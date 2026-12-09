#!/usr/bin/env python3
"""Run Paper #144 v1.1.0 Bravyi-grade circuit-level noise sweep on 20 Grace cores.
Decoders:
  - Rotated surface codes (d=11,13,15): PyMatching v2 MWPM
  - BB qLDPC codes ([[144,12,12]], [[180,8,16]], [[216,12,12]], [[216,8,14]]):
    Min-Sum BP + OSD-CS (order=10, matched max_iter) via ldpc.BpOsdDecoder
"""
from __future__ import annotations
import argparse, csv, json, math, pathlib, time
import numpy as np
import sinter
import stim
from scipy.sparse import csc_matrix
from scipy.stats import beta as beta_dist
from ldpc.bposd_decoder import BpOsdDecoder

from build_bb_circuits import (
    audit_bb_schedule_and_dcirc,
    build_bb_circuit,
    build_rotated_surface_circuit,
)


def dem_to_matrices(dem: stim.DetectorErrorModel):
    """Convert a Stim DetectorErrorModel to sparse (H_det, H_obs, priors)."""
    dem_flat = dem.flattened()
    n_det = dem_flat.num_detectors
    n_obs = dem_flat.num_observables
    rows_h, cols_h = [], []
    rows_o, cols_o = [], []
    priors = []
    col = 0
    for inst in dem_flat:
        if inst.type != "error":
            continue
        p = float(inst.args_copy()[0])
        if p <= 0.0:
            continue
        dets = set()
        obs = set()
        for t in inst.targets_copy():
            if t.is_relative_detector_id():
                d = t.val
                if d in dets:
                    dets.remove(d)
                else:
                    dets.add(d)
            elif t.is_logical_observable_id():
                o = t.val
                if o in obs:
                    obs.remove(o)
                else:
                    obs.add(o)
        if not dets and not obs:
            continue
        for d in dets:
            rows_h.append(d)
            cols_h.append(col)
        for o in obs:
            rows_o.append(o)
            cols_o.append(col)
        priors.append(min(max(p, 1e-12), 0.499999))
        col += 1
    H_det = csc_matrix((np.ones(len(rows_h), dtype=np.uint8), (rows_h, cols_h)), shape=(n_det, col))
    H_obs = csc_matrix((np.ones(len(rows_o), dtype=np.uint8), (rows_o, cols_o)), shape=(n_obs, col))
    return H_det, H_obs, np.array(priors, dtype=np.float64)


class CompiledBpOsd(sinter.CompiledDecoder):
    def __init__(self, dem: stim.DetectorErrorModel, max_iter: int, osd_order: int):
        self.H_det, self.H_obs, self.priors = dem_to_matrices(dem)
        self.n_det = dem.num_detectors
        self.n_obs = dem.num_observables
        self.dec = BpOsdDecoder(
            self.H_det,
            error_channel=self.priors.tolist(),
            max_iter=max_iter,
            bp_method="minimum_sum",
            schedule="serial",
            ms_scaling_factor=0.625,
            osd_method="osd_cs",
            osd_order=osd_order,
        )

    def decode_shots_bit_packed(self, *, bit_packed_detection_event_data: np.ndarray) -> np.ndarray:
        n_shots = bit_packed_detection_event_data.shape[0]
        dets = np.unpackbits(
            bit_packed_detection_event_data, axis=1, bitorder="little"
        )[:, : self.n_det]
        out_obs = np.zeros((n_shots, self.n_obs), dtype=np.uint8)
        for i in range(n_shots):
            syn = dets[i]
            if not np.any(syn):
                continue
            err = self.dec.decode(syn)
            pred = (self.H_obs @ err) & 1
            out_obs[i] = pred
        return np.packbits(out_obs, axis=1, bitorder="little")


class SinterBpOsdDecoder(sinter.Decoder):
    def __init__(self, max_iter: int = 30, osd_order: int = 10):
        self.max_iter = max_iter
        self.osd_order = osd_order

    def compile_decoder_for_dem(self, *, dem: stim.DetectorErrorModel) -> sinter.CompiledDecoder:
        return CompiledBpOsd(dem, max_iter=self.max_iter, osd_order=self.osd_order)


def clopper_pearson_95(errors: int, shots: int) -> tuple[float, float]:
    if shots <= 0:
        return (0.0, 1.0)
    lo = 0.0 if errors == 0 else float(beta_dist.ppf(0.025, errors, shots - errors + 1))
    hi = 1.0 if errors == shots else float(beta_dist.ppf(0.975, errors + 1, shots - errors))
    return (lo, hi)


def per_round_per_qubit(p_block: float, k: int, rounds: int) -> float:
    if p_block <= 0.0:
        return 0.0
    if p_block >= 1.0:
        return 1.0
    return 1.0 - math.pow(1.0 - p_block, 1.0 / (k * rounds))


def run_pilot(by_id: dict, audits: dict, workers: int, max_iter: int, osd_order: int):
    print(f"=== PILOT TIMING CALIBRATION (workers={workers}, max_iter={max_iter}, osd_order={osd_order}, schedule=serial) ===", flush=True)
    for cid in ["bb15x6_180_8_16", "bb12x9_216_8_14"]:
        c_ent = by_id[cid]
        aud = audits[cid]
        for p in (5e-4, 1e-3, 3e-3, 5e-3):
            circ = build_bb_circuit(
                c_ent["ell"], c_ent["m"], c_ent["A_monomials"], c_ent["B_monomials"],
                rounds=c_ent["d"], basis="memory_z", noise_model="SD6", p=p,
                a_perm=tuple(aud["a_perm"]), b_perm=tuple(aud["b_perm"]), at_perm=tuple(aud["at_perm"]),
            )
            t0 = time.perf_counter()
            stats = sinter.collect(
                num_workers=workers,
                tasks=[sinter.Task(circuit=circ, json_metadata={"code": cid, "p": p})],
                decoders=["bposd10"],
                custom_decoders={"bposd10": SinterBpOsdDecoder(max_iter=max_iter, osd_order=osd_order)},
                max_shots=500,
                max_errors=500,
            )
            dt = time.perf_counter() - t0
            st = stats[0]
            print(f"PILOT {cid} p={p:.1e}: shots={st.shots} errors={st.errors} dt={dt:.2f}s rate={st.shots/max(dt,1e-6):.1f} shots/s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=20)
    ap.add_argument("--max-iter", type=int, default=30)
    ap.add_argument("--osd-order", type=int, default=10)
    ap.add_argument("--pilot-only", action="store_true")
    ap.add_argument("--bposd-max-shots", type=int, default=2_000_000)
    ap.add_argument("--bposd-low-p-shots", type=int, default=500_000)
    ap.add_argument("--pm-max-shots", type=int, default=10_000_000)
    args = ap.parse_args()

    base = pathlib.Path(__file__).resolve().parents[1]
    cat = json.loads((base / "exports/qldpc_hw_catalog.json").read_text())
    target_bb = ["bb12x6_144_12_12", "bb15x6_180_8_16", "bb18x6_216_12_12", "bb12x9_216_8_14"]
    by_id = {c["id"]: c for c in cat["codes"]}

    out_dir = base / "sim/out"
    out_dir.mkdir(parents=True, exist_ok=True)

    audits = {}
    for cid in target_bb:
        aud = audit_bb_schedule_and_dcirc(by_id[cid])
        audits[cid] = aud
        print(f"AUDIT {cid}: p0_viol=0 d_alg={aud['d_alg']} d_circ_ub=(Z={aud['d_circ_ub_z']}, X={aud['d_circ_ub_x']}) sched=({aud['a_perm']},{aud['b_perm']},{aud['at_perm']})", flush=True)
    (out_dir / "dcirc_audit.json").write_text(json.dumps(list(audits.values()), indent=2) + "\n")

    if args.pilot_only:
        run_pilot(by_id, audits, args.workers, args.max_iter, args.osd_order)
        return

    # Export canonical multi-round Stim circuits for external reproducibility
    for cid in target_bb:
        c_ent = by_id[cid]
        aud = audits[cid]
        for basis, btag in (("memory_z", "mz"), ("memory_x", "mx")):
            circ = build_bb_circuit(
                c_ent["ell"], c_ent["m"], c_ent["A_monomials"], c_ent["B_monomials"],
                rounds=c_ent["d"], basis=basis, noise_model="SD6", p=1e-3,
                a_perm=tuple(aud["a_perm"]), b_perm=tuple(aud["b_perm"]), at_perm=tuple(aud["at_perm"]),
            )
            (base / "exports" / f"{cid}_sd6_p1e3_{btag}.stim").write_text(str(circ) + "\n")

    ps = [5e-4, 7e-4, 1e-3, 1.5e-3, 2e-3, 3e-3, 4e-3, 5e-3]
    surf_ds = [11, 13, 15]

    pm_tasks = []
    bb_tasks = []

    # 1. SD6 + SI1000 main grid
    for nm in ("SD6", "SI1000"):
        for p in ps:
            me = 100 if p <= 7e-4 else 200
            for basis in ("memory_z", "memory_x"):
                for d in surf_ds:
                    circ = build_rotated_surface_circuit(d, d, basis, nm, p)
                    pm_tasks.append(sinter.Task(
                        circuit=circ,
                        json_metadata={"code": f"surf_d{d}", "family": "surface", "n": 2*d*d - 1, "k": 1, "d": d, "rounds": d, "basis": basis, "noise": nm, "p": p, "p_idle_mult": 1.0},
                        collection_options=sinter.CollectionOptions(max_shots=args.pm_max_shots, max_errors=me),
                    ))
                for cid in target_bb:
                    c_ent = by_id[cid]
                    aud = audits[cid]
                    circ = build_bb_circuit(
                        c_ent["ell"], c_ent["m"], c_ent["A_monomials"], c_ent["B_monomials"],
                        rounds=c_ent["d"], basis=basis, noise_model=nm, p=p,
                        a_perm=tuple(aud["a_perm"]), b_perm=tuple(aud["b_perm"]), at_perm=tuple(aud["at_perm"]),
                    )
                    if p <= 1.5e-3:
                        bb_ms = min(args.bposd_max_shots, 100_000)
                    elif p <= 3.0e-3:
                        bb_ms = min(args.bposd_max_shots, 40_000)
                    else:
                        bb_ms = min(args.bposd_max_shots, 10_000)
                    bb_tasks.append(sinter.Task(
                        circuit=circ,
                        json_metadata={"code": cid, "family": "bb", "n": c_ent["n"], "k": c_ent["k"], "d": c_ent["d"], "rounds": c_ent["d"], "basis": basis, "noise": nm, "p": p, "p_idle_mult": 1.0},
                        collection_options=sinter.CollectionOptions(max_shots=bb_ms, max_errors=me),
                    ))

    # 2. Neutral-atom AOD idle/shuttle sensitivity sweep at p=1e-3
    for mult in (0.1, 0.5, 1.0, 2.0):
        p = 1e-3
        p_idle = mult * p
        me = 100
        for basis in ("memory_z", "memory_x"):
            for d in (13, 15):
                circ = build_rotated_surface_circuit(d, d, basis, "AOD", p, idle_override=p_idle)
                pm_tasks.append(sinter.Task(
                    circuit=circ,
                    json_metadata={"code": f"surf_d{d}", "family": "surface", "n": 2*d*d - 1, "k": 1, "d": d, "rounds": d, "basis": basis, "noise": "AOD", "p": p, "p_idle_mult": mult},
                    collection_options=sinter.CollectionOptions(max_shots=args.pm_max_shots, max_errors=me),
                ))
            for cid in target_bb:
                c_ent = by_id[cid]
                aud = audits[cid]
                circ = build_bb_circuit(
                    c_ent["ell"], c_ent["m"], c_ent["A_monomials"], c_ent["B_monomials"],
                    rounds=c_ent["d"], basis=basis, noise_model="AOD", p=p,
                    a_perm=tuple(aud["a_perm"]), b_perm=tuple(aud["b_perm"]), at_perm=tuple(aud["at_perm"]),
                    idle_override=p_idle,
                )
                bb_tasks.append(sinter.Task(
                    circuit=circ,
                    json_metadata={"code": cid, "family": "bb", "n": c_ent["n"], "k": c_ent["k"], "d": c_ent["d"], "rounds": c_ent["d"], "basis": basis, "noise": "AOD", "p": p, "p_idle_mult": mult},
                    collection_options=sinter.CollectionOptions(max_shots=40_000, max_errors=me),
                ))

    t0 = time.perf_counter()
    print(f"=== Running {len(pm_tasks)} PyMatching surface-code tasks on {args.workers} workers ===", flush=True)
    pm_stats = sinter.collect(
        num_workers=args.workers,
        tasks=pm_tasks,
        decoders=["pymatching"],
        save_resume_filepath=str(out_dir / "sinter_pm.csv"),
    )
    print(f"PyMatching complete in {time.perf_counter() - t0:.1f}s", flush=True)

    t1 = time.perf_counter()
    print(f"=== Running {len(bb_tasks)} BP-OSD(order={args.osd_order}, max_iter={args.max_iter}) BB qLDPC tasks on {args.workers} workers ===", flush=True)
    bb_stats = sinter.collect(
        num_workers=args.workers,
        tasks=bb_tasks,
        decoders=["bposd10"],
        custom_decoders={"bposd10": SinterBpOsdDecoder(max_iter=args.max_iter, osd_order=args.osd_order)},
        save_resume_filepath=str(out_dir / "sinter_bb.csv"),
    )
    print(f"BP-OSD complete in {time.perf_counter() - t1:.1f}s", flush=True)

    all_stats = list(pm_stats) + list(bb_stats)
    # Write combined raw CSV
    raw_csv = out_dir / "qldpc_sinter_raw.csv"
    with raw_csv.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["code", "family", "n", "k", "d", "rounds", "noise", "p", "p_idle_mult", "basis", "decoder",
                    "shots", "errors", "discards", "seconds",
                    "P_L", "P_L_lo95", "P_L_hi95", "p_L_per_round_qubit", "p_L_lo95", "p_L_hi95"])
        rows_by_key = {}
        for st in all_stats:
            md = st.json_metadata
            e, n_sh = int(st.errors), int(st.shots)
            k, R = int(md["k"]), int(md["rounds"])
            P_L = e / n_sh if n_sh > 0 else 0.0
            P_lo, P_hi = clopper_pearson_95(e, n_sh)
            p_L = per_round_per_qubit(P_L, k, R)
            p_lo = per_round_per_qubit(P_lo, k, R)
            p_hi = per_round_per_qubit(P_hi, k, R)
            rec = {
                **md,
                "decoder": st.decoder,
                "shots": n_sh,
                "errors": e,
                "discards": int(st.discards),
                "seconds": round(float(st.seconds), 3),
                "P_L": P_L, "P_L_lo95": P_lo, "P_L_hi95": P_hi,
                "p_L": p_L, "p_L_lo95": p_lo, "p_L_hi95": p_hi,
            }
            w.writerow([
                md["code"], md["family"], md["n"], k, md["d"], R, md["noise"], md["p"], md["p_idle_mult"], md["basis"], st.decoder,
                n_sh, e, int(st.discards), round(float(st.seconds), 3),
                f"{P_L:.6e}", f"{P_lo:.6e}", f"{P_hi:.6e}", f"{p_L:.6e}", f"{p_lo:.6e}", f"{p_hi:.6e}",
            ])
            key = (md["code"], md["noise"], md["p"], md["p_idle_mult"])
            rows_by_key.setdefault(key, {})[md["basis"]] = rec

    # Aggregate worst-basis & joint logical error per (code, noise, p, p_idle_mult)
    agg = []
    for (code, noise, p, mult), bmap in sorted(rows_by_key.items()):
        rz, rx = bmap.get("memory_z"), bmap.get("memory_x")
        if not (rz and rx):
            continue
        k, R = rz["k"], rz["rounds"]
        worst = rz if rz["P_L"] >= rx["P_L"] else rx
        P_joint = 1.0 - (1.0 - rz["P_L"]) * (1.0 - rx["P_L"])
        P_joint_lo = 1.0 - (1.0 - rz["P_L_lo95"]) * (1.0 - rx["P_L_lo95"])
        P_joint_hi = 1.0 - (1.0 - rz["P_L_hi95"]) * (1.0 - rx["P_L_hi95"])
        p_joint = per_round_per_qubit(P_joint, k, R)
        entry = {
            "code": code, "family": rz["family"], "n": rz["n"], "k": k, "d": rz["d"], "rounds": R,
            "noise": noise, "p": p, "p_idle_mult": mult, "decoder": rz["decoder"],
            "worst_basis": worst["basis"],
            "P_L_z": rz["P_L"], "P_L_x": rx["P_L"],
            "P_L_worst": worst["P_L"], "P_L_worst_lo95": worst["P_L_lo95"], "P_L_worst_hi95": worst["P_L_hi95"],
            "p_L_worst": worst["p_L"], "p_L_worst_lo95": worst["p_L_lo95"], "p_L_worst_hi95": worst["p_L_hi95"],
            "P_L_joint": P_joint, "P_L_joint_lo95": P_joint_lo, "P_L_joint_hi95": P_joint_hi,
            "p_L_joint": p_joint,
            "shots_z": rz["shots"], "errors_z": rz["errors"],
            "shots_x": rx["shots"], "errors_x": rx["errors"],
        }
        if rz["family"] == "surface":
            entry["P_L_k8_matched"] = 1.0 - math.pow(1.0 - worst["P_L"], 8)
            entry["P_L_k12_matched"] = 1.0 - math.pow(1.0 - worst["P_L"], 12)
        agg.append(entry)

    summary = {
        "schema": "omega-principia-qldpc-v1.1.0",
        "total_wall_seconds": round(time.perf_counter() - t0, 2),
        "workers": args.workers,
        "bposd_config": {"bp_method": "minimum_sum", "schedule": "serial", "ms_scaling_factor": 0.625, "osd_method": "osd_cs", "osd_order": args.osd_order, "max_iter": args.max_iter},
        "dcirc_audit": list(audits.values()),
        "results": agg,
    }
    (out_dir / "qldpc_v11_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"DONE: total_wall={summary['total_wall_seconds']}s, rows={len(agg)}, saved {out_dir / 'qldpc_v11_summary.json'}", flush=True)


if __name__ == "__main__":
    main()
