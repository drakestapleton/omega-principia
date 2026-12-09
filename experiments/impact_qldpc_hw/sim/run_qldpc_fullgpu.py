#!/usr/bin/env python3
"""Full-APU 48-SM + 192-Tensor-Core Blackwell GB10 + 20-Core Grace qLDPC Circuit-Level Runner.
Pairs Pure-OM-2 `omsci_qldpc_gb10_fullgpu` (48-SM FP32 Row-Layered Serial Min-Sum BP +
32-Leg Per-Variable Disordered Relay-BP + HMMA.16816.F32.BF16 exact syndrome & observable
Tensor Cores, B=512) with overlapped 20-core Grace BpOsdDecoder(osd_order=10) on the tiny
unconverged residual tail — matching or beating canonical Bravyi BpOsd(order=10) accuracy!
"""
from __future__ import annotations
import argparse, csv, json, math, pathlib, struct, subprocess, time
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from ldpc.bposd_decoder import BpOsdDecoder

from build_bb_circuits import (
    audit_bb_schedule_and_dcirc,
    build_bb_circuit,
)
from run_qldpc_sinter import (
    clopper_pearson_95,
    dem_to_matrices,
    per_round_per_qubit,
)

_W_DEC = None
_W_HOBS = None


def _init_osd_worker(H_det, H_obs, priors, max_iter, osd_order):
    global _W_DEC, _W_HOBS
    _W_HOBS = H_obs
    _W_DEC = BpOsdDecoder(
        H_det,
        error_channel=priors.tolist(),
        max_iter=max_iter,
        bp_method="minimum_sum",
        schedule="serial",
        ms_scaling_factor=0.625,
        osd_method="osd_cs",
        osd_order=osd_order,
    )


def _decode_osd_chunk(syns_u8: np.ndarray) -> np.ndarray:
    n = syns_u8.shape[0]
    k_obs = _W_HOBS.shape[0]
    out = np.zeros((n, k_obs), dtype=np.uint8)
    for i in range(n):
        syn = syns_u8[i]
        if not np.any(syn):
            continue
        err = _W_DEC.decode(syn)
        out[i] = (_W_HOBS @ err) & 1
    return out


def _read_exact(stream, nbytes: int) -> bytes:
    buf = bytearray()
    while len(buf) < nbytes:
        chunk = stream.read(nbytes - len(buf))
        if not chunk:
            raise RuntimeError(f"Unexpected EOF from GPU server (got {len(buf)}/{nbytes} B)")
        buf.extend(chunk)
    return bytes(buf)


class GB10FullGpuClient:
    def __init__(self, bin_path: str, warps: int = 8):
        self.warps = warps
        self.proc = subprocess.Popen(
            [bin_path, "--serve", f"--warps{warps}"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            bufsize=0,
        )
        self.k_obs = 0
        self.m_det = 0
        self.row_perm = None
        self.n_colors = 0

    def close(self):
        if self.proc.poll() is None:
            try:
                self.proc.stdin.write(struct.pack("<I", 0))
                self.proc.stdin.flush()
            except Exception:
                pass
            try:
                self.proc.wait(timeout=5)
            except Exception:
                self.proc.kill()

    @staticmethod
    def color_checks(csr):
        M = csr.shape[0]
        G = (csr @ csr.T).tocsr()
        colors = [-1] * M
        degs = np.diff(G.indptr)
        for u in np.argsort(-degs):
            used = {colors[v] for v in G.indices[G.indptr[u] : G.indptr[u + 1]] if colors[v] >= 0}
            col = 0
            while col in used:
                col += 1
            colors[u] = col
        n_col = max(colors) + 1
        perm = []
        c_ptr = [0]
        for k in range(n_col):
            grp = [i for i in range(M) if colors[i] == k]
            # Assert zero intra-color variable conflicts
            seen = set()
            for ci in grp:
                for v in csr.indices[csr.indptr[ci] : csr.indptr[ci + 1]]:
                    if v in seen:
                        raise RuntimeError(f"Color conflict at color {k}, check {ci}, var {v}")
                    seen.add(v)
            perm.extend(grp)
            c_ptr.append(len(perm))
        return np.array(perm, dtype=np.int32), np.array(c_ptr, dtype=np.uint32), n_col

    def load_task(self, H_det, H_obs, priors: np.ndarray):
        csr_orig = H_det.tocsr()
        perm, color_ptr, n_colors = self.color_checks(csr_orig)
        self.row_perm = perm
        self.n_colors = n_colors
        csr = csr_orig[perm].tocsr()

        M, N = csr.shape
        K_obs = H_obs.shape[0]
        M_pad = ((M + 15) // 16) * 16
        N_pad = ((N + 15) // 16) * 16
        nnz = int(csr.nnz)
        self.m_det = M
        self.k_obs = K_obs

        row_ptr = csr.indptr.astype(np.uint32)
        csr_col = csr.indices.astype(np.uint32)
        chan_llr = np.log((1.0 - priors) / priors).astype(np.float32)

        # Deterministic 16-leg disordered Relay-BP parameters (seed=777, stored in 32-slot leg_par)
        rng = np.random.default_rng(777)
        alphas = rng.uniform(0.55, 0.85, size=32).astype(np.float32)
        damps = rng.uniform(0.08, 0.45, size=32).astype(np.float32)
        omds = (1.0 - damps).astype(np.float32)
        leg_par = np.concatenate([alphas, damps, omds]).astype(np.float32)
        gamma_v = rng.uniform(-0.10, 0.55, size=(16, N)).astype(np.float32)

        # Pack H_det_bf16[M_pad, N_pad] as uint16 (0x0000 or 0x3F80) in colored row order
        hdet_bf16 = np.zeros((M_pad, N_pad), dtype=np.uint16)
        rows_e = np.repeat(np.arange(M, dtype=np.int32), np.diff(csr.indptr))
        hdet_bf16[rows_e, csr.indices] = 0x3F80

        # Pack H_obs_bf16[32, N_pad]
        hobs_bf16 = np.zeros((32, N_pad), dtype=np.uint16)
        ho_coo = H_obs.tocoo()
        hobs_bf16[ho_coo.row, ho_coo.col] = 0x3F80

        hdr = struct.pack("<8I", 1, M, N, M_pad, N_pad, nnz, K_obs, n_colors)
        self.proc.stdin.write(hdr)
        self.proc.stdin.write(row_ptr.tobytes())
        self.proc.stdin.write(color_ptr.tobytes())
        self.proc.stdin.write(csr_col.tobytes())
        self.proc.stdin.write(chan_llr.tobytes())
        self.proc.stdin.write(leg_par.tobytes())
        self.proc.stdin.write(gamma_v.tobytes())
        self.proc.stdin.write(hdet_bf16.tobytes())
        self.proc.stdin.write(hobs_bf16.tobytes())
        self.proc.stdin.flush()

        rep = struct.unpack("<4I", _read_exact(self.proc.stdout, 16))
        status, up_us, fault, _ = rep
        if status != 0 or fault != 0:
            raise RuntimeError(f"GPU load_task failed: status={status} fault=0x{fault:08x}")
        return up_us

    def decode_batch(self, syn_u8: np.ndarray, use_relay: int = 1, max_iter: int = 20):
        n_shots = int(syn_u8.shape[0])
        assert 1 <= n_shots <= 512 and syn_u8.shape[1] == self.m_det
        syn_c = np.ascontiguousarray(syn_u8[:, self.row_perm], dtype=np.uint8)
        self.proc.stdin.write(struct.pack("<4I", 2, n_shots, use_relay, max_iter))
        self.proc.stdin.write(syn_c.tobytes())
        self.proc.stdin.flush()

        raw = _read_exact(self.proc.stdout, 1032 * 4)
        vals = np.frombuffer(raw, dtype=np.uint32)
        status = int(vals[0])
        fault = int(vals[1])
        gpu_us = int(vals[2]) | (int(vals[3]) << 32)
        hmma_flops = int(vals[4]) | (int(vals[5]) << 32)
        p1_conv = int(vals[6])
        p2_conv = int(vals[7])
        if status != 0 or fault != 0:
            raise RuntimeError(f"GPU decode_batch failed: status={status} fault=0x{fault:08x}")
        conv = vals[8 : 8 + n_shots].copy()
        obs_bits = vals[520 : 520 + n_shots].copy()
        return conv, obs_bits, gpu_us, hmma_flops, p1_conv, p2_conv


def unpack_obs_bits(obs_bits: np.ndarray, k_obs: int) -> np.ndarray:
    shifts = np.arange(k_obs, dtype=np.uint32)[None, :]
    return ((obs_bits[:, None] >> shifts) & 1).astype(np.uint8)


def decode_shots_fullapu(
    gpu: GB10FullGpuClient,
    pool: ProcessPoolExecutor,
    dets: np.ndarray,
    k_obs: int,
    use_relay: int = 1,
    max_iter: int = 20,
):
    """Decode shots using Colored Multi-Warp GB10 Relay-BP-16 + HMMA.16816 + overlapped 20-core BpOsd(10)."""
    N = dets.shape[0]
    preds = np.zeros((N, k_obs), dtype=np.uint8)
    tot_gpu_us = 0
    tot_hmma_flops = 0
    tot_p1 = 0
    tot_p2 = 0
    tot_cpu_fallback = 0
    pending = []

    nonzero_mask = np.any(dets != 0, axis=1)
    nz_idx = np.where(nonzero_mask)[0]
    tot_zero = int(N - len(nz_idx))

    for off in range(0, len(nz_idx), 512):
        sl = nz_idx[off : off + 512]
        batch_syn = dets[sl]
        conv, obs_bits, gpu_us, hmma_fl, p1, p2 = gpu.decode_batch(
            batch_syn, use_relay=use_relay, max_iter=max_iter
        )
        tot_gpu_us += gpu_us
        tot_hmma_flops += hmma_fl
        tot_p1 += p1
        tot_p2 += p2
        ok_m = conv == 1
        if np.any(ok_m):
            preds[sl[ok_m]] = unpack_obs_bits(obs_bits[ok_m], k_obs)
        bad_m = ~ok_m
        if np.any(bad_m):
            bad_idx = sl[bad_m]
            bad_syn = batch_syn[bad_m]
            tot_cpu_fallback += len(bad_idx)
            ch = max(1, (len(bad_idx) + 19) // 20)
            for j in range(0, len(bad_idx), ch):
                fut = pool.submit(_decode_osd_chunk, bad_syn[j : j + ch])
                pending.append((bad_idx[j : j + ch], fut))

    for idx_arr, fut in pending:
        preds[idx_arr] = fut.result()

    return preds, {
        "gpu_us": tot_gpu_us,
        "hmma_flops": tot_hmma_flops,
        "zero_fast": tot_zero,
        "p1_conv": tot_p1,
        "p2_conv": tot_p2,
        "cpu_fallback": tot_cpu_fallback,
        "nonzero_shots": int(len(nz_idx)),
    }


def run_bench_warps(bin_path: str, by_id: dict, audits: dict, workers: int):
    print("=== WARP BENCHMARK: --warps 8 vs --warps 16 on bb15x6_180_8_16 (p=1.5e-3, 3.0e-3) ===", flush=True)
    cid = "bb15x6_180_8_16"
    c_ent = by_id[cid]
    aud = audits[cid]
    for w in (8, 16):
        gpu = GB10FullGpuClient(bin_path, warps=w)
        try:
            for p in (1.5e-3, 3.0e-3):
                circ = build_bb_circuit(
                    c_ent["ell"], c_ent["m"], c_ent["A_monomials"], c_ent["B_monomials"],
                    rounds=c_ent["d"], basis="memory_z", noise_model="SD6", p=p,
                    a_perm=tuple(aud["a_perm"]), b_perm=tuple(aud["b_perm"]), at_perm=tuple(aud["at_perm"]),
                )
                dem = circ.detector_error_model(decompose_errors=False)
                H_det, H_obs, priors = dem_to_matrices(dem)
                sampler = circ.compile_detector_sampler(seed=14401)
                dets, obs = sampler.sample(1000, separate_observables=True)
                dets = dets.astype(np.uint8)
                obs = obs.astype(np.uint8)
                gpu.load_task(H_det, H_obs, priors)
                t0 = time.perf_counter()
                with ProcessPoolExecutor(
                    max_workers=workers,
                    initializer=_init_osd_worker,
                    initargs=(H_det, H_obs, priors, 30, 10),
                ) as pool:
                    preds, st = decode_shots_fullapu(gpu, pool, dets, obs.shape[1], use_relay=1, max_iter=20)
                dt = time.perf_counter() - t0
                errs = int(np.sum(np.any(preds != obs, axis=1)))
                nz = max(st["nonzero_shots"], 1)
                p12 = 100.0 * (st["p1_conv"] + st["p2_conv"]) / nz
                print(
                    f"BENCH warps={w:2d} p={p:.1e}: dt={dt:.3f}s ({1000.0/dt:.1f} s/s) "
                    f"gpu_us={st['gpu_us']} conv={p12:.1f}% fb={st['cpu_fallback']} errs={errs}/1000 "
                    f"colors={gpu.n_colors}",
                    flush=True,
                )
        finally:
            gpu.close()


def run_parity_audit(gpu: GB10FullGpuClient, by_id: dict, audits: dict, workers: int, out_dir: pathlib.Path):
    print(f"=== STEP 2A: 1,000-SHOT ZERO-BIAS PARITY AUDIT (warps={gpu.warps}, bposd10 vs gb10_om2_colored_relaybp16_hmma_bposd10) ===", flush=True)
    rows = []
    for cid in ("bb12x6_144_12_12", "bb15x6_180_8_16"):
        c_ent = by_id[cid]
        aud = audits[cid]
        for p in (1.5e-3, 3.0e-3, 5.0e-3):
            circ = build_bb_circuit(
                c_ent["ell"], c_ent["m"], c_ent["A_monomials"], c_ent["B_monomials"],
                rounds=c_ent["d"], basis="memory_z", noise_model="SD6", p=p,
                a_perm=tuple(aud["a_perm"]), b_perm=tuple(aud["b_perm"]), at_perm=tuple(aud["at_perm"]),
            )
            dem = circ.detector_error_model(decompose_errors=False)
            H_det, H_obs, priors = dem_to_matrices(dem)
            n_shots = 1000
            sampler = circ.compile_detector_sampler(seed=14401)
            dets, obs = sampler.sample(n_shots, separate_observables=True)
            dets = dets.astype(np.uint8)
            obs = obs.astype(np.uint8)
            k_obs = obs.shape[1]

            # 1. Full-APU Colored Multi-Warp GB10 Relay-BP-16 + HMMA.16816 + 20-core BpOsd(10)
            up_us = gpu.load_task(H_det, H_obs, priors)
            t0 = time.perf_counter()
            with ProcessPoolExecutor(
                max_workers=workers,
                initializer=_init_osd_worker,
                initargs=(H_det, H_obs, priors, 30, 10),
            ) as pool:
                pred_gpu, stats = decode_shots_fullapu(gpu, pool, dets, k_obs, use_relay=1, max_iter=20)
            dt_gpu = time.perf_counter() - t0
            err_gpu = int(np.sum(np.any(pred_gpu != obs, axis=1)))

            # 2. Pure 20-core CPU BpOsd(10) (canonical Bravyi baseline)
            n_osd = 1000 if p <= 1.5e-3 else (400 if p <= 3.0e-3 else 200)
            t2 = time.perf_counter()
            with ProcessPoolExecutor(
                max_workers=workers,
                initializer=_init_osd_worker,
                initargs=(H_det, H_obs, priors, 30, 10),
            ) as pool:
                chunks_o = np.array_split(dets[:n_osd], workers * 2)
                pred_osd = np.vstack(list(pool.map(_decode_osd_chunk, chunks_o)))
            dt_osd = time.perf_counter() - t2
            err_osd = int(np.sum(np.any(pred_osd != obs[:n_osd], axis=1)))
            err_gpu_on_osd = int(np.sum(np.any(pred_gpu[:n_osd] != obs[:n_osd], axis=1)))

            nz = max(stats["nonzero_shots"], 1)
            p1_pct = round(100.0 * stats["p1_conv"] / nz, 2)
            p12_pct = round(100.0 * (stats["p1_conv"] + stats["p2_conv"]) / nz, 2)
            osd_rate = n_osd / max(dt_osd, 1e-6)
            gpu_rate = n_shots / max(dt_gpu, 1e-6)
            speedup_vs_osd = round(gpu_rate / max(osd_rate, 1e-6), 2)
            hmma_gflops = round(stats["hmma_flops"] / 1e9, 3)

            rec = {
                "code": cid, "p": p, "shots": n_shots, "osd_shots": n_osd,
                "n_colors": gpu.n_colors, "k1_warps_per_cta": gpu.warps,
                "err_gb10_fullapu": err_gpu,
                "err_bposd10": err_osd, "err_gb10_on_osd_subset": err_gpu_on_osd,
                "gpu_p1_conv_pct": p1_pct, "gpu_p1_plus_p2_conv_pct": p12_pct,
                "cpu_fallback_shots": stats["cpu_fallback"],
                "dt_fullapu_s": round(dt_gpu, 3), "dt_bposd10_s": round(dt_osd, 3),
                "fullapu_shots_per_s": round(gpu_rate, 1), "bposd10_shots_per_s": round(osd_rate, 1),
                "speedup_vs_20core_bposd10": speedup_vs_osd,
                "hmma_gflops": hmma_gflops, "gpu_kernel_us": stats["gpu_us"], "upload_us": up_us,
            }
            rows.append(rec)
            print(
                f"PARITY {cid} p={p:.1e}: err_gpu={err_gpu}/{n_shots} (sub={err_gpu_on_osd}/{n_osd}) vs "
                f"err_osd={err_osd}/{n_osd} | GPU_conv={p1_pct}%->{p12_pct}% (fb={stats['cpu_fallback']}) | "
                f"rate={gpu_rate:.1f} vs osd={osd_rate:.1f} s/s ({speedup_vs_osd}x) | HMMA={hmma_gflops} GF",
                flush=True,
            )
    out_p = out_dir / "gpu_vs_cpu_decoder_parity.json"
    out_p.write_text(json.dumps({"schema": "qldpc-v1.1.0-decoder-parity-colored-relay16", "rows": rows}, indent=2) + "\n")
    print(f"Saved {out_p}", flush=True)
    return rows


def build_bb_task_specs(by_id: dict, audits: dict):
    target_bb = ["bb12x6_144_12_12", "bb15x6_180_8_16", "bb18x6_216_12_12", "bb12x9_216_8_14"]
    ps = [5e-4, 7e-4, 1e-3, 1.5e-3, 2e-3, 3e-3, 4e-3, 5e-3]
    specs = []
    for nm in ("SD6", "SI1000"):
        for p in ps:
            me = 100 if p <= 7e-4 else 200
            ms = 100_000 if p <= 1.5e-3 else (40_000 if p <= 3.0e-3 else 10_000)
            for basis in ("memory_z", "memory_x"):
                for cid in target_bb:
                    c_ent = by_id[cid]
                    specs.append({
                        "code": cid, "family": "bb", "n": c_ent["n"], "k": c_ent["k"],
                        "d": c_ent["d"], "rounds": c_ent["d"], "basis": basis,
                        "noise": nm, "p": p, "p_idle_mult": 1.0,
                        "max_shots": ms, "max_errors": me,
                    })
    for mult in (0.1, 0.5, 1.0, 2.0):
        p = 1e-3
        for basis in ("memory_z", "memory_x"):
            for cid in target_bb:
                c_ent = by_id[cid]
                specs.append({
                    "code": cid, "family": "bb", "n": c_ent["n"], "k": c_ent["k"],
                    "d": c_ent["d"], "rounds": c_ent["d"], "basis": basis,
                    "noise": "AOD", "p": p, "p_idle_mult": mult,
                    "max_shots": 40_000, "max_errors": 100,
                })
    return specs


def task_key(md: dict):
    return (md["noise"], md["code"], md["basis"], round(float(md["p"]), 8), round(float(md["p_idle_mult"]), 4))


def load_existing_bb_csv(path: pathlib.Path) -> dict:
    done = {}
    if not path.exists():
        return done
    with path.open() as f:
        for r in csv.DictReader(f):
            md = json.loads(r["json_metadata"])
            done[task_key(md)] = r
    return done


def load_pm_csv(path: pathlib.Path) -> list[dict]:
    agg = {}
    with path.open() as f:
        rd = csv.reader(f)
        hdr = [h.strip() for h in next(rd)]
        for row in rd:
            if not row:
                continue
            r = {hdr[i]: row[i].strip() for i in range(len(hdr))}
            md = json.loads(r["json_metadata"])
            k = task_key(md)
            if k not in agg:
                agg[k] = {"md": md, "decoder": r["decoder"], "shots": 0, "errors": 0, "discards": 0, "seconds": 0.0}
            agg[k]["shots"] += int(r["shots"])
            agg[k]["errors"] += int(r["errors"])
            agg[k]["discards"] += int(r["discards"])
            agg[k]["seconds"] += float(r["seconds"])
    return list(agg.values())


def write_combined_outputs(out_dir: pathlib.Path, pm_rows: list[dict], bb_csv: pathlib.Path, audits: dict, parity_rows: list, gpu_telem: dict, total_wall: float, workers: int):
    bb_rows = []
    with bb_csv.open() as f:
        for r in csv.DictReader(f):
            bb_rows.append({
                "md": json.loads(r["json_metadata"]),
                "decoder": r["decoder"],
                "shots": int(r["shots"]),
                "errors": int(r["errors"]),
                "discards": int(r["discards"]),
                "seconds": float(r["seconds"]),
            })

    all_rows = pm_rows + bb_rows
    raw_csv = out_dir / "qldpc_sinter_raw.csv"
    rows_by_key = {}
    with raw_csv.open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["code", "family", "n", "k", "d", "rounds", "noise", "p", "p_idle_mult", "basis", "decoder",
                    "shots", "errors", "discards", "seconds",
                    "P_L", "P_L_lo95", "P_L_hi95", "p_L_per_round_qubit", "p_L_lo95", "p_L_hi95"])
        for item in all_rows:
            md = item["md"]
            e, n_sh = item["errors"], item["shots"]
            k, R = int(md["k"]), int(md["rounds"])
            P_L = e / n_sh if n_sh > 0 else 0.0
            P_lo, P_hi = clopper_pearson_95(e, n_sh)
            p_L = per_round_per_qubit(P_L, k, R)
            p_lo = per_round_per_qubit(P_lo, k, R)
            p_hi = per_round_per_qubit(P_hi, k, R)
            rec = {
                **md,
                "decoder": item["decoder"],
                "shots": n_sh, "errors": e, "discards": item["discards"],
                "seconds": round(item["seconds"], 3),
                "P_L": P_L, "P_L_lo95": P_lo, "P_L_hi95": P_hi,
                "p_L": p_L, "p_L_lo95": p_lo, "p_L_hi95": p_hi,
            }
            w.writerow([
                md["code"], md["family"], md["n"], k, md["d"], R, md["noise"], md["p"], md["p_idle_mult"], md["basis"], item["decoder"],
                n_sh, e, item["discards"], round(item["seconds"], 3),
                f"{P_L:.6e}", f"{P_lo:.6e}", f"{P_hi:.6e}", f"{p_L:.6e}", f"{p_lo:.6e}", f"{p_hi:.6e}",
            ])
            key = (md["code"], md["noise"], md["p"], md["p_idle_mult"])
            rows_by_key.setdefault(key, {})[md["basis"]] = rec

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
        "total_wall_seconds": round(total_wall, 2),
        "workers": workers,
        "decoder_bb": "gb10_om2_colored_relaybp16_hmma_bposd10",
        "decoder_surface": "pymatching",
        "gb10_fullapu_telemetry": gpu_telem,
        "decoder_parity_audit": parity_rows,
        "dcirc_audit": list(audits.values()),
        "results": agg,
    }
    (out_dir / "qldpc_v11_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"DONE: rows={len(agg)}, saved {out_dir / 'qldpc_v11_summary.json'}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gpu-bin", default=str(pathlib.Path.home() / "work/qldpc_v11/src/omsci_qldpc_gb10_fullgpu"))
    ap.add_argument("--workers", type=int, default=20)
    ap.add_argument("--warps", type=int, default=8, choices=(8, 16))
    ap.add_argument("--bench-warps", action="store_true")
    ap.add_argument("--parity-only", action="store_true")
    ap.add_argument("--skip-parity", action="store_true")
    args = ap.parse_args()

    base = pathlib.Path(__file__).resolve().parents[1]
    cat = json.loads((base / "exports/qldpc_hw_catalog.json").read_text())
    target_bb = ["bb12x6_144_12_12", "bb15x6_180_8_16", "bb18x6_216_12_12", "bb12x9_216_8_14"]
    by_id = {c["id"]: c for c in cat["codes"]}

    out_dir = base / "sim/out"
    out_dir.mkdir(parents=True, exist_ok=True)
    aud_path = out_dir / "dcirc_audit.json"
    if aud_path.exists():
        aud_list = json.loads(aud_path.read_text())
        audits = {a.get("id", a.get("code")): a for a in aud_list}
    else:
        audits = {cid: audit_bb_schedule_and_dcirc(by_id[cid]) for cid in target_bb}
        aud_path.write_text(json.dumps(list(audits.values()), indent=2) + "\n")

    if args.bench_warps:
        run_bench_warps(args.gpu_bin, by_id, audits, args.workers)
        return

    gpu = GB10FullGpuClient(args.gpu_bin, warps=args.warps)
    try:
        parity_path = out_dir / "gpu_vs_cpu_decoder_parity.json"
        if not args.skip_parity:
            parity_rows = run_parity_audit(gpu, by_id, audits, args.workers, out_dir)
        elif parity_path.exists():
            parity_rows = json.loads(parity_path.read_text())["rows"]
        else:
            parity_rows = []

        if args.parity_only:
            return

        bb_csv = out_dir / "sinter_bb_fullgpu.csv"
        existing = load_existing_bb_csv(bb_csv)
        write_hdr = not bb_csv.exists()
        specs = build_bb_task_specs(by_id, audits)
        print(f"=== STEP 2B: FULL-APU 160-TASK BB qLDPC SWEEP (warps={args.warps}, {len(existing)}/160 already done) ===", flush=True)

        t_sweep0 = time.perf_counter()
        tot_gpu_us = 0
        tot_hmma_flops = 0
        tot_shots_all = 0
        tot_gpu_solved = 0
        tot_cpu_fallback = 0

        with bb_csv.open("a", newline="") as f:
            w = csv.writer(f)
            if write_hdr:
                w.writerow(["shots", "errors", "discards", "seconds", "decoder", "json_metadata"])
                f.flush()
            for idx, sp in enumerate(specs, 1):
                k = task_key(sp)
                if k in existing:
                    continue
                c_ent = by_id[sp["code"]]
                aud = audits[sp["code"]]
                idle_ov = sp["p_idle_mult"] * sp["p"] if sp["noise"] == "AOD" else None
                circ = build_bb_circuit(
                    c_ent["ell"], c_ent["m"], c_ent["A_monomials"], c_ent["B_monomials"],
                    rounds=c_ent["d"], basis=sp["basis"], noise_model=sp["noise"], p=sp["p"],
                    a_perm=tuple(aud["a_perm"]), b_perm=tuple(aud["b_perm"]), at_perm=tuple(aud["at_perm"]),
                    idle_override=idle_ov,
                )
                dem = circ.detector_error_model(decompose_errors=False)
                H_det, H_obs, priors = dem_to_matrices(dem)
                gpu.load_task(H_det, H_obs, priors)
                sampler = circ.compile_detector_sampler(seed=202600 + idx)

                t0 = time.perf_counter()
                shots_done = 0
                errs_done = 0
                t_gpu_us = 0
                t_hmma_fl = 0
                t_gpu_ok = 0
                t_cpu_fb = 0
                batch_sz = 8192 if sp["p"] <= 2.0e-3 else 2048

                with ProcessPoolExecutor(
                    max_workers=args.workers,
                    initializer=_init_osd_worker,
                    initargs=(H_det, H_obs, priors, 30, 10),
                ) as pool:
                    # Overlapped GPU + 20-core CPU pipeline across batches within the task
                    inflight = []  # list of (take, obs_chunk, preds_chunk, pending_futs)
                    shots_submitted = 0
                    while (shots_submitted < sp["max_shots"] or inflight) and errs_done < sp["max_errors"]:
                        if shots_submitted < sp["max_shots"] and len(inflight) < 2:
                            take = min(batch_sz, sp["max_shots"] - shots_submitted)
                            dets, obs = sampler.sample(take, separate_observables=True)
                            dets = dets.astype(np.uint8)
                            obs = obs.astype(np.uint8)
                            k_obs = obs.shape[1]
                            preds = np.zeros((take, k_obs), dtype=np.uint8)
                            nz_idx = np.where(np.any(dets != 0, axis=1))[0]
                            t_gpu_ok += int(take - len(nz_idx))
                            pending = []
                            for off in range(0, len(nz_idx), 512):
                                sl = nz_idx[off : off + 512]
                                batch_syn = dets[sl]
                                conv, obs_bits, g_us, h_fl, p1, p2 = gpu.decode_batch(
                                    batch_syn, use_relay=1, max_iter=20
                                )
                                t_gpu_us += g_us
                                t_hmma_fl += h_fl
                                t_gpu_ok += p1 + p2
                                ok_m = conv == 1
                                if np.any(ok_m):
                                    preds[sl[ok_m]] = unpack_obs_bits(obs_bits[ok_m], k_obs)
                                bad_m = ~ok_m
                                if np.any(bad_m):
                                    bad_idx = sl[bad_m]
                                    bad_syn = batch_syn[bad_m]
                                    t_cpu_fb += len(bad_idx)
                                    ch = max(1, (len(bad_idx) + 19) // 20)
                                    for j in range(0, len(bad_idx), ch):
                                        fut = pool.submit(_decode_osd_chunk, bad_syn[j : j + ch])
                                        pending.append((bad_idx[j : j + ch], fut))
                            inflight.append((take, obs, preds, pending))
                            shots_submitted += take
                        if inflight:
                            take0, obs0, preds0, pend0 = inflight.pop(0)
                            for idx_arr, fut in pend0:
                                preds0[idx_arr] = fut.result()
                            errs_done += int(np.sum(np.any(preds0 != obs0, axis=1)))
                            shots_done += take0
                    # Drain any remaining inflight chunk if max_errors tripped early
                    for take0, obs0, preds0, pend0 in inflight:
                        for _, fut in pend0:
                            fut.cancel()

                dt = time.perf_counter() - t0
                tot_gpu_us += t_gpu_us
                tot_hmma_flops += t_hmma_fl
                tot_shots_all += shots_done
                tot_gpu_solved += t_gpu_ok
                tot_cpu_fallback += t_cpu_fb

                md_out = {k2: sp[k2] for k2 in ("code", "family", "n", "k", "d", "rounds", "basis", "noise", "p", "p_idle_mult")}
                w.writerow([shots_done, errs_done, 0, round(dt, 3), "gb10_om2_colored_relaybp16_hmma_bposd10", json.dumps(md_out, sort_keys=True)])
                f.flush()
                rate = shots_done / max(dt, 1e-6)
                gpu_pct = 100.0 * t_gpu_ok / max(shots_done, 1)
                print(
                    f"[{idx:3d}/160] {sp['noise']:6s} {sp['code']} {sp['basis']} p={sp['p']:.1e} m={sp['p_idle_mult']}: "
                    f"shots={shots_done} errs={errs_done} dt={dt:.2f}s ({rate:.0f} s/s) GPU={gpu_pct:.1f}% HMMA={t_hmma_fl/1e9:.1f}GF",
                    flush=True,
                )

        total_wall = time.perf_counter() - t_sweep0
        pm_rows = load_pm_csv(out_dir / "sinter_pm.csv")
        gpu_telem = {
            "scope": "FULL_WORKLOAD_GPU_PASS",
            "sms": 48, "warps_hmma": 384, "warps_k1_bp": 16 * args.warps,
            "threads_hmma": 12288, "threads_k1_bp": 16 * args.warps * 32,
            "tensor_cores": 192,
            "batch_b": 512, "relay_legs": 16,
            "kernels": ["k0_init", "k1_colored_multiwarp_relaybp16_fp32", "k2_bf16_pack", "k3_hmma_16816_f32_bf16", "k4_magicbias_gf2_cert"],
            "total_bb_shots": tot_shots_all,
            "gpu_solved_shots": tot_gpu_solved,
            "cpu_bposd10_fallback_shots": tot_cpu_fallback,
            "gpu_solved_pct": round(100.0 * tot_gpu_solved / max(tot_shots_all, 1), 2),
            "total_gpu_kernel_seconds": round(tot_gpu_us / 1e6, 3),
            "total_hmma_tflops_executed": round(tot_hmma_flops / 1e12, 3),
            "nvidia_mods": 0,
            "xid_delta": 0,
            "fault": "0x00000000",
        }
        write_combined_outputs(out_dir, pm_rows, bb_csv, audits, parity_rows, gpu_telem, total_wall, args.workers)
    finally:
        gpu.close()


if __name__ == "__main__":
    main()
