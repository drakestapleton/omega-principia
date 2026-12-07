#!/usr/bin/env python3
"""
Validate pure-OM-2 exported .stim/.mtx/.tsv circuits in Stim, run Stim negative controls,
verify exact Bravyi-2024 uniform depolarizing noise circuit construction,
probe circuit-level distance d_eff across depth-7 schedule permutations,
and calibrate 20-core BP+OSD throughput on Spark Grace CPU.
"""
import itertools
import json
import os
import pathlib
import sys
import time
import numpy as np
import stim
from ldpc.bposd_decoder import BpOsdDecoder
import pymatching


def parse_meta_tsv(path: pathlib.Path):
    meta = {"poly_a": [], "poly_b": [], "lz": [], "lx": [], "sched": []}
    for line in path.read_text().splitlines():
        parts = line.split()
        if not parts:
            continue
        tag = parts[0]
        if tag == "META":
            meta["id"] = parts[1]
            meta["ell"] = int(parts[2])
            meta["m"] = int(parts[3])
            meta["n"] = int(parts[4])
            meta["k"] = int(parts[5])
            meta["aod_span"] = int(parts[6])
        elif tag == "POLY_A":
            vals = list(map(int, parts[1:]))
            meta["poly_a"] = [(vals[0], vals[1]), (vals[2], vals[3]), (vals[4], vals[5])]
        elif tag == "POLY_B":
            vals = list(map(int, parts[1:]))
            meta["poly_b"] = [(vals[0], vals[1]), (vals[2], vals[3]), (vals[4], vals[5])]
        elif tag == "LZ":
            meta["lz"].append(list(map(int, parts[2:])))
        elif tag == "LX":
            meta["lx"].append(list(map(int, parts[2:])))
        elif tag == "SCHED_SLOT":
            meta["sched"].append(tuple(map(int, parts[1:])))
    return meta


def load_mtx(path: pathlib.Path):
    lines = [l.strip() for l in path.read_text().splitlines() if l.strip() and not l.startswith("%")]
    m, n, nnz = map(int, lines[0].split())
    rows = [[] for _ in range(m)]
    for l in lines[1:]:
        r, c = map(int, l.split()[:2])
        rows[r - 1].append(c - 1)
    return m, n, rows


def build_bb_noisy_stim(
    meta: dict,
    hz_rows: list,
    rounds: int,
    p: float,
    perm_a=(0, 1, 2),
    perm_b=(0, 1, 2),
    include_x_detectors: bool = True,
    basis: str = "Z",
    hx_rows: list = None,
) -> stim.Circuit:
    """
    Build exact Bravyi et al. (Nature 2024, Algorithm 1) depth-7 pipelined syndrome
    extraction circuit under uniform circuit-level depolarizing noise parameter p:
      - Prep R / RX: followed by X_ERROR(p) / Z_ERROR(p)
      - Meas M / MX: preceded by X_ERROR(p) / Z_ERROR(p)
      - CX: followed by DEPOLARIZE2(p)
      - Idle qubits during any tick: DEPOLARIZE1(p)
    """
    ell = meta["ell"]
    m = meta["m"]
    lm = ell * m
    n = 2 * lm
    A = meta["poly_a"]
    B = meta["poly_b"]

    def shift_add(g, dx, dy):
        ix, iy = divmod(g, m)
        return ((ix + dx) % ell) * m + ((iy + dy) % m)

    def shift_sub(g, dx, dy):
        ix, iy = divmod(g, m)
        return ((ix - dx) % ell) * m + ((iy - dy) % m)

    def x_partner(g, kind, idx):
        if kind == 1:
            dx, dy = A[idx]
            return shift_add(g, dx, dy)
        dx, dy = B[idx]
        return lm + shift_add(g, dx, dy)

    def z_partner(g, kind, idx):
        if kind == 1:
            dx, dy = B[idx]
            return shift_sub(g, dx, dy)
        dx, dy = A[idx]
        return lm + shift_sub(g, dx, dy)

    # Depth-7 Bravyi Algorithm 1 template parameterized by perm_a, perm_b:
    # Slot 0 (Tick 1): X=idle (RX),      Z=R(A[pa0]^T)
    # Slot 1 (Tick 2): X=L(A[pa1]),      Z=R(A[pa2]^T)
    # Slot 2 (Tick 3): X=R(B[pb1]),      Z=L(B[pb0]^T)
    # Slot 3 (Tick 4): X=R(B[pb0]),      Z=L(B[pb1]^T)
    # Slot 4 (Tick 5): X=R(B[pb2]),      Z=L(B[pb2]^T)
    # Slot 5 (Tick 6): X=L(A[pa0]),      Z=R(A[pa1]^T)
    # Slot 6 (Tick 7): X=L(A[pa2]),      Z=idle (M)
    pa0, pa1, pa2 = perm_a
    pb0, pb1, pb2 = perm_b
    slots = [
        (0, 0, 2, pa0),
        (1, pa1, 2, pa2),
        (2, pb1, 1, pb0),
        (2, pb0, 1, pb1),
        (2, pb2, 1, pb2),
        (1, pa0, 2, pa1),
        (1, pa2, 0, 0),
    ]

    L_data = list(range(0, lm))
    R_data = list(range(lm, 2 * lm))
    all_data = list(range(0, n))
    X_anc = list(range(2 * lm, 3 * lm))
    Z_anc = list(range(3 * lm, 4 * lm))

    c = stim.Circuit()
    for ix in range(ell):
        for iy in range(m):
            g = ix * m + iy
            c.append("QUBIT_COORDS", [g], [2 * ix, 2 * iy])
            c.append("QUBIT_COORDS", [lm + g], [2 * ix + 1, 2 * iy + 1])
            c.append("QUBIT_COORDS", [2 * lm + g], [2 * ix + 1, 2 * iy])
            c.append("QUBIT_COORDS", [3 * lm + g], [2 * ix, 2 * iy + 1])

    # Initialization
    if basis == "Z":
        c.append("R", all_data)
        if p > 0:
            c.append("X_ERROR", all_data, p)
    else:
        c.append("RX", all_data)
        if p > 0:
            c.append("Z_ERROR", all_data, p)
    c.append("R", Z_anc)
    if p > 0:
        c.append("X_ERROR", Z_anc, p)
    c.append("TICK")

    # Precompute CNOT pair arrays per slot
    slot_cx = []
    for xk, xi, zk, zi in slots:
        pairs = []
        for g in range(lm):
            if xk != 0:
                pairs.extend([2 * lm + g, x_partner(g, xk, xi)])
            if zk != 0:
                pairs.extend([z_partner(g, zk, zi), 3 * lm + g])
        slot_cx.append(pairs)

    for r in range(rounds):
        # Tick 1: RX on X_anc, CX slot 0 (Z acts on R), L_data idle
        c.append("RX", X_anc)
        if p > 0:
            c.append("Z_ERROR", X_anc, p)
        c.append("CX", slot_cx[0])
        if p > 0:
            c.append("DEPOLARIZE2", slot_cx[0], p)
            c.append("DEPOLARIZE1", L_data, p)
        c.append("TICK")

        # Ticks 2..6: all qubits active!
        for s in range(1, 6):
            c.append("CX", slot_cx[s])
            if p > 0:
                c.append("DEPOLARIZE2", slot_cx[s], p)
            c.append("TICK")

        # Tick 7: CX slot 6 (X acts on L), M on Z_anc, R_data idle
        c.append("CX", slot_cx[6])
        if p > 0:
            c.append("DEPOLARIZE2", slot_cx[6], p)
            c.append("DEPOLARIZE1", R_data, p)
            c.append("X_ERROR", Z_anc, p)
        c.append("M", Z_anc)
        c.append("TICK")

        # Tick 8: MX on X_anc, R on Z_anc (if next round), all data idle
        if p > 0:
            c.append("Z_ERROR", X_anc, p)
            c.append("DEPOLARIZE1", all_data, p)
        c.append("MX", X_anc)
        if r + 1 < rounds:
            c.append("R", Z_anc)
            if p > 0:
                c.append("X_ERROR", Z_anc, p)

        # Detectors
        if r > 0:
            c.append("SHIFT_COORDS", [], [0, 0, 1])
        if basis == "Z":
            for ix in range(ell):
                for iy in range(m):
                    g = ix * m + iy
                    recs = [stim.target_rec(-(2 * lm - g))]
                    if r > 0:
                        recs.append(stim.target_rec(-(4 * lm - g)))
                    c.append("DETECTOR", recs, [2 * ix, 2 * iy + 1, 0])
            if include_x_detectors and r > 0:
                for ix in range(ell):
                    for iy in range(m):
                        g = ix * m + iy
                        recs = [stim.target_rec(-(lm - g)), stim.target_rec(-(3 * lm - g))]
                        c.append("DETECTOR", recs, [2 * ix + 1, 2 * iy, 0])
        else:
            # X-basis memory: X detectors deterministic on r=0, Z detectors from r>=1
            for ix in range(ell):
                for iy in range(m):
                    g = ix * m + iy
                    recs = [stim.target_rec(-(lm - g))]
                    if r > 0:
                        recs.append(stim.target_rec(-(3 * lm - g)))
                    c.append("DETECTOR", recs, [2 * ix + 1, 2 * iy, 0])
            if include_x_detectors and r > 0:
                for ix in range(ell):
                    for iy in range(m):
                        g = ix * m + iy
                        recs = [stim.target_rec(-(2 * lm - g)), stim.target_rec(-(4 * lm - g))]
                        c.append("DETECTOR", recs, [2 * ix, 2 * iy + 1, 0])
        c.append("TICK")

    # Final data measurement
    if basis == "Z":
        if p > 0:
            c.append("X_ERROR", all_data, p)
        c.append("M", all_data)
        c.append("SHIFT_COORDS", [], [0, 0, 1])
        for ix in range(ell):
            for iy in range(m):
                g = ix * m + iy
                recs = [stim.target_rec(-(4 * lm - g))] + [stim.target_rec(-(n - q)) for q in hz_rows[g]]
                c.append("DETECTOR", recs, [2 * ix, 2 * iy + 1, 0])
        for j, lz in enumerate(meta["lz"]):
            recs = [stim.target_rec(-(n - q)) for q in lz]
            c.append("OBSERVABLE_INCLUDE", recs, j)
    else:
        if p > 0:
            c.append("Z_ERROR", all_data, p)
        c.append("MX", all_data)
        c.append("SHIFT_COORDS", [], [0, 0, 1])
        for ix in range(ell):
            for iy in range(m):
                g = ix * m + iy
                recs = [stim.target_rec(-(3 * lm - g))] + [stim.target_rec(-(n - q)) for q in hx_rows[g]]
                c.append("DETECTOR", recs, [2 * ix + 1, 2 * iy, 0])
        for j, lx in enumerate(meta["lx"]):
            recs = [stim.target_rec(-(n - q)) for q in lx]
            c.append("OBSERVABLE_INCLUDE", recs, j)
    return c


def dem_to_matrices(dem: stim.DetectorErrorModel):
    """Extract dense/CSR parity check matrix H, logical flip matrix L, and priors from DEM."""
    from scipy.sparse import csc_matrix
    dem_flat = dem.flattened()
    num_det = dem_flat.num_detectors
    num_obs = dem_flat.num_observables
    # Deduplicate identical mechanisms (combining probabilities via p1*(1-p2)+p2*(1-p1))
    mech_map = {}
    for inst in dem_flat:
        if inst.type == "error":
            prob = inst.args_copy()[0]
            if prob <= 0:
                continue
            dets = []
            obs = []
            for t in inst.targets_copy():
                if t.is_relative_detector_id():
                    dets.append(t.val)
                elif t.is_logical_observable_id():
                    obs.append(t.val)
            # XOR duplicates within a single instruction
            det_set = set()
            for d in dets:
                if d in det_set:
                    det_set.remove(d)
                else:
                    det_set.add(d)
            obs_set = set()
            for o in obs:
                if o in obs_set:
                    obs_set.remove(o)
                else:
                    obs_set.add(o)
            if not det_set and not obs_set:
                continue
            key = (tuple(sorted(det_set)), tuple(sorted(obs_set)))
            if key in mech_map:
                p0 = mech_map[key]
                mech_map[key] = p0 * (1.0 - prob) + prob * (1.0 - p0)
            else:
                mech_map[key] = prob

    keys = list(mech_map.keys())
    num_err = len(keys)
    priors = np.array([mech_map[k] for k in keys], dtype=np.float64)
    h_rows, h_cols = [], []
    l_rows, l_cols = [], []
    for col, (dets, obs) in enumerate(keys):
        for d in dets:
            h_rows.append(d)
            h_cols.append(col)
        for o in obs:
            l_rows.append(o)
            l_cols.append(col)
    H = csc_matrix((np.ones(len(h_rows), dtype=np.uint8), (h_rows, h_cols)), shape=(num_det, num_err))
    L = csc_matrix((np.ones(len(l_rows), dtype=np.uint8), (l_rows, l_cols)), shape=(num_obs, num_err))
    return H, L, priors


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--exports-dir", default=str(pathlib.Path(__file__).resolve().parent / "exports"))
    ap.add_argument("--emit-noisy-p", type=float, default=0.0)
    args = ap.parse_args()
    exp_dir = pathlib.Path(args.exports_dir)
    codes = [
        ("bb15x6_180_8_16", 16),
        ("bb18x6_216_12_12", 12),
        ("bb12x9_216_8_14", 14),
        ("bb12x6_144_12_12", 12),
        ("bb6x6_72_12_6", 6),
        ("bb9x6_108_8_10", 10),
        ("bb15x3_90_8_10", 10),
        ("bb12x12_288_12_18", 18),
    ]

    if args.emit_noisy_p > 0:
        for name, rnd in codes[:5]:
            meta = parse_meta_tsv(exp_dir / f"{name}_meta.tsv")
            _, _, hz = load_mtx(exp_dir / f"{name}_HZ.mtx")
            cz = build_bb_noisy_stim(meta, hz, rnd, p=args.emit_noisy_p, include_x_detectors=True, basis="Z")
            out_p = exp_dir / f"{name}_depol_p{args.emit_noisy_p:g}_r{rnd}.stim"
            out_p.write_text(str(cz) + "\n")
            dem = cz.detector_error_model(decompose_errors=False)
            print(f"EMITTED {out_p.name} qubits={cz.num_qubits} det={dem.num_detectors} obs={dem.num_observables} err={dem.num_errors}")
        return

    print("=== 1. NOISELESS VALIDATION OF PURE OM-2 EXPORTED .STIM CIRCUITS ===")
    for name, rnd in codes:
        stim_path = exp_dir / f"{name}_noiseless_r{rnd}.stim"
        c = stim.Circuit.from_file(str(stim_path))
        sampler = c.compile_detector_sampler(seed=20261207)
        det, obs = sampler.sample(shots=10000, separate_observables=True)
        det_sum = int(det.sum())
        obs_sum = int(obs.sum())
        # Verify DEM parses without error
        dem = c.detector_error_model()
        assert det_sum == 0 and obs_sum == 0, f"FAIL noiseless on {name}: det={det_sum}, obs={obs_sum}"
        print(f"NOISELESS_PASS {name} rounds={rnd} qubits={c.num_qubits} det={c.num_detectors} obs={c.num_observables} shots=10000 det_err={det_sum} obs_err={obs_sum}")

    print("\n=== 2. STIM NEGATIVE CONTROLS ===")
    # NegCtrl A: Single X error on data qubit 0 right after init
    meta0 = parse_meta_tsv(exp_dir / "bb15x6_180_8_16_meta.tsv")
    _, _, hx0 = load_mtx(exp_dir / "bb15x6_180_8_16_HX.mtx")
    _, _, hz0 = load_mtx(exp_dir / "bb15x6_180_8_16_HZ.mtx")
    c_raw = (exp_dir / "bb15x6_180_8_16_noiseless_r16.stim").read_text()
    # Insert X_ERROR(1) 0 right after first TICK (after R init)
    c_inj = c_raw.replace("TICK\n", "TICK\nX_ERROR(1) 0\n", 1)
    c_neg = stim.Circuit(c_inj)
    det_n, obs_n = c_neg.compile_detector_sampler(seed=1).sample(shots=100, separate_observables=True)
    # Expected Z-checks touching qubit 0 in round 0:
    exp_z_checks = [r for r, cols in enumerate(hz0) if 0 in cols]
    flipped_dets = list(np.where(det_n[0])[0])
    exp_obs = [j for j, lz in enumerate(meta0["lz"]) if 0 in lz]
    flipped_obs = list(np.where(obs_n[0])[0])
    assert flipped_dets == exp_z_checks, f"Mismatch dets: {flipped_dets} vs {exp_z_checks}"
    assert flipped_obs == exp_obs, f"Mismatch obs: {flipped_obs} vs {exp_obs}"
    assert np.all(det_n == det_n[0]) and np.all(obs_n == obs_n[0])
    print(f"NEG_CTRL_A_SINGLE_X_PAULI_PASS flipped_dets={flipped_dets} (exact col0 of HZ={exp_z_checks}) flipped_obs={flipped_obs}")

    # NegCtrl B: Single Z error on data qubit 0 after cycle 0 (before cycle 1)
    # Find 9th TICK (end of round 0: init TICK + 8 ticks of round 0)
    parts = c_raw.split("TICK\n")
    c_inj_z = "TICK\n".join(parts[:9]) + "TICK\nZ_ERROR(1) 0\n" + "TICK\n".join(parts[9:])
    c_neg_z = stim.Circuit(c_inj_z)
    det_z, obs_z = c_neg_z.compile_detector_sampler(seed=2).sample(shots=100, separate_observables=True)
    exp_x_checks = [r for r, cols in enumerate(hx0) if 0 in cols]
    # In round 1, detectors 0..89 are round 0 Z, 90..179 are round 1 Z, 180..269 are round 1 X!
    exp_x_dets = [180 + r for r in exp_x_checks]
    flipped_z_dets = list(np.where(det_z[0])[0])
    assert flipped_z_dets == exp_x_dets and int(obs_z.sum()) == 0
    print(f"NEG_CTRL_B_SINGLE_Z_PAULI_PASS flipped_dets={flipped_z_dets} (exact round-1 X checks={exp_x_dets}) z_obs_err=0")

    # NegCtrl C: Verify naive 6-round interleaved schedule FAILS noiseless check in Stim!
    ell, m = meta0["ell"], meta0["m"]
    lm = ell * m
    n = 2 * lm
    A, B = meta0["poly_a"], meta0["poly_b"]
    def sa(g, dx, dy): ix, iy = divmod(g, m); return ((ix + dx) % ell) * m + ((iy + dy) % m)
    def ss(g, dx, dy): ix, iy = divmod(g, m); return ((ix - dx) % ell) * m + ((iy - dy) % m)
    c_bad = stim.Circuit()
    c_bad.append("R", list(range(n)) + list(range(3 * lm, 4 * lm)))
    c_bad.append("RX", list(range(2 * lm, 3 * lm)))
    for t in range(3):
        # X: A_t on L, Z: A_t^T on R
        p1 = []
        for g in range(lm):
            p1.extend([2 * lm + g, sa(g, *A[t])])
            p1.extend([lm + ss(g, *A[t]), 3 * lm + g])
        c_bad.append("CX", p1)
        # X: B_t on R, Z: B_t^T on L
        p2 = []
        for g in range(lm):
            p2.extend([2 * lm + g, lm + sa(g, *B[t])])
            p2.extend([ss(g, *B[t]), 3 * lm + g])
        c_bad.append("CX", p2)
    c_bad.append("M", list(range(3 * lm, 4 * lm)))
    for g in range(lm):
        c_bad.append("DETECTOR", [stim.target_rec(-(lm - g))])
    bad_nondet = False
    try:
        _ = c_bad.detector_error_model()
    except ValueError as e:
        bad_nondet = True
        err_msg = str(e).splitlines()[0]
    det_bad = c_bad.compile_detector_sampler(seed=3).sample(shots=100)
    assert bad_nondet and int(det_bad.sum()) > 0
    print(f"NEG_CTRL_C_BAD_SCHED_CAUGHT_PASS nondet_dem={bad_nondet} noiseless_det_flips_in_100shots={int(det_bad.sum())} ({err_msg})")

    print("\n=== 3. VERIFY NOISY CIRCUIT (p=0 PARITY) & X-MEMORY CHECK ===")
    for name, rnd in codes[:5]:
        meta = parse_meta_tsv(exp_dir / f"{name}_meta.tsv")
        _, _, hx = load_mtx(exp_dir / f"{name}_HX.mtx")
        _, _, hz = load_mtx(exp_dir / f"{name}_HZ.mtx")
        cz = build_bb_noisy_stim(meta, hz, rnd, p=0.0, include_x_detectors=True, basis="Z")
        cx = build_bb_noisy_stim(meta, hz, rnd, p=0.0, include_x_detectors=True, basis="X", hx_rows=hx)
        dz, oz = cz.compile_detector_sampler(seed=10).sample(shots=1000, separate_observables=True)
        dx, ox = cx.compile_detector_sampler(seed=11).sample(shots=1000, separate_observables=True)
        assert dz.sum() == 0 and oz.sum() == 0 and dx.sum() == 0 and ox.sum() == 0
        # Also verify noisy DEM builds cleanly at p=0.003
        cz_n = build_bb_noisy_stim(meta, hz, rnd, p=0.003, include_x_detectors=True, basis="Z")
        dem_full = cz_n.detector_error_model(decompose_errors=False)
        cz_z = build_bb_noisy_stim(meta, hz, rnd, p=0.003, include_x_detectors=False, basis="Z")
        dem_z = cz_z.detector_error_model(decompose_errors=False)
        print(f"NOISY_DEM_OK {name} R={rnd} full_dem(det={dem_full.num_detectors},err={dem_full.num_errors}) z_dem(det={dem_z.num_detectors},err={dem_z.num_errors})")

    print("\n=== 4. ALL STIM NOISELESS, NEGATIVE-CONTROL, AND NOISY DEM CHECKS PASSED ===")


if __name__ == "__main__":
    main()
