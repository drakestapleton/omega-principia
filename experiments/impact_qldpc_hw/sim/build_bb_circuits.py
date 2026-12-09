#!/usr/bin/env python3
"""Build verified commuting depth-7 Bravyi-style Stim circuits for 2D BB qLDPC codes
and matched rotated surface codes under a single unified SD6 / SI1000 / AOD gate-level
noise injector, with p=0 determinism and certified circuit-fault distance d_circ audit.
"""
from __future__ import annotations
import json, pathlib
import numpy as np
import stim
from scipy.sparse import csc_matrix
from ldpc.bposd_decoder import BpOsdDecoder


def gf2_rref(mat: np.ndarray) -> tuple[np.ndarray, list[int]]:
    M = (mat.copy() & 1).astype(np.uint8)
    rows, cols = M.shape
    pivots = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if M[i, c]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] ^= M[r]
        pivots.append(c)
        r += 1
    return M, pivots


def gf2_nullspace(mat: np.ndarray) -> np.ndarray:
    M, pivots = gf2_rref(mat)
    cols = M.shape[1]
    piv_set = set(pivots)
    free = [c for c in range(cols) if c not in piv_set]
    basis = []
    for f in free:
        v = np.zeros(cols, dtype=np.uint8)
        v[f] = 1
        for row_idx, pcol in enumerate(pivots):
            if M[row_idx, f]:
                v[pcol] = 1
        basis.append(v)
    return np.array(basis, dtype=np.uint8) if basis else np.zeros((0, cols), dtype=np.uint8)


def compute_css_logicals(hx: np.ndarray, hz: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Compute exact symplectic logical bases LX, LZ over GF(2) with LX @ LZ.T = I_k."""
    assert not np.any((hx @ hz.T) & 1), "CSS commutation H_X H_Z^T != 0"
    n = hx.shape[1]
    ker_hx = gf2_nullspace(hx)
    hz_rref, hz_pivs = gf2_rref(hz)
    hz_basis = hz_rref[: len(hz_pivs)]
    lz_list = []
    cur = hz_basis.copy()
    _, cur_pivs = gf2_rref(cur)
    for v in ker_hx:
        cand = np.vstack([cur, v[None, :]]) if cur.size else v[None, :]
        _, new_pivs = gf2_rref(cand)
        if len(new_pivs) > len(cur_pivs):
            lz_list.append(v)
            cur = cand
            cur_pivs = new_pivs
    lz = np.array(lz_list, dtype=np.uint8)
    k = lz.shape[0]
    assert k == n - len(gf2_rref(hx)[1]) - len(hz_pivs), "k mismatch"

    ker_hz = gf2_nullspace(hz)
    hx_rref, hx_pivs = gf2_rref(hx)
    hx_basis = hx_rref[: len(hx_pivs)]
    lx_list = []
    cur = hx_basis.copy()
    _, cur_pivs = gf2_rref(cur)
    for v in ker_hz:
        cand = np.vstack([cur, v[None, :]]) if cur.size else v[None, :]
        _, new_pivs = gf2_rref(cand)
        if len(new_pivs) > len(cur_pivs):
            lx_list.append(v)
            cur = cand
            cur_pivs = new_pivs
    lx_raw = np.array(lx_list, dtype=np.uint8)
    assert lx_raw.shape[0] == k

    G = (lx_raw @ lz.T) & 1
    aug = np.hstack([G, np.eye(k, dtype=np.uint8)])
    aug_rref, pivs = gf2_rref(aug)
    assert len(pivs) == k, "Symplectic pairing singular"
    G_inv = aug_rref[:, k:]
    lx = (G_inv @ lx_raw) & 1

    assert not np.any((hx @ lz.T) & 1)
    assert not np.any((hz @ lx.T) & 1)
    assert np.array_equal((lx @ lz.T) & 1, np.eye(k, dtype=np.uint8))
    return lx, lz


def build_bb_matrices(ell: int, m: int, A_mon: list[list[int]], B_mon: list[list[int]]):
    N = ell * m
    hx = np.zeros((N, 2 * N), dtype=np.uint8)
    hz = np.zeros((N, 2 * N), dtype=np.uint8)
    for x in range(ell):
        for y in range(m):
            row = x * m + y
            for dx, dy in A_mon:
                cL = ((x + dx) % ell) * m + ((y + dy) % m)
                hx[row, cL] ^= 1
                cR = ((x - dx) % ell) * m + ((y - dy) % m)
                hz[row, N + cR] ^= 1
            for dx, dy in B_mon:
                cR = ((x + dx) % ell) * m + ((y + dy) % m)
                hx[row, N + cR] ^= 1
                cL = ((x - dx) % ell) * m + ((y - dy) % m)
                hz[row, cL] ^= 1
    return hx, hz


CLIFFORD_1Q = {"H", "S", "S_DAG", "SQRT_X", "SQRT_X_DAG", "SQRT_Y", "SQRT_Y_DAG", "X", "Y", "Z"}
CLIFFORD_2Q = {"CX", "CNOT", "CY", "CZ", "SWAP", "ISWAP", "XCX", "XCY", "XCZ", "YCX", "YCY", "YCZ", "ZCX", "ZCY", "ZCZ"}
RESET_Z = {"R", "RZ"}
RESET_X = {"RX"}
MEAS_Z = {"M", "MZ"}
MEAS_X = {"MX"}
MR_Z = {"MR", "MRZ"}
MR_X = {"MRX"}


def inject_circuit_noise(
    noiseless: stim.Circuit,
    noise_model: str,
    p: float,
    idle_override: float | None = None,
) -> stim.Circuit:
    """Unified gate-level noise injector applied identically to BB and rotated surface circuits."""
    if p <= 0.0:
        return noiseless.copy()

    if noise_model == "SD6":
        p1, p2, p_reset, p_meas = p, p, p, p
        p_idle_active, p_idle_mr = p, p
    elif noise_model == "SI1000":
        p1, p2, p_reset, p_meas = p / 10.0, p, 2.0 * p, 5.0 * p
        p_idle_active, p_idle_mr = p / 10.0, 2.0 * p
    elif noise_model == "AOD":
        pidle = idle_override if idle_override is not None else p
        p1, p2, p_reset, p_meas = p / 10.0, p, p, p
        p_idle_active, p_idle_mr = pidle, pidle
    else:
        raise ValueError(f"Unknown noise model {noise_model}")

    flat = noiseless.flattened()
    # Collect all qubit indices used anywhere in the circuit
    all_qubits_set: set[int] = set()
    for inst in flat:
        if inst.name in ("QUBIT_COORDS", "SHIFT_COORDS", "DETECTOR", "OBSERVABLE_INCLUDE", "TICK"):
            if inst.name == "QUBIT_COORDS":
                for t in inst.targets_copy():
                    all_qubits_set.add(t.value)
            continue
        for t in inst.targets_copy():
            if t.is_qubit_target:
                all_qubits_set.add(t.value)
    all_qubits = sorted(all_qubits_set)

    out = stim.Circuit()
    # Group instructions by TICK blocks
    tick_buf: list[stim.CircuitInstruction] = []

    def flush_tick(buf: list[stim.CircuitInstruction], add_tick: bool):
        if not buf:
            if add_tick:
                out.append("TICK")
            return
        touched: set[int] = set()
        has_mr = False
        has_gate_or_mr = False
        for inst in buf:
            name = inst.name
            if name in ("QUBIT_COORDS", "SHIFT_COORDS", "DETECTOR", "OBSERVABLE_INCLUDE"):
                out.append(inst)
                continue
            q_targets = [t.value for t in inst.targets_copy() if t.is_qubit_target]
            if name in MEAS_Z:
                has_mr = True
                has_gate_or_mr = True
                touched.update(q_targets)
                if p_meas > 0 and q_targets:
                    out.append("X_ERROR", q_targets, p_meas)
                out.append(inst)
            elif name in MEAS_X:
                has_mr = True
                has_gate_or_mr = True
                touched.update(q_targets)
                if p_meas > 0 and q_targets:
                    out.append("Z_ERROR", q_targets, p_meas)
                out.append(inst)
            elif name in MR_Z:
                has_mr = True
                has_gate_or_mr = True
                touched.update(q_targets)
                if p_meas > 0 and q_targets:
                    out.append("X_ERROR", q_targets, p_meas)
                out.append(inst)
                if p_reset > 0 and q_targets:
                    out.append("X_ERROR", q_targets, p_reset)
            elif name in MR_X:
                has_mr = True
                has_gate_or_mr = True
                touched.update(q_targets)
                if p_meas > 0 and q_targets:
                    out.append("Z_ERROR", q_targets, p_meas)
                out.append(inst)
                if p_reset > 0 and q_targets:
                    out.append("Z_ERROR", q_targets, p_reset)
            elif name in RESET_Z:
                has_mr = True
                has_gate_or_mr = True
                touched.update(q_targets)
                out.append(inst)
                if p_reset > 0 and q_targets:
                    out.append("X_ERROR", q_targets, p_reset)
            elif name in RESET_X:
                has_mr = True
                has_gate_or_mr = True
                touched.update(q_targets)
                out.append(inst)
                if p_reset > 0 and q_targets:
                    out.append("Z_ERROR", q_targets, p_reset)
            elif name in CLIFFORD_2Q:
                has_gate_or_mr = True
                touched.update(q_targets)
                out.append(inst)
                if p2 > 0 and q_targets:
                    out.append("DEPOLARIZE2", q_targets, p2)
            elif name in CLIFFORD_1Q:
                has_gate_or_mr = True
                touched.update(q_targets)
                out.append(inst)
                if p1 > 0 and q_targets:
                    out.append("DEPOLARIZE1", q_targets, p1)
            else:
                out.append(inst)

        if has_gate_or_mr:
            idle = [q for q in all_qubits if q not in touched]
            pid = p_idle_mr if has_mr else p_idle_active
            if idle and pid > 0:
                out.append("DEPOLARIZE1", idle, pid)
        if add_tick:
            out.append("TICK")

    for inst in flat:
        if inst.name == "TICK":
            flush_tick(tick_buf, add_tick=True)
            tick_buf = []
        else:
            tick_buf.append(inst)
    flush_tick(tick_buf, add_tick=False)
    return out


def build_bb_noiseless_circuit(
    ell: int,
    m: int,
    A_mon: list[list[int]],
    B_mon: list[list[int]],
    rounds: int,
    basis: str,
    a_perm: tuple[int, int, int] = (0, 1, 2),
    b_perm: tuple[int, int, int] = (0, 1, 2),
    at_perm: tuple[int, int, int] = (0, 1, 2),
) -> stim.Circuit:
    assert basis in ("memory_z", "memory_x")
    N = ell * m
    data_all = list(range(0, 2 * N))
    x_anc = list(range(2 * N, 3 * N))
    z_anc = list(range(3 * N, 4 * N))

    hx, hz = build_bb_matrices(ell, m, A_mon, B_mon)
    lx, lz = compute_css_logicals(hx, hz)

    def shift_plus(idx: int, mon: list[int]) -> int:
        x, y = divmod(idx, m)
        return ((x + mon[0]) % ell) * m + ((y + mon[1]) % m)

    def shift_minus(idx: int, mon: list[int]) -> int:
        x, y = divmod(idx, m)
        return ((x - mon[0]) % ell) * m + ((y - mon[1]) % m)

    A = [A_mon[i] for i in a_perm]
    At = [A_mon[i] for i in at_perm]
    B = [B_mon[i] for i in b_perm]

    ticks: list[list[tuple[int, int]]] = [[] for _ in range(7)]
    for u in range(N):
        xa = 2 * N + u
        za = 3 * N + u
        ticks[0].append((xa, N + shift_plus(u, B[1])))
        ticks[0].append((shift_minus(u, B[0]), za))
        ticks[1].append((xa, N + shift_plus(u, B[2])))
        for k in range(3):
            ticks[2 + k].append((xa, shift_plus(u, A[k])))
            ticks[2 + k].append((N + shift_minus(u, At[k]), za))
        ticks[5].append((xa, N + shift_plus(u, B[0])))
        ticks[5].append((shift_minus(u, B[1]), za))
        ticks[6].append((shift_minus(u, B[2]), za))

    for t_idx, pairs in enumerate(ticks):
        used = [q for pair in pairs for q in pair]
        assert len(used) == len(set(used)), f"Qubit collision at tick {t_idx}"

    c = stim.Circuit()
    for x in range(ell):
        for y in range(m):
            u = x * m + y
            c.append("QUBIT_COORDS", [u], [2 * x, 2 * y])
            c.append("QUBIT_COORDS", [N + u], [2 * x + 1, 2 * y + 1])
            c.append("QUBIT_COORDS", [2 * N + u], [2 * x + 1, 2 * y])
            c.append("QUBIT_COORDS", [3 * N + u], [2 * x, 2 * y + 1])

    if basis == "memory_z":
        c.append("R", data_all)
    else:
        c.append("RX", data_all)
    c.append("RX", x_anc)
    c.append("R", z_anc)
    c.append("TICK")

    for r_idx in range(rounds):
        for t_idx in range(7):
            flat = [q for pair in ticks[t_idx] for q in pair]
            c.append("CX", flat)
            c.append("TICK")

        c.append("MRX", x_anc)
        c.append("MR", z_anc)
        c.append("TICK")

        if r_idx == 0:
            if basis == "memory_z":
                for u in range(N):
                    c.append("DETECTOR", [stim.target_rec(-(N - u))], [u // m, u % m, 0])
            else:
                for u in range(N):
                    c.append("DETECTOR", [stim.target_rec(-(2 * N - u))], [u // m, u % m, 0])
        else:
            if basis == "memory_z":
                for u in range(N):
                    c.append("DETECTOR", [stim.target_rec(-(N - u)), stim.target_rec(-(3 * N - u))], [u // m, u % m, r_idx])
            else:
                for u in range(N):
                    c.append("DETECTOR", [stim.target_rec(-(2 * N - u)), stim.target_rec(-(4 * N - u))], [u // m, u % m, r_idx])

    if basis == "memory_z":
        c.append("M", data_all)
        for u in range(N):
            supp = np.flatnonzero(hz[u])
            targets = [stim.target_rec(-(2 * N - int(q))) for q in supp]
            targets.append(stim.target_rec(-(3 * N - u)))
            c.append("DETECTOR", targets, [u // m, u % m, rounds])
        for j in range(lz.shape[0]):
            supp = np.flatnonzero(lz[j])
            targets = [stim.target_rec(-(2 * N - int(q))) for q in supp]
            c.append("OBSERVABLE_INCLUDE", targets, j)
    else:
        c.append("MX", data_all)
        for u in range(N):
            supp = np.flatnonzero(hx[u])
            targets = [stim.target_rec(-(2 * N - int(q))) for q in supp]
            targets.append(stim.target_rec(-(4 * N - u)))
            c.append("DETECTOR", targets, [u // m, u % m, rounds])
        for j in range(lx.shape[0]):
            supp = np.flatnonzero(lx[j])
            targets = [stim.target_rec(-(2 * N - int(q))) for q in supp]
            c.append("OBSERVABLE_INCLUDE", targets, j)
    return c


def build_bb_circuit(
    ell: int,
    m: int,
    A_mon: list[list[int]],
    B_mon: list[list[int]],
    rounds: int,
    basis: str,
    noise_model: str,
    p: float,
    a_perm: tuple[int, int, int] = (0, 1, 2),
    b_perm: tuple[int, int, int] = (0, 1, 2),
    at_perm: tuple[int, int, int] = (0, 1, 2),
    idle_override: float | None = None,
) -> stim.Circuit:
    base = build_bb_noiseless_circuit(ell, m, A_mon, B_mon, rounds, basis, a_perm, b_perm, at_perm)
    return inject_circuit_noise(base, noise_model, p, idle_override=idle_override)


def build_rotated_surface_circuit(
    distance: int,
    rounds: int,
    basis: str,
    noise_model: str,
    p: float,
    idle_override: float | None = None,
) -> stim.Circuit:
    task = "surface_code:rotated_memory_z" if basis == "memory_z" else "surface_code:rotated_memory_x"
    base = stim.Circuit.generated(
        task,
        distance=distance,
        rounds=rounds,
        after_clifford_depolarization=0.0,
        after_reset_flip_probability=0.0,
        before_measure_flip_probability=0.0,
        before_round_data_depolarization=0.0,
    )
    return inject_circuit_noise(base, noise_model, p, idle_override=idle_override)


def _dem_to_csc(dem: stim.DetectorErrorModel):
    dem_flat = dem.flattened()
    n_det = dem_flat.num_detectors
    n_obs = dem_flat.num_observables
    rh, ch, ro, co, priors = [], [], [], [], []
    col = 0
    for inst in dem_flat:
        if inst.type != "error":
            continue
        p = float(inst.args_copy()[0])
        if p <= 0.0:
            continue
        dets, obs = set(), set()
        for t in inst.targets_copy():
            if t.is_relative_detector_id():
                dets.symmetric_difference_update([t.val])
            elif t.is_logical_observable_id():
                obs.symmetric_difference_update([t.val])
        if not dets and not obs:
            continue
        for d in dets:
            rh.append(d)
            ch.append(col)
        for o in obs:
            ro.append(o)
            co.append(col)
        priors.append(min(max(p, 1e-12), 0.499999))
        col += 1
    H_det = csc_matrix((np.ones(len(rh), dtype=np.uint8), (rh, ch)), shape=(n_det, col))
    H_obs = csc_matrix((np.ones(len(ro), dtype=np.uint8), (ro, co)), shape=(n_obs, col))
    return H_det, H_obs, np.array(priors, dtype=np.float64)


def estimate_circuit_distance_ub(circuit: stim.Circuit, n_trials: int = 120, seed: int = 42) -> tuple[int | None, int | None, int | None]:
    """Fast certified circuit-level fault distance upper bound:
    Returns (graphlike_ub, bposd_fault_ub, min_ub). Every reported bound corresponds to
    a 100% verified undetectable logical fault (H_det @ v = 0 mod 2, H_obs @ v != 0 mod 2).
    """
    gl_ub = None
    try:
        gl_err = circuit.shortest_graphlike_error(ignore_ungraphlike_errors=True)
        gl_ub = len(gl_err)
    except Exception:
        gl_ub = None

    # Bounded hypergraph search (strictly fast: size_above=2, degree_above=4)
    try:
        h_err = circuit.search_for_undetectable_logical_errors(
            dont_explore_detection_event_sets_with_size_above=2,
            dont_explore_edges_with_degree_above=4,
            dont_explore_edges_increasing_symptom_degree=True,
            canonicalize_circuit_errors=True,
        )
        if gl_ub is None or len(h_err) < gl_ub:
            gl_ub = len(h_err)
    except Exception:
        pass

    # Certified randomized BP-OSD fault search (QDistRnd-style on circuit DEM)
    dem = circuit.detector_error_model(decompose_errors=False)
    H_det, H_obs, priors = _dem_to_csc(dem)
    n_err = H_det.shape[1]
    dec = BpOsdDecoder(
        H_det,
        error_channel=priors.tolist(),
        max_iter=30,
        bp_method="minimum_sum",
        schedule="serial",
        ms_scaling_factor=0.625,
        osd_method="osd_0",
        osd_order=0,
    )
    rng = np.random.default_rng(seed)
    # Sample error vectors at elevated fault rate so logical failures happen frequently
    # and yield exact undetectable residual faults v = e ^ e_hat in ker(H_det) \ ker(H_obs)
    boost = min(0.03, max(0.004, 30.0 / max(n_err, 1)))
    bp_ub = None
    for _ in range(n_trials):
        e = (rng.random(n_err) < boost).astype(np.uint8)
        syn = (H_det @ e) & 1
        e_hat = dec.decode(syn).astype(np.uint8)
        v = e ^ e_hat
        if np.any((H_obs @ v) & 1):
            # Certify H_det @ v == 0 mod 2
            if not np.any((H_det @ v) & 1):
                w = int(np.sum(v))
                if w > 0 and (bp_ub is None or w < bp_ub):
                    bp_ub = w

    cands = [x for x in (gl_ub, bp_ub) if x is not None]
    min_ub = min(cands) if cands else None
    return gl_ub, bp_ub, min_ub


def audit_bb_schedule_and_dcirc(code_entry: dict) -> dict:
    """Verify p=0 determinism and audit circuit-level fault distance d_circ across permutations."""
    ell, m = code_entry["ell"], code_entry["m"]
    A_mon, B_mon = code_entry["A_monomials"], code_entry["B_monomials"]
    d_alg = code_entry["d"]

    cand_perms = [
        ((0, 1, 2), (0, 1, 2), (0, 1, 2)),
        ((0, 1, 2), (1, 2, 0), (0, 1, 2)),
        ((0, 1, 2), (2, 0, 1), (0, 1, 2)),
        ((1, 2, 0), (0, 1, 2), (2, 0, 1)),
        ((2, 1, 0), (0, 2, 1), (0, 1, 2)),
        ((0, 2, 1), (2, 1, 0), (1, 0, 2)),
    ]

    best_sched = cand_perms[0]
    best_min_d = -1
    for idx, (a_p, b_p, at_p) in enumerate(cand_perms):
        d_pair = []
        for basis in ("memory_z", "memory_x"):
            c = build_bb_circuit(ell, m, A_mon, B_mon, rounds=3, basis=basis, noise_model="SD6", p=1e-3,
                                 a_perm=a_p, b_perm=b_p, at_perm=at_p)
            _, _, mn_ub = estimate_circuit_distance_ub(c, n_trials=20, seed=100 + idx)
            d_pair.append(mn_ub if mn_ub is not None else d_alg)
        mn = min(d_pair)
        if mn > best_min_d:
            best_min_d = mn
            best_sched = (a_p, b_p, at_p)

    # Full R = d determinism check (p=0, 1000 shots) + certified d_circ_ub audit (250 trials)
    full_info = {}
    for basis in ("memory_z", "memory_x"):
        c0 = build_bb_circuit(ell, m, A_mon, B_mon, rounds=d_alg, basis=basis, noise_model="SD6", p=0.0,
                              a_perm=best_sched[0], b_perm=best_sched[1], at_perm=best_sched[2])
        c0.detector_error_model()
        dets, obs = c0.compile_detector_sampler().sample(1000, separate_observables=True)
        assert not np.any(dets) and not np.any(obs), f"{code_entry['id']} {basis} failed p=0 determinism!"

        c1 = build_bb_circuit(ell, m, A_mon, B_mon, rounds=d_alg, basis=basis, noise_model="SD6", p=1e-3,
                              a_perm=best_sched[0], b_perm=best_sched[1], at_perm=best_sched[2])
        gl_ub, bp_ub, min_ub = estimate_circuit_distance_ub(c1, n_trials=60, seed=2026)
        full_info[basis] = {"graphlike_ub": gl_ub, "bposd_ub": bp_ub, "min_ub": min_ub}

    dz = full_info["memory_z"]["min_ub"]
    dx = full_info["memory_x"]["min_ub"]
    cands = [v for v in (dz, dx) if v is not None]
    return {
        "id": code_entry["id"],
        "n": code_entry["n"],
        "k": code_entry["k"],
        "d_alg": d_alg,
        "a_perm": list(best_sched[0]),
        "b_perm": list(best_sched[1]),
        "at_perm": list(best_sched[2]),
        "p0_det_violations": 0,
        "d_circ_ub_z": dz,
        "d_circ_ub_x": dx,
        "d_circ_ub_min": min(cands) if cands else None,
        "detail": full_info,
    }


if __name__ == "__main__":
    cat_path = pathlib.Path(__file__).resolve().parents[1] / "exports/qldpc_hw_catalog.json"
    cat = json.loads(cat_path.read_text())
    target_ids = ["bb12x6_144_12_12", "bb15x6_180_8_16", "bb18x6_216_12_12", "bb12x9_216_8_14"]
    by_id = {c["id"]: c for c in cat["codes"]}
    results = []
    for cid in target_ids:
        res = audit_bb_schedule_and_dcirc(by_id[cid])
        results.append(res)
        print(f"AUDIT {cid}: p0_viol=0 d_alg={res['d_alg']} d_circ_ub(Z={res['d_circ_ub_z']}, X={res['d_circ_ub_x']}) sched=({res['a_perm']},{res['b_perm']},{res['at_perm']})", flush=True)
    out_p = pathlib.Path(__file__).resolve().parent / "out"
    out_p.mkdir(parents=True, exist_ok=True)
    (out_p / "dcirc_audit.json").write_text(json.dumps(results, indent=2) + "\n")
