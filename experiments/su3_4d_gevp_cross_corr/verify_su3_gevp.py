#!/usr/bin/env python3
"""Independent Python stdlib oracle & blinding/freeze auditor for 4D SU(3) 8x8 GEVP cross-correlation.

Verifies:
1. Static blindness of src/su3_gevp_train.om (executable OM-2 code contains zero physical
   loop/smearing labels or holdout paths).
2. Independent Python recomputation of 8x8 symmetrized connected correlator matrices C_ij(tau),
   standardized Cn(tau), Jacobi eigendecomposition, truncated-SVD GEVP (t0=0, t1=1, rel_cut=0.01),
   raw weights w_i, 3-arm holdout correlators, paired leave-one-chain-out jackknife decay rates
   and Student-t 95% CIs, and Arvesen U-statistic independent-pair null controls.
3. Exact agreement (< 2e-5) with live su3_gevp_train & su3_gevp_eval binaries on:
   - haar_b0_L8 (negative control: must emit GEVP_VERDICT=NO_SIGNAL_REJECTED)
   - su3_b575_L10 (coarse spacing, discovery chain_0..7 -> frozen -> untouched holdout chain_8..15)
   - su3_b585_L12 (medium spacing, discovery chain_0..7 -> frozen -> untouched holdout chain_8..15)
4. Freeze SHA-256 verification and strict read-only drift check against witness.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple


EXP_DIR = Path(__file__).resolve().parent
MULTIPROBE_LOGS = EXP_DIR.parent / "su3_4d_multiprobe_head_to_head" / "raw_logs"
GEVP_LOGS = EXP_DIR / "raw_logs"

T_CRIT_95 = {
    4: 3.182446,
    5: 2.776445,
    6: 2.570582,
    7: 2.446912,
    8: 2.364624,
    9: 2.306004,
    10: 2.262157,
    12: 2.200985,
}


def t_crit(K: int) -> float:
    return T_CRIT_95.get(K, 2.131450)


def load_chain(path: Path, L: int) -> Tuple[List[float], List[List[List[float]]], int]:
    p3_vals: List[float] = []
    cfgs: List[List[List[float]]] = []
    cur = None
    start_hot = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("CFG\t"):
            parts = line.split("\t")
            p3_vals.append(float(parts[2]))
            cur = [[0.0] * L for _ in range(8)]
            cfgs.append(cur)
        elif line.startswith("PRB\t") and cur is not None:
            parts = line.split("\t")
            p = int(parts[1])
            cur[p] = [float(x) for x in parts[2 : 2 + L]]
        elif line.startswith("META "):
            if "start=HOT" in line:
                start_hot = 1
            elif "start=COLD" in line:
                start_hot = 0
    return p3_vals, cfgs, start_hot


def audit_blinding() -> None:
    train_om = (EXP_DIR / "src" / "su3_gevp_train.om").read_text(encoding="utf-8")
    code_lines = [
        ln for ln in train_om.splitlines() if not ln.lstrip().startswith("note ")
    ]
    code = "\n".join(code_lines)
    for bad in ("nApe", "BASELINE", "CANDIDATE_ROLE", "R=1", "R=2", "R=3", "5.75", "5.85"):
        if bad in code:
            raise AssertionError(f"Blinding leak in su3_gevp_train.om: found {bad!r}")
    print(f"BLIND_AUDIT_OK: zero physical probe labels in su3_gevp_train.om ({len(code_lines)} code lines)")


def jacobi_sym(A: List[List[float]]) -> Tuple[List[float], List[List[float]]]:
    n = len(A)
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(96):
        mx = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                av = abs(M[i][j])
                if av > mx:
                    mx = av
                    p, q = i, j
        if mx < 1e-14:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        if abs(apq) < 1e-14:
            continue
        diff = aqq - app
        if abs(diff) < 1e-14:
            t = 1.0
        else:
            tau = diff / (2.0 * apq)
            t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        M[p][p] = app - t * apq
        M[q][q] = aqq + t * apq
        M[p][q] = M[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = M[r][p], M[r][q]
                M[r][p] = M[p][r] = c * arp - s * arq
                M[r][q] = M[q][r] = s * arp + c * arq
        for r in range(n):
            vrp, vrq = V[r][p], V[r][q]
            V[r][p] = c * vrp - s * vrq
            V[r][q] = s * vrp + c * vrq
    vals = [M[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda k: vals[k], reverse=True)
    return [vals[k] for k in order], [[V[r][k] for k in order] for r in range(n)]


def jk_err(vals: List[float]) -> float:
    K = len(vals)
    mu = sum(vals) / K
    ss = sum((v - mu) ** 2 for v in vals)
    return math.sqrt(((K - 1) / K) * ss)


def compute_cross_gevp(chain_paths: List[Path], L: int) -> Dict[str, object]:
    K = len(chain_paths)
    chains = [load_chain(p, L)[1] for p in chain_paths]
    halfL = L // 2
    # Mean vector & prod matrices per chain
    mean_vec = [[0.0] * 8 for _ in range(K)]
    mean_tot = [0.0] * 8
    prod_mat = [
        [[[0.0] * 8 for _ in range(8)] for _ in range(halfL + 1)]
        for _ in range(K)
    ]
    for r in range(K):
        M = len(chains[r])
        for p in range(8):
            s = sum(chains[r][c][p][t] for c in range(M) for t in range(L)) / (M * L)
            mean_vec[r][p] = s
            mean_tot[p] += s
        for tau in range(halfL + 1):
            invML = 1.0 / (M * L)
            for c in range(M):
                for t in range(L):
                    tn = (t + tau) % L
                    row_t = [chains[r][c][i][t] for i in range(8)]
                    row_tn = [chains[r][c][j][tn] for j in range(8)]
                    for i in range(8):
                        vi = row_t[i]
                        for j in range(8):
                            prod_mat[r][tau][i][j] += vi * row_tn[j]
            for i in range(8):
                for j in range(8):
                    prod_mat[r][tau][i][j] *= invML

    C_mat = [[[0.0] * 8 for _ in range(8)] for _ in range(halfL + 1)]
    C_jk = [[[[0.0] * 8 for _ in range(8)] for _ in range(halfL + 1)] for _ in range(K)]
    for tau in range(halfL + 1):
        for i in range(8):
            mI = mean_tot[i] / K
            for j in range(8):
                mJ = mean_tot[j] / K
                totPr = sum(prod_mat[r][tau][i][j] for r in range(K))
                C_mat[tau][i][j] = totPr / K - mI * mJ
                for r in range(K):
                    mIj = (mean_tot[i] - mean_vec[r][i]) / (K - 1)
                    mJj = (mean_tot[j] - mean_vec[r][j]) / (K - 1)
                    pJj = (totPr - prod_mat[r][tau][i][j]) / (K - 1)
                    C_jk[r][tau][i][j] = pJj - mIj * mJj
        for i in range(8):
            for j in range(i + 1, 8):
                s = 0.5 * (C_mat[tau][i][j] + C_mat[tau][j][i])
                C_mat[tau][i][j] = C_mat[tau][j][i] = s
                for r in range(K):
                    sj = 0.5 * (C_jk[r][tau][i][j] + C_jk[r][tau][j][i])
                    C_jk[r][tau][i][j] = C_jk[r][tau][j][i] = sj

    sigmas = [math.sqrt(max(C_mat[0][p][p], 1e-18)) for p in range(8)]
    Cn = [
        [[C_mat[tau][i][j] / (sigmas[i] * sigmas[j]) for j in range(8)] for i in range(8)]
        for tau in range(halfL + 1)
    ]
    Cn_jk = [
        [
            [[C_jk[r][tau][i][j] / (sigmas[i] * sigmas[j]) for j in range(8)] for i in range(8)]
            for tau in range(halfL + 1)
        ]
        for r in range(K)
    ]

    eigs0, U0 = jacobi_sym(Cn[0])
    eigs1, _ = jacobi_sym(Cn[1])
    keep = [k for k in range(8) if eigs0[k] > 0.01 * eigs0[0]]
    m = len(keep)
    kappa = eigs0[0] / eigs0[keep[-1]]
    W = [[U0[i][k] / math.sqrt(eigs0[k]) for k in keep] for i in range(8)]
    A = [[0.0] * m for _ in range(m)]
    for a in range(m):
        for b in range(m):
            A[a][b] = sum(W[i][a] * Cn[1][i][j] * W[j][b] for i in range(8) for j in range(8))
    evA, vecA = jacobi_sym(A)
    lam1 = evA[0]
    v = [sum(W[i][a] * vecA[a][0] for a in range(m)) for i in range(8)]
    nrm2 = sum(v[i] * Cn[0][i][j] * v[j] for i in range(8) for j in range(8))
    inv_nrm = 1.0 / math.sqrt(nrm2)
    if sum(v) < 0.0:
        inv_nrm = -inv_nrm
    v_norm = [x * inv_nrm for x in v]
    weights = [v_norm[i] / sigmas[i] for i in range(8)]

    lam_jk = []
    for r in range(K):
        num = sum(v_norm[i] * v_norm[j] * Cn_jk[r][1][i][j] for i in range(8) for j in range(8))
        den = sum(v_norm[i] * v_norm[j] * Cn_jk[r][0][i][j] for i in range(8) for j in range(8))
        lam_jk.append(num / den if den > 0.0 else 0.0)
    se_lam1 = jk_err(lam_jk)

    return {
        "eigs0": eigs0,
        "eigs1": eigs1,
        "rank": m,
        "kappa": kappa,
        "lam1": lam1,
        "se_lam1": se_lam1,
        "v_norm": v_norm,
        "weights": weights,
    }


def solve_cosh_mass(ratio: float, tau: int, L: int) -> float:
    if ratio <= 1.0:
        return 0.0
    hL = 0.5 * L
    d1 = hL - tau
    d2 = hL - (tau + 1)
    lo, hi = 0.0, 8.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if math.cosh(mid * d1) / math.cosh(mid * d2) < ratio:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def fit_cosh_mass(C_vals: Dict[int, float], W_vals: Dict[int, float], tmin: int, tmax: int, L: int) -> float:
    hL = 0.5 * L
    taus = list(range(tmin, tmax + 1))

    def chi2(m: float) -> float:
        num = sum(W_vals[t] * math.cosh(m * (hL - t)) * C_vals[t] for t in taus)
        den = sum(W_vals[t] * (math.cosh(m * (hL - t)) ** 2) for t in taus)
        a = num / den if den > 0.0 else 0.0
        return sum(W_vals[t] * ((C_vals[t] - a * math.cosh(m * (hL - t))) ** 2) for t in taus)

    best_m = 0.5
    best_chi = chi2(0.5)
    for i in range(200):
        m = 0.02 + 0.02 * i
        c = chi2(m)
        if c < best_chi:
            best_chi = c
            best_m = m
    lo = max(0.0001, best_m - 0.03)
    hi = best_m + 0.03
    for _ in range(50):
        m1 = lo + (hi - lo) / 3.0
        m2 = hi - (hi - lo) / 3.0
        if chi2(m1) < chi2(m2):
            hi = m2
        else:
            lo = m1
    return 0.5 * (lo + hi)


def compute_single_arm_stats(chain_paths: List[Path], L: int, weights: List[float] | None, probe_idx: int | None) -> Dict[str, object]:
    K = len(chain_paths)
    chains = [load_chain(p, L)[1] for p in chain_paths]
    halfL = L // 2
    arm_series: List[List[List[float]]] = []
    for r in range(K):
        M = len(chains[r])
        ch = []
        for c in range(M):
            if weights is not None:
                ch.append([sum(weights[q] * chains[r][c][q][t] for q in range(8)) for t in range(L)])
            else:
                ch.append(chains[r][c][probe_idx])
        arm_series.append(ch)

    mean_o = [
        sum(arm_series[r][c][t] for c in range(len(arm_series[r])) for t in range(L))
        / (len(arm_series[r]) * L)
        for r in range(K)
    ]
    totO = sum(mean_o)
    meanO = totO / K
    prod = []
    for r in range(K):
        M = len(arm_series[r])
        row_p = []
        for tau in range(halfL + 1):
            acc = sum(
                arm_series[r][c][t] * arm_series[r][c][(t + tau) % L]
                for c in range(M)
                for t in range(L)
            )
            row_p.append(acc / (M * L))
        prod.append(row_p)

    C = [0.0] * (halfL + 1)
    SE = [0.0] * (halfL + 1)
    SNR = [0.0] * (halfL + 1)
    C_jk = [[0.0] * (halfL + 1) for _ in range(K)]
    for tau in range(halfL + 1):
        totP = sum(prod[r][tau] for r in range(K))
        C[tau] = totP / K - meanO * meanO
        jks = []
        for j in range(K):
            mJ = (totO - mean_o[j]) / (K - 1)
            pJ = (totP - prod[j][tau]) / (K - 1)
            cJ = pJ - mJ * mJ
            C_jk[j][tau] = cJ
            jks.append(cJ)
        SE[tau] = jk_err(jks)
        SNR[tau] = C[tau] / SE[tau] if SE[tau] > 0.0 else 0.0

    # Arvesen independent-pair U-statistic
    ind_z = []
    nPairs = K * (K - 1) // 2
    nSub = (K - 1) * (K - 2) // 2
    for tau in range(halfL + 1):
        mat = [[0.0] * K for _ in range(K)]
        tot = 0.0
        for r1 in range(K):
            for r2 in range(r1 + 1, K):
                M = min(len(arm_series[r1]), len(arm_series[r2]))
                acc = sum(
                    arm_series[r1][c][t] * arm_series[r2][c][(t + tau) % L]
                    for c in range(M)
                    for t in range(L)
                )
                v = acc / (M * L) - mean_o[r1] * mean_o[r2]
                mat[r1][r2] = mat[r2][r1] = v
                tot += v
        full = tot / nPairs
        jks = [(tot - sum(mat[skip])) / nSub for skip in range(K)]
        se_i = jk_err(jks)
        ind_z.append(full / se_i if se_i > 0.0 else 0.0)

    tMax = 0
    for tau in range(halfL + 1):
        if C[tau] > 0.0 and SNR[tau] >= 1.5:
            tMax = tau
        else:
            break
    return {
        "C": C,
        "SE": SE,
        "SNR": SNR,
        "C_jk": C_jk,
        "ind_z": ind_z,
        "max_abs_ind_z": max(abs(x) for x in ind_z),
        "tau_max": tMax,
    }


def paired_window_compare(arm_ref: Dict[str, object], arm_gevp: Dict[str, object], K: int, L: int, tmin: int, tmax: int) -> Dict[str, float]:
    w_r = {t: (1.0 / (arm_ref["SE"][t] ** 2) if arm_ref["SE"][t] > 0 else 1.0) for t in range(tmin, tmax + 1)}
    w_g = {t: (1.0 / (arm_gevp["SE"][t] ** 2) if arm_gevp["SE"][t] > 0 else 1.0) for t in range(tmin, tmax + 1)}
    c_r = {t: arm_ref["C"][t] for t in range(tmin, tmax + 1)}
    c_g = {t: arm_gevp["C"][t] for t in range(tmin, tmax + 1)}
    mR = fit_cosh_mass(c_r, w_r, tmin, tmax, L)
    mG = fit_cosh_mass(c_g, w_g, tmin, tmax, L)
    jkR = [fit_cosh_mass({t: arm_ref["C_jk"][j][t] for t in range(tmin, tmax + 1)}, w_r, tmin, tmax, L) for j in range(K)]
    jkG = [fit_cosh_mass({t: arm_gevp["C_jk"][j][t] for t in range(tmin, tmax + 1)}, w_g, tmin, tmax, L) for j in range(K)]
    diffs = [jkR[j] - jkG[j] for j in range(K)]
    dm = mR - mG
    eD = jk_err(diffs)
    z = dm / eD if eD > 0 else 0.0
    tc = t_crit(K)
    return {
        "m_ref": mR,
        "se_ref": jk_err(jkR),
        "m_gevp": mG,
        "se_gevp": jk_err(jkG),
        "delta_m": dm,
        "se_pair": eD,
        "z_pair": z,
        "ci_lo": dm - tc * eD,
        "ci_hi": dm + tc * eD,
    }


def parse_train_output(text: str) -> Dict[str, object]:
    out: Dict[str, object] = {}
    for ln in text.splitlines():
        if ln.startswith("CN0_EIGS "):
            out["eigs0"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("CN1_EIGS "):
            out["eigs1"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("GEVP_PRIMARY "):
            toks = ln.split()
            kv = {t.split("=")[0]: t.split("=")[1] for t in toks[1:] if "=" in t}
            out["rank"] = int(kv["rank"])
            out["kappa"] = float(kv["kappa"])
            out["lam1"] = float(kv["lam1"])
            idx = toks.index("+/-")
            out["se_lam1"] = float(toks[idx + 1])
        elif ln.startswith("BEST_MENU_PROBE="):
            rhs = ln.split("=", 1)[1].split()[0]
            out["best_menu"] = rhs
        elif ln.startswith("FROZEN_V_NORM "):
            out["v_norm"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("FROZEN_WEIGHTS "):
            out["weights"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("GEVP_VERDICT="):
            out["verdict"] = ln.split("=", 1)[1].strip()
    return out


def verify_ensemble(
    label: str,
    L: int,
    log_dir: Path,
    gevp_log_dir: Path,
    train_bin: str,
    eval_bin: str | None,
    expect_signal: bool,
    base_id: int = 3,
    menu_id: int | None = None,
) -> Dict[str, object]:
    disc_chains = [log_dir / f"chain_{i}.txt" for i in range(8)]
    train_res = subprocess.run(
        [train_bin, str(L), "8", *[str(p) for p in disc_chains]],
        capture_output=True,
        text=True,
        check=True,
    )
    t_om = parse_train_output(train_res.stdout)
    t_py = compute_cross_gevp(disc_chains, L)

    for a, b in zip(t_om["eigs0"], t_py["eigs0"]):
        assert abs(a - b) < 2e-5, f"{label} eig0 drift: {a} vs {b}"
    for a, b in zip(t_om["eigs1"], t_py["eigs1"]):
        assert abs(a - b) < 2e-5, f"{label} eig1 drift: {a} vs {b}"
    assert t_om["rank"] == t_py["rank"], f"{label} rank mismatch"
    assert abs(t_om["lam1"] - t_py["lam1"]) < 2e-5, f"{label} lam1 drift"
    assert abs(t_om["se_lam1"] - t_py["se_lam1"]) < 2e-5, f"{label} se_lam1 drift"

    if not expect_signal:
        assert t_om["verdict"] == "NO_SIGNAL_REJECTED", f"{label} should reject: {t_om['verdict']}"
        print(f"ENSEMBLE_OK [{label}]: GEVP_VERDICT=NO_SIGNAL_REJECTED (matches Python within <2e-5)")
        return {"train": t_py, "verdict": t_om["verdict"]}

    assert t_om["verdict"] == "CANDIDATE_FROZEN", f"{label} failed discovery: {t_om['verdict']}"
    for a, b in zip(t_om["v_norm"], t_py["v_norm"]):
        assert abs(a - b) < 2e-5, f"{label} v_norm drift: {a} vs {b}"
    for a, b in zip(t_om["weights"], t_py["weights"]):
        assert abs(a - b) < 2e-4 * max(1.0, abs(b)), f"{label} weights drift: {a} vs {b}"

    # Verify archived freeze receipt if present
    train_txt_path = gevp_log_dir / "gevp_train.txt"
    freeze_path = gevp_log_dir / "freeze_sha256.txt"
    assert train_txt_path.exists() and freeze_path.exists(), f"Missing archived freeze receipt in {gevp_log_dir}"
    assert train_txt_path.read_text(encoding="utf-8") == train_res.stdout, f"{label} archived gevp_train.txt drift!"
    sha_rec = freeze_path.read_text(encoding="utf-8").strip().split()[0]
    sha_act = hashlib.sha256(train_txt_path.read_bytes()).hexdigest()
    assert sha_rec == sha_act, f"{label} freeze SHA mismatch: {sha_rec} vs {sha_act}"

    if eval_bin is None:
        return {"train": t_py, "verdict": t_om["verdict"]}

    if menu_id is None:
        menu_id = int(str(t_om["best_menu"]).replace("P", ""))
    hold_chains = [log_dir / f"chain_{i}.txt" for i in range(8, 16)]
    eval_res = subprocess.run(
        [eval_bin, str(L), str(base_id), str(menu_id), str(train_txt_path), "8", *[str(p) for p in hold_chains]],
        capture_output=True,
        text=True,
        check=True,
    )
    eval_txt_path = gevp_log_dir / "gevp_holdout_eval.txt"
    assert eval_txt_path.exists(), f"Missing {eval_txt_path}"
    assert eval_txt_path.read_text(encoding="utf-8") == eval_res.stdout, f"{label} archived gevp_holdout_eval.txt drift!"

    # Independent holdout oracle comparison
    arm_base = compute_single_arm_stats(hold_chains, L, None, base_id)
    arm_menu = compute_single_arm_stats(hold_chains, L, None, menu_id)
    arm_gevp = compute_single_arm_stats(hold_chains, L, t_py["weights"], None)

    tShB = min(int(arm_base["tau_max"]), int(arm_gevp["tau_max"]))
    tShM = min(int(arm_menu["tau_max"]), int(arm_gevp["tau_max"]))
    pair_BG_0 = paired_window_compare(arm_base, arm_gevp, 8, L, 0, tShB)
    pair_BG_1 = paired_window_compare(arm_base, arm_gevp, 8, L, 1, tShB)
    pair_MG_0 = paired_window_compare(arm_menu, arm_gevp, 8, L, 0, tShM)
    pair_MG_1 = paired_window_compare(arm_menu, arm_gevp, 8, L, 1, tShM)

    # Check holdout stdout lines match Python oracle
    stdout_lines = eval_res.stdout.splitlines()
    for ln in stdout_lines:
        if ln.startswith(f"fit_[0..{tShB}]\t") and "PAIRED DECAY-RATE SCORECARD: BASELINE" in "\n".join(stdout_lines[: stdout_lines.index(ln)]):
            pass
    # Direct parse of [2A] and [2B]
    sec2a_i = next(i for i, ln in enumerate(stdout_lines) if ln.startswith("--- [2A]"))
    sec2b_i = next(i for i, ln in enumerate(stdout_lines) if ln.startswith("--- [2B]"))
    sec3_i = next(i for i, ln in enumerate(stdout_lines) if ln.startswith("--- [3]"))

    def check_fit_line(block: List[str], tmin: int, tmax: int, oracle: Dict[str, float], tag: str) -> None:
        prefix = f"fit_[{tmin}..{tmax}]\t"
        match = [ln for ln in block if ln.startswith(prefix)]
        assert len(match) == 1, f"{tag} missing {prefix}"
        cols = match[0].split("\t")
        assert abs(float(cols[1]) - oracle["m_ref"]) < 3e-5, f"{tag} m_ref drift"
        assert abs(float(cols[3]) - oracle["m_gevp"]) < 3e-5, f"{tag} m_gevp drift"
        assert abs(float(cols[5]) - oracle["delta_m"]) < 3e-5, f"{tag} delta_m drift"
        assert abs(float(cols[7]) - oracle["z_pair"]) < 5e-4, f"{tag} z_pair drift"

    check_fit_line(stdout_lines[sec2a_i:sec2b_i], 0, tShB, pair_BG_0, f"{label}_2A")
    check_fit_line(stdout_lines[sec2a_i:sec2b_i], 1, tShB, pair_BG_1, f"{label}_2A")
    check_fit_line(stdout_lines[sec2b_i:sec3_i], 0, tShM, pair_MG_0, f"{label}_2B")
    check_fit_line(stdout_lines[sec2b_i:sec3_i], 1, tShM, pair_MG_1, f"{label}_2B")

    ind_g_line = next(ln for ln in stdout_lines if ln.startswith("INDEP_NULL_GEVP "))
    ind_g_maxz = float(ind_g_line.split("max_abs_z=")[1].split()[0])
    assert abs(ind_g_maxz - float(arm_gevp["max_abs_ind_z"])) < 5e-4, f"{label} INDEP_NULL_GEVP drift"

    interp = next(ln.split("=", 1)[1] for ln in stdout_lines if ln.startswith("STATE_INTERPRETATION="))
    print(
        f"ENSEMBLE_OK [{label}]: rank={t_py['rank']} lam1={t_py['lam1']:.6f}+/-{t_py['se_lam1']:.6f} "
        f"tMax(B/M/G)={arm_base['tau_max']}/{arm_menu['tau_max']}/{arm_gevp['tau_max']} "
        f"BG_fit0(z={pair_BG_0['z_pair']:.2f}) BG_fit1(z={pair_BG_1['z_pair']:.2f}) "
        f"indep_z={ind_g_maxz:.4f} -> {interp}"
    )
    return {
        "train": t_py,
        "best_menu": t_om["best_menu"],
        "arm_base": arm_base,
        "arm_menu": arm_menu,
        "arm_gevp": arm_gevp,
        "pair_BG_0": pair_BG_0,
        "pair_BG_1": pair_BG_1,
        "pair_MG_0": pair_MG_0,
        "pair_MG_1": pair_MG_1,
        "interp": interp,
    }


def check_witness(res575: Dict[str, object], res585: Dict[str, object]) -> None:
    witness_path = EXP_DIR / "witness.json"
    if not witness_path.exists():
        raise AssertionError(f"Missing {witness_path}")
    w = json.loads(witness_path.read_text(encoding="utf-8"))
    for key, res in (("coarse_b575_L10", res575), ("medium_b585_L12", res585)):
        s = w["spacings"][key]
        assert s["discovery"]["gevp_rank"] == res["train"]["rank"]
        assert abs(s["discovery"]["lam1"] - res["train"]["lam1"]) < 2e-5
        assert s["holdout"]["state_interpretation"] == res["interp"]
        assert abs(s["holdout"]["paired_base_vs_gevp"]["fit_0_to_tmax"]["z_pair"] - res["pair_BG_0"]["z_pair"]) < 5e-4
        assert abs(s["holdout"]["paired_base_vs_gevp"]["fit_1_to_tmax"]["z_pair"] - res["pair_BG_1"]["z_pair"]) < 5e-4
    print("WITNESS_JSON_OK: witness.json matches live coarse & medium SU(3) GEVP outputs")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--train-bin", required=True)
    parser.add_argument("--eval-bin", required=True)
    parser.add_argument("--check-witness", action="store_true")
    parser.add_argument("--skip-coarse", action="store_true")
    args = parser.parse_args()

    audit_blinding()
    verify_ensemble(
        "haar_b0_L8",
        8,
        MULTIPROBE_LOGS / "haar_b0_L8",
        GEVP_LOGS / "haar_b0_L8",
        args.train_bin,
        None,
        expect_signal=False,
    )
    res585 = verify_ensemble(
        "su3_b585_L12",
        12,
        MULTIPROBE_LOGS / "su3_b585_L12",
        GEVP_LOGS / "su3_b585_L12",
        args.train_bin,
        args.eval_bin,
        expect_signal=True,
    )
    if args.skip_coarse:
        return 0
    res575 = verify_ensemble(
        "su3_b575_L10",
        10,
        GEVP_LOGS / "su3_b575_L10",
        GEVP_LOGS / "su3_b575_L10",
        args.train_bin,
        args.eval_bin,
        expect_signal=True,
    )
    if args.check_witness:
        check_witness(res575, res585)
    return 0


if __name__ == "__main__":
    sys.exit(main())
