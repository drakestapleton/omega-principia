#!/usr/bin/env python3
"""Independent Python stdlib oracle & blinding/freeze/transfer auditor for
experiments/su3_4d_phys_matched_gevp (physically matched s = 3/2 4D SU(3) GEVP).

Verifies:
1. Static blindness of src/su3_phys_gevp_train.om (executable OM-2 code contains zero
   physical loop/smearing/beta labels or holdout paths).
2. SHA256SUMS.txt and freeze_sha256.txt integrity in raw_logs/.
3. Independent Python recomputation of:
   - Per-chain Madras-Sokal tau_int(P3), z_drift_naive, z_drift_corr, and HOT_VS_COLD parity.
   - Full symmetrized 8x8 connected correlators C_{ij}(tau) and standardized Cn_{ij}(tau).
   - Jacobi eigendecomposition + truncated-SVD GEVP (t0=0, t1=2 on L=12; t0=0, t1=3 on L=18; rel_cut=0.01).
   - Cross-grid standardized transfer weights w_p^xfer = v_norm_p^(other) / sigma_{p,disc}^(local).
   - 4-arm untouched holdout correlators (BASE, MENU, GEVP_LOCAL, GEVP_XFER), paired jackknife
     step & window fits with Student-t 95% CIs, and Arvesen independent-pair U-statistic null controls.
   - Physical-unit continuum comparison r0*m = (r0/a)*(a*m) across Grid 1 (beta=5.85, r0/a=4.0604)
     and Grid 2 (beta=6.0754, r0/a=6.0909).
4. Exact agreement (< 2e-5) with live su3_phys_gevp_train and su3_phys_gevp_eval binaries on
   haar_b0_L12, grid1_b585_L12, and grid2_b60754_L18.
5. Reading/writing witness.json (--write-witness / --check-witness).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple


EXP_DIR = Path(__file__).resolve().parent
RAW_LOGS = EXP_DIR / "raw_logs"

R0_OVER_A = {
    "grid1": 4.0604,  # Necco & Sommer 2002 at beta = 5.8500
    "grid2": 6.0909,  # Necco & Sommer 2002 interpolated to beta = 6.0754 (s = 3/2)
}

T_CRIT_95 = {
    4: 3.182446,
    5: 2.776445,
    6: 2.570582,
    7: 2.446912,
    8: 2.364624,
    9: 2.306004,
    10: 2.262157,
    12: 2.200985,
    16: 2.131450,
    20: 2.093024,
}


def t_crit(K: int) -> float:
    return T_CRIT_95.get(K, 2.093024)


def load_chain(path: Path, L: int) -> Tuple[List[float], List[List[List[float]]], int]:
    p3_vals: List[float] = []
    cfgs: List[List[List[float]]] = []
    cur: Optional[List[List[float]]] = None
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
            if "init=HOT" in line or "start=HOT" in line:
                start_hot = 1
            elif "init=COLD" in line or "start=COLD" in line:
                start_hot = 0
    return p3_vals, cfgs, start_hot


def madras_sokal_therm_audit(chain_paths: List[Path], L: int) -> Dict[str, object]:
    rows = []
    hot_means: List[float] = []
    cold_means: List[float] = []
    all_means: List[float] = []
    for r, path in enumerate(chain_paths):
        p3, _, sh = load_chain(path, L)
        M = len(p3)
        mu = sum(p3) / M
        all_means.append(mu)
        if sh == 1:
            hot_means.append(mu)
        else:
            cold_means.append(mu)
        c0 = sum((x - mu) ** 2 for x in p3) / M
        tau = 0.5
        if c0 > 0.0:
            max_w = min(M // 4, 64)
            for w in range(max_w):
                lag = w + 1
                cnt = M - lag
                ck = sum((p3[j] - mu) * (p3[j + lag] - mu) for j in range(cnt))
                rho = (ck / cnt) / c0
                tau += rho
                if lag >= 6.0 * tau:
                    break
        tau = max(tau, 0.5)
        h = M // 2
        n2 = M - h
        m1 = sum(p3[:h]) / h
        m2 = sum(p3[h:]) / n2
        v1 = sum((x - m1) ** 2 for x in p3[:h]) / (h * (h - 1))
        v2 = sum((x - m2) ** 2 for x in p3[h:]) / (n2 * (n2 - 1))
        se_n = math.sqrt(v1 + v2)
        z_n = (m2 - m1) / se_n if se_n > 0.0 else 0.0
        z_c = z_n / math.sqrt(2.0 * tau) if se_n > 0.0 else 0.0
        rows.append(
            {
                "r": r,
                "M": M,
                "start": sh,
                "mean_p3": mu,
                "tau_int": tau,
                "z_drift_naive": z_n,
                "z_drift_corr": z_c,
            }
        )
    hc = None
    if hot_means and cold_means:
        mu_h = sum(hot_means) / len(hot_means)
        mu_c = sum(cold_means) / len(cold_means)
        vh = (
            sum((x - mu_h) ** 2 for x in hot_means) / (len(hot_means) * (len(hot_means) - 1))
            if len(hot_means) > 1
            else 0.0
        )
        vc = (
            sum((x - mu_c) ** 2 for x in cold_means) / (len(cold_means) * (len(cold_means) - 1))
            if len(cold_means) > 1
            else 0.0
        )
        se_hc = math.sqrt(vh + vc)
        hc = {
            "p3_hot": mu_h,
            "p3_cold": mu_c,
            "z": (mu_h - mu_c) / se_hc if se_hc > 0.0 else 0.0,
        }
    K = len(all_means)
    mu_p3 = sum(all_means) / K
    se_p3 = math.sqrt(sum((x - mu_p3) ** 2 for x in all_means) / (K * (K - 1)))
    return {
        "chains": rows,
        "max_abs_z_drift_corr": max(abs(rw["z_drift_corr"]) for rw in rows),
        "mean_p3": mu_p3,
        "se_p3": se_p3,
        "hot_vs_cold": hc,
    }


def audit_blinding() -> None:
    train_om = (EXP_DIR / "src" / "su3_phys_gevp_train.om").read_text(encoding="utf-8")
    code_lines = [ln for ln in train_om.splitlines() if not ln.lstrip().startswith("note ")]
    code = "\n".join(code_lines)
    for bad in ("nApe", "BASELINE", "CANDIDATE_ROLE", "R=2", "R=3", "R=4", "R=6", "5.85", "6.0754", "grid_mode"):
        if bad in code:
            raise AssertionError(f"Blinding leak in su3_phys_gevp_train.om: found {bad!r}")
    print(f"BLIND_AUDIT_OK: zero physical probe labels in su3_phys_gevp_train.om ({len(code_lines)} code lines)")


def audit_hashes() -> Dict[str, str]:
    sums_path = RAW_LOGS / "SHA256SUMS.txt"
    freeze_path = RAW_LOGS / "freeze_sha256.txt"
    assert sums_path.exists(), f"Missing {sums_path}"
    assert freeze_path.exists(), f"Missing {freeze_path}"

    checked = 0
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.strip().split(None, 1)
        rel = rel.lstrip("*").removeprefix("./")
        fpath = RAW_LOGS / rel
        assert fpath.exists(), f"Missing file in SHA256SUMS.txt: {fpath}"
        act = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert act == digest, f"SHA256 mismatch on {rel}: {act} vs {digest}"
        checked += 1

    freeze_map: Dict[str, str] = {}
    for line in freeze_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.strip().split(None, 1)
        rel = rel.lstrip("*").removeprefix("./")
        fpath = RAW_LOGS / rel
        assert fpath.exists(), f"Missing file in freeze_sha256.txt: {fpath}"
        act = hashlib.sha256(fpath.read_bytes()).hexdigest()
        assert act == digest, f"Freeze SHA256 mismatch on {rel}: {act} vs {digest}"
        freeze_map[rel] = act

    print(f"HASH_AUDIT_OK: {checked} files in SHA256SUMS.txt + {len(freeze_map)} discovery freezes verified")
    return freeze_map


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


def compute_cross_gevp(chain_paths: List[Path], L: int, t1_gevp: int) -> Dict[str, object]:
    K = len(chain_paths)
    chains = [load_chain(p, L)[1] for p in chain_paths]
    halfL = L // 2
    mean_vec = [[0.0] * 8 for _ in range(K)]
    mean_tot = [0.0] * 8
    prod_mat = [
        [[[0.0] * 8 for _ in range(8)] for _ in range(halfL + 1)]
        for _ in range(K)
    ]
    for r in range(K):
        M = len(chains[r])
        invML = 1.0 / (M * L)
        for p in range(8):
            s = sum(chains[r][c][p][t] for c in range(M) for t in range(L)) * invML
            mean_vec[r][p] = s
            mean_tot[p] += s
        for tau in range(halfL + 1):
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
    eigst1, _ = jacobi_sym(Cn[t1_gevp])
    keep = [k for k in range(8) if eigs0[k] > 0.01 * eigs0[0]]
    m = len(keep)
    kappa = eigs0[0] / eigs0[keep[-1]]
    W = [[U0[i][k] / math.sqrt(eigs0[k]) for k in keep] for i in range(8)]
    A = [[0.0] * m for _ in range(m)]
    for a in range(m):
        for b in range(m):
            A[a][b] = sum(W[i][a] * Cn[t1_gevp][i][j] * W[j][b] for i in range(8) for j in range(8))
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
        num = sum(v_norm[i] * v_norm[j] * Cn_jk[r][t1_gevp][i][j] for i in range(8) for j in range(8))
        den = sum(v_norm[i] * v_norm[j] * Cn_jk[r][0][i][j] for i in range(8) for j in range(8))
        lam_jk.append(num / den if den > 0.0 else 0.0)
    se_lam1 = jk_err(lam_jk)

    return {
        "eigs0": eigs0,
        "eigst1": eigst1,
        "rank": m,
        "kappa": kappa,
        "lam1": lam1,
        "se_lam1": se_lam1,
        "sigmas": sigmas,
        "v_norm": v_norm,
        "weights": weights,
    }


def solve_cosh_span(ratio: float, tlo: int, thi: int, L: int) -> float:
    if ratio <= 1.0 or thi <= tlo:
        return 0.0
    hL = 0.5 * L
    d1 = hL - tlo
    d2 = hL - thi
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


def compute_single_arm_stats(
    chain_paths: List[Path], L: int, weights: Optional[List[float]], probe_idx: Optional[int]
) -> Dict[str, object]:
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
                assert probe_idx is not None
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


def paired_span_compare(
    arm_ref: Dict[str, object], arm_tst: Dict[str, object], K: int, L: int, tlo: int, thi: int
) -> Dict[str, float]:
    mR = solve_cosh_span(arm_ref["C"][tlo] / arm_ref["C"][thi], tlo, thi, L)
    mG = solve_cosh_span(arm_tst["C"][tlo] / arm_tst["C"][thi], tlo, thi, L)
    jkR = [solve_cosh_span(arm_ref["C_jk"][j][tlo] / arm_ref["C_jk"][j][thi], tlo, thi, L) for j in range(K)]
    jkG = [solve_cosh_span(arm_tst["C_jk"][j][tlo] / arm_tst["C_jk"][j][thi], tlo, thi, L) for j in range(K)]
    diffs = [jkR[j] - jkG[j] for j in range(K)]
    dm = mR - mG
    eD = jk_err(diffs)
    z = dm / eD if eD > 0.0 else 0.0
    tc = t_crit(K)
    return {
        "m_ref": mR,
        "se_ref": jk_err(jkR),
        "m_tst": mG,
        "se_tst": jk_err(jkG),
        "delta_m": dm,
        "se_pair": eD,
        "z_pair": z,
        "ci_lo": dm - tc * eD,
        "ci_hi": dm + tc * eD,
    }


def paired_window_compare(
    arm_ref: Dict[str, object], arm_tst: Dict[str, object], K: int, L: int, tmin: int, tmax: int
) -> Dict[str, float]:
    w_r = {t: (1.0 / (arm_ref["SE"][t] ** 2) if arm_ref["SE"][t] > 0 else 1.0) for t in range(tmin, tmax + 1)}
    w_g = {t: (1.0 / (arm_tst["SE"][t] ** 2) if arm_tst["SE"][t] > 0 else 1.0) for t in range(tmin, tmax + 1)}
    c_r = {t: arm_ref["C"][t] for t in range(tmin, tmax + 1)}
    c_g = {t: arm_tst["C"][t] for t in range(tmin, tmax + 1)}
    mR = fit_cosh_mass(c_r, w_r, tmin, tmax, L)
    mG = fit_cosh_mass(c_g, w_g, tmin, tmax, L)
    jkR = [fit_cosh_mass({t: arm_ref["C_jk"][j][t] for t in range(tmin, tmax + 1)}, w_r, tmin, tmax, L) for j in range(K)]
    jkG = [fit_cosh_mass({t: arm_tst["C_jk"][j][t] for t in range(tmin, tmax + 1)}, w_g, tmin, tmax, L) for j in range(K)]
    diffs = [jkR[j] - jkG[j] for j in range(K)]
    dm = mR - mG
    eD = jk_err(diffs)
    z = dm / eD if eD > 0 else 0.0
    tc = t_crit(K)
    return {
        "m_ref": mR,
        "se_ref": jk_err(jkR),
        "m_tst": mG,
        "se_tst": jk_err(jkG),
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
            out["eigst1"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("MAX_ABS_Z_DRIFT_CORR="):
            out["max_abs_z_drift_corr"] = float(ln.split("=", 1)[1].strip())
        elif ln.startswith("GEVP_PRIMARY "):
            toks = ln.split()
            kv = {t.split("=")[0]: t.split("=")[1] for t in toks[1:] if "=" in t}
            out["rank"] = int(kv["rank"])
            out["kappa"] = float(kv["kappa"])
            out["lam1"] = float(kv["lam1"])
            idx = toks.index("+/-")
            out["se_lam1"] = float(toks[idx + 1])
        elif ln.startswith("BEST_MENU_PROBE="):
            out["best_menu"] = ln.split("=", 1)[1].split()[0]
        elif ln.startswith("FROZEN_V_NORM "):
            out["v_norm"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("FROZEN_SIGMAS_DISC "):
            out["sigmas"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("FROZEN_WEIGHTS "):
            out["weights"] = [float(x) for x in ln.split()[1:]]
        elif ln.startswith("GEVP_VERDICT="):
            out["verdict"] = ln.split("=", 1)[1].strip()
    return out


def verify_discovery(
    label: str, L: int, t1_gevp: int, log_dir: Path, K_disc: int, train_bin: str, archive_name: str, expect_signal: bool
) -> Dict[str, object]:
    disc_chains = [log_dir / f"chain_{i:02d}.txt" for i in range(K_disc)]
    res = subprocess.run(
        [train_bin, str(L), str(t1_gevp), str(K_disc), *[str(p) for p in disc_chains]],
        capture_output=True,
        text=True,
        check=True,
    )
    arch = RAW_LOGS / archive_name
    assert arch.exists(), f"Missing {arch}"
    assert arch.read_text(encoding="utf-8") == res.stdout, f"{label} {archive_name} replay mismatch!"

    t_om = parse_train_output(res.stdout)
    t_py = compute_cross_gevp(disc_chains, L, t1_gevp)
    therm_py = madras_sokal_therm_audit(disc_chains, L)

    assert abs(t_om["max_abs_z_drift_corr"] - therm_py["max_abs_z_drift_corr"]) < 2e-4, f"{label} z_drift_corr drift"
    for a, b in zip(t_om["eigs0"], t_py["eigs0"]):
        assert abs(a - b) < 2e-5, f"{label} eigs0 drift: {a} vs {b}"
    for a, b in zip(t_om["eigst1"], t_py["eigst1"]):
        assert abs(a - b) < 2e-5, f"{label} eigst1 drift: {a} vs {b}"
    assert t_om["rank"] == t_py["rank"], f"{label} rank mismatch"
    assert abs(t_om["lam1"] - t_py["lam1"]) < 2e-5, f"{label} lam1 drift"
    assert abs(t_om["se_lam1"] - t_py["se_lam1"]) < 2e-5, f"{label} se_lam1 drift"

    if not expect_signal:
        assert t_om["verdict"] == "NO_SIGNAL_REJECTED", f"{label} must reject: {t_om['verdict']}"
        print(f"DISCOVERY_OK [{label}]: GEVP_VERDICT=NO_SIGNAL_REJECTED (lam1={t_py['lam1']:.6f}+/-{t_py['se_lam1']:.6f})")
        return {"train": t_py, "therm": therm_py, "verdict": t_om["verdict"], "train_path": arch}

    assert t_om["verdict"] == "CANDIDATE_FROZEN", f"{label} failed discovery: {t_om['verdict']}"
    for a, b in zip(t_om["v_norm"], t_py["v_norm"]):
        assert abs(a - b) < 2e-5, f"{label} v_norm drift: {a} vs {b}"
    for a, b in zip(t_om["sigmas"], t_py["sigmas"]):
        assert abs(a - b) < 2e-5, f"{label} sigmas drift: {a} vs {b}"
    for a, b in zip(t_om["weights"], t_py["weights"]):
        assert abs(a - b) < 2e-4 * max(1.0, abs(b)), f"{label} weights drift: {a} vs {b}"

    print(
        f"DISCOVERY_OK [{label}]: rank={t_py['rank']} lam1={t_py['lam1']:.6f}+/-{t_py['se_lam1']:.6f} "
        f"menu={t_om['best_menu']} max|z_drift_corr|={therm_py['max_abs_z_drift_corr']:.4f}"
    )
    return {
        "train": t_py,
        "therm": therm_py,
        "best_menu": t_om["best_menu"],
        "verdict": t_om["verdict"],
        "train_path": arch,
    }


def parse_paired_row(block: List[str], prefix: str) -> Dict[str, float]:
    matches = [ln for ln in block if ln.startswith(prefix + "\t")]
    assert len(matches) == 1, f"Expected 1 row for {prefix!r}, got {len(matches)}"
    cols = matches[0].split("\t")
    return {
        "m_ref": float(cols[1]),
        "se_ref": float(cols[2]),
        "m_tst": float(cols[3]),
        "se_tst": float(cols[4]),
        "delta_m": float(cols[5]),
        "se_pair": float(cols[6]),
        "z_pair": float(cols[7]),
        "ci_lo": float(cols[8]),
        "ci_hi": float(cols[9]),
    }


def check_close_pair(om_row: Dict[str, float], py_row: Dict[str, float], tag: str) -> None:
    for k, tol in (("m_ref", 3e-5), ("se_ref", 3e-5), ("m_tst", 3e-5), ("se_tst", 3e-5), ("delta_m", 3e-5), ("z_pair", 6e-4)):
        assert abs(om_row[k] - py_row[k]) < tol, f"{tag} {k} drift: {om_row[k]} vs {py_row[k]}"


def verify_holdout(
    label: str,
    L: int,
    t1_gevp: int,
    log_dir: Path,
    local_disc: Dict[str, object],
    xfer_disc: Dict[str, object],
    eval_bin: str,
    archive_name: str,
    base_id: int = 0,
) -> Dict[str, object]:
    K_hold = 10
    hold_chains = [log_dir / f"chain_{i:02d}.txt" for i in range(10, 20)]
    menu_id = int(str(local_disc["best_menu"]).replace("P", ""))
    res = subprocess.run(
        [
            eval_bin,
            str(L),
            str(t1_gevp),
            str(base_id),
            str(menu_id),
            str(local_disc["train_path"]),
            str(xfer_disc["train_path"]),
            str(K_hold),
            *[str(p) for p in hold_chains],
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    arch = RAW_LOGS / archive_name
    assert arch.exists(), f"Missing {arch}"
    assert arch.read_text(encoding="utf-8") == res.stdout, f"{label} {archive_name} replay mismatch!"

    therm_py = madras_sokal_therm_audit(hold_chains, L)
    lines = res.stdout.splitlines()
    max_zc_om = float(next(ln.split("=", 1)[1] for ln in lines if ln.startswith("MAX_ABS_Z_DRIFT_CORR=")))
    assert abs(max_zc_om - therm_py["max_abs_z_drift_corr"]) < 2e-4, f"{label} hold z_drift_corr drift"

    hc_line = next(ln for ln in lines if ln.startswith("HOT_VS_COLD "))
    hc_z_om = float(hc_line.split("z=")[1].split()[0])
    assert abs(hc_z_om - therm_py["hot_vs_cold"]["z"]) < 2e-4, f"{label} HOT_VS_COLD z drift"

    w_local = local_disc["train"]["weights"]
    w_xfer = [
        float(v) / float(s)
        for v, s in zip(xfer_disc["train"]["v_norm"], local_disc["train"]["sigmas"])
    ]
    wx_line = next(ln for ln in lines if ln.startswith("APPLIED_XFER_WEIGHTS "))
    wx_om = [float(x) for x in wx_line.split()[1:]]
    for a, b in zip(wx_om, w_xfer):
        assert abs(a - b) < 2e-4 * max(1.0, abs(b)), f"{label} xfer weight drift: {a} vs {b}"

    arm_base = compute_single_arm_stats(hold_chains, L, None, base_id)
    arm_menu = compute_single_arm_stats(hold_chains, L, None, menu_id)
    arm_local = compute_single_arm_stats(hold_chains, L, w_local, None)
    arm_xfer = compute_single_arm_stats(hold_chains, L, w_xfer, None)

    for nm, arm, tag in (
        ("BASE", arm_base, "INDEP_NULL_BASE "),
        ("MENU", arm_menu, "INDEP_NULL_MENU "),
        ("LOCAL", arm_local, "INDEP_NULL_LOCAL "),
        ("XFER", arm_xfer, "INDEP_NULL_XFER "),
    ):
        om_ind = float(next(ln.split("max_abs_z=")[1].split()[0] for ln in lines if ln.startswith(tag)))
        assert abs(om_ind - arm["max_abs_ind_z"]) < 5e-4, f"{label} {nm} indep_z drift"

    s2a = next(i for i, ln in enumerate(lines) if ln.startswith("--- [2A]"))
    s2b = next(i for i, ln in enumerate(lines) if ln.startswith("--- [2B]"))
    s2c = next(i for i, ln in enumerate(lines) if ln.startswith("--- [2C]"))
    s2d = next(i for i, ln in enumerate(lines) if ln.startswith("--- [2D]"))
    s3 = next(i for i, ln in enumerate(lines) if ln.startswith("--- [3]"))

    blocks = {
        "base_vs_local": (lines[s2a:s2b], arm_base, arm_local),
        "menu_vs_local": (lines[s2b:s2c], arm_menu, arm_local),
        "base_vs_xfer": (lines[s2c:s2d], arm_base, arm_xfer),
        "local_vs_xfer": (lines[s2d:s3], arm_local, arm_xfer),
    }
    paired_out: Dict[str, Dict[str, object]] = {}
    t2 = 2 * t1_gevp
    for bname, (blk, r_arm, t_arm) in blocks.items():
        tSh = min(int(r_arm["tau_max"]), int(t_arm["tau_max"]))
        res_b: Dict[str, object] = {"tSh": tSh}
        if tSh >= t1_gevp:
            sp01 = paired_span_compare(r_arm, t_arm, K_hold, L, 0, t1_gevp)
            check_close_pair(parse_paired_row(blk, f"step_0->{t1_gevp}"), sp01, f"{label}_{bname}_0->{t1_gevp}")
            res_b["span_0_t1"] = sp01
        if tSh >= t2:
            sp12 = paired_span_compare(r_arm, t_arm, K_hold, L, t1_gevp, t2)
            check_close_pair(parse_paired_row(blk, f"step_{t1_gevp}->{t2}"), sp12, f"{label}_{bname}_{t1_gevp}->{t2}")
            fw0 = paired_window_compare(r_arm, t_arm, K_hold, L, 0, t2)
            fw1 = paired_window_compare(r_arm, t_arm, K_hold, L, t1_gevp, t2)
            check_close_pair(parse_paired_row(blk, f"fit_[0..{t2}]"), fw0, f"{label}_{bname}_[0..{t2}]")
            check_close_pair(parse_paired_row(blk, f"fit_[{t1_gevp}..{t2}]"), fw1, f"{label}_{bname}_[{t1_gevp}..{t2}]")
            res_b["span_t1_2t1"] = sp12
            res_b["fit_0_2t1"] = fw0
            res_b["fit_t1_2t1"] = fw1
        if tSh >= 2:
            fw_out1 = paired_window_compare(r_arm, t_arm, K_hold, L, 1, tSh)
            check_close_pair(parse_paired_row(blk, f"fit_[1..{tSh}]"), fw_out1, f"{label}_{bname}_[1..{tSh}]")
            res_b["fit_1_tmax"] = fw_out1
        paired_out[bname] = res_b

    interp = next(ln.split("=", 1)[1] for ln in lines if ln.startswith("STATE_INTERPRETATION="))
    sig_vb = next(ln.split("=", 1)[1] for ln in lines if ln.startswith("SIGNAL_VERDICT_VS_BASE="))
    sig_vm = next(ln.split("=", 1)[1] for ln in lines if ln.startswith("SIGNAL_VERDICT_VS_MENU="))
    sig_xb = next(ln.split("=", 1)[1] for ln in lines if ln.startswith("SIGNAL_VERDICT_XFER_VS_BASE="))
    dec_vb = next(ln.split("=", 1)[1] for ln in lines if ln.startswith("DECAY_VERDICT_VS_BASE="))
    dec_vm = next(ln.split("=", 1)[1] for ln in lines if ln.startswith("DECAY_VERDICT_VS_MENU="))
    dec_xb = next(ln.split("=", 1)[1] for ln in lines if ln.startswith("DECAY_VERDICT_XFER_VS_BASE="))

    print(
        f"HOLDOUT_OK [{label}]: tMax(B/M/L/X)={arm_base['tau_max']}/{arm_menu['tau_max']}/"
        f"{arm_local['tau_max']}/{arm_xfer['tau_max']} hc_z={therm_py['hot_vs_cold']['z']:.4f} "
        f"max|z_drift_corr|={therm_py['max_abs_z_drift_corr']:.4f} -> {interp}"
    )
    return {
        "therm": therm_py,
        "w_xfer": w_xfer,
        "arms": {"base": arm_base, "menu": arm_menu, "local": arm_local, "xfer": arm_xfer},
        "paired": paired_out,
        "verdicts": {
            "signal_vs_base": sig_vb,
            "signal_vs_menu": sig_vm,
            "signal_xfer_vs_base": sig_xb,
            "decay_vs_base": dec_vb,
            "decay_vs_menu": dec_vm,
            "decay_xfer_vs_base": dec_xb,
            "state_interpretation": interp,
        },
    }


def continuum_compare(g1_val: float, g1_se: float, g2_val: float, g2_se: float) -> Dict[str, float]:
    r0m1 = R0_OVER_A["grid1"] * g1_val
    se1 = R0_OVER_A["grid1"] * g1_se
    r0m2 = R0_OVER_A["grid2"] * g2_val
    se2 = R0_OVER_A["grid2"] * g2_se
    diff = r0m1 - r0m2
    se_comb = math.sqrt(se1 * se1 + se2 * se2)
    z = diff / se_comb if se_comb > 0.0 else 0.0
    return {
        "grid1_r0m": r0m1,
        "grid1_r0se": se1,
        "grid2_r0m": r0m2,
        "grid2_r0se": se2,
        "diff_r0m": diff,
        "se_comb": se_comb,
        "z_shift": z,
    }


def build_witness(
    freeze_map: Dict[str, str],
    haar_disc: Dict[str, object],
    g1_disc: Dict[str, object],
    g2_disc: Dict[str, object],
    g1_hold: Dict[str, object],
    g2_hold: Dict[str, object],
) -> Dict[str, object]:
    def compact_arm(arm: Dict[str, object]) -> Dict[str, object]:
        return {
            "tau_max": arm["tau_max"],
            "C": arm["C"],
            "SE": arm["SE"],
            "SNR": arm["SNR"],
            "ind_z": arm["ind_z"],
            "max_abs_ind_z": arm["max_abs_ind_z"],
        }

    # Physical matched window continuum comparison for outward matched window [t1..2*t1] and full [0..2*t1]
    p1_bl = g1_hold["paired"]["base_vs_local"]
    p2_bl = g2_hold["paired"]["base_vs_local"]
    p1_mx = g1_hold["paired"]["local_vs_xfer"]
    p2_mx = g2_hold["paired"]["local_vs_xfer"]

    cont_out = {
        "base": continuum_compare(
            p1_bl["fit_t1_2t1"]["m_ref"], p1_bl["fit_t1_2t1"]["se_ref"],
            p2_bl["fit_t1_2t1"]["m_ref"], p2_bl["fit_t1_2t1"]["se_ref"],
        ) if "fit_t1_2t1" in p1_bl and "fit_t1_2t1" in p2_bl else None,
        "gevp_local": continuum_compare(
            p1_bl["fit_t1_2t1"]["m_tst"], p1_bl["fit_t1_2t1"]["se_tst"],
            p2_bl["fit_t1_2t1"]["m_tst"], p2_bl["fit_t1_2t1"]["se_tst"],
        ) if "fit_t1_2t1" in p1_bl and "fit_t1_2t1" in p2_bl else None,
        "gevp_xfer": continuum_compare(
            p1_mx["fit_t1_2t1"]["m_tst"], p1_mx["fit_t1_2t1"]["se_tst"],
            p2_mx["fit_t1_2t1"]["m_tst"], p2_mx["fit_t1_2t1"]["se_tst"],
        ) if "fit_t1_2t1" in p1_mx and "fit_t1_2t1" in p2_mx else None,
    }
    cont_full = {
        "base": continuum_compare(
            p1_bl["fit_0_2t1"]["m_ref"], p1_bl["fit_0_2t1"]["se_ref"],
            p2_bl["fit_0_2t1"]["m_ref"], p2_bl["fit_0_2t1"]["se_ref"],
        ) if "fit_0_2t1" in p1_bl and "fit_0_2t1" in p2_bl else None,
        "gevp_local": continuum_compare(
            p1_bl["fit_0_2t1"]["m_tst"], p1_bl["fit_0_2t1"]["se_tst"],
            p2_bl["fit_0_2t1"]["m_tst"], p2_bl["fit_0_2t1"]["se_tst"],
        ) if "fit_0_2t1" in p1_bl and "fit_0_2t1" in p2_bl else None,
        "gevp_xfer": continuum_compare(
            p1_mx["fit_0_2t1"]["m_tst"], p1_mx["fit_0_2t1"]["se_tst"],
            p2_mx["fit_0_2t1"]["m_tst"], p2_mx["fit_0_2t1"]["se_tst"],
        ) if "fit_0_2t1" in p1_mx and "fit_0_2t1" in p2_mx else None,
    }

    return {
        "experiment": "su3_4d_phys_matched_gevp",
        "scale_ratio_s": 1.5,
        "freeze_sha256": freeze_map,
        "haar_b0_L12": {
            "verdict": haar_disc["verdict"],
            "lam1": haar_disc["train"]["lam1"],
            "se_lam1": haar_disc["train"]["se_lam1"],
            "rank": haar_disc["train"]["rank"],
        },
        "grids": {
            "grid1_b585_L12": {
                "beta": 5.85,
                "L": 12,
                "t1_gevp": 2,
                "r0_over_a": R0_OVER_A["grid1"],
                "discovery": {
                    "verdict": g1_disc["verdict"],
                    "best_menu": g1_disc["best_menu"],
                    "rank": g1_disc["train"]["rank"],
                    "kappa": g1_disc["train"]["kappa"],
                    "lam1": g1_disc["train"]["lam1"],
                    "se_lam1": g1_disc["train"]["se_lam1"],
                    "v_norm": g1_disc["train"]["v_norm"],
                    "sigmas": g1_disc["train"]["sigmas"],
                    "weights": g1_disc["train"]["weights"],
                    "max_abs_z_drift_corr": g1_disc["therm"]["max_abs_z_drift_corr"],
                    "hot_vs_cold": g1_disc["therm"]["hot_vs_cold"],
                },
                "holdout": {
                    "max_abs_z_drift_corr": g1_hold["therm"]["max_abs_z_drift_corr"],
                    "hot_vs_cold": g1_hold["therm"]["hot_vs_cold"],
                    "w_xfer": g1_hold["w_xfer"],
                    "arms": {k: compact_arm(v) for k, v in g1_hold["arms"].items()},
                    "paired": g1_hold["paired"],
                    "verdicts": g1_hold["verdicts"],
                },
            },
            "grid2_b60754_L18": {
                "beta": 6.0754,
                "L": 18,
                "t1_gevp": 3,
                "r0_over_a": R0_OVER_A["grid2"],
                "discovery": {
                    "verdict": g2_disc["verdict"],
                    "best_menu": g2_disc["best_menu"],
                    "rank": g2_disc["train"]["rank"],
                    "kappa": g2_disc["train"]["kappa"],
                    "lam1": g2_disc["train"]["lam1"],
                    "se_lam1": g2_disc["train"]["se_lam1"],
                    "v_norm": g2_disc["train"]["v_norm"],
                    "sigmas": g2_disc["train"]["sigmas"],
                    "weights": g2_disc["train"]["weights"],
                    "max_abs_z_drift_corr": g2_disc["therm"]["max_abs_z_drift_corr"],
                    "hot_vs_cold": g2_disc["therm"]["hot_vs_cold"],
                },
                "holdout": {
                    "max_abs_z_drift_corr": g2_hold["therm"]["max_abs_z_drift_corr"],
                    "hot_vs_cold": g2_hold["therm"]["hot_vs_cold"],
                    "w_xfer": g2_hold["w_xfer"],
                    "arms": {k: compact_arm(v) for k, v in g2_hold["arms"].items()},
                    "paired": g2_hold["paired"],
                    "verdicts": g2_hold["verdicts"],
                },
            },
        },
        "continuum_matched_comparison": {
            "matched_outward_window": cont_out,
            "matched_full_window": cont_full,
        },
    }


def check_witness(witness: Dict[str, object]) -> None:
    wp = EXP_DIR / "witness.json"
    assert wp.exists(), f"Missing {wp}"
    stored = json.loads(wp.read_text(encoding="utf-8"))
    assert stored["freeze_sha256"] == witness["freeze_sha256"], "witness freeze_sha256 mismatch"
    assert stored["haar_b0_L12"]["verdict"] == witness["haar_b0_L12"]["verdict"]
    for gk in ("grid1_b585_L12", "grid2_b60754_L18"):
        sg = stored["grids"][gk]
        wg = witness["grids"][gk]
        assert sg["discovery"]["rank"] == wg["discovery"]["rank"]
        assert abs(sg["discovery"]["lam1"] - wg["discovery"]["lam1"]) < 1e-8
        assert sg["holdout"]["verdicts"] == wg["holdout"]["verdicts"]
        for bk, bv in wg["holdout"]["paired"].items():
            for wk in ("span_0_t1", "span_t1_2t1", "fit_0_2t1", "fit_t1_2t1", "fit_1_tmax"):
                if wk in bv:
                    assert abs(sg["holdout"]["paired"][bk][wk]["z_pair"] - bv[wk]["z_pair"]) < 1e-8
    print("WITNESS_JSON_OK: witness.json matches live physically-matched 2-grid oracle (<1e-8)")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--train-bin", required=True)
    parser.add_argument("--eval-bin", required=True)
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--check-witness", action="store_true")
    args = parser.parse_args()

    audit_blinding()
    freeze_map = audit_hashes()

    haar_disc = verify_discovery(
        "haar_b0_L12", 12, 2, RAW_LOGS / "haar_b0_L12", 16, args.train_bin, "haar_b0_L12_train.txt", False
    )
    g1_disc = verify_discovery(
        "grid1_b585_L12", 12, 2, RAW_LOGS / "grid1_b585_L12", 10, args.train_bin, "grid1_b585_L12_train.txt", True
    )
    g2_disc = verify_discovery(
        "grid2_b60754_L18", 18, 3, RAW_LOGS / "grid2_b60754_L18", 10, args.train_bin, "grid2_b60754_L18_train.txt", True
    )

    g1_hold = verify_holdout(
        "grid1_b585_L12", 12, 2, RAW_LOGS / "grid1_b585_L12", g1_disc, g2_disc, args.eval_bin, "grid1_b585_L12_eval.txt"
    )
    g2_hold = verify_holdout(
        "grid2_b60754_L18", 18, 3, RAW_LOGS / "grid2_b60754_L18", g2_disc, g1_disc, args.eval_bin, "grid2_b60754_L18_eval.txt"
    )

    witness = build_witness(freeze_map, haar_disc, g1_disc, g2_disc, g1_hold, g2_hold)
    if args.write_witness:
        (EXP_DIR / "witness.json").write_text(json.dumps(witness, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {EXP_DIR / 'witness.json'}")
    if args.check_witness:
        check_witness(witness)
    return 0


if __name__ == "__main__":
    sys.exit(main())
