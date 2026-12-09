#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent pure-Python stdlib oracle for Test 2 (Path 1: beta=6.00, L=16, N=26,000).

Parses chain_{0..K-1}.txt, recomputes from scratch:
  - Per-chain P3 mean, Madras-Sokal tau_int(P3), z_drift_naive, z_drift_corr,
    HOT_VS_COLD z, and max_unit_err.
  - Connected correlators C_p(tau), leave-one-chain-out jackknife SEs, SNR,
    and RESOLVED_TAU_MAX for B1 (R=1, nApe=10), B2 (R=2, nApe=10), P5 (R=4, nApe=17).
  - Periodic cosh effective masses (step ratios and weighted 200-pt grid + 48-step
    golden-section fits with fixed full-sample inverse-variance weights).
  - Paired B1 vs P5 and B2 vs P5 differences with Student-t_{K-1, 0.975} 95% CIs.
  - Arvesen independent-pair U-statistic null controls across all K*(K-1)/2 pairs.
  - Exact SPEC.md §2.4 pre-gates and mutually exclusive WIN/LOSS/INCONCLUSIVE verdict
    on primary fit_[1..3] (0.093-0.279 fm) + sensitivity fit_[1..4] (0.093-0.373 fm).
  - Strictly separated >= 0.466 fm (tau >= 5) longer-distance table with explicit
    NONPOSITIVE_REPLICATE / UNRESOLVED reporting.
  - Optional numerical parity verification against su3_path1_analyze output.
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
from typing import Dict, List, Optional, Sequence, Tuple


R0_OVER_A = 5.368
LATTICE_A_FM = 0.09314
PROBES = ("B1", "B2", "P5")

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
    26: 2.059539,
}


def t_crit_95(K: int) -> float:
    if K <= 4:
        return T_CRIT_95[4]
    return T_CRIT_95.get(K, 2.059539)


def natural_chain_paths(chains_dir: Path, K: int) -> List[Path]:
    paths = [chains_dir / f"chain_{i}.txt" for i in range(K)]
    if all(p.exists() for p in paths):
        return paths
    found = sorted(
        chains_dir.glob("chain_*.txt"),
        key=lambda p: [int(s) if s.isdigit() else s for s in re.split(r"(\d+)", p.name)],
    )
    if found:
        return found
    raise FileNotFoundError(f"No chain_*.txt files found in {chains_dir}")


def load_chain(path: Path, L: int) -> Dict[str, object]:
    p3_vals: List[float] = []
    probes: Dict[str, List[List[float]]] = {p: [] for p in PROBES}
    cur_idx: Optional[int] = None
    start_hot: Optional[int] = None
    unit_err = 0.0
    therm_z = 0.0
    rho1 = 0.0

    for raw in path.read_text(encoding="utf-8").splitlines():
        if raw.startswith("CFG\t"):
            cols = raw.split("\t")
            p3_vals.append(float(cols[2]))
            cur_idx = len(p3_vals) - 1
            for p in PROBES:
                probes[p].append([0.0] * L)
        elif cur_idx is not None and (raw.startswith("B1\t") or raw.startswith("B2\t") or raw.startswith("P5\t")):
            cols = raw.split("\t")
            pname = cols[0]
            probes[pname][cur_idx] = [float(x) for x in cols[1 : 1 + L]]
        elif raw.startswith("META "):
            if "start=HOT" in raw or "init=HOT" in raw:
                start_hot = 1
            elif "start=COLD" in raw or "init=COLD" in raw:
                start_hot = 0
            m_u = re.search(r"unit_err=([0-9eE.+\-]+)", raw)
            if m_u:
                unit_err = float(m_u.group(1))
            m_tz = re.search(r"therm_z=([0-9eE.+\-]+)", raw)
            if m_tz:
                therm_z = float(m_tz.group(1))
            m_r1 = re.search(r"rho1=([0-9eE.+\-]+)", raw)
            if m_r1:
                rho1 = float(m_r1.group(1))

    return {
        "path": str(path),
        "p3": p3_vals,
        "probes": probes,
        "start_hot": start_hot,
        "unit_err": unit_err,
        "therm_z": therm_z,
        "rho1": rho1,
    }


def madras_sokal_audit(chains: Sequence[Dict[str, object]]) -> Dict[str, object]:
    rows = []
    hot_means: List[float] = []
    cold_means: List[float] = []
    all_means: List[float] = []
    max_unit_err = 0.0

    for r, ch in enumerate(chains):
        p3: List[float] = ch["p3"]  # type: ignore[assignment]
        M = len(p3)
        mu = sum(p3) / M
        all_means.append(mu)
        if ch["start_hot"] == 1:
            hot_means.append(mu)
        elif ch["start_hot"] == 0:
            cold_means.append(mu)
        max_unit_err = max(max_unit_err, float(ch["unit_err"]))  # type: ignore[arg-type]

        if M < 8:
            tau, z_n, z_c = 0.5, 0.0, 0.0
        else:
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
                "start_hot": ch["start_hot"],
                "mean_p3": mu,
                "tau_int": tau,
                "z_drift_naive": z_n,
                "z_drift_corr": z_c,
                "unit_err": ch["unit_err"],
            }
        )

    K = len(all_means)
    mu_p3 = sum(all_means) / K
    se_p3 = math.sqrt(sum((x - mu_p3) ** 2 for x in all_means) / (K * (K - 1)))

    hc = None
    if len(hot_means) >= 2 and len(cold_means) >= 2:
        mu_h = sum(hot_means) / len(hot_means)
        mu_c = sum(cold_means) / len(cold_means)
        vh = sum((x - mu_h) ** 2 for x in hot_means) / (len(hot_means) * (len(hot_means) - 1))
        vc = sum((x - mu_c) ** 2 for x in cold_means) / (len(cold_means) * (len(cold_means) - 1))
        se_hc = math.sqrt(vh + vc)
        hc = {
            "n_hot": len(hot_means),
            "n_cold": len(cold_means),
            "p3_hot": mu_h,
            "p3_cold": mu_c,
            "z": abs(mu_h - mu_c) / se_hc if se_hc > 0.0 else 0.0,
        }

    return {
        "chains": rows,
        "total_cfgs": sum(int(rw["M"]) for rw in rows),  # type: ignore[arg-type]
        "mean_p3": mu_p3,
        "se_p3": se_p3,
        "hot_vs_cold": hc,
        "max_abs_z_drift_corr": max(abs(float(rw["z_drift_corr"])) for rw in rows),  # type: ignore[arg-type]
        "max_tau_int": max(float(rw["tau_int"]) for rw in rows),  # type: ignore[arg-type]
        "max_unit_err": max_unit_err,
    }


def jk_se(vals: Sequence[float]) -> float:
    K = len(vals)
    mu = sum(vals) / K
    ss = sum((v - mu) ** 2 for v in vals)
    return math.sqrt(((K - 1.0) / K) * ss)


def compute_probe_stats(chains: Sequence[Dict[str, object]], L: int, pname: str) -> Dict[str, object]:
    K = len(chains)
    half_L = L // 2
    mean_o_chain: List[float] = []
    prod_chain: List[List[float]] = []

    for ch in chains:
        mat: List[List[float]] = ch["probes"][pname]  # type: ignore[index]
        M = len(mat)
        sum_o = sum(sum(row) for row in mat)
        mean_o_chain.append(sum_o / (M * L))
        p_taus: List[float] = []
        for tau in range(half_L + 1):
            acc = 0.0
            for row in mat:
                for t in range(L):
                    acc += row[t] * row[(t + tau) % L]
            p_taus.append(acc / (M * L))
        prod_chain.append(p_taus)

    tot_o = sum(mean_o_chain)
    mean_o = tot_o / K
    C_full: List[float] = []
    SE_full: List[float] = []
    SNR_full: List[float] = []
    ret_full: List[float] = []
    jk_C: List[List[float]] = [[] for _ in range(K)]

    inv_km1 = 1.0 / (K - 1)
    for tau in range(half_L + 1):
        tot_p = sum(prod_chain[r][tau] for r in range(K))
        c_val = (tot_p / K) - (mean_o * mean_o)
        C_full.append(c_val)
        rep_vals: List[float] = []
        for j in range(K):
            mj = (tot_o - mean_o_chain[j]) * inv_km1
            pj = (tot_p - prod_chain[j][tau]) * inv_km1
            cj = pj - mj * mj
            jk_C[j].append(cj)
            rep_vals.append(cj)
        se = jk_se(rep_vals)
        SE_full.append(se)
        SNR_full.append(c_val / se if se > 0.0 else 0.0)
        ret_full.append(c_val / C_full[0] if C_full[0] > 0.0 else 0.0)

    tau_max = 0
    for tau in range(1, half_L + 1):
        if SNR_full[tau] >= 2.0:
            tau_max = tau
        else:
            break

    return {
        "probe": pname,
        "mean_o_chain": mean_o_chain,
        "prod_chain": prod_chain,
        "C": C_full,
        "SE": SE_full,
        "SNR": SNR_full,
        "ret": ret_full,
        "jk_C": jk_C,
        "tau_max": tau_max,
    }


def f_cosh(x: float) -> float:
    ax = abs(x)
    if ax > 50.0:
        return 0.5 * math.exp(50.0)
    return math.cosh(ax)


def solve_cosh_mass(ratio: float, tau: int, L: int) -> float:
    if ratio <= 1.0:
        return 0.0
    hL = 0.5 * L
    d1 = hL - tau
    d2 = hL - (tau + 1)
    lo, hi = 0.0, 8.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        r_mid = f_cosh(mid * d1) / f_cosh(mid * d2)
        if r_mid < ratio:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def cosh_fit_amp(m: float, fit_c: Sequence[float], fit_w: Sequence[float], t_min: int, t_max: int, L: int) -> float:
    hL = 0.5 * L
    num = 0.0
    den = 0.0
    for tau in range(t_min, t_max + 1):
        f = f_cosh(m * (hL - tau))
        w = fit_w[tau]
        num += w * fit_c[tau] * f
        den += w * f * f
    if den <= 0.0:
        return -1.0
    return num / den


def cosh_fit_chi2(m: float, fit_c: Sequence[float], fit_w: Sequence[float], t_min: int, t_max: int, L: int) -> float:
    amp = cosh_fit_amp(m, fit_c, fit_w, t_min, t_max, L)
    if amp < 0.0:
        return 1e9
    hL = 0.5 * L
    chi2 = 0.0
    for tau in range(t_min, t_max + 1):
        f = f_cosh(m * (hL - tau))
        res = fit_c[tau] - amp * f
        chi2 += fit_w[tau] * res * res
    return chi2


def fit_cosh_mass(fit_c: Sequence[float], fit_w: Sequence[float], t_min: int, t_max: int, L: int) -> Tuple[float, float]:
    best_m = 0.5
    best_chi = cosh_fit_chi2(0.5, fit_c, fit_w, t_min, t_max, L)
    for i in range(200):
        m = 0.02 + 0.02 * i
        c = cosh_fit_chi2(m, fit_c, fit_w, t_min, t_max, L)
        if c < best_chi:
            best_chi = c
            best_m = m
    lo = max(0.01, best_m - 0.03)
    hi = best_m + 0.03
    for _ in range(48):
        m1 = lo + 0.38196601125 * (hi - lo)
        m2 = lo + 0.61803398875 * (hi - lo)
        if cosh_fit_chi2(m1, fit_c, fit_w, t_min, t_max, L) < cosh_fit_chi2(m2, fit_c, fit_w, t_min, t_max, L):
            hi = m2
        else:
            lo = m1
    m_best = 0.5 * (lo + hi)
    amp_best = cosh_fit_amp(m_best, fit_c, fit_w, t_min, t_max, L)
    return m_best, amp_best


def check_pos_window(st_b: Dict[str, object], st_c: Dict[str, object], K: int, t_min: int, t_max: int) -> Tuple[bool, List[bool], List[bool]]:
    cb: List[float] = st_b["C"]  # type: ignore[assignment]
    cc: List[float] = st_c["C"]  # type: ignore[assignment]
    jkb: List[List[float]] = st_b["jk_C"]  # type: ignore[assignment]
    jkc: List[List[float]] = st_c["jk_C"]  # type: ignore[assignment]

    full_bad = False
    fail_b = [False] * K
    fail_c = [False] * K

    for tau in range(t_min, t_max + 1):
        if cb[tau] <= 0.0 or cc[tau] <= 0.0:
            full_bad = True
        for j in range(K):
            if jkb[j][tau] <= 0.0:
                fail_b[j] = True
            if jkc[j][tau] <= 0.0:
                fail_c[j] = True

    ok = (not full_bad) and (not any(fail_b)) and (not any(fail_c))
    return ok, fail_b, fail_c


def make_paired_summary(
    label: str,
    m_b: float,
    m_b_reps: Sequence[float],
    m_c: float,
    m_c_reps: Sequence[float],
    K: int,
) -> Dict[str, object]:
    diffs = [b - c for b, c in zip(m_b_reps, m_c_reps)]
    se_b = jk_se(m_b_reps)
    se_c = jk_se(m_c_reps)
    dm = m_b - m_c
    se_pair = jk_se(diffs)
    z_pair = dm / se_pair if se_pair > 0.0 else 0.0
    hw = t_crit_95(K) * se_pair
    ci_lo = dm - hw
    ci_hi = dm + hw
    return {
        "window": label,
        "status": "OK",
        "m_base": m_b,
        "se_b": se_b,
        "m_p5": m_c,
        "se_p": se_c,
        "delta_am": dm,
        "se_pair": se_pair,
        "z_pair": z_pair,
        "ci_lo": ci_lo,
        "ci_hi": ci_hi,
        "r0_dm": R0_OVER_A * dm,
        "r0_ci_lo": R0_OVER_A * ci_lo,
        "r0_ci_hi": R0_OVER_A * ci_hi,
    }


def eval_paired_step(st_b: Dict[str, object], st_c: Dict[str, object], K: int, L: int, tau: int) -> Dict[str, object]:
    label = f"step_{tau}->{tau + 1}"
    ok, fail_b, fail_c = check_pos_window(st_b, st_c, K, tau, tau + 1)
    if not ok:
        return {
            "window": label,
            "status": "NONPOSITIVE_REPLICATE",
            "unresolved": True,
            "failed_base": sum(1 for x in fail_b if x),
            "failed_p5": sum(1 for x in fail_c if x),
            "K": K,
        }
    cb: List[float] = st_b["C"]  # type: ignore[assignment]
    cc: List[float] = st_c["C"]  # type: ignore[assignment]
    jkb: List[List[float]] = st_b["jk_C"]  # type: ignore[assignment]
    jkc: List[List[float]] = st_c["jk_C"]  # type: ignore[assignment]

    m_b = solve_cosh_mass(cb[tau] / cb[tau + 1], tau, L)
    m_c = solve_cosh_mass(cc[tau] / cc[tau + 1], tau, L)
    m_b_reps = [solve_cosh_mass(jkb[j][tau] / jkb[j][tau + 1], tau, L) for j in range(K)]
    m_c_reps = [solve_cosh_mass(jkc[j][tau] / jkc[j][tau + 1], tau, L) for j in range(K)]
    return make_paired_summary(label, m_b, m_b_reps, m_c, m_c_reps, K)


def eval_paired_window(st_b: Dict[str, object], st_c: Dict[str, object], K: int, L: int, t_min: int, t_max: int) -> Dict[str, object]:
    label = f"fit_[{t_min}..{t_max}]"
    ok, fail_b, fail_c = check_pos_window(st_b, st_c, K, t_min, t_max)
    if not ok:
        return {
            "window": label,
            "status": "NONPOSITIVE_REPLICATE",
            "unresolved": True,
            "failed_base": sum(1 for x in fail_b if x),
            "failed_p5": sum(1 for x in fail_c if x),
            "K": K,
        }

    cb: List[float] = st_b["C"]  # type: ignore[assignment]
    eb: List[float] = st_b["SE"]  # type: ignore[assignment]
    jkb: List[List[float]] = st_b["jk_C"]  # type: ignore[assignment]

    cc: List[float] = st_c["C"]  # type: ignore[assignment]
    ec: List[float] = st_c["SE"]  # type: ignore[assignment]
    jkc: List[List[float]] = st_c["jk_C"]  # type: ignore[assignment]

    wb = [(1.0 / (s * s) if s > 0.0 else 1.0) for s in eb]
    wc = [(1.0 / (s * s) if s > 0.0 else 1.0) for s in ec]

    amp_fail = False
    m_b, a_b = fit_cosh_mass(cb, wb, t_min, t_max, L)
    if a_b <= 0.0:
        amp_fail = True
    m_b_reps: List[float] = []
    for j in range(K):
        mj, aj = fit_cosh_mass(jkb[j], wb, t_min, t_max, L)
        if aj <= 0.0:
            fail_b[j] = True
            amp_fail = True
        m_b_reps.append(mj)

    m_c, a_c = fit_cosh_mass(cc, wc, t_min, t_max, L)
    if a_c <= 0.0:
        amp_fail = True
    m_c_reps: List[float] = []
    for j in range(K):
        mj, aj = fit_cosh_mass(jkc[j], wc, t_min, t_max, L)
        if aj <= 0.0:
            fail_c[j] = True
            amp_fail = True
        m_c_reps.append(mj)

    if amp_fail:
        return {
            "window": label,
            "status": "NONPOSITIVE_REPLICATE",
            "unresolved": True,
            "failed_base": sum(1 for x in fail_b if x),
            "failed_p5": sum(1 for x in fail_c if x),
            "K": K,
        }

    return make_paired_summary(label, m_b, m_b_reps, m_c, m_c_reps, K)


def compute_indep_null(chains: Sequence[Dict[str, object]], L: int, pname: str, mean_o_chain: Sequence[float]) -> Dict[str, object]:
    K = len(chains)
    half_L = L // 2
    n_pairs = K * (K - 1) // 2
    n_sub = (K - 1) * (K - 2) // 2

    z_by_tau: List[float] = []
    for tau in range(half_L + 1):
        mat = [[0.0] * K for _ in range(K)]
        tot = 0.0
        for r1 in range(K):
            p1: List[List[float]] = chains[r1]["probes"][pname]  # type: ignore[index]
            for r2 in range(r1 + 1, K):
                p2: List[List[float]] = chains[r2]["probes"][pname]  # type: ignore[index]
                M = min(len(p1), len(p2))
                acc = 0.0
                for c in range(M):
                    row1 = p1[c]
                    row2 = p2[c]
                    for t in range(L):
                        acc += row1[t] * row2[(t + tau) % L]
                val = (acc / (M * L)) - mean_o_chain[r1] * mean_o_chain[r2]
                mat[r1][r2] = val
                mat[r2][r1] = val
                tot += val
        full = tot / n_pairs
        reps = [(tot - sum(mat[skip])) / n_sub for skip in range(K)]
        se = jk_se(reps)
        z = full / se if se > 0.0 else 0.0
        z_by_tau.append(z)

    return {
        "z_by_tau": z_by_tau,
        "max_abs_z": max(abs(z) for z in z_by_tau),
    }


def evaluate_test2(chains: Sequence[Dict[str, object]], L: int) -> Dict[str, object]:
    K = len(chains)
    therm = madras_sokal_audit(chains)
    probes = {p: compute_probe_stats(chains, L, p) for p in PROBES}
    indep = {p: compute_indep_null(chains, L, p, probes[p]["mean_o_chain"]) for p in PROBES}  # type: ignore[arg-type]

    early_b1 = [eval_paired_step(probes["B1"], probes["P5"], K, L, s) for s in range(4)]
    early_b1.append(eval_paired_window(probes["B1"], probes["P5"], K, L, 1, 3))
    early_b1.append(eval_paired_window(probes["B1"], probes["P5"], K, L, 1, 4))
    early_b1.append(eval_paired_window(probes["B1"], probes["P5"], K, L, 0, 4))

    early_b2 = [eval_paired_step(probes["B2"], probes["P5"], K, L, s) for s in range(4)]
    early_b2.append(eval_paired_window(probes["B2"], probes["P5"], K, L, 1, 3))
    early_b2.append(eval_paired_window(probes["B2"], probes["P5"], K, L, 1, 4))
    early_b2.append(eval_paired_window(probes["B2"], probes["P5"], K, L, 0, 4))

    long_b1 = [
        eval_paired_step(probes["B1"], probes["P5"], K, L, 4),
        eval_paired_window(probes["B1"], probes["P5"], K, L, 3, 5),
        eval_paired_window(probes["B1"], probes["P5"], K, L, 4, 6),
        eval_paired_window(probes["B1"], probes["P5"], K, L, 5, 7),
        eval_paired_window(probes["B1"], probes["P5"], K, L, 4, 8),
    ]
    long_b2 = [
        eval_paired_step(probes["B2"], probes["P5"], K, L, 4),
        eval_paired_window(probes["B2"], probes["P5"], K, L, 3, 5),
        eval_paired_window(probes["B2"], probes["P5"], K, L, 4, 6),
        eval_paired_window(probes["B2"], probes["P5"], K, L, 5, 7),
        eval_paired_window(probes["B2"], probes["P5"], K, L, 4, 8),
    ]

    fit13_b1 = next(rw for rw in early_b1 if rw["window"] == "fit_[1..3]")
    fit13_b2 = next(rw for rw in early_b2 if rw["window"] == "fit_[1..3]")

    hc = therm["hot_vs_cold"]
    pg_configs = (K == 26 and therm["total_cfgs"] == 26000)
    pg_unit = (float(therm["max_unit_err"]) <= 5e-5)  # type: ignore[arg-type]
    pg_hc = (hc is not None and float(hc["z"]) <= 3.0)  # type: ignore[index]
    pg_drift = (float(therm["max_abs_z_drift_corr"]) <= 4.0)  # type: ignore[arg-type]
    pg_indep = all(float(indep[p]["max_abs_z"]) <= 4.0 for p in PROBES)  # type: ignore[arg-type]
    pg_res = (
        all(int(probes[p]["tau_max"]) >= 3 for p in PROBES)  # type: ignore[arg-type]
        and fit13_b1["status"] == "OK"
        and fit13_b2["status"] == "OK"
    )
    all_pg = pg_configs and pg_unit and pg_hc and pg_drift and pg_indep and pg_res

    if not all_pg:
        verdict = "INCONCLUSIVE"
    else:
        lo1 = float(fit13_b1["r0_ci_lo"])  # type: ignore[arg-type]
        hi1 = float(fit13_b1["r0_ci_hi"])  # type: ignore[arg-type]
        lo2 = float(fit13_b2["r0_ci_lo"])  # type: ignore[arg-type]
        hi2 = float(fit13_b2["r0_ci_hi"])  # type: ignore[arg-type]
        if lo1 > 0.0 and lo2 > 0.0:
            verdict = "WIN"
        elif (hi1 < 0.0 or hi2 < 0.0) or (lo1 <= 0.0 and hi1 < 0.25 and lo2 <= 0.0 and hi2 < 0.25):
            verdict = "LOSS"
        else:
            verdict = "INCONCLUSIVE"

    return {
        "L": L,
        "K": K,
        "therm": therm,
        "probes": probes,
        "indep": indep,
        "early_b1": early_b1,
        "early_b2": early_b2,
        "long_b1": long_b1,
        "long_b2": long_b2,
        "pre_gates": {
            "configs": pg_configs,
            "unit_err": pg_unit,
            "hot_cold": pg_hc,
            "drift_corr": pg_drift,
            "indep_null": pg_indep,
            "early_res": pg_res,
            "all_pass": all_pg,
        },
        "verdict": verdict,
    }


def parse_analyzer_output(text: str) -> Dict[str, object]:
    lines = text.splitlines()
    out: Dict[str, object] = {}

    m_ens = re.search(r"ENSEMBLE L=(\d+) K_chains=(\d+) total_cfgs=(\d+) P3_spatial=([0-9eE.+\-]+) \+/- ([0-9eE.+\-]+)", text)
    if m_ens:
        out["L"] = int(m_ens.group(1))
        out["K"] = int(m_ens.group(2))
        out["total_cfgs"] = int(m_ens.group(3))
        out["mean_p3"] = float(m_ens.group(4))
        out["se_p3"] = float(m_ens.group(5))

    m_hc = re.search(r"HOT_VS_COLD P3_hot=([0-9eE.+\-]+) P3_cold=([0-9eE.+\-]+) z=([0-9eE.+\-]+)", text)
    if m_hc:
        out["hc_z"] = float(m_hc.group(3))

    m_ms = re.search(r"MADRAS_SOKAL_DRIFT max_abs_z_drift_corr=([0-9eE.+\-]+) max_tau_int=([0-9eE.+\-]+)", text)
    if m_ms:
        out["max_abs_z_drift_corr"] = float(m_ms.group(1))
        out["max_tau_int"] = float(m_ms.group(2))

    m_hm = re.search(r"RESOLVED_TAU_MAX B1=(\d+) B2=(\d+) P5=(\d+)", text)
    if m_hm:
        out["tau_max"] = {"B1": int(m_hm.group(1)), "B2": int(m_hm.group(2)), "P5": int(m_hm.group(3))}

    m_ind = re.search(r"INDEP_NULL_SUMMARY B1_max_z=([0-9eE.+\-]+) B2_max_z=([0-9eE.+\-]+) P5_max_z=([0-9eE.+\-]+)", text)
    if m_ind:
        out["indep_max"] = {"B1": float(m_ind.group(1)), "B2": float(m_ind.group(2)), "P5": float(m_ind.group(3))}

    m_pg = re.search(r"PREGATE_STATUS=(PASS|FAIL)", text)
    if m_pg:
        out["pregate_status"] = m_pg.group(1)

    m_vd = re.search(r"TEST2_VERDICT=(WIN|LOSS|INCONCLUSIVE)", text)
    if m_vd:
        out["verdict"] = m_vd.group(1)

    def parse_sig_block() -> Dict[int, Dict[str, float]]:
        i0 = next(i for i, ln in enumerate(lines) if ln.startswith("tau\tC_B1\tSNR_B1"))
        res: Dict[int, Dict[str, float]] = {}
        for ln in lines[i0 + 1 :]:
            if ln.startswith("RESOLVED_TAU_MAX"):
                break
            cols = ln.split("\t")
            tau = int(cols[0])
            res[tau] = {
                "C_B1": float(cols[1]),
                "SNR_B1": float(cols[2]),
                "C_B2": float(cols[4]),
                "SNR_B2": float(cols[5]),
                "C_P5": float(cols[7]),
                "SNR_P5": float(cols[8]),
            }
        return res

    def parse_pair_section(start_prefix: str, stop_prefixes: Tuple[str, ...]) -> Dict[str, Dict[str, object]]:
        i0 = next(i for i, ln in enumerate(lines) if ln.startswith(start_prefix))
        i_hdr = next(i for i in range(i0 + 1, len(lines)) if lines[i].startswith("window\ta*m_base"))
        rows: Dict[str, Dict[str, object]] = {}
        for ln in lines[i_hdr + 1 :]:
            if not ln.strip() or any(ln.startswith(sp) for sp in stop_prefixes):
                break
            cols = ln.split("\t")
            win = cols[0]
            if cols[1] == "NONPOSITIVE_REPLICATE":
                fb = cols[3].split("=", 1)[1].split("/")[0]
                fp = cols[4].split("=", 1)[1].split("/")[0]
                rows[win] = {
                    "status": "NONPOSITIVE_REPLICATE",
                    "unresolved": (cols[2] == "UNRESOLVED"),
                    "failed_base": int(fb),
                    "failed_p5": int(fp),
                }
            else:
                rows[win] = {
                    "status": "OK",
                    "m_base": float(cols[1]),
                    "se_b": float(cols[2]),
                    "m_p5": float(cols[3]),
                    "se_p": float(cols[4]),
                    "delta_am": float(cols[5]),
                    "se_pair": float(cols[6]),
                    "z_pair": float(cols[7]),
                    "ci_lo": float(cols[8]),
                    "ci_hi": float(cols[9]),
                    "r0_dm": float(cols[10]),
                    "r0_ci_lo": float(cols[11]),
                    "r0_ci_hi": float(cols[12]),
                }
        return rows

    out["sig"] = parse_sig_block()
    out["early_b1"] = parse_pair_section("--- [2A]", ("--- [2B]",))
    out["early_b2"] = parse_pair_section("--- [2B]", ("--- [3]",))
    out["long_b1"] = parse_pair_section("--- [6A]", ("--- [6B]",))
    out["long_b2"] = parse_pair_section("--- [6B]", ("=== ",))
    return out


def verify_against_analyzer(oracle: Dict[str, object], analyzer_stdout: str) -> None:
    om = parse_analyzer_output(analyzer_stdout)
    therm = oracle["therm"]
    probes = oracle["probes"]
    indep = oracle["indep"]

    assert om["L"] == oracle["L"], f"L mismatch: {om['L']} vs {oracle['L']}"
    assert om["K"] == oracle["K"], f"K mismatch: {om['K']} vs {oracle['K']}"
    assert om["total_cfgs"] == therm["total_cfgs"], "total_cfgs mismatch"  # type: ignore[index]
    assert abs(float(om["mean_p3"]) - float(therm["mean_p3"])) <= 2e-5  # type: ignore[arg-type,index]
    assert abs(float(om["max_abs_z_drift_corr"]) - float(therm["max_abs_z_drift_corr"])) <= 5e-4  # type: ignore[arg-type,index]
    if therm["hot_vs_cold"] is not None:  # type: ignore[index]
        assert abs(float(om["hc_z"]) - float(therm["hot_vs_cold"]["z"])) <= 5e-4  # type: ignore[arg-type,index]

    for p in PROBES:
        assert om["tau_max"][p] == probes[p]["tau_max"], f"{p} tau_max mismatch"  # type: ignore[index]
        assert abs(float(om["indep_max"][p]) - float(indep[p]["max_abs_z"])) <= 5e-4  # type: ignore[arg-type,index]

    sig_om = om["sig"]  # type: ignore[assignment]
    for tau, row in sig_om.items():  # type: ignore[attr-defined]
        for p in PROBES:
            assert abs(row[f"C_{p}"] - probes[p]["C"][tau]) <= 2e-5, f"C_{p}({tau}) mismatch"  # type: ignore[index]

    def check_pair_rows(om_rows: Dict[str, Dict[str, object]], py_list: List[Dict[str, object]], tag: str) -> None:
        for py_r in py_list:
            win = str(py_r["window"])
            assert win in om_rows, f"Missing {tag} {win} in analyzer output"
            om_r = om_rows[win]
            assert om_r["status"] == py_r["status"], f"{tag} {win} status mismatch: {om_r['status']} vs {py_r['status']}"
            if py_r["status"] != "OK":
                assert om_r.get("unresolved") is True
                assert om_r["failed_base"] == py_r["failed_base"], f"{tag} {win} failed_base mismatch"
                assert om_r["failed_p5"] == py_r["failed_p5"], f"{tag} {win} failed_p5 mismatch"
            else:
                for col, tol in (
                    ("m_base", 3e-5),
                    ("se_b", 3e-5),
                    ("m_p5", 3e-5),
                    ("se_p", 3e-5),
                    ("delta_am", 3e-5),
                    ("se_pair", 3e-5),
                    ("ci_lo", 3e-5),
                    ("ci_hi", 3e-5),
                    ("r0_dm", 3e-4),
                    ("r0_ci_lo", 3e-4),
                    ("r0_ci_hi", 3e-4),
                    ("z_pair", 6e-4),
                ):
                    diff = abs(float(om_r[col]) - float(py_r[col]))  # type: ignore[arg-type]
                    assert diff <= tol, f"{tag} {win} {col} drift={diff:.6g} > {tol} ({om_r[col]} vs {py_r[col]})"

    check_pair_rows(om["early_b1"], oracle["early_b1"], "early_b1")  # type: ignore[arg-type]
    check_pair_rows(om["early_b2"], oracle["early_b2"], "early_b2")  # type: ignore[arg-type]
    check_pair_rows(om["long_b1"], oracle["long_b1"], "long_b1")  # type: ignore[arg-type]
    check_pair_rows(om["long_b2"], oracle["long_b2"], "long_b2")  # type: ignore[arg-type]

    exp_pg = "PASS" if oracle["pre_gates"]["all_pass"] else "FAIL"  # type: ignore[index]
    assert om.get("pregate_status") == exp_pg, f"PREGATE_STATUS mismatch: {om.get('pregate_status')} vs {exp_pg}"
    assert om.get("verdict") == oracle["verdict"], f"TEST2_VERDICT mismatch: {om.get('verdict')} vs {oracle['verdict']}"


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Independent pure-Python oracle for Test 2 Path 1.")
    ap.add_argument("--chains-dir", type=Path, default=None, help="Directory containing chain_{0..K-1}.txt")
    ap.add_argument("--chains", nargs="*", type=Path, default=None, help="Explicit chain file paths")
    ap.add_argument("--L", type=int, default=16, help="Lattice size L (default: 16)")
    ap.add_argument("--K", type=int, default=26, help="Number of chains K (default: 26)")
    ap.add_argument("--analyze-bin", type=Path, default=None, help="Path to compiled su3_path1_analyze binary")
    ap.add_argument("--analyze-out", type=Path, default=None, help="Saved stdout from su3_path1_analyze")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional JSON summary output path")
    args = ap.parse_args(argv)

    if args.chains:
        chain_paths = list(args.chains)
    else:
        cdir = args.chains_dir or (Path(__file__).resolve().parent.parent / "experiments" / "su3_4d_b600_L16_path1_26k" / "test2" / "raw_logs")
        chain_paths = natural_chain_paths(cdir, args.K)

    chains = [load_chain(p, args.L) for p in chain_paths]
    oracle = evaluate_test2(chains, args.L)

    analyzer_text: Optional[str] = None
    if args.analyze_out is not None:
        analyzer_text = args.analyze_out.read_text(encoding="utf-8")
    elif args.analyze_bin is not None:
        cmd = [str(args.analyze_bin), str(args.L), str(len(chain_paths)), *[str(p) for p in chain_paths]]
        res = subprocess.run(cmd, capture_output=True, text=True, check=True)
        analyzer_text = res.stdout

    if analyzer_text is not None:
        verify_against_analyzer(oracle, analyzer_text)

    if args.json_out is not None:
        args.json_out.write_text(json.dumps(oracle, indent=2), encoding="utf-8")

    therm = oracle["therm"]
    pg = oracle["pre_gates"]
    print(
        f"ORACLE_OK L={oracle['L']} K={oracle['K']} total_cfgs={therm['total_cfgs']} "
        f"P3={therm['mean_p3']:.6f}+/-{therm['se_p3']:.6f} "
        f"max|z_drift_corr|={therm['max_abs_z_drift_corr']:.4f} "
        f"PREGATE_STATUS={'PASS' if pg['all_pass'] else 'FAIL'} "
        f"TEST2_VERDICT={oracle['verdict']}"
        + (" PARITY=EXACT" if analyzer_text is not None else "")
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
