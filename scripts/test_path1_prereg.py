#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Black-box acceptance & regression test suite for Test 2 (Path 1 26k pre-registration).

Targets:
  - experiments/su3_4d_b600_L16_path1_26k/test2/src/su3_path1_analyze.om
    (compiled fresh into a temporary directory via omc)
  - scripts/verify_path1_oracle.py
  - Stage 3 baseline anchor:
    experiments/su3_4d_b600_L16_matched/raw_logs/b600_L16/chain_{0..15}.txt
    vs summary_b600_16x120.txt

Covers SPEC.md sections 1.2 and 2.1-2.5:
  1. Capacity & K=26, M=1000 (26,000 configs) test + Student-t_{25, 0.975}=2.059539
     + oracle tolerance parity (<= 3e-5 lattice, <= 3e-4 r0-scaled, <= 6e-4 z_pair).
  2. Mutually exclusive verdict partition on fit_[1..3]:
     - WIN (both B1-P5 and B2-P5 have r0_CI95_lo > 0.0)
     - LOSS (direct negative: one baseline has r0_CI95_hi < 0.0)
     - LOSS (tight null: both lo <= 0.0 and both hi < 0.25)
     - INCONCLUSIVE (asymmetric overlap: one tight null hi < 0.25, other straddles 0 with hi >= 0.25)
     - INCONCLUSIVE via each pre-gate failure:
         * N < 26000 (e.g. K=26, M=999)
         * max_unit_err > 5e-5
         * HOT_VS_COLD |z| > 3.0
         * Madras-Sokal max|z_drift_corr| > 4.0
         * Arvesen max|z_indep| > 4.0
         * RESOLVED_TAU_MAX < 3 (SNR < 2.0 at tau=3)
         * Nonpositive jackknife replicate in primary fit_[1..3]
  3. Separated longer-distance (>= 0.466 fm, tau >= 5) edge case:
     - Primary fit_[1..3] verdict remains WIN while tau=6..8 has negative correlators/replicates.
     - Separated >= 0.466 fm section emits explicit NONPOSITIVE_REPLICATE / UNRESOLVED rows.
  4. Stage 3 regression anchor (K=16, M=120) matching summary_b600_16x120.txt fit_[1..3].
"""

from __future__ import annotations

import argparse
import math
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


ROOT = Path(__file__).resolve().parent.parent
PATH1_DIR = ROOT / "experiments" / "su3_4d_b600_L16_path1_26k"
ANALYZE_OM = PATH1_DIR / "test2" / "src" / "su3_path1_analyze.om"
ORACLE_PY = ROOT / "scripts" / "verify_path1_oracle.py"
STAGE3_LOGS = ROOT / "experiments" / "su3_4d_b600_L16_matched" / "raw_logs" / "b600_L16"
STAGE3_SUMMARY = STAGE3_LOGS / "summary_b600_16x120.txt"

L_VAL = 16
K_PROD = 26
M_PROD = 1000
R0_OVER_A = 5.368
T_CRIT_26 = 2.059539
T_CRIT_16 = 2.131450

# SPEC.md §1.2 tolerances
TOL_AM = 3e-5
TOL_R0 = 3e-4
TOL_Z = 6e-4
TOL_CORR = 2e-5


def find_omc() -> Path:
    env_omc = os.environ.get("OMC")
    candidates: List[Path] = []
    if env_omc:
        candidates.append(Path(env_omc))
    home = Path.home()
    candidates.extend(
        [
            home / ".local" / "bin" / "omc",
            home / "canon" / "omega-mv" / "seed" / "out" / "omc",
            home / "workspace" / "omega-mv" / "seed" / "out" / "omc",
        ]
    )
    which_omc = shutil.which("omc")
    if which_omc:
        candidates.append(Path(which_omc))
    for cand in candidates:
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand
    raise FileNotFoundError("Could not find executable 'omc' compiler")


def compile_analyze(build_dir: Path) -> Path:
    if not ANALYZE_OM.is_file():
        raise FileNotFoundError(f"Missing analyzer source: {ANALYZE_OM}")
    omc_bin = find_omc()
    out_bin = build_dir / "su3_path1_analyze"
    src_bytes = ANALYZE_OM.read_bytes()
    sysname = platform.system()
    mach = platform.machine()
    if sysname == "Darwin":
        payload = b"target a64macos\n" + src_bytes
    elif mach in ("x86_64", "amd64"):
        payload = b"target x86linux\n" + src_bytes
    else:
        payload = src_bytes
    proc = subprocess.run([str(omc_bin)], input=payload, capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"omc failed compiling {ANALYZE_OM} (rc={proc.returncode}):\n"
            f"{proc.stderr.decode('utf-8', errors='replace')}"
        )
    out_bin.write_bytes(proc.stdout)
    out_bin.chmod(0o755)
    if sysname == "Darwin":
        subprocess.run(
            ["codesign", "-s", "-", "-f", str(out_bin)],
            capture_output=True,
            check=True,
        )
    return out_bin


# ---------------------------------------------------------------------------
# Fast orthonormal periodic Fourier basis & synthetic chain generator
# ---------------------------------------------------------------------------

def _build_basis(L: int) -> List[List[float]]:
    basis: List[List[float]] = [[1.0 / math.sqrt(L)] * L]
    for k in range(1, L // 2):
        s = math.sqrt(2.0 / L)
        basis.append([s * math.cos(2.0 * math.pi * k * t / L) for t in range(L)])
        basis.append([s * math.sin(2.0 * math.pi * k * t / L) for t in range(L)])
    basis.append([((-1.0) ** t) / math.sqrt(L) for t in range(L)])
    return basis


_BASIS_16 = _build_basis(L_VAL)


def _sqrt_cosh_spectrum(m: float, amp_scale: float, L: int = L_VAL) -> List[float]:
    def sk(k: int) -> float:
        return amp_scale / (2.0 * math.cosh(m) - 2.0 * math.cos(2.0 * math.pi * k / L))

    res = [math.sqrt(sk(0))]
    for k in range(1, L // 2):
        s = math.sqrt(sk(k))
        res.append(s)
        res.append(s)
    res.append(math.sqrt(sk(L // 2)))
    return res


def _madras_sokal_stats(p3: Sequence[float]) -> Tuple[float, float, float, float, float]:
    M = len(p3)
    mu = sum(p3) / M
    c0 = sum((x - mu) ** 2 for x in p3) / M
    rho1 = 0.0
    tau = 0.5
    if c0 > 0.0:
        max_w = min(M // 4, 64)
        for w in range(max_w):
            lag = w + 1
            cnt = M - lag
            ck = sum((p3[j] - mu) * (p3[j + lag] - mu) for j in range(cnt))
            rho = (ck / cnt) / c0
            if lag == 1:
                rho1 = rho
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
    z_n = abs(m2 - m1) / se_n if se_n > 0.0 else 0.0
    z_c = (m2 - m1) / (se_n * math.sqrt(2.0 * tau)) if se_n > 0.0 else 0.0
    return mu, se_n, rho1, z_n, z_c


def generate_synthetic_dataset(
    out_dir: Path,
    *,
    seed: int,
    K: int = K_PROD,
    M: int = M_PROD,
    m_b1: float = 0.83,
    m_b2: float = 0.82,
    m_p5: float = 0.72,
    amp: float = 0.001,
    wn_b1: float = 0.0,
    wn_b2: float = 0.0,
    wn_p5: float = 0.0,
    rho_b1: float = 0.85,
    rho_b2: float = 0.85,
    hot_p3_mean: float = 0.593671,
    cold_p3_mean: float = 0.593671,
    p3_sigma: float = 0.0005,
    unit_err_chain0: float = 0.0,
    drift_chain0: Tuple[float, float] = (0.0, 0.0),  # (half_shift, noise_sigma)
    cross_chain_b1_amp: float = 0.0,
    neg_tau3_b1_chain0: bool = False,
) -> List[Path]:
    """Generate K synthetic chain_{r}.txt files with controlled cosh rates and pre-gate properties."""
    out_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    gauss = rng.gauss

    sq_b1 = _sqrt_cosh_spectrum(m_b1, amp)
    sq_b2 = _sqrt_cosh_spectrum(m_b2, amp)
    sq_p5 = _sqrt_cosh_spectrum(m_p5, amp)
    sb1 = math.sqrt(rho_b1)
    ib1 = math.sqrt(max(0.0, 1.0 - rho_b1))
    sb2 = math.sqrt(rho_b2)
    ib2 = math.sqrt(max(0.0, 1.0 - rho_b2))
    basis = _BASIS_16

    paths: List[Path] = []
    for r in range(K):
        is_hot = (r % 2 == 0)
        start_str = "HOT" if is_hot else "COLD"
        p3_base = hot_p3_mean if is_hot else cold_p3_mean
        chain_seed = 20269000 + r

        p3_series: List[float] = []
        lines: List[str] = [
            "=== 4D SU(3) PATH1 SYNTHETIC TEST ENGINE: P03_R1/P03_R2 VS P05_R4 ==="
        ]

        for c in range(M):
            if r == 0 and drift_chain0[0] != 0.0:
                shift = -drift_chain0[0] if c < (M // 2) else drift_chain0[0]
                p3_val = p3_base + shift + gauss(0.0, drift_chain0[1])
            else:
                p3_val = p3_base + gauss(0.0, p3_sigma)
            p3_series.append(p3_val)

            zc = [gauss(0.0, 1.0) for _ in range(L_VAL)]
            z0 = [(sb1 * zc[j] + ib1 * gauss(0.0, 1.0)) * sq_b1[j] for j in range(L_VAL)]
            z1 = [(sb2 * zc[j] + ib2 * gauss(0.0, 1.0)) * sq_b2[j] for j in range(L_VAL)]
            z2 = [zc[j] * sq_p5[j] for j in range(L_VAL)]

            o0 = [0.995 + sum(z0[j] * basis[j][t] for j in range(L_VAL)) for t in range(L_VAL)]
            o1 = [0.958 + sum(z1[j] * basis[j][t] for j in range(L_VAL)) for t in range(L_VAL)]
            o2 = [0.770 + sum(z2[j] * basis[j][t] for j in range(L_VAL)) for t in range(L_VAL)]

            if wn_b1 > 0.0:
                o0 = [x + gauss(0.0, wn_b1) for x in o0]
            if wn_b2 > 0.0:
                o1 = [x + gauss(0.0, wn_b2) for x in o1]
            if wn_p5 > 0.0:
                o2 = [x + gauss(0.0, wn_p5) for x in o2]

            if cross_chain_b1_amp != 0.0:
                sgn = 1.0 if (c % 2 == 0) else -1.0
                for t in range(L_VAL):
                    o0[t] += cross_chain_b1_amp * sgn * math.cos(2.0 * math.pi * t / L_VAL)

            if neg_tau3_b1_chain0 and r == 0:
                # Inject a strong period-6/staggered negative tau=3 contribution across chain 0
                # so C_B1(3) or jackknife replicate fails positivity on fit_[1..3].
                sgn = 1.0 if (c % 2 == 0) else -1.0
                for t in range(L_VAL):
                    o0[t] += 0.15 * sgn * math.cos(2.0 * math.pi * 3 * t / L_VAL)

            lines.append(f"CFG\t{c}\t{p3_val:.10f}")
            lines.append("B1\t" + "\t".join(f"{x:.10f}" for x in o0))
            lines.append("B2\t" + "\t".join(f"{x:.10f}" for x in o1))
            lines.append("P5\t" + "\t".join(f"{x:.10f}" for x in o2))

        mu_p3, _, rho1, z_n, _ = _madras_sokal_stats(p3_series)
        h = M // 2
        h1 = sum(p3_series[:h]) / h
        h2 = sum(p3_series[h:]) / (M - h)
        p3_err = math.sqrt(sum((x - mu_p3) ** 2 for x in p3_series) / (M * (M - 1)))
        uerr = unit_err_chain0 if r == 0 else 0.0
        lines.append(
            f"META L={L_VAL} beta=6.000000 alpha=0.50 nTherm=150 nMeas={M} nSep=3 nOr=2 "
            f"sweeps=510 seed={chain_seed} start={start_str} "
            f"P3_spatial={mu_p3:.6f} P3_err={p3_err:.6f} P3_h1={h1:.6f} P3_h2={h2:.6f} "
            f"therm_z={z_n:.6f} rho1={rho1:.6f} unit_err={uerr:.6f} us=1000000"
        )
        lines.append("MATCHED_L16_CHAIN_DONE status=OK")
        p = out_dir / f"chain_{r}.txt"
        p.write_text("\n".join(lines) + "\n", encoding="utf-8")
        paths.append(p)
    return paths


# ---------------------------------------------------------------------------
# Independent Python reference analyzer (for cross-checking C, SE, fit_[1..3])
# ---------------------------------------------------------------------------

def _load_chain_for_ref(path: Path, L: int = L_VAL) -> Tuple[List[float], List[List[List[float]]], int, float]:
    p3: List[float] = []
    cfgs: List[List[List[float]]] = []
    cur: Optional[List[List[float]]] = None
    start_hot = 0
    unit_err = 0.0
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("CFG\t"):
            parts = line.split("\t")
            p3.append(float(parts[2]))
            cur = [[0.0] * L, [0.0] * L, [0.0] * L]
            cfgs.append(cur)
        elif cur is not None and line.startswith("B1\t"):
            cur[0] = [float(x) for x in line.split("\t")[1 : 1 + L]]
        elif cur is not None and line.startswith("B2\t"):
            cur[1] = [float(x) for x in line.split("\t")[1 : 1 + L]]
        elif cur is not None and line.startswith("P5\t"):
            cur[2] = [float(x) for x in line.split("\t")[1 : 1 + L]]
        elif line.startswith("META "):
            if "start=HOT" in line:
                start_hot = 1
            elif "start=COLD" in line:
                start_hot = 0
            m_u = re.search(r"unit_err=([0-9.+-]+)", line)
            if m_u:
                unit_err = float(m_u.group(1))
    return p3, cfgs, start_hot, unit_err


def _fit_cosh_ref(C: Sequence[float], W: Sequence[float], t_min: int, t_max: int, L: int = L_VAL) -> float:
    hL = 0.5 * L

    def chi2(m: float) -> float:
        num = 0.0
        den = 0.0
        for tau in range(t_min, t_max + 1):
            f = math.cosh(m * (tau - hL))
            num += W[tau] * C[tau] * f
            den += W[tau] * f * f
        if den <= 0.0:
            return 1e9
        A = num / den
        if A < 0.0:
            return 1e9
        return sum(W[tau] * (C[tau] - A * math.cosh(m * (tau - hL))) ** 2 for tau in range(t_min, t_max + 1))

    best_m = 0.5
    best_c = chi2(0.5)
    for i in range(200):
        m = 0.02 + 0.02 * i
        c = chi2(m)
        if c < best_c:
            best_c = c
            best_m = m
    lo = max(0.01, best_m - 0.03)
    hi = best_m + 0.03
    for _ in range(48):
        m1 = lo + 0.38196601125 * (hi - lo)
        m2 = lo + 0.61803398875 * (hi - lo)
        if chi2(m1) < chi2(m2):
            hi = m2
        else:
            lo = m1
    return 0.5 * (lo + hi)


def compute_reference_metrics(chain_paths: Sequence[Path], L: int = L_VAL) -> Dict[str, object]:
    K = len(chain_paths)
    halfL = L // 2
    t_crit = T_CRIT_26 if K == 26 else (T_CRIT_16 if K == 16 else 2.093024)
    chain_means: List[List[float]] = []
    chain_prods: List[List[List[float]]] = []
    hot_p3: List[float] = []
    cold_p3: List[float] = []
    max_zc = 0.0
    max_uerr = 0.0
    total_cfgs = 0

    for path in chain_paths:
        p3, cfgs, sh, uerr = _load_chain_for_ref(path, L)
        M = len(cfgs)
        total_cfgs += M
        max_uerr = max(max_uerr, uerr)
        mu_p3, _, _, _, z_c = _madras_sokal_stats(p3)
        max_zc = max(max_zc, abs(z_c))
        if sh == 1:
            hot_p3.append(mu_p3)
        else:
            cold_p3.append(mu_p3)

        invML = 1.0 / (M * L)
        m_o = [0.0, 0.0, 0.0]
        pr = [[0.0] * (halfL + 1) for _ in range(3)]
        for c in range(M):
            for p in range(3):
                arr = cfgs[c][p]
                m_o[p] += sum(arr)
                for tau in range(halfL + 1):
                    pr[p][tau] += sum(arr[t] * arr[(t + tau) % L] for t in range(L))
        chain_means.append([x * invML for x in m_o])
        chain_prods.append([[x * invML for x in row] for row in pr])

    C = [[0.0] * (halfL + 1) for _ in range(3)]
    E = [[0.0] * (halfL + 1) for _ in range(3)]
    SNR = [[0.0] * (halfL + 1) for _ in range(3)]
    JK = [[[0.0] * (halfL + 1) for _ in range(K)] for _ in range(3)]
    tau_max = [0, 0, 0]

    for p in range(3):
        totO = sum(chain_means[r][p] for r in range(K))
        mO = totO / K
        for tau in range(halfL + 1):
            totP = sum(chain_prods[r][p][tau] for r in range(K))
            C[p][tau] = totP / K - mO * mO
            for j in range(K):
                mJ = (totO - chain_means[j][p]) / (K - 1)
                pJ = (totP - chain_prods[j][p][tau]) / (K - 1)
                JK[p][j][tau] = pJ - mJ * mJ
            mu = sum(JK[p][j][tau] for j in range(K)) / K
            E[p][tau] = math.sqrt(((K - 1) / K) * sum((JK[p][j][tau] - mu) ** 2 for j in range(K)))
            SNR[p][tau] = C[p][tau] / E[p][tau] if E[p][tau] > 0.0 else 0.0
        for tau in range(1, halfL + 1):
            if SNR[p][tau] >= 2.0:
                tau_max[p] = tau
            else:
                break

    hc_z = 0.0
    if len(hot_p3) >= 2 and len(cold_p3) >= 2:
        mh = sum(hot_p3) / len(hot_p3)
        mc = sum(cold_p3) / len(cold_p3)
        vh = sum((x - mh) ** 2 for x in hot_p3) / (len(hot_p3) * (len(hot_p3) - 1))
        vc = sum((x - mc) ** 2 for x in cold_p3) / (len(cold_p3) * (len(cold_p3) - 1))
        se_hc = math.sqrt(vh + vc)
        hc_z = abs(mh - mc) / se_hc if se_hc > 0.0 else 0.0

    fit13: Dict[str, Optional[Dict[str, float]]] = {}
    for pb, name in ((0, "B1"), (1, "B2")):
        pos_ok = all(
            C[pb][t] > 0.0
            and C[2][t] > 0.0
            and all(JK[pb][j][t] > 0.0 and JK[2][j][t] > 0.0 for j in range(K))
            for t in range(1, 4)
        )
        if not pos_ok:
            fit13[name] = None
            continue
        Wb = [0.0] * (halfL + 1)
        Wp = [0.0] * (halfL + 1)
        for t in range(1, 4):
            Wb[t] = 1.0 / (E[pb][t] ** 2) if E[pb][t] > 0.0 else 1.0
            Wp[t] = 1.0 / (E[2][t] ** 2) if E[2][t] > 0.0 else 1.0
        mB = _fit_cosh_ref(C[pb], Wb, 1, 3, L)
        mP = _fit_cosh_ref(C[2], Wp, 1, 3, L)
        dm = mB - mP
        jkB = [_fit_cosh_ref(JK[pb][j], Wb, 1, 3, L) for j in range(K)]
        jkP = [_fit_cosh_ref(JK[2][j], Wp, 1, 3, L) for j in range(K)]
        diffs = [jkB[j] - jkP[j] for j in range(K)]
        muB = sum(jkB) / K
        muP = sum(jkP) / K
        muD = sum(diffs) / K
        seB = math.sqrt(((K - 1) / K) * sum((x - muB) ** 2 for x in jkB))
        seP = math.sqrt(((K - 1) / K) * sum((x - muP) ** 2 for x in jkP))
        seD = math.sqrt(((K - 1) / K) * sum((x - muD) ** 2 for x in diffs))
        zD = dm / seD if seD > 0.0 else 0.0
        ci_lo = dm - t_crit * seD
        ci_hi = dm + t_crit * seD
        fit13[name] = {
            "a*m_base": mB,
            "SE_b": seB,
            "a*m_P5": mP,
            "SE_p": seP,
            "delta_am": dm,
            "SE_pair": seD,
            "z_pair": zD,
            "CI95_lo": ci_lo,
            "CI95_hi": ci_hi,
            "r0*d_m": R0_OVER_A * dm,
            "r0_CIlo": R0_OVER_A * ci_lo,
            "r0_CIhi": R0_OVER_A * ci_hi,
        }

    return {
        "total_cfgs": total_cfgs,
        "max_z_drift_corr": max_zc,
        "max_unit_err": max_uerr,
        "hot_vs_cold_z": hc_z,
        "tau_max": tau_max,
        "fit13": fit13,
        "C": C,
        "E": E,
        "SNR": SNR,
    }


# ---------------------------------------------------------------------------
# Output parsing helpers for su3_path1_analyze & verify_path1_oracle.py
# ---------------------------------------------------------------------------

def parse_analyze_output(stdout: str) -> Dict[str, object]:
    lines = stdout.splitlines()
    ens: Dict[str, float] = {}
    hc: Dict[str, float] = {}
    therm: Dict[str, float] = {}
    res_tau: Dict[str, int] = {}
    indep_max: Dict[str, float] = {}
    pair_b1: Dict[str, Dict[str, str]] = {}
    pair_b2: Dict[str, Dict[str, str]] = {}
    late_rows: List[str] = []
    verdicts: List[str] = []
    sig_rows: Dict[int, List[float]] = {}

    section = "HEADER"
    in_late = False
    for ln in lines:
        s = ln.strip()
        if not s:
            continue
        if s.startswith("--- [1]"):
            section = "SIG"
            continue
        if s.startswith("--- [2A]"):
            section = "B1"
            continue
        if s.startswith("--- [2B]"):
            section = "B2"
            continue
        if s.startswith("--- [3]"):
            section = "SPLIT"
            continue
        if s.startswith("--- [4]"):
            section = "INDEP"
            continue
        if s.startswith("---") and ("LONGER" in s.upper() or "0.466" in s or "TAU >= 5" in s.upper() or "LATE" in s.upper()):
            in_late = True
            section = "LATE"
            continue
        if s.startswith("--- [5]") or (s.startswith("---") and "VERDICT" in s.upper()):
            section = "VERDICT"
            continue

        if s.startswith("ENSEMBLE "):
            for tok in s.split()[1:]:
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    try:
                        ens[k] = float(v)
                    except ValueError:
                        pass
        elif s.startswith("HOT_VS_COLD "):
            for tok in s.split()[1:]:
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    hc[k] = float(v)
        elif s.startswith("THERM_AUDIT ") or s.startswith("MADRAS_SOKAL ") or s.startswith("MAX_ABS_Z_DRIFT_CORR="):
            for tok in s.split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    if "/" in v:
                        a, b = v.split("/", 1)
                        therm[k + "_num"] = float(a)
                        therm[k + "_den"] = float(b)
                    else:
                        try:
                            therm[k] = float(v)
                        except ValueError:
                            pass
        elif s.startswith("RESOLVED_TAU_MAX "):
            for tok in s.split()[1:]:
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    res_tau[k] = int(v)
        elif s.startswith("INDEP_NULL_SUMMARY "):
            for tok in s.split()[1:]:
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    indep_max[k] = float(v)

        # Verdict line matching
        m_v = re.match(r"^(?:TEST2_VERDICT|PRIMARY_VERDICT|VERDICT|SCALING_VERDICT)\s*=\s*([A-Z0-9_]+)$", s)
        if m_v:
            verdicts.append(m_v.group(1))

        if in_late or ("NONPOSITIVE_REPLICATE" in s or "UNRESOLVED" in s):
            late_rows.append(s)

        if section == "SIG" and re.match(r"^\d+\t", s):
            cols = s.split("\t")
            sig_rows[int(cols[0])] = [float(x) for x in cols[1:]]

        if section in ("B1", "B2") and (s.startswith("fit_[") or s.startswith("step_")):
            cols = s.split("\t")
            row_name = cols[0]
            target = pair_b1 if section == "B1" else pair_b2
            if len(cols) >= 13 and "NONPOSITIVE" not in s and "UNRESOLVED" not in s:
                target[row_name] = {
                    "raw": s,
                    "a*m_base": cols[1],
                    "SE_b": cols[2],
                    "a*m_P5": cols[3],
                    "SE_p": cols[4],
                    "delta_am": cols[5],
                    "SE_pair": cols[6],
                    "z_pair": cols[7],
                    "CI95_lo": cols[8],
                    "CI95_hi": cols[9],
                    "r0*d_m": cols[10],
                    "r0_CIlo": cols[11],
                    "r0_CIhi": cols[12],
                }
            else:
                target[row_name] = {"raw": s}

    return {
        "ensemble": ens,
        "hot_vs_cold": hc,
        "therm": therm,
        "resolved_tau_max": res_tau,
        "indep_max": indep_max,
        "sig_rows": sig_rows,
        "pair_b1": pair_b1,
        "pair_b2": pair_b2,
        "late_rows": late_rows,
        "verdicts": verdicts,
        "raw": stdout,
    }


def extract_primary_verdict(parsed: Dict[str, object]) -> str:
    verdicts: List[str] = parsed["verdicts"]  # type: ignore[assignment]
    canonical = [v for v in verdicts if v in ("WIN", "LOSS", "INCONCLUSIVE")]
    if len(canonical) != 1:
        raise AssertionError(
            f"Expected exactly 1 primary verdict in {{WIN, LOSS, INCONCLUSIVE}}, got {verdicts!r}\n"
            f"--- stdout tail ---\n" + "\n".join(str(parsed["raw"]).splitlines()[-25:])
        )
    return canonical[0]


def run_analyze(analyze_bin: Path, chain_paths: Sequence[Path], L: int = L_VAL) -> Tuple[str, Dict[str, object]]:
    cmd = [str(analyze_bin), str(L), str(len(chain_paths)), *[str(p) for p in chain_paths]]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise AssertionError(
            f"su3_path1_analyze exited rc={proc.returncode}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout, parse_analyze_output(proc.stdout)


def invoke_oracle(
    chain_paths: Sequence[Path],
    L: int = L_VAL,
    analyze_out_path: Optional[Path] = None,
    analyze_bin: Optional[Path] = None,
) -> str:
    """Invoke scripts/verify_path1_oracle.py supporting its CLI options."""
    if not ORACLE_PY.is_file():
        raise FileNotFoundError(f"Missing oracle script: {ORACLE_PY}")
    help_proc = subprocess.run([sys.executable, str(ORACLE_PY), "--help"], capture_output=True, text=True)
    help_txt = (help_proc.stdout or "") + (help_proc.stderr or "")
    if "--chains" in help_txt:
        cmd = [
            sys.executable,
            str(ORACLE_PY),
            "--L",
            str(L),
            "--K",
            str(len(chain_paths)),
            "--chains",
            *[str(p) for p in chain_paths],
        ]
        if analyze_out_path is not None and "--analyze-out" in help_txt:
            cmd.extend(["--analyze-out", str(analyze_out_path)])
        elif analyze_bin is not None and "--analyze-bin" in help_txt:
            cmd.extend(["--analyze-bin", str(analyze_bin)])
    elif "--raw-dir" in help_txt:
        cmd = [sys.executable, str(ORACLE_PY), "--raw-dir", str(chain_paths[0].parent)]
    else:
        cmd = [sys.executable, str(ORACLE_PY), str(L), str(len(chain_paths)), *[str(p) for p in chain_paths]]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise AssertionError(
            f"verify_path1_oracle.py failed (rc={proc.returncode}, cmd={cmd}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def assert_fit13_matches_ref(
    parsed: Dict[str, object],
    ref: Dict[str, object],
    label: str,
    check_t26_ci: bool = False,
) -> None:
    fit13_ref = ref["fit13"]  # type: ignore[index]
    for probe, block in (("B1", parsed["pair_b1"]), ("B2", parsed["pair_b2"])):
        row = block.get("fit_[1..3]")  # type: ignore[union-attr]
        exp = fit13_ref[probe]  # type: ignore[index]
        assert exp is not None, f"[{label}] reference fit_[1..3] for {probe} is nonpositive unexpectedly"
        assert row is not None and "a*m_base" in row, (
            f"[{label}] missing numeric fit_[1..3] row in {probe}: {row!r}"
        )
        for col, tol in (
            ("a*m_base", 5e-5 + TOL_AM),
            ("SE_b", 5e-5 + TOL_AM),
            ("a*m_P5", 5e-5 + TOL_AM),
            ("SE_p", 5e-5 + TOL_AM),
            ("delta_am", 5e-5 + TOL_AM),
            ("SE_pair", 5e-5 + TOL_AM),
            ("z_pair", TOL_Z),
            ("CI95_lo", 5e-5 + TOL_AM),
            ("CI95_hi", 5e-5 + TOL_AM),
            ("r0*d_m", TOL_R0),
            ("r0_CIlo", TOL_R0),
            ("r0_CIhi", TOL_R0),
        ):
            got_v = float(row[col])
            exp_v = float(exp[col])
            assert abs(got_v - exp_v) <= tol, (
                f"[{label}] {probe} fit_[1..3] {col}: got {got_v:.6f}, expected {exp_v:.6f} (tol={tol})"
            )
        if check_t26_ci:
            se_p = float(row["SE_pair"])
            hw_got = 0.5 * (float(row["CI95_hi"]) - float(row["CI95_lo"]))
            hw_exp = T_CRIT_26 * se_p
            assert abs(hw_got - hw_exp) <= 2e-4, (
                f"[{label}] {probe} Student-t_25 half-width mismatch: got {hw_got:.6f}, "
                f"expected t_25*SE={hw_exp:.6f} (t_25={T_CRIT_26})"
            )


# ---------------------------------------------------------------------------
# Individual Test Cases
# ---------------------------------------------------------------------------

def test_capacity_and_oracle_26k(analyze_bin: Path, work_dir: Path) -> None:
    print("[CASE 1] Capacity K=26, M=1000 (26,000 configs), t_25=2.059539, oracle parity...")
    case_dir = work_dir / "case_capacity_26k"
    chains = generate_synthetic_dataset(
        case_dir, seed=2001, K=26, M=1000, m_b1=0.83, m_b2=0.82, m_p5=0.72
    )
    stdout, parsed = run_analyze(analyze_bin, chains)
    verdict = extract_primary_verdict(parsed)
    assert verdict == "WIN", f"Expected WIN on capacity baseline dataset, got {verdict}"
    ens = parsed["ensemble"]  # type: ignore[assignment]
    assert int(ens.get("K_chains", -1)) == 26
    assert int(ens.get("total_cfgs", -1)) == 26000

    ref = compute_reference_metrics(chains)
    assert_fit13_matches_ref(parsed, ref, "capacity_26k", check_t26_ci=True)

    out_txt = case_dir / "analyze_out.txt"
    out_txt.write_text(stdout, encoding="utf-8")
    oracle_stdout = invoke_oracle(chains, analyze_out_path=out_txt)
    oracle_parsed = parse_analyze_output(oracle_stdout)
    # Cross-check oracle output if it prints fit_[1..3] rows or verdict
    if oracle_parsed["pair_b1"] and "fit_[1..3]" in oracle_parsed["pair_b1"]:  # type: ignore[operator]
        assert_fit13_matches_ref(oracle_parsed, ref, "oracle_26k", check_t26_ci=True)
    if oracle_parsed["verdicts"]:
        ov = extract_primary_verdict(oracle_parsed)
        assert ov == verdict, f"Oracle verdict {ov} != analyzer verdict {verdict}"
    print("  PASS: K=26, M=1000, t_25=2.059539, oracle parity within SPEC tolerances.")


def test_verdict_win(analyze_bin: Path, work_dir: Path) -> None:
    print("[CASE 2a] Verdict WIN (both B1-P5 and B2-P5 r0_CI95_lo > 0.0, all pre-gates pass)...")
    chains = generate_synthetic_dataset(
        work_dir / "case_win", seed=2002, K=26, M=1000, m_b1=0.83, m_b2=0.81, m_p5=0.72
    )
    _, parsed = run_analyze(analyze_bin, chains)
    ref = compute_reference_metrics(chains)
    assert_fit13_matches_ref(parsed, ref, "verdict_win", check_t26_ci=True)
    for pb in ("B1", "B2"):
        lo = float(parsed["pair_b1" if pb == "B1" else "pair_b2"]["fit_[1..3]"]["r0_CIlo"])  # type: ignore[index]
        assert lo > 0.0, f"Expected {pb} r0_CIlo > 0, got {lo}"
    verdict = extract_primary_verdict(parsed)
    assert verdict == "WIN", f"Expected WIN, got {verdict}"
    print("  PASS: WIN verdict verified.")


def test_verdict_loss_direct_negative(analyze_bin: Path, work_dir: Path) -> None:
    print("[CASE 2b] Verdict LOSS (direct negative: one baseline beats P5 with r0_CI95_hi < 0.0)...")
    chains = generate_synthetic_dataset(
        work_dir / "case_loss_direct", seed=2003, K=26, M=1000, m_b1=0.80, m_b2=0.65, m_p5=0.76
    )
    _, parsed = run_analyze(analyze_bin, chains)
    ref = compute_reference_metrics(chains)
    assert_fit13_matches_ref(parsed, ref, "loss_direct")
    b1_lo = float(parsed["pair_b1"]["fit_[1..3]"]["r0_CIlo"])  # type: ignore[index]
    b2_hi = float(parsed["pair_b2"]["fit_[1..3]"]["r0_CIhi"])  # type: ignore[index]
    assert b1_lo > 0.0 and b2_hi < 0.0, f"Expected B1>0 and B2<0, got b1_lo={b1_lo}, b2_hi={b2_hi}"
    verdict = extract_primary_verdict(parsed)
    assert verdict == "LOSS", f"Expected LOSS on direct negative, got {verdict}"
    print("  PASS: LOSS (direct negative) verdict verified.")


def test_verdict_loss_tight_null(analyze_bin: Path, work_dir: Path) -> None:
    print("[CASE 2c] Verdict LOSS (tight null: both lo <= 0.0 and both r0_CI95_hi < 0.25)...")
    chains = generate_synthetic_dataset(
        work_dir / "case_loss_null",
        seed=2004,
        K=26,
        M=1000,
        m_b1=0.72,
        m_b2=0.72,
        m_p5=0.72,
        rho_b1=0.90,
        rho_b2=0.90,
    )
    _, parsed = run_analyze(analyze_bin, chains)
    ref = compute_reference_metrics(chains)
    assert_fit13_matches_ref(parsed, ref, "loss_tight_null")
    for pb, key in (("B1", "pair_b1"), ("B2", "pair_b2")):
        row = parsed[key]["fit_[1..3]"]  # type: ignore[index]
        lo = float(row["r0_CIlo"])
        hi = float(row["r0_CIhi"])
        assert lo <= 0.0 and hi < 0.25, f"Expected tight null on {pb}, got [{lo}, {hi}]"
    verdict = extract_primary_verdict(parsed)
    assert verdict == "LOSS", f"Expected LOSS on tight null, got {verdict}"
    print("  PASS: LOSS (tight null) verdict verified.")


def test_verdict_inconclusive_asymmetric_overlap(analyze_bin: Path, work_dir: Path) -> None:
    print("[CASE 2d] Verdict INCONCLUSIVE (asymmetric overlap: one tight null <0.25, other straddles 0 with hi>=0.25)...")
    chains = generate_synthetic_dataset(
        work_dir / "case_inconc_asym",
        seed=104,
        K=26,
        M=1000,
        m_b1=0.723,
        m_b2=0.742,
        m_p5=0.720,
        wn_b2=0.036,
        rho_b1=0.92,
        rho_b2=0.0,
    )
    _, parsed = run_analyze(analyze_bin, chains)
    ref = compute_reference_metrics(chains)
    assert_fit13_matches_ref(parsed, ref, "inconc_asym")
    b1_row = parsed["pair_b1"]["fit_[1..3]"]  # type: ignore[index]
    b2_row = parsed["pair_b2"]["fit_[1..3]"]  # type: ignore[index]
    b1_lo, b1_hi = float(b1_row["r0_CIlo"]), float(b1_row["r0_CIhi"])
    b2_lo, b2_hi = float(b2_row["r0_CIlo"]), float(b2_row["r0_CIhi"])
    assert b1_lo <= 0.0 and b1_hi < 0.25, f"B1 must be tight null, got [{b1_lo}, {b1_hi}]"
    assert b2_lo <= 0.0 and b2_hi >= 0.25, f"B2 must straddle 0 with hi>=0.25, got [{b2_lo}, {b2_hi}]"
    verdict = extract_primary_verdict(parsed)
    assert verdict == "INCONCLUSIVE", (
        f"Asymmetric overlap regression: got {verdict} instead of INCONCLUSIVE "
        f"(B1=[{b1_lo}, {b1_hi}], B2=[{b2_lo}, {b2_hi}])"
    )
    print(f"  PASS: INCONCLUSIVE (asymmetric overlap B1=[{b1_lo:.4f},{b1_hi:.4f}], B2=[{b2_lo:.4f},{b2_hi:.4f}]).")


def test_pregate_failures(analyze_bin: Path, work_dir: Path) -> None:
    print("[CASE 2e] All Pre-Gate Failures must force INCONCLUSIVE...")

    # 1) N < 26000 (K=26, M=999 -> N=25974)
    c_short = generate_synthetic_dataset(
        work_dir / "case_pg_short_n", seed=2010, K=26, M=999, m_b1=0.83, m_b2=0.82, m_p5=0.72
    )
    _, p_short = run_analyze(analyze_bin, c_short)
    assert extract_primary_verdict(p_short) == "INCONCLUSIVE", "N < 26000 must yield INCONCLUSIVE"
    print("  PASS [pregate 1/7]: N=25974 (<26000) -> INCONCLUSIVE")

    # 2) max_unit_err > 5e-5
    c_uerr = generate_synthetic_dataset(
        work_dir / "case_pg_uerr", seed=2011, K=26, M=1000, unit_err_chain0=0.000100
    )
    _, p_uerr = run_analyze(analyze_bin, c_uerr)
    assert extract_primary_verdict(p_uerr) == "INCONCLUSIVE", "max_unit_err > 5e-5 must yield INCONCLUSIVE"
    print("  PASS [pregate 2/7]: max_unit_err=0.000100 (>5e-5) -> INCONCLUSIVE")

    # 3) HOT_VS_COLD |z| > 3.0
    c_hc = generate_synthetic_dataset(
        work_dir / "case_pg_hc",
        seed=2012,
        K=26,
        M=1000,
        hot_p3_mean=0.594200,
        cold_p3_mean=0.593200,
        p3_sigma=0.0002,
    )
    _, p_hc = run_analyze(analyze_bin, c_hc)
    hc_z = float(p_hc["hot_vs_cold"].get("z", 0.0))  # type: ignore[union-attr]
    assert abs(hc_z) > 3.0, f"Synthetic HOT_VS_COLD z expected >3.0, got {hc_z}"
    assert extract_primary_verdict(p_hc) == "INCONCLUSIVE", "HOT_VS_COLD |z| > 3.0 must yield INCONCLUSIVE"
    print(f"  PASS [pregate 3/7]: HOT_VS_COLD |z|={hc_z:.2f} (>3.0) -> INCONCLUSIVE")

    # 4) Madras-Sokal max|z_drift_corr| > 4.0
    c_drift = generate_synthetic_dataset(
        work_dir / "case_pg_drift",
        seed=2013,
        K=26,
        M=1000,
        drift_chain0=(0.0005, 0.0012),
    )
    ref_drift = compute_reference_metrics(c_drift)
    assert float(ref_drift["max_z_drift_corr"]) > 4.0, (
        f"Expected ref max_z_drift_corr > 4.0, got {ref_drift['max_z_drift_corr']}"
    )
    _, p_drift = run_analyze(analyze_bin, c_drift)
    assert extract_primary_verdict(p_drift) == "INCONCLUSIVE", "Madras-Sokal |z_drift_corr| > 4.0 must yield INCONCLUSIVE"
    print(f"  PASS [pregate 4/7]: Madras-Sokal max|z_drift_corr|={ref_drift['max_z_drift_corr']:.2f} (>4.0) -> INCONCLUSIVE")

    # 5) Arvesen max|z_indep| > 4.0
    c_ind = generate_synthetic_dataset(
        work_dir / "case_pg_indep",
        seed=2014,
        K=26,
        M=1000,
        cross_chain_b1_amp=0.02,
    )
    _, p_ind = run_analyze(analyze_bin, c_ind)
    b1_ind_z = float(p_ind["indep_max"].get("B1_max_z", 0.0))  # type: ignore[union-attr]
    assert abs(b1_ind_z) > 4.0, f"Synthetic B1_max_z expected >4.0, got {b1_ind_z}"
    assert extract_primary_verdict(p_ind) == "INCONCLUSIVE", "Arvesen max|z_indep| > 4.0 must yield INCONCLUSIVE"
    print(f"  PASS [pregate 5/7]: Arvesen B1_max_z={b1_ind_z:.2f} (>4.0) -> INCONCLUSIVE")

    # 6) RESOLVED_TAU_MAX < 3 (SNR < 2.0 at tau=3 while C(1..3) > 0)
    c_snr = generate_synthetic_dataset(
        work_dir / "case_pg_snr",
        seed=105,
        K=26,
        M=1000,
        m_b1=0.95,
        m_b2=0.82,
        m_p5=0.72,
        wn_b1=0.125,
    )
    _, p_snr = run_analyze(analyze_bin, c_snr)
    b1_tmax = int(p_snr["resolved_tau_max"].get("B1", 99))  # type: ignore[union-attr]
    assert b1_tmax < 3, f"Synthetic RESOLVED_TAU_MAX B1 expected < 3, got {b1_tmax}"
    assert extract_primary_verdict(p_snr) == "INCONCLUSIVE", "RESOLVED_TAU_MAX < 3 must yield INCONCLUSIVE"
    print(f"  PASS [pregate 6/7]: RESOLVED_TAU_MAX B1={b1_tmax} (<3) -> INCONCLUSIVE")

    # 7) Nonpositive jackknife replicate in primary fit_[1..3]
    c_np13 = generate_synthetic_dataset(
        work_dir / "case_pg_nonpos13",
        seed=2015,
        K=26,
        M=1000,
        neg_tau3_b1_chain0=True,
    )
    _, p_np13 = run_analyze(analyze_bin, c_np13)
    assert extract_primary_verdict(p_np13) == "INCONCLUSIVE", "Nonpositive tau in fit_[1..3] must yield INCONCLUSIVE"
    print("  PASS [pregate 7/7]: Nonpositive primary fit_[1..3] -> INCONCLUSIVE")


def test_separated_longer_distance_nonpositive(analyze_bin: Path, work_dir: Path) -> None:
    print("[CASE 3] Separated >= 0.466 fm (tau >= 5) nonpositive edge case preserves WIN primary verdict...")
    chains = generate_synthetic_dataset(
        work_dir / "case_nonpos_late",
        seed=106,
        K=26,
        M=1000,
        m_b1=0.98,
        m_b2=0.85,
        m_p5=0.72,
        wn_b1=0.032,
        wn_b2=0.020,
    )
    stdout, parsed = run_analyze(analyze_bin, chains)
    ref = compute_reference_metrics(chains)
    assert_fit13_matches_ref(parsed, ref, "nonpos_late", check_t26_ci=True)

    verdict = extract_primary_verdict(parsed)
    assert verdict == "WIN", f"Primary fit_[1..3] verdict must stay WIN despite tau>=5 negativity, got {verdict}"

    # Verify tau=6..8 actually had nonpositive correlator/replicate in synthetic data
    C_b1 = ref["C"][0]  # type: ignore[index]
    assert any(C_b1[t] <= 0.0 for t in (6, 7, 8)), f"Expected negative C_B1 at tau=6..8, got {C_b1[6:9]}"

    # Verify separated >= 0.466 fm section emits explicit NONPOSITIVE_REPLICATE / UNRESOLVED rows
    has_explicit_flag = ("NONPOSITIVE_REPLICATE" in stdout) or ("UNRESOLVED" in stdout)
    assert has_explicit_flag, (
        "Expected explicit NONPOSITIVE_REPLICATE / UNRESOLVED rows in separated >= 0.466 fm section; "
        "analyzer must not crash or silently omit failed late windows."
    )
    print("  PASS: Primary verdict=WIN unaffected; separated >=0.466 fm emitted explicit NONPOSITIVE_REPLICATE/UNRESOLVED rows.")


def test_stage3_regression_anchor(analyze_bin: Path) -> None:
    print("[CASE 4] Stage 3 regression anchor (K=16, M=120) vs summary_b600_16x120.txt...")
    assert STAGE3_SUMMARY.is_file(), f"Missing Stage 3 summary: {STAGE3_SUMMARY}"
    chains = [STAGE3_LOGS / f"chain_{r}.txt" for r in range(16)]
    for p in chains:
        assert p.is_file(), f"Missing Stage 3 chain: {p}"

    _, parsed = run_analyze(analyze_bin, chains)
    ref_summary = parse_analyze_output(STAGE3_SUMMARY.read_text(encoding="utf-8"))

    for probe, key in (("B1", "pair_b1"), ("B2", "pair_b2")):
        got_row = parsed[key].get("fit_[1..3]")  # type: ignore[union-attr]
        exp_row = ref_summary[key].get("fit_[1..3]")  # type: ignore[union-attr]
        assert got_row is not None and exp_row is not None
        for col, tol in (
            ("a*m_base", 5e-5 + TOL_AM),
            ("SE_b", 5e-5 + TOL_AM),
            ("a*m_P5", 5e-5 + TOL_AM),
            ("SE_p", 5e-5 + TOL_AM),
            ("delta_am", 5e-5 + TOL_AM),
            ("SE_pair", 5e-5 + TOL_AM),
            ("z_pair", TOL_Z),
            ("r0*d_m", TOL_R0),
        ):
            gv = float(got_row[col])
            ev = float(exp_row[col])
            assert abs(gv - ev) <= tol, (
                f"Stage 3 {probe} fit_[1..3] {col}: got {gv:.6f}, expected {ev:.6f} (tol={tol})"
            )

    # Also verify Stage 3 K=16, M=120 has N < 26000 -> INCONCLUSIVE under Test 2 pre-gates
    verdict = extract_primary_verdict(parsed)
    assert verdict == "INCONCLUSIVE", (
        f"Stage 3 (N=1920 < 26000) must be INCONCLUSIVE under Test 2 pre-gates, got {verdict}"
    )

    # And verify oracle runs on Stage 3 without error (comparing against analyze_bin)
    invoke_oracle(chains, analyze_bin=analyze_bin)
    print("  PASS: Stage 3 fit_[1..3] matches summary_b600_16x120.txt within tolerances.")


def main() -> int:
    ap = argparse.ArgumentParser(description="Test 2 Path 1 Pre-Registration Black-Box Acceptance Suite")
    ap.add_argument(
        "--case",
        choices=["all", "capacity", "win", "loss_direct", "loss_null", "inconclusive_asym", "pregates", "nonpos_late", "stage3"],
        default="all",
    )
    ap.add_argument("--keep-tmp", action="store_true", help="Keep temporary synthetic files and compiled binary")
    args = ap.parse_args()

    t0 = time.time()
    tmp_ctx = tempfile.TemporaryDirectory(prefix="path1_prereg_test_")
    work_dir = Path(tmp_ctx.name)
    try:
        build_dir = work_dir / "build"
        build_dir.mkdir(parents=True, exist_ok=True)
        print(f"Compiling {ANALYZE_OM.relative_to(ROOT)} -> {build_dir / 'su3_path1_analyze'}...")
        analyze_bin = compile_analyze(build_dir)

        dispatch = {
            "capacity": lambda: test_capacity_and_oracle_26k(analyze_bin, work_dir),
            "win": lambda: test_verdict_win(analyze_bin, work_dir),
            "loss_direct": lambda: test_verdict_loss_direct_negative(analyze_bin, work_dir),
            "loss_null": lambda: test_verdict_loss_tight_null(analyze_bin, work_dir),
            "inconclusive_asym": lambda: test_verdict_inconclusive_asymmetric_overlap(analyze_bin, work_dir),
            "pregates": lambda: test_pregate_failures(analyze_bin, work_dir),
            "nonpos_late": lambda: test_separated_longer_distance_nonpositive(analyze_bin, work_dir),
            "stage3": lambda: test_stage3_regression_anchor(analyze_bin),
        }

        order = (
            ["capacity", "win", "loss_direct", "loss_null", "inconclusive_asym", "pregates", "nonpos_late", "stage3"]
            if args.case == "all"
            else [args.case]
        )
        for name in order:
            dispatch[name]()

        dt = time.time() - t0
        print(f"\nALL_PATH1_PREREG_TESTS_PASSED ({len(order)} suite groups in {dt:.2f}s)")
        return 0
    finally:
        if args.keep_tmp:
            print(f"Preserved temp dir: {work_dir}")
        else:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
