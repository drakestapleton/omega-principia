#!/usr/bin/env python3
"""Independent Python stdlib oracle and audit for the 4D massive Abelian (Proca F_12)
continuum probe-discovery experiment.

Verifies:
1. Continuum 1D momentum integral G(t) = int_0^16 dk (k^4 e^-k^2 / sqrt(k^2+1)) e^(-t sqrt(k^2+1))
   via composite Simpson quadrature (N=4000 vs N=8000 refinement convergence < 1e-12).
2. All 14 normalized even probes' correlators and effective decay rates at t=4, 8, 16,
   including 3-decimal match to (5.457, 4.952, 4.550) and (2.728, 2.476, 2.275).
3. Static information-barrier audit on src/omega_blind_heldout_discovery.om ensuring
   blind selectors never reference truth/generator globals or functions.
4. Live cross-check against compiled pure-OM-2 binaries (--exact-bin, --blind-bin)
   and strict read-only validation against witness.json.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Tuple


ROOT = Path(__file__).resolve().parent


def proca_integrand(k: float, t: float, mass: float = 1.0, sigma: float = 1.0) -> float:
    e = math.sqrt(k * k + mass * mass)
    return (k ** 4) * math.exp(-(sigma * sigma) * k * k - t * e) / e


def simpson_proca_G(t: float, n_panels: int = 4000, kmax: float = 16.0) -> float:
    if n_panels % 2 != 0:
        raise ValueError("n_panels must be even")
    h = kmax / n_panels
    acc = proca_integrand(0.0, t) + proca_integrand(kmax, t)
    for i in range(1, n_panels):
        k = i * h
        w = 4.0 if (i % 2 == 1) else 2.0
        acc += w * proca_integrand(k, t)
    return acc * h / 3.0


def gauss_f(eps: float, d: float) -> float:
    s = math.sqrt(d * d - eps)
    return eps / (d * s * (d + s))


def coshm1(z: float) -> float:
    s = math.sinh(0.5 * z)
    return 2.0 * s * s


PROBES: List[Tuple[int, str, str, Tuple[float, ...], int]] = [
    (0, "P0_H4_start", "poly", (0.0, 1.0, 0.0), 4),
    (1, "P1_H2_target", "poly", (1.0, 0.0, 0.0), 2),
    (2, "P2_H6", "poly", (0.0, 0.0, 1.0), 6),
    (3, "P3_X4", "poly", (6.0, 1.0, 0.0), 2),
    (4, "P4_X6", "poly", (45.0, 15.0, 1.0), 2),
    (5, "P5_X4_m3X2", "poly", (3.0, 1.0, 0.0), 2),
    (6, "P6_X4_m5X2", "poly", (1.0, 1.0, 0.0), 2),
    (7, "P7_X4_m5p9X2", "poly", (0.1, 1.0, 0.0), 2),
    (8, "P8_X4_m5p99X2", "poly", (0.01, 1.0, 0.0), 2),
    (9, "P9_H2_p_0p5H6", "poly", (1.0, 0.0, 0.5), 2),
    (10, "P10_exp_m0p5X2", "gauss", (0.5,), 2),
    (11, "P11_exp_m1X2", "gauss", (1.0,), 2),
    (12, "P12_cos_X", "cos", (1.0,), 2),
    (13, "P13_cos_2X", "cos", (2.0,), 2),
]


def eval_probe_corr(kind: str, params: Tuple[float, ...], r: float) -> float:
    if kind == "poly":
        c2, c4, c6 = params
        w2 = 2.0 * c2 * c2
        w4 = 24.0 * c4 * c4
        w6 = 720.0 * c6 * c6
        r2 = r * r
        r4 = r2 * r2
        r6 = r4 * r2
        return (w2 * r2 + w4 * r4 + w6 * r6) / (w2 + w4 + w6)
    if kind == "gauss":
        (a,) = params
        d = 1.0 + 2.0 * a
        a24 = 4.0 * a * a
        return gauss_f(a24 * r * r, d) / gauss_f(a24, d)
    if kind == "cos":
        (w,) = params
        w2 = w * w
        return coshm1(w2 * r) / coshm1(w2)
    raise ValueError(f"unknown probe kind: {kind}")


def check_quadrature() -> Tuple[Dict[int, float], Dict[int, Dict[str, object]]]:
    g0_4k = simpson_proca_G(0.0, 4000)
    g0_8k = simpson_proca_G(0.0, 8000)
    rhos_4k: Dict[int, float] = {}
    max_rho_diff = 0.0
    for t in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17]:
        r4 = simpson_proca_G(float(t), 4000) / g0_4k
        r8 = simpson_proca_G(float(t), 8000) / g0_8k
        rhos_4k[t] = r4
        diff = abs(r4 - r8)
        if diff > max_rho_diff:
            max_rho_diff = diff
    if max_rho_diff >= 1e-12:
        raise AssertionError(f"Simpson convergence failed: max_rho_diff={max_rho_diff}")

    probe_oracle: Dict[int, Dict[str, object]] = {}
    for idx, name, kind, params, asymp in PROBES:
        meff = {}
        for t in (4, 8, 16):
            c0 = eval_probe_corr(kind, params, rhos_4k[t])
            c1 = eval_probe_corr(kind, params, rhos_4k[t + 1])
            meff[t] = -math.log(c1 / c0)
        probe_oracle[idx] = {
            "id": idx,
            "name": name,
            "meff_t4": meff[4],
            "meff_t8": meff[8],
            "meff_t16": meff[16],
            "asymp": asymp,
        }

    # Verify canonical 3-decimal targets from continuum Proca F_12 benchmark
    p0 = probe_oracle[0]
    p1 = probe_oracle[1]
    assert f"{p0['meff_t4']:.3f}" == "5.457", p0
    assert f"{p0['meff_t8']:.3f}" == "4.952", p0
    assert f"{p0['meff_t16']:.3f}" == "4.550", p0
    assert f"{p1['meff_t4']:.3f}" == "2.728", p1
    assert f"{p1['meff_t8']:.3f}" == "2.476", p1
    assert f"{p1['meff_t16']:.3f}" == "2.275", p1
    ratio = float(p1["meff_t4"]) / float(p0["meff_t4"])
    assert abs(ratio - 0.5) < 1e-12, f"exact halving mismatch: {ratio}"

    print(
        f"ORACLE_OK: Simpson 4k vs 8k max_diff={max_rho_diff:.3e}; "
        f"H4=({p0['meff_t4']:.3f}, {p0['meff_t8']:.3f}, {p0['meff_t16']:.3f}) -> 4; "
        f"H2=({p1['meff_t4']:.3f}, {p1['meff_t8']:.3f}, {p1['meff_t16']:.3f}) -> 2"
    )
    return rhos_4k, probe_oracle


def audit_blind_barrier() -> None:
    om_path = ROOT / "src" / "omega_blind_heldout_discovery.om"
    src = om_path.read_text(encoding="utf-8")
    start_marker = "note BLIND SELECTORS"
    end_marker = "note EXPERIMENTS & ADVERSARIAL CONTROLS"
    i0 = src.find(start_marker)
    i1 = src.find(end_marker)
    if i0 < 0 or i1 < 0 or i1 <= i0:
        raise AssertionError("Could not locate blind selector markers in omega_blind_heldout_discovery.om")

    blind_section = src[i0:i1]
    code_lines = [
        line for line in blind_section.splitlines() if not line.lstrip().startswith("note ")
    ]
    code_text = "\n".join(code_lines)

    forbidden_idents = [
        "g_rho",
        "g_c2",
        "g_c4",
        "g_c6",
        "g_kind",
        "g_param",
        "g_ctrue",
        "g_btrue",
        "proca_G",
        "eval_probe_corr",
    ]
    hits = []
    for ident in forbidden_idents:
        if re.search(rf"\b{re.escape(ident)}\b", code_text):
            hits.append(ident)
    if hits:
        raise AssertionError(f"Information-barrier violation in blind selector block: {hits}")
    print(f"BARRIER_OK: 0 forbidden truth/generator identifiers inside blind selector block ({len(code_lines)} lines)")


def parse_kv_tokens(line: str) -> Dict[str, str]:
    out: Dict[str, str] = {}
    for tok in line.split()[1:]:
        if "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = v
    return out


def verify_live_bins(
    exact_bin: str,
    blind_bin: str,
    rhos_oracle: Dict[int, float],
    probe_oracle: Dict[int, Dict[str, object]],
    witness: Dict[str, object],
) -> None:
    exact_res = subprocess.run([exact_bin], capture_output=True, text=True, check=True)
    exact_lines = exact_res.stdout.strip().splitlines()

    seen_rho: Dict[int, float] = {}
    seen_probes: Dict[int, Dict[str, str]] = {}
    exact_status = None
    selected_line = None
    for line in exact_lines:
        if line.startswith("RHO "):
            kv = parse_kv_tokens(line)
            seen_rho[int(kv["t"])] = float(kv["rho"])
        elif line.startswith("PROBE "):
            kv = parse_kv_tokens(line)
            seen_probes[int(kv["id"])] = kv
        elif line.startswith("SELECTED_PROBE "):
            selected_line = parse_kv_tokens(line)
        elif line.startswith("EXACT_SEARCH_STATUS "):
            exact_status = line.split()[1]

    if exact_status != "PASS":
        raise AssertionError(f"omega_proca4d_exact_search did not PASS: {exact_status}")
    if selected_line is None or selected_line["name"] != "P1_H2_target":
        raise AssertionError(f"Unexpected selected probe: {selected_line}")
    if abs(float(selected_line["ratio_t4"]) - 0.5) >= 1e-6:
        raise AssertionError(f"Unexpected ratio_t4: {selected_line}")

    for t_str, w_val in witness["propagator_rho"].items():
        t = int(t_str)
        if t not in seen_rho:
            raise AssertionError(f"Missing RHO t={t} in exact stdout")
        rel_tol = 2e-6 * max(1e-30, abs(rhos_oracle[t]))
        if abs(seen_rho[t] - rhos_oracle[t]) >= rel_tol:
            raise AssertionError(f"RHO drift t={t}: om={seen_rho[t]} oracle={rhos_oracle[t]}")
        if abs(seen_rho[t] - float(w_val)) >= rel_tol:
            raise AssertionError(f"RHO witness drift t={t}: om={seen_rho[t]} witness={w_val}")

    witness_probes = {p["id"]: p for p in witness["probes"]}
    for idx, oracle in probe_oracle.items():
        if idx not in seen_probes or idx not in witness_probes:
            raise AssertionError(f"Missing probe id={idx}")
        om_p = seen_probes[idx]
        w_p = witness_probes[idx]
        if om_p["name"] != oracle["name"] or w_p["name"] != oracle["name"]:
            raise AssertionError(f"Probe name mismatch at {idx}")
        if int(om_p["asymp"]) != oracle["asymp"] or int(w_p["asymp"]) != oracle["asymp"]:
            raise AssertionError(f"Probe asymp mismatch at {idx}")
        for field in ("meff_t4", "meff_t8", "meff_t16"):
            om_v = float(om_p[field])
            or_v = float(oracle[field])
            w_v = float(w_p[field])
            if abs(om_v - or_v) >= 2e-6:
                raise AssertionError(f"Probe {idx} {field} om vs oracle drift: {om_v} vs {or_v}")
            if abs(om_v - w_v) >= 2e-6:
                raise AssertionError(f"Probe {idx} {field} om vs witness drift: {om_v} vs {w_v}")

    blind_res = subprocess.run([blind_bin], capture_output=True, text=True, check=True)
    blind_lines = blind_res.stdout.strip().splitlines()

    mode1_rows: Dict[float, Dict[str, str]] = {}
    mode2_rows: Dict[float, Dict[str, str]] = {}
    ctrls: Dict[str, Dict[str, str]] = {}
    blind_status = None
    for line in blind_lines:
        if line.startswith("MODE1_DISCRETE "):
            kv = parse_kv_tokens(line)
            mode1_rows[round(float(kv["srel"]), 6)] = kv
        elif line.startswith("MODE2_GEVP3 "):
            kv = parse_kv_tokens(line)
            mode2_rows[round(float(kv["srel"]), 6)] = kv
        elif line.startswith("CTRL_"):
            tag = line.split()[0]
            ctrls[tag] = parse_kv_tokens(line)
        elif line.startswith("BLIND_DISCOVERY_STATUS "):
            blind_status = line.split()[1]

    if blind_status != "PASS":
        raise AssertionError(f"omega_blind_heldout_discovery did not PASS: {blind_status}")

    for w_row in witness["blind_mode1_discrete"]:
        srel = round(float(w_row["srel"]), 6)
        om_row = mode1_rows[srel]
        assert om_row["status"] == "PASS" and w_row["status"] == "PASS"
        assert int(om_row["rate2_hits"]) == int(w_row["rate2_hits"]) == 200
        assert int(om_row["exact_h2_hits"]) == int(w_row["exact_h2_hits"])
        for f in ("mean_meff4", "mean_meff8"):
            assert abs(float(om_row[f]) - float(w_row[f])) < 2e-6

    for w_row in witness["blind_mode2_gevp3"]:
        srel = round(float(w_row["srel"]), 6)
        om_row = mode2_rows[srel]
        assert om_row["status"] == "PASS" and w_row["status"] == "PASS"
        assert int(om_row["valid"]) == int(w_row["valid"])
        for f in ("mean_align", "mean_meff4", "mean_meff6", "mean_meff8"):
            assert abs(float(om_row[f]) - float(w_row[f])) < 2e-6

    w_ctrl = witness["controls"]
    assert ctrls["CTRL_A_PURE_NOISE"]["status"] == "PASS"
    assert int(ctrls["CTRL_A_PURE_NOISE"]["rejected"]) == int(w_ctrl["A_pure_noise"]["rejected"]) == 200
    assert int(ctrls["CTRL_A_PURE_NOISE"]["false_positives"]) == int(w_ctrl["A_pure_noise"]["false_positives"]) == 0

    assert ctrls["CTRL_B_H2_FREE"]["status"] == "PASS"
    assert int(ctrls["CTRL_B_H2_FREE"]["selected_H4"]) == int(w_ctrl["B_h2_free_subspace"]["selected_H4"]) == 200
    assert abs(float(ctrls["CTRL_B_H2_FREE"]["mean_meff4"]) - float(w_ctrl["B_h2_free_subspace"]["mean_meff4"])) < 2e-6

    assert ctrls["CTRL_C_ADDITIVE_NOISE"]["status"] == "PASS"
    assert int(ctrls["CTRL_C_ADDITIVE_NOISE"]["naive_failures"]) == int(w_ctrl["C_additive_noise_floor"]["naive_failures"])
    assert int(ctrls["CTRL_C_ADDITIVE_NOISE"]["gated_rate2"]) == int(w_ctrl["C_additive_noise_floor"]["gated_rate2"]) == 200

    assert ctrls["CTRL_D_BROKEN_NONPOSITIVE"]["status"] == "PASS"
    assert int(ctrls["CTRL_D_BROKEN_NONPOSITIVE"]["hankel_bad_rejected"]) == int(w_ctrl["D_broken_nonpositive"]["hankel_bad_rejected"]) == 1
    assert int(ctrls["CTRL_D_BROKEN_NONPOSITIVE"]["gevp_nonpos_rejected"]) == int(w_ctrl["D_broken_nonpositive"]["gevp_nonpos_rejected"]) == 1

    print("LIVE_BINS_OK: exact 14-probe search, blind Mode 1 & Mode 2, Controls A-D, and witness.json all match")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--exact-bin", help="Path to compiled omega_proca4d_exact_search binary")
    parser.add_argument("--blind-bin", help="Path to compiled omega_blind_heldout_discovery binary")
    parser.add_argument("--no-bins", action="store_true", help="Run offline quadrature & barrier checks only")
    args = parser.parse_args()

    rhos_oracle, probe_oracle = check_quadrature()
    audit_blind_barrier()

    witness_path = ROOT / "witness.json"
    witness = json.loads(witness_path.read_text(encoding="utf-8"))

    if args.no_bins:
        return 0
    if not args.exact_bin or not args.blind_bin:
        print("FAIL: --exact-bin and --blind-bin are required (or pass --no-bins)", file=sys.stderr)
        return 2

    verify_live_bins(args.exact_bin, args.blind_bin, rhos_oracle, probe_oracle, witness)
    return 0


if __name__ == "__main__":
    sys.exit(main())
