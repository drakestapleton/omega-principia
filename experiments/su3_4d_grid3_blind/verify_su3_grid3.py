#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent Python oracle for experiments/su3_4d_grid3_blind.

Cross-checks the pure seeded OM-2 3-point continuum extrapolator and parses/verifies
the blinded Grid 3 trainer, dual zero-shot transfer evaluators (G1->G3 and G2->G3),
and witness.json against raw GB10 gauge logs.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import re
import subprocess
import sys
from typing import Any, Dict, List, Tuple


EXP_DIR = pathlib.Path(__file__).resolve().parent
RAW_LOGS = EXP_DIR / "raw_logs"
REF_LOGS = EXP_DIR.parent / "su3_4d_phys_matched_gevp" / "raw_logs"


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_chain_file(path: pathlib.Path) -> Tuple[Dict[str, str], List[float], List[List[List[float]]]]:
    meta: Dict[str, str] = {}
    p3s: List[float] = []
    probes: List[List[List[float]]] = []
    cur_probes: List[List[float]] = []
    with path.open("r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line:
                continue
            if line.startswith("META "):
                for tok in line.split()[1:]:
                    if "=" in tok:
                        k, v = tok.split("=", 1)
                        meta[k] = v
            elif line.startswith("CFG\t"):
                if cur_probes:
                    probes.append(cur_probes)
                    cur_probes = []
                parts = line.split("\t")
                p3s.append(float(parts[2]))
            elif line.startswith("PRB\t"):
                parts = line.split("\t")
                cur_probes.append([float(x) for x in parts[2:]])
    if cur_probes:
        probes.append(cur_probes)
    return meta, p3s, probes


def parse_train_output(text: str) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("DISCOVERY_ENSEMBLE "):
            m = re.search(r"L=(\d+)\s+K_disc=(\d+)\s+total_cfgs=(\d+)\s+P3_spatial=([0-9.eE+-]+)\s+\+/-\s+([0-9.eE+-]+)", s)
            if m:
                out["L"] = int(m.group(1))
                out["K_disc"] = int(m.group(2))
                out["total_cfgs"] = int(m.group(3))
                out["p3_mean"] = float(m.group(4))
                out["p3_se"] = float(m.group(5))
        elif s.startswith("MAX_ABS_Z_DRIFT_CORR="):
            out["max_abs_z_drift_corr"] = float(s.split("=", 1)[1])
        elif s.startswith("GEVP_PRIMARY "):
            m = re.search(r"t1_gevp=(\d+)\s+rel_cut=([0-9.eE+-]+)\s+rank=(\d+)\s+kappa=([0-9.eE+-]+)\s+lam1=([0-9.eE+-]+)\s+\+/-\s+([0-9.eE+-]+)", s)
            if m:
                out["t1_gevp"] = int(m.group(1))
                out["rank"] = int(m.group(3))
                out["kappa"] = float(m.group(4))
                out["lam1"] = float(m.group(5))
                out["se_lam1"] = float(m.group(6))
        elif s.startswith("CN0_EIGS"):
            out["cn0_eigs"] = [float(x) for x in s.split()[1:]]
        elif s.startswith("BEST_MENU_PROBE="):
            out["best_menu"] = s.split("=", 1)[1].split()[0]
        elif s.startswith("FROZEN_V_NORM"):
            out["v_norm"] = [float(x) for x in s.split()[1:]]
        elif s.startswith("FROZEN_SIGMAS_DISC"):
            out["sigmas"] = [float(x) for x in s.split()[1:]]
        elif s.startswith("FROZEN_WEIGHTS"):
            out["weights"] = [float(x) for x in s.split()[1:]]
        elif s.startswith("GEVP_VERDICT="):
            out["verdict"] = s.split("=", 1)[1]
    return out


def parse_eval_output(text: str) -> Dict[str, Any]:
    out: Dict[str, Any] = {"paired": {}, "indep_null": {}, "verdicts": {}}
    section = None
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("HOLDOUT_ENSEMBLE "):
            m = re.search(r"L=(\d+)\s+K_hold=(\d+)\s+total_cfgs=(\d+)\s+P3_spatial=([0-9.eE+-]+)\s+\+/-\s+([0-9.eE+-]+)", s)
            if m:
                out["L"] = int(m.group(1))
                out["K_hold"] = int(m.group(2))
                out["total_cfgs"] = int(m.group(3))
                out["p3_mean"] = float(m.group(4))
                out["p3_se"] = float(m.group(5))
        elif s.startswith("HOT_VS_COLD "):
            m = re.search(r"P3_hot=([0-9.eE+-]+)\s+P3_cold=([0-9.eE+-]+)\s+z=([0-9.eE+-]+)", s)
            if m:
                out["hot_vs_cold"] = {
                    "p3_hot": float(m.group(1)),
                    "p3_cold": float(m.group(2)),
                    "z": float(m.group(3)),
                }
        elif s.startswith("MAX_ABS_Z_DRIFT_CORR="):
            out["max_abs_z_drift_corr"] = float(s.split("=", 1)[1])
        elif s.startswith("APPLIED_XFER_WEIGHTS"):
            out["w_xfer"] = [float(x) for x in s.split()[1:]]
        elif s.startswith("RESOLVED_TAU_MAX "):
            m = re.search(r"base=(\d+)\s+menu=(\d+)\s+local=(\d+)\s+xfer=(\d+)", s)
            if m:
                out["tau_max"] = {
                    "base": int(m.group(1)),
                    "menu": int(m.group(2)),
                    "local": int(m.group(3)),
                    "xfer": int(m.group(4)),
                }
        elif s.startswith("--- [2A]"):
            section = "base_vs_local"
            out["paired"][section] = {}
        elif s.startswith("--- [2B]"):
            section = "menu_vs_local"
            out["paired"][section] = {}
        elif s.startswith("--- [2C]"):
            section = "base_vs_xfer"
            out["paired"][section] = {}
        elif s.startswith("--- [2D]"):
            section = "local_vs_xfer"
            out["paired"][section] = {}
        elif s.startswith("--- [3]") or s.startswith("--- [4]"):
            section = None
        elif section is not None and ("\t" in s) and not s.startswith("window\t"):
            parts = s.split("\t")
            if len(parts) >= 10:
                out["paired"][section][parts[0]] = {
                    "m_ref": float(parts[1]),
                    "se_ref": float(parts[2]),
                    "m_tst": float(parts[3]),
                    "se_tst": float(parts[4]),
                    "delta_m": float(parts[5]),
                    "se_pair": float(parts[6]),
                    "z_pair": float(parts[7]),
                    "ci_lo": float(parts[8]),
                    "ci_hi": float(parts[9]),
                }
        elif s.startswith("INDEP_NULL_"):
            m = re.search(r"INDEP_NULL_([A-Z]+)\s+max_abs_z=([0-9.eE+-]+)\s+chi2_dof=([0-9.eE+-]+)", s)
            if m:
                out["indep_null"][m.group(1).lower()] = {
                    "max_abs_z": float(m.group(2)),
                    "chi2_dof": float(m.group(3)),
                }
        elif "=" in s and any(s.startswith(p) for p in ("SIGNAL_VERDICT_", "DECAY_VERDICT_", "STATE_INTERPRETATION=")):
            k, v = s.split("=", 1)
            out["verdicts"][k.lower()] = v
    return out


def wls_continuum_3pt(pts: List[Tuple[float, float, float]]) -> Dict[str, Any]:
    xs = [1.0 / (r0a * r0a) for r0a, _, _ in pts]
    ys = [r0a * am for r0a, am, _ in pts]
    ss = [r0a * se for r0a, _, se in pts]
    ws = [1.0 / (s * s) for s in ss]
    sw = sum(ws)
    swx = sum(w * x for w, x in zip(ws, xs))
    swy = sum(w * y for w, y in zip(ws, ys))
    swxx = sum(w * x * x for w, x in zip(ws, xs))
    swxy = sum(w * x * y for w, x, y in zip(ws, xs, ys))
    y_const = swy / sw
    se_const = math.sqrt(1.0 / sw)
    chi2_const = sum(w * (y - y_const) ** 2 for w, y in zip(ws, ys))
    det = sw * swxx - swx * swx
    c0 = (swxx * swy - swx * swxy) / det
    c1 = (sw * swxy - swx * swy) / det
    se_c0 = math.sqrt(swxx / det)
    se_c1 = math.sqrt(sw / det)
    chi2_lin = sum(w * (y - (c0 + c1 * x)) ** 2 for w, x, y in zip(ws, xs, ys))
    pairs = {}
    for (i, j, name) in ((0, 1, "g1_vs_g2"), (1, 2, "g2_vs_g3"), (0, 2, "g1_vs_g3")):
        d = ys[i] - ys[j]
        se = math.hypot(ss[i], ss[j])
        pairs[name] = {"diff": d, "se": se, "z": d / se}
    return {
        "points": [
            {"r0_over_a": pts[k][0], "a_over_r0_sq": xs[k], "am": pts[k][1], "se_am": pts[k][2], "r0_m": ys[k], "se_r0_m": ss[k]}
            for k in range(3)
        ],
        "const_fit": {"r0_m": y_const, "se": se_const, "chi2": chi2_const, "dof": 2},
        "linear_a2_fit": {"r0_m_cont": c0, "se_cont": se_c0, "slope_c1": c1, "se_slope": se_c1, "chi2": chi2_lin, "dof": 1},
        "pairs": pairs,
    }


def check_extrap_bin(extrap_bin: str, pts: List[Tuple[float, float, float]], label: str) -> Dict[str, Any]:
    ref = wls_continuum_3pt(pts)
    args = [extrap_bin]
    for r0a, am, se in pts:
        args.extend([f"{r0a:.6f}", f"{am:.9f}", f"{se:.9f}"])
    res = subprocess.run(args, check=True, capture_output=True, text=True)
    m_c = re.search(r"CONST_FIT r0_m_const=([0-9.eE+-]+) \+/- ([0-9.eE+-]+) chi2=([0-9.eE+-]+)", res.stdout)
    m_l = re.search(r"LINEAR_A2_FIT r0_m_cont=([0-9.eE+-]+) \+/- ([0-9.eE+-]+) slope_c1=([0-9.eE+-]+) \+/- ([0-9.eE+-]+) chi2=([0-9.eE+-]+)", res.stdout)
    if not m_c or not m_l:
        raise RuntimeError(f"Failed to parse su3_continuum_extrap3 output for {label}:\n{res.stdout}")
    checks = [
        ("const_r0m", float(m_c.group(1)), ref["const_fit"]["r0_m"]),
        ("const_se", float(m_c.group(2)), ref["const_fit"]["se"]),
        ("const_chi2", float(m_c.group(3)), ref["const_fit"]["chi2"]),
        ("cont_r0m", float(m_l.group(1)), ref["linear_a2_fit"]["r0_m_cont"]),
        ("cont_se", float(m_l.group(2)), ref["linear_a2_fit"]["se_cont"]),
        ("slope_c1", float(m_l.group(3)), ref["linear_a2_fit"]["slope_c1"]),
        ("slope_se", float(m_l.group(4)), ref["linear_a2_fit"]["se_slope"]),
        ("lin_chi2", float(m_l.group(5)), ref["linear_a2_fit"]["chi2"]),
    ]
    max_diff = max(abs(a - b) for _, a, b in checks)
    if max_diff > 2e-5:
        raise RuntimeError(f"OM-2 vs Python mismatch in {label}: max_diff={max_diff}")
    print(f"  extrap3 [{label}]: cont={ref['linear_a2_fit']['r0_m_cont']:.4f} +/- {ref['linear_a2_fit']['se_cont']:.4f}, const={ref['const_fit']['r0_m']:.4f} +/- {ref['const_fit']['se']:.4f} (chi2_lin={ref['linear_a2_fit']['chi2']:.4f}, max_diff={max_diff:.2e})")
    return ref


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--extrap-bin", required=True)
    ap.add_argument("--write-witness", action="store_true")
    ap.add_argument("--check-witness", action="store_true")
    args = ap.parse_args()

    g1_eval = parse_eval_output((REF_LOGS / "grid1_b585_L12_eval.txt").read_text(encoding="utf-8"))
    g2_eval = parse_eval_output((REF_LOGS / "grid2_b60754_L18_eval.txt").read_text(encoding="utf-8"))
    g3_train = parse_train_output((RAW_LOGS / "grid3_b62662_L24_train.txt").read_text(encoding="utf-8"))
    g3_eval_g1 = parse_eval_output((RAW_LOGS / "grid3_b62662_L24_eval_xfer_g1.txt").read_text(encoding="utf-8"))
    g3_eval_g2 = parse_eval_output((RAW_LOGS / "grid3_b62662_L24_eval_xfer_g2.txt").read_text(encoding="utf-8"))

    # Independent P3 check on Grid 3 discovery & holdout raw logs
    g3_dir = RAW_LOGS / "grid3_b62662_L24"
    disc_p3 = []
    hold_p3 = []
    for i in range(10):
        _, p3s, _ = parse_chain_file(g3_dir / f"chain_{i:02d}.txt")
        disc_p3.append(sum(p3s) / len(p3s))
    for i in range(10, 20):
        _, p3s, _ = parse_chain_file(g3_dir / f"chain_{i:02d}.txt")
        hold_p3.append(sum(p3s) / len(p3s))
    py_disc_p3 = sum(disc_p3) / len(disc_p3)
    py_hold_p3 = sum(hold_p3) / len(hold_p3)
    assert abs(py_disc_p3 - g3_train["p3_mean"]) < 2e-6, f"disc P3 mismatch: {py_disc_p3} vs {g3_train['p3_mean']}"
    assert abs(py_hold_p3 - g3_eval_g1["p3_mean"]) < 2e-6, f"hold P3 mismatch: {py_hold_p3} vs {g3_eval_g1['p3_mean']}"
    print(f"  Grid 3 P3 parity PASS: disc={py_disc_p3:.6f}, hold={py_hold_p3:.6f}")

    # 3-point continuum extrapolations
    r1, r2, r3 = 4.060395, 6.090945, 8.121250
    extrap = {}

    # Outward matched window [0.493, 0.985] r_0: fit_[2..4], fit_[3..6], fit_[4..8]
    g1_loc_out = g1_eval["paired"]["base_vs_local"]["fit_[2..4]"]
    g2_loc_out = g2_eval["paired"]["base_vs_local"]["fit_[3..6]"]
    g3_loc_out = g3_eval_g1["paired"]["base_vs_local"]["fit_[4..8]"]
    extrap["outward_local"] = check_extrap_bin(
        args.extrap_bin,
        [(r1, g1_loc_out["m_tst"], g1_loc_out["se_tst"]),
         (r2, g2_loc_out["m_tst"], g2_loc_out["se_tst"]),
         (r3, g3_loc_out["m_tst"], g3_loc_out["se_tst"])],
        "outward_local",
    )

    # Zero-shot Grid 1 -> all 3 grids outward
    g2_xf1_out = g2_eval["paired"]["base_vs_xfer"]["fit_[3..6]"]
    g3_xf1_out = g3_eval_g1["paired"]["base_vs_xfer"]["fit_[4..8]"]
    extrap["outward_xfer_from_g1"] = check_extrap_bin(
        args.extrap_bin,
        [(r1, g1_loc_out["m_tst"], g1_loc_out["se_tst"]),
         (r2, g2_xf1_out["m_tst"], g2_xf1_out["se_tst"]),
         (r3, g3_xf1_out["m_tst"], g3_xf1_out["se_tst"])],
        "outward_xfer_from_g1",
    )

    # Short-distance window [0, 0.985] r_0: fit_[0..4], fit_[0..6], fit_[0..8]
    g1_loc_0 = g1_eval["paired"]["base_vs_local"]["fit_[0..4]"]
    g2_loc_0 = g2_eval["paired"]["base_vs_local"]["fit_[0..6]"]
    g3_loc_0 = g3_eval_g1["paired"]["base_vs_local"]["fit_[0..8]"]
    extrap["short_local"] = check_extrap_bin(
        args.extrap_bin,
        [(r1, g1_loc_0["m_tst"], g1_loc_0["se_tst"]),
         (r2, g2_loc_0["m_tst"], g2_loc_0["se_tst"]),
         (r3, g3_loc_0["m_tst"], g3_loc_0["se_tst"])],
        "short_local",
    )

    g1_base_0 = g1_eval["paired"]["base_vs_local"]["fit_[0..4]"]
    g2_base_0 = g2_eval["paired"]["base_vs_local"]["fit_[0..6]"]
    g3_base_0 = g3_eval_g1["paired"]["base_vs_local"]["fit_[0..8]"]
    extrap["short_base"] = check_extrap_bin(
        args.extrap_bin,
        [(r1, g1_base_0["m_ref"], g1_base_0["se_ref"]),
         (r2, g2_base_0["m_ref"], g2_base_0["se_ref"]),
         (r3, g3_base_0["m_ref"], g3_base_0["se_ref"])],
        "short_base",
    )

    witness = {
        "experiment": "su3_4d_grid3_blind",
        "preregistration_sha256": sha256_file(EXP_DIR / "PREREGISTRATION.md"),
        "grid3_freeze_sha256": sha256_file(RAW_LOGS / "grid3_b62662_L24_train.txt"),
        "grid3_b62662_L24": {
            "beta": 6.2662,
            "L": 24,
            "t1_gevp": 4,
            "r0_over_a": r3,
            "discovery": g3_train,
            "holdout_xfer_g1": g3_eval_g1,
            "holdout_xfer_g2": g3_eval_g2,
        },
        "continuum_3pt": extrap,
    }

    wpath = EXP_DIR / "witness.json"
    if args.write_witness:
        wpath.write_text(json.dumps(witness, indent=2) + "\n", encoding="utf-8")
        print(f"  Wrote {wpath}")
    if args.check_witness:
        saved = json.loads(wpath.read_text(encoding="utf-8"))
        if saved != witness:
            raise RuntimeError("witness.json mismatch against live replayed outputs")
        print("  witness.json parity: EXACT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
