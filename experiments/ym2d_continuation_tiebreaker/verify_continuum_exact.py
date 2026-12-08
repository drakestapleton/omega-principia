#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""
Exact Python verification oracle for experiments/ym2d_continuation_tiebreaker.

Uses Python 3 standard library only (no third-party packages):
  1. Zero-benchmark-leakage static audit of src/omega_probe_search.om
  2. Exact Machin/Gregory rational enclosure verification for pi
  3. Independent exact fractions.Fraction D=64 dyadic grid enumeration & witness check
  4. Live parity verification against omega_probe_search and omega_benchmark_and_controls
  5. Exact R3 Controls C1-C3 verification (including SE(2) rotated-frame inner products)
  6. 1D Weyl-angle SU(2) heat-kernel quadrature (j_max = 40) and 2D independent-integral
     quadrature of E[W(L)W(P)] across g^2 in {0.1, 0.5, 1.0, 2.0, 5.0}
  7. Strict read-only drift validation against committed witness.json
"""

from __future__ import annotations

import argparse
import json
import math
import os
import platform
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple


COUPLINGS_G2 = [0.1, 0.5, 1.0, 2.0, 5.0]
PI_LO = Fraction(3141592, 1_000_000)
PI_HI = Fraction(3141593, 1_000_000)
H_S_HI = Fraction(886227, 1_000_000)
ARCH_LO = Fraction(223, 71)
ARCH_HI = Fraction(22, 7)


def fail(msg: str) -> None:
    print(f"FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def parse_frac(s: str) -> Fraction:
    s = s.strip()
    return Fraction(s)


def arctan_alternating_bounds(x: Fraction, m: int) -> Tuple[Fraction, Fraction]:
    """
    For 0 < x < 1, alternating Taylor series S_N(x) satisfies:
      S_{2m}(x) < arctan(x) < S_{2m-1}(x).
    Returns (lower, upper).
    """
    s_even = Fraction(0)
    s_odd = Fraction(0)
    xp = x
    x2 = x * x
    for k in range(2 * m):
        term = xp / (2 * k + 1)
        if k % 2 == 0:
            s_even += term
        else:
            s_even -= term
        if k < 2 * m - 1:
            s_odd = s_even
        xp *= x2
    return s_even, s_odd


def verify_pi_enclosure() -> None:
    lo5, hi5 = arctan_alternating_bounds(Fraction(1, 5), 5)
    lo239, hi239 = arctan_alternating_bounds(Fraction(1, 239), 5)
    machin_lo = 4 * (4 * lo5 - hi239)
    machin_hi = 4 * (4 * hi5 - lo239)

    if not (ARCH_LO < PI_LO < machin_lo < machin_hi < PI_HI < ARCH_HI):
        fail("Certified pi enclosure ordering failed against Machin bounds.")
    if not (machin_lo < Fraction(math.pi) < machin_hi):
        fail("math.pi does not lie strictly inside Machin exact rational bracket.")
    if not (PI_LO < Fraction(math.pi) < PI_HI):
        fail("math.pi does not lie strictly inside [3141592/10^6, 3141593/10^6].")
    if not (4 * H_S_HI * H_S_HI >= PI_HI):
        fail("h_S_hi = 886227/10^6 does not satisfy 4 * h_S_hi^2 >= pi_hi.")
    print(
        f"[pi] PASS: Machin bracket [{float(machin_lo):.15f}, {float(machin_hi):.15f}] "
        f"strictly inside [{PI_LO}, {PI_HI}] and Archimedes [{ARCH_LO}, {ARCH_HI}]"
    )


def audit_zero_benchmark_leakage(search_om_path: Path) -> None:
    if not search_om_path.is_file():
        fail(f"Missing search .om source: {search_om_path}")
    text = search_om_path.read_text(encoding="utf-8")

    forbidden_patterns = [
        (r"(?<![0-9.])0?\.94(?![0-9])", "0.94"),
        (r"(?<![0-9.])0?\.02(?![0-9])", "0.02"),
        (r"(?<![0-9])94\s*/\s*100(?![0-9])", "94/100"),
        (r"(?<![0-9])47\s*/\s*50(?![0-9])", "47/50"),
        (r"(?<![0-9])1\s*/\s*50(?![0-9])", "1/50"),
        (r"(?<![0-9])2\s*/\s*100(?![0-9])", "2/100"),
        (r"benchmark", "benchmark"),
    ]
    for pat, label in forbidden_patterns:
        m = re.search(pat, text, flags=re.IGNORECASE)
        if m:
            fail(
                f"Zero-benchmark-leakage audit FAILED on {search_om_path.name}: "
                f"found forbidden token '{label}' (match={m.group(0)!r})"
            )

    # Also check line-by-line pairing of 94 with 100 or 50 anywhere on a line
    for lineno, line in enumerate(text.splitlines(), start=1):
        has_94 = re.search(r"(?<![0-9])94(?![0-9])", line)
        has_denom = re.search(r"(?<![0-9])(100|50)(?![0-9])", line)
        if has_94 and has_denom:
            fail(
                f"Zero-benchmark-leakage audit FAILED on {search_om_path.name}:{lineno}: "
                f"found '94' paired with '{has_denom.group(0)}' in line: {line!r}"
            )
    print(f"[leakage-audit] PASS: {search_om_path.name} contains zero benchmark leakage tokens")


def compile_om_if_needed(src_path: Path, out_bin: Path) -> None:
    system = platform.system()
    omc_env = os.environ.get("OMC")
    if omc_env:
        omc = Path(omc_env)
    elif system == "Darwin":
        omc = Path.home() / ".local/bin/omc"
    else:
        omc = Path.home() / "canon/omega-mv/seed/out/omc"

    if not omc.is_file() or not os.access(omc, os.X_OK):
        fail(f"omc compiler not found or not executable at {omc}")

    src_text = src_path.read_text(encoding="utf-8")
    if system == "Darwin":
        lines = src_text.splitlines()
        if not any(line.strip().startswith("target ") for line in lines[:5]):
            src_text = "target a64macos\n" + src_text

    proc = subprocess.run(
        [str(omc)],
        input=src_text.encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        fail(f"omc compilation failed for {src_path}: {proc.stderr.decode('utf-8', 'replace')}")

    out_bin.write_bytes(proc.stdout)
    out_bin.chmod(0o755)
    if system == "Darwin":
        cs = subprocess.run(
            ["codesign", "-s", "-", "-f", str(out_bin)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if cs.returncode != 0:
            fail(f"codesign failed for {out_bin}: {cs.stderr.decode('utf-8', 'replace')}")


# Exact geometric predicates (SPEC.md Section 4.2)
def is_inside_circle(cx: Fraction, cy: Fraction, r: Fraction) -> bool:
    return r < 1 and (cx * cx + cy * cy) < (1 - r) ** 2


def is_disjoint_circle(cx: Fraction, cy: Fraction, r: Fraction) -> bool:
    return (cx * cx + cy * cy) > (1 + r) ** 2


def is_inside_square(cx: Fraction, cy: Fraction, r: Fraction, pi_lo: Fraction = PI_LO) -> bool:
    ax, ay = abs(cx), abs(cy)
    return 4 * (ax + r) ** 2 < pi_lo and 4 * (ay + r) ** 2 < pi_lo


def disjoint_square_gap(
    cx: Fraction,
    cy: Fraction,
    r: Fraction,
    pi_hi: Fraction = PI_HI,
    h_s_hi: Fraction = H_S_HI,
) -> Optional[Fraction]:
    ax, ay = abs(cx), abs(cy)
    gaps: List[Fraction] = []
    if ax > r and 4 * (ax - r) ** 2 > pi_hi:
        gaps.append((ax - r) ** 2 - pi_hi / 4)
    if ay > r and 4 * (ay - r) ** 2 > pi_hi:
        gaps.append((ay - r) ** 2 - pi_hi / 4)
    if ax > h_s_hi and ay > h_s_hi and (ax - h_s_hi) ** 2 + (ay - h_s_hi) ** 2 > r ** 2:
        gaps.append((ax - h_s_hi) ** 2 + (ay - h_s_hi) ** 2 - r ** 2)
    return max(gaps) if gaps else None


def run_exact_grid_search() -> dict:
    D = 64
    counts_by_k: Dict[int, Dict[str, int]] = {}
    best_overall = None
    best_by_class: Dict[str, tuple] = {}

    for k in (4, 3, 2, 1):
        r = Fraction(k, D)
        cnt_sc = 0
        cnt_cs = 0
        for i in range(-80, 81):
            cx = Fraction(i, D)
            for j in range(-80, 81):
                cy = Fraction(j, D)
                if is_inside_square(cx, cy, r) and is_disjoint_circle(cx, cy, r):
                    cnt_sc += 1
                    margin = min(
                        PI_LO / 4 - (abs(cx) + r) ** 2,
                        PI_LO / 4 - (abs(cy) + r) ** 2,
                        (cx * cx + cy * cy) - (1 + r) ** 2,
                    )
                    key = (r, margin, cx, -abs(cy), cy)
                    cand = ("INSIDE_S_DISJOINT_C", cx, cy, r, margin, i, j, k)
                    if best_overall is None or key > best_overall[0]:
                        best_overall = (key, cand)
                    if "INSIDE_S_DISJOINT_C" not in best_by_class or key > best_by_class["INSIDE_S_DISJOINT_C"][0]:
                        best_by_class["INSIDE_S_DISJOINT_C"] = (key, cand)

                if is_inside_circle(cx, cy, r):
                    gs = disjoint_square_gap(cx, cy, r)
                    if gs is not None:
                        cnt_cs += 1
                        margin = min((1 - r) ** 2 - (cx * cx + cy * cy), gs)
                        key = (r, margin, cx, -abs(cy), cy)
                        cand = ("INSIDE_C_DISJOINT_S", cx, cy, r, margin, i, j, k)
                        if best_overall is None or key > best_overall[0]:
                            best_overall = (key, cand)
                        if "INSIDE_C_DISJOINT_S" not in best_by_class or key > best_by_class["INSIDE_C_DISJOINT_S"][0]:
                            best_by_class["INSIDE_C_DISJOINT_S"] = (key, cand)

        counts_by_k[k] = {"INSIDE_S_DISJOINT_C": cnt_sc, "INSIDE_C_DISJOINT_S": cnt_cs}

    assert best_overall is not None
    w = best_overall[1]
    alt = best_by_class["INSIDE_C_DISJOINT_S"][1]
    if w[:4] != ("INSIDE_S_DISJOINT_C", Fraction(25, 32), Fraction(25, 32), Fraction(1, 16)):
        fail(f"Unexpected grid search winner: {w}")
    if alt[:4] != ("INSIDE_C_DISJOINT_S", Fraction(15, 16), Fraction(0, 1), Fraction(3, 64)):
        fail(f"Unexpected alt witness: {alt}")

    return {
        "counts_by_k": counts_by_k,
        "total_sc": sum(v["INSIDE_S_DISJOINT_C"] for v in counts_by_k.values()),
        "total_cs": sum(v["INSIDE_C_DISJOINT_S"] for v in counts_by_k.values()),
        "primary": w,
        "alt": alt,
    }


def verify_search_binary(search_bin: Path, grid_res: dict) -> str:
    proc = subprocess.run(
        [str(search_bin)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        fail(f"{search_bin} exited with {proc.returncode}:\n{proc.stderr}\n{proc.stdout}")
    out = proc.stdout

    # Parse WITNESS and ALT_WITNESS lines
    m_wit = re.search(
        r"^WITNESS\s+cx=(\S+)\s+cy=(\S+)\s+r=(\S+)\s+class=(\S+)",
        out,
        flags=re.MULTILINE,
    )
    if not m_wit:
        fail(f"Missing WITNESS line in omega_probe_search output:\n{out}")
    w_cx, w_cy, w_r, w_cls = (
        parse_frac(m_wit.group(1)),
        parse_frac(m_wit.group(2)),
        parse_frac(m_wit.group(3)),
        m_wit.group(4),
    )
    if (w_cls, w_cx, w_cy, w_r) != grid_res["primary"][:4]:
        fail(f"omega_probe_search WITNESS {(w_cls, w_cx, w_cy, w_r)} != Python exact {grid_res['primary'][:4]}")

    m_alt = re.search(
        r"^ALT_WITNESS\s+cx=(\S+)\s+cy=(\S+)\s+r=(\S+)\s+class=(\S+)",
        out,
        flags=re.MULTILINE,
    )
    if not m_alt:
        fail(f"Missing ALT_WITNESS line in omega_probe_search output:\n{out}")
    a_cx, a_cy, a_r, a_cls = (
        parse_frac(m_alt.group(1)),
        parse_frac(m_alt.group(2)),
        parse_frac(m_alt.group(3)),
        m_alt.group(4),
    )
    if (a_cls, a_cx, a_cy, a_r) != grid_res["alt"][:4]:
        fail(f"omega_probe_search ALT_WITNESS {(a_cls, a_cx, a_cy, a_r)} != Python exact {grid_res['alt'][:4]}")

    # Verify candidate counts reported in stdout match Python exact counts
    for k, expected in grid_res["counts_by_k"].items():
        sc = expected["INSIDE_S_DISJOINT_C"]
        cs = expected["INSIDE_C_DISJOINT_S"]
        if str(sc) not in out:
            fail(f"Candidate count {sc} (k={k}, INSIDE_S_DISJOINT_C) missing from omega_probe_search stdout")
        if k != 4 and str(cs) not in out:
            fail(f"Candidate count {cs} (k={k}, INSIDE_C_DISJOINT_S) missing from omega_probe_search stdout")
    for tot in (grid_res["total_sc"], grid_res["total_cs"]):
        if str(tot) not in out:
            fail(f"Total candidate count {tot} missing from omega_probe_search stdout")

    # Parse and verify CERT_WITNESS and CERT_ALT_WITNESS exact integer certificates
    m_cert_w = re.search(r"^CERT_WITNESS\s+(.+)$", out, flags=re.MULTILINE)
    if not m_cert_w:
        fail(f"Missing CERT_WITNESS line in omega_probe_search stdout:\n{out}")
    cw_kv = dict(re.findall(r"([A-Za-z0-9_]+)=(-?\d+)", m_cert_w.group(1)))
    required_cw = (
        "inside_S_x_lhs",
        "inside_S_x_rhs",
        "inside_S_y_lhs",
        "inside_S_y_rhs",
        "disjoint_C_lhs",
        "disjoint_C_rhs",
    )
    for k in required_cw:
        if k not in cw_kv:
            fail(f"Missing {k} in CERT_WITNESS line: {m_cert_w.group(0)}")
    cw = {k: int(cw_kv[k]) for k in required_cw}
    d2_pi = 64 * 64 * 1_000_000
    d2 = 64 * 64
    if not (cw["inside_S_x_lhs"] < cw["inside_S_x_rhs"] and cw["inside_S_y_lhs"] < cw["inside_S_y_rhs"]):
        fail(f"CERT_WITNESS inside_S inequalities failed: {cw}")
    if not (cw["disjoint_C_lhs"] > cw["disjoint_C_rhs"]):
        fail(f"CERT_WITNESS disjoint_C inequality failed: {cw}")
    if Fraction(cw["inside_S_x_lhs"], d2_pi) != 4 * (abs(w_cx) + w_r) ** 2:
        fail(f"CERT_WITNESS inside_S_x_lhs Fraction mismatch: {cw['inside_S_x_lhs']}")
    if Fraction(cw["inside_S_y_lhs"], d2_pi) != 4 * (abs(w_cy) + w_r) ** 2:
        fail(f"CERT_WITNESS inside_S_y_lhs Fraction mismatch: {cw['inside_S_y_lhs']}")
    if Fraction(cw["inside_S_x_rhs"], d2_pi) != PI_LO or Fraction(cw["inside_S_y_rhs"], d2_pi) != PI_LO:
        fail(f"CERT_WITNESS inside_S rhs Fraction mismatch against PI_LO")
    if Fraction(cw["disjoint_C_lhs"], d2) != w_cx ** 2 + w_cy ** 2:
        fail(f"CERT_WITNESS disjoint_C_lhs Fraction mismatch: {cw['disjoint_C_lhs']}")
    if Fraction(cw["disjoint_C_rhs"], d2) != (1 + w_r) ** 2:
        fail(f"CERT_WITNESS disjoint_C_rhs Fraction mismatch: {cw['disjoint_C_rhs']}")

    m_cert_a = re.search(r"^CERT_ALT_WITNESS\s+(.+)$", out, flags=re.MULTILINE)
    if not m_cert_a:
        fail(f"Missing CERT_ALT_WITNESS line in omega_probe_search stdout:\n{out}")
    ca_kv = dict(re.findall(r"([A-Za-z0-9_]+)=(-?\d+)", m_cert_a.group(1)))
    required_ca = ("inside_C_lhs", "inside_C_rhs", "disjoint_S_lhs", "disjoint_S_rhs")
    for k in required_ca:
        if k not in ca_kv:
            fail(f"Missing {k} in CERT_ALT_WITNESS line: {m_cert_a.group(0)}")
    ca = {k: int(ca_kv[k]) for k in required_ca}
    if not (ca["inside_C_lhs"] < ca["inside_C_rhs"] and ca["disjoint_S_lhs"] > ca["disjoint_S_rhs"]):
        fail(f"CERT_ALT_WITNESS inequalities failed: {ca}")
    if Fraction(ca["inside_C_lhs"], d2) != a_cx ** 2 + a_cy ** 2:
        fail(f"CERT_ALT_WITNESS inside_C_lhs Fraction mismatch: {ca['inside_C_lhs']}")
    if Fraction(ca["inside_C_rhs"], d2) != (1 - a_r) ** 2:
        fail(f"CERT_ALT_WITNESS inside_C_rhs Fraction mismatch: {ca['inside_C_rhs']}")
    if Fraction(ca["disjoint_S_lhs"], d2_pi) != 4 * (abs(a_cx) - a_r) ** 2:
        fail(f"CERT_ALT_WITNESS disjoint_S_lhs Fraction mismatch: {ca['disjoint_S_lhs']}")
    if Fraction(ca["disjoint_S_rhs"], d2_pi) != PI_HI:
        fail(f"CERT_ALT_WITNESS disjoint_S_rhs Fraction mismatch against PI_HI")

    print(
        f"[search-parity] PASS: omega_probe_search matched Python Fraction search "
        f"(WITNESS=25/32,25/32,1/16; ALT=15/16,0/1,3/64; totals={grid_res['total_sc']}/{grid_res['total_cs']})"
    )
    return out


def verify_controls_and_benchmark(controls_bin: Path) -> str:
    # 1. Exact Fraction check of benchmark (47/50, 0), r = 1/50 under Archimedes & tight brackets
    bx, by, br = Fraction(47, 50), Fraction(0, 1), Fraction(1, 50)
    if not is_inside_circle(bx, by, br):
        fail("Benchmark failed inside_circle")
    if 4 * (abs(bx) - br) ** 2 <= ARCH_HI:
        fail("Benchmark failed Archimedes pi < 22/7 disjointness from square")
    if disjoint_square_gap(bx, by, br, pi_hi=PI_HI) is None:
        fail("Benchmark failed tight pi_hi disjointness from square")

    # 2. Exact Fraction check of R3 Control 1 (semicircle split) across all 4 probes
    probes = [
        ("P*", Fraction(25, 32), Fraction(25, 32), Fraction(1, 16), "INSIDE_S_DISJOINT_C"),
        ("P_alt", Fraction(15, 16), Fraction(0, 1), Fraction(3, 64), "INSIDE_C_DISJOINT_S"),
        ("P_bench", bx, by, br, "INSIDE_C_DISJOINT_S"),
        ("P_ext", Fraction(2, 1), Fraction(0, 1), Fraction(1, 4), "EXTERIOR"),
    ]
    for pname, px, py, pr, expected_cls in probes:
        in_c = is_inside_circle(px, py, pr)
        disj_c = is_disjoint_circle(px, py, pr)
        in_s = is_inside_square(px, py, pr)
        disj_s = disjoint_square_gap(px, py, pr) is not None
        if expected_cls == "INSIDE_S_DISJOINT_C":
            assert in_s and disj_c and not in_c and not disj_s, pname
        elif expected_cls == "INSIDE_C_DISJOINT_S":
            assert in_c and disj_s and not in_s and not disj_c, pname
        elif expected_cls == "EXTERIOR":
            assert disj_c and disj_s and not in_c and not in_s, pname

    # 3. Exact Fraction check of R3 Control 3 (SE(2) rotated-frame inner-product check)
    c, s = Fraction(3, 5), Fraction(4, 5)
    vx, vy = Fraction(7, 4), Fraction(-3, 4)
    if c * c + s * s != 1:
        fail("SE(2) rotation (c,s) is not orthogonal")

    for label, px, py, pr, expected_cls in [
        ("P*", Fraction(25, 32), Fraction(25, 32), Fraction(1, 16), "INSIDE_S_DISJOINT_C"),
        ("P_bench", bx, by, br, "INSIDE_C_DISJOINT_S"),
    ]:
        tx = c * px - s * py + vx
        ty = s * px + c * py + vy
        dx = tx - vx
        dy = ty - vy
        p1 = c * dx + s * dy
        p2 = -s * dx + c * dy
        if (p1, p2) != (px, py):
            fail(f"SE(2) rotated-frame inverse check failed for {label}: {(p1, p2)} != {(px, py)}")
        # Evaluate Section 4.2 predicates in rotated frame (dx^2+dy^2 for C, (p1, p2) for S)
        rot_in_c = pr < 1 and (dx * dx + dy * dy) < (1 - pr) ** 2
        rot_disj_c = (dx * dx + dy * dy) > (1 + pr) ** 2
        rot_in_s = is_inside_square(p1, p2, pr)
        rot_disj_s = disjoint_square_gap(p1, p2, pr) is not None
        if expected_cls == "INSIDE_S_DISJOINT_C":
            if not (rot_in_s and rot_disj_c):
                fail(f"SE(2) rotated predicate failed for {label}")
        else:
            if not (rot_in_c and rot_disj_s):
                fail(f"SE(2) rotated predicate failed for {label}")

    # 4. Run controls binary and check stdout
    proc = subprocess.run(
        [str(controls_bin)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        fail(f"{controls_bin} exited with {proc.returncode}:\n{proc.stderr}\n{proc.stdout}")
    out = proc.stdout

    # Check key structured lines and values in controls stdout
    m_bm = re.search(r"^BENCHMARK_CHECK\s+(.+)$", out, flags=re.MULTILINE)
    if not m_bm:
        fail(f"Missing BENCHMARK_CHECK line in omega_benchmark_and_controls stdout:\n{out}")
    bm_line = m_bm.group(1)
    bm_kv = dict(re.findall(r"([A-Za-z0-9_]+)=([A-Za-z0-9_/(),.-]+)", bm_line))
    if bm_kv.get("class") != "INSIDE_C_DISJOINT_S" or bm_kv.get("status") != "PASS":
        fail(f"BENCHMARK_CHECK failed: {bm_line}")
    if int(bm_kv["insideC_lhs"]) >= int(bm_kv["insideC_rhs"]):
        fail("BENCHMARK_CHECK insideC inequality failed")
    if Fraction(int(bm_kv["insideC_lhs"]), 2500) != bx ** 2 + by ** 2 or Fraction(int(bm_kv["insideC_rhs"]), 2500) != (1 - br) ** 2:
        fail("BENCHMARK_CHECK insideC Fraction mismatch")
    if int(bm_kv["arch_lhs"]) <= int(bm_kv["arch_rhs"]) or (int(bm_kv["arch_lhs"]), int(bm_kv["arch_rhs"])) != (59248, 55000):
        fail("BENCHMARK_CHECK Archimedes certificate mismatch")
    if int(bm_kv["tight_lhs"]) <= int(bm_kv["tight_rhs"]):
        fail("BENCHMARK_CHECK tight certificate inequality failed")
    if Fraction(int(bm_kv["tight_lhs"]), 2500 * 1_000_000) != 4 * (abs(bx) - br) ** 2 or Fraction(int(bm_kv["tight_rhs"]), 2500 * 1_000_000) != PI_HI:
        fail("BENCHMARK_CHECK tight certificate Fraction mismatch")

    required_lines = [
        "COMPARE_WITNESS",
        "COMPARE_ALT_WITNESS",
        "CONTROL1_SEMICIRCLE_SPLIT",
        "CONTROL2_EXTERIOR_PROBE",
        "CONTROL3_SE2_ISOMETRY",
        "NEG_CTRL_A",
        "NEG_CTRL_B",
        "NEG_CTRL_C",
        "NEG_CTRL_D",
        "BENCHMARK_AND_CONTROLS_STATUS PASS",
    ]
    for marker in required_lines:
        if marker not in out:
            fail(f"Expected {marker!r} missing from omega_benchmark_and_controls stdout:\n{out}")

    for line in out.splitlines():
        if line.startswith(("COMPARE_", "CONTROL", "NEG_CTRL_")):
            if "status=PASS" not in line:
                fail(f"Control/comparison line did not report status=PASS: {line}")

    # Check that no FAIL line appears
    if re.search(r"\bFAIL\b", out):
        fail(f"omega_benchmark_and_controls stdout reported a FAIL line:\n{out}")

    print("[controls-parity] PASS: benchmark (47/50, 0, 1/50), R3 Controls C1-C3, and negative controls verified")
    return out


# Weyl-angle SU(2) heat-kernel quadrature
def heat_kernel_su2(theta: float, area: float, g2: float, j_max: int = 40) -> float:
    s = math.sin(theta)
    total = 0.0
    for two_j in range(0, 2 * j_max + 1):
        j = 0.5 * two_j
        dim = two_j + 1
        if abs(s) < 1e-14:
            chi = float(dim) if theta < 1.0 else float(((-1) ** two_j) * dim)
        else:
            chi = math.sin(dim * theta) / s
        total += dim * chi * math.exp(-0.5 * g2 * j * (j + 1.0) * area)
    return total


def weyl_haar_weight(theta: float) -> float:
    return (2.0 / math.pi) * (math.sin(theta) ** 2)


def simpson_1d(func, a: float, b: float, n: int) -> float:
    h = (b - a) / n
    acc = func(a) + func(b)
    for idx in range(1, n):
        x = a + idx * h
        acc += (4.0 if idx % 2 == 1 else 2.0) * func(x)
    return acc * h / 3.0


def closed_form_var_p(x: float) -> float:
    if x < 1e-3:
        s = 0.0
        fact = 1.0
        xk = x
        p34 = 0.75
        for k in range(2, 15):
            fact *= k
            xk *= x
            p34 *= 0.75
            sign = 1.0 if k % 2 == 0 else -1.0
            s += sign * (xk / fact) * (0.75 - p34)
        return s
    return 0.25 * (1.0 + 3.0 * math.exp(-x)) - math.exp(-0.75 * x)


def closed_form_cov_nested(area_L: float, area_P: float, g2: float) -> dict:
    area_ann = area_L - area_P
    ew_L = math.exp(-0.375 * g2 * area_L)
    ew_P = math.exp(-0.375 * g2 * area_P)
    var_P = closed_form_var_p(g2 * area_P)
    hk_factor = math.exp(-0.375 * g2 * area_ann)
    cov_nested = hk_factor * var_P
    return {
        "ew_L": ew_L,
        "ew_P": ew_P,
        "var_P": var_P,
        "hk_factor": hk_factor,
        "cov_nested": cov_nested,
    }


def verify_weyl_quadrature() -> Dict[str, List[dict]]:
    area_L = math.pi
    probes = [
        ("primary_witness", Fraction(1, 16)),
        ("alt_witness", Fraction(3, 64)),
        ("benchmark", Fraction(1, 50)),
    ]
    n1 = 256
    n2 = 128
    h2 = math.pi / n2
    u_nodes = (-1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0))

    results: Dict[str, List[dict]] = {}
    max_err_1d = 0.0
    max_err_2d = 0.0

    for name, r_frac in probes:
        r = float(r_frac)
        area_P = math.pi * r * r
        area_ann = area_L - area_P
        probe_rows = []
        for g2 in COUPLINGS_G2:
            cf = closed_form_cov_nested(area_L, area_P, g2)

            # 1D quadrature on [0, pi]
            norm_P = simpson_1d(
                lambda t: heat_kernel_su2(t, area_P, g2, 40) * weyl_haar_weight(t),
                0.0,
                math.pi,
                n1,
            )
            ew_P_num = simpson_1d(
                lambda t: math.cos(t) * heat_kernel_su2(t, area_P, g2, 40) * weyl_haar_weight(t),
                0.0,
                math.pi,
                n1,
            )
            ew2_P_num = simpson_1d(
                lambda t: (math.cos(t) ** 2) * heat_kernel_su2(t, area_P, g2, 40) * weyl_haar_weight(t),
                0.0,
                math.pi,
                n1,
            )
            ew_B_num = simpson_1d(
                lambda t: math.cos(t) * heat_kernel_su2(t, area_ann, g2, 40) * weyl_haar_weight(t),
                0.0,
                math.pi,
                n1,
            )
            var_P_num = ew2_P_num - ew_P_num * ew_P_num
            cov_1d = ew_B_num * var_P_num

            # 2D independent-integral quadrature E[h_B tensor h_P]
            kb_vals = []
            for ib in range(n2 + 1):
                wb = (1.0 if (ib == 0 or ib == n2) else (4.0 if ib % 2 == 1 else 2.0)) * h2 / 3.0
                tb = ib * h2
                kb_vals.append((wb * heat_kernel_su2(tb, area_ann, g2, 40) * weyl_haar_weight(tb), math.cos(tb), math.sin(tb)))

            kp_vals = []
            for ip in range(n2 + 1):
                wp = (1.0 if (ip == 0 or ip == n2) else (4.0 if ip % 2 == 1 else 2.0)) * h2 / 3.0
                tp = ip * h2
                kp_vals.append((wp * heat_kernel_su2(tp, area_P, g2, 40) * weyl_haar_weight(tp), math.cos(tp), math.sin(tp)))

            ewL_wP_2d = 0.0
            for wkb, cb, sb in kb_vals:
                inner = 0.0
                for wkp, cp, sp in kp_vals:
                    u_avg = 0.0
                    for u in u_nodes:
                        wL = cb * cp - sb * sp * u
                        u_avg += 0.5 * (wL * cp)
                    inner += wkp * u_avg
                ewL_wP_2d += wkb * inner

            cov_2d = ewL_wP_2d - (ew_B_num * ew_P_num) * ew_P_num

            err_1d = abs(cov_1d - cf["cov_nested"])
            err_2d = abs(cov_2d - cf["cov_nested"])
            max_err_1d = max(max_err_1d, err_1d)
            max_err_2d = max(max_err_2d, err_2d)

            if abs(norm_P - 1.0) >= 1e-12:
                fail(f"Haar normalization failed for {name} g2={g2}: norm_P={norm_P}")
            if not (cf["cov_nested"] > 0.0 and cov_1d > 0.0 and cov_2d > 0.0):
                fail(f"Nested covariance not strictly positive for {name} g2={g2}")
            if err_1d >= 1e-12 or err_2d >= 1e-12:
                fail(
                    f"Quadrature mismatch >= 1e-12 for {name} g2={g2}: "
                    f"err_1d={err_1d:.3e}, err_2d={err_2d:.3e}"
                )

            probe_rows.append({"g2": g2, **cf, "cov_1d": cov_1d, "cov_2d": cov_2d})
        results[name] = probe_rows

    print(
        f"[weyl-quadrature] PASS: 1D (j_max=40) & 2D independent-integral quadrature match "
        f"closed-form Cov_nested across g^2={COUPLINGS_G2} "
        f"(max_err_1d={max_err_1d:.3e}, max_err_2d={max_err_2d:.3e} < 1e-12)"
    )
    return results


def validate_witness_json(witness_path: Path, grid_res: dict, quad_res: Dict[str, List[dict]]) -> None:
    if not witness_path.is_file():
        fail(f"Missing witness.json at {witness_path}")
    data = json.loads(witness_path.read_text(encoding="utf-8"))

    # Check pi enclosure
    pi_enc = data["pi_enclosure"]
    if parse_frac(pi_enc["archimedes"]["lo"]) != ARCH_LO or parse_frac(pi_enc["archimedes"]["hi"]) != ARCH_HI:
        fail("witness.json Archimedes bracket drift")
    if parse_frac(pi_enc["certified_tight"]["lo"]) != PI_LO or parse_frac(pi_enc["certified_tight"]["hi"]) != PI_HI:
        fail("witness.json tight pi bracket drift")
    if parse_frac(pi_enc["certified_tight"]["h_S_hi"]) != H_S_HI:
        fail("witness.json h_S_hi drift")

    # Check search grid counts
    sg = data["search_grid"]
    if sg["denominator"] != 64 or sg["i_range"] != [-80, 80] or sg["j_range"] != [-80, 80] or sg["k_values"] != [4, 3, 2, 1]:
        fail("witness.json search_grid parameters drift")
    for k, exp_counts in grid_res["counts_by_k"].items():
        row = sg["counts_by_k"][str(k)]
        if parse_frac(row["r"]) != Fraction(k, 64):
            fail(f"witness.json counts_by_k[{k}].r drift")
        if row["INSIDE_S_DISJOINT_C"] != exp_counts["INSIDE_S_DISJOINT_C"]:
            fail(f"witness.json counts_by_k[{k}].INSIDE_S_DISJOINT_C drift")
        if row["INSIDE_C_DISJOINT_S"] != exp_counts["INSIDE_C_DISJOINT_S"]:
            fail(f"witness.json counts_by_k[{k}].INSIDE_C_DISJOINT_S drift")
    if sg["totals"]["INSIDE_S_DISJOINT_C"] != grid_res["total_sc"] or sg["totals"]["INSIDE_C_DISJOINT_S"] != grid_res["total_cs"]:
        fail("witness.json search_grid.totals drift")

    # Check primary witness
    pw = data["primary_witness"]
    p_cls, p_cx, p_cy, p_r, p_margin, p_i, p_j, p_k = grid_res["primary"]
    if (pw["class"], parse_frac(pw["cx"]), parse_frac(pw["cy"]), parse_frac(pw["r"])) != (p_cls, p_cx, p_cy, p_r):
        fail("witness.json primary_witness coordinate/class drift")
    if parse_frac(pw["margin_exact"]) != p_margin:
        fail("witness.json primary_witness.margin_exact drift")
    if pw["grid_coords"] != {"D": 64, "i": p_i, "j": p_j, "k": p_k}:
        fail("witness.json primary_witness.grid_coords drift")
    cert_s = pw["certificates"]["inside_S"]
    if parse_frac(cert_s["lhs"]) != 4 * (abs(p_cx) + p_r) ** 2 or parse_frac(cert_s["rhs"]) != PI_LO:
        fail("witness.json primary_witness.certificates.inside_S drift")
    cert_c = pw["certificates"]["disjoint_C"]
    if parse_frac(cert_c["lhs"]) != p_cx ** 2 + p_cy ** 2 or parse_frac(cert_c["rhs"]) != (1 + p_r) ** 2:
        fail("witness.json primary_witness.certificates.disjoint_C drift")

    # Check alt witness
    aw = data["alt_witness"]
    a_cls, a_cx, a_cy, a_r, a_margin, a_i, a_j, a_k = grid_res["alt"]
    if (aw["class"], parse_frac(aw["cx"]), parse_frac(aw["cy"]), parse_frac(aw["r"])) != (a_cls, a_cx, a_cy, a_r):
        fail("witness.json alt_witness coordinate/class drift")
    if parse_frac(aw["margin_exact"]) != a_margin:
        fail("witness.json alt_witness.margin_exact drift")
    if aw["grid_coords"] != {"D": 64, "i": a_i, "j": a_j, "k": a_k}:
        fail("witness.json alt_witness.grid_coords drift")

    # Check benchmark
    bm = data["benchmark"]
    bx, by, br = Fraction(47, 50), Fraction(0, 1), Fraction(1, 50)
    if (bm["class"], parse_frac(bm["cx"]), parse_frac(bm["cy"]), parse_frac(bm["r"])) != ("INSIDE_C_DISJOINT_S", bx, by, br):
        fail("witness.json benchmark coordinate/class drift")
    if parse_frac(bm["certificates"]["inside_C"]["lhs"]) != bx ** 2 + by ** 2:
        fail("witness.json benchmark inside_C lhs drift")
    if parse_frac(bm["certificates"]["inside_C"]["rhs"]) != (1 - br) ** 2:
        fail("witness.json benchmark inside_C rhs drift")
    if parse_frac(bm["certificates"]["disjoint_S_archimedes"]["lhs"]) != 4 * (abs(bx) - br) ** 2:
        fail("witness.json benchmark disjoint_S_archimedes lhs drift")
    if parse_frac(bm["certificates"]["disjoint_S_archimedes"]["rhs"]) != ARCH_HI:
        fail("witness.json benchmark disjoint_S_archimedes rhs drift")

    # Check covariance predictions across g^2 in {0.1, 0.5, 1.0, 2.0, 5.0}
    cp = data["covariance_predictions"]
    if cp["couplings_g2"] != COUPLINGS_G2:
        fail("witness.json covariance_predictions.couplings_g2 drift")
    for key in ("primary_witness", "alt_witness", "benchmark"):
        rows_json = cp[key]
        rows_calc = quad_res[key]
        if len(rows_json) != len(rows_calc):
            fail(f"witness.json covariance_predictions.{key} length drift")
        for rj, rc in zip(rows_json, rows_calc):
            if rj["g2"] != rc["g2"]:
                fail(f"witness.json covariance_predictions.{key} g2 drift")
            if rj["cov_disjoint"] != 0.0:
                fail(f"witness.json covariance_predictions.{key} cov_disjoint != 0.0")
            for field in ("ew_L", "ew_P", "var_P", "hk_factor", "cov_nested"):
                if abs(rj[field] - rc[field]) > 1e-15:
                    fail(
                        f"witness.json drift in {key}[g2={rj['g2']}].{field}: "
                        f"{rj[field]} vs {rc[field]}"
                    )

    # Check controls C1-C3
    ctrls = data["controls"]
    if ctrls["C1_semicircle_split"]["status"] != "VERIFIED":
        fail("witness.json C1 status drift")
    c2 = ctrls["C2_exterior_probe"]
    if (parse_frac(c2["cx"]), parse_frac(c2["cy"]), parse_frac(c2["r"])) != (Fraction(2, 1), Fraction(0, 1), Fraction(1, 4)):
        fail("witness.json C2 exterior probe coordinates drift")
    if c2["cov_C"] != 0.0 or c2["cov_S"] != 0.0 or not c2["cases_remain_tied"]:
        fail("witness.json C2 covariance/tie status drift")
    c3 = ctrls["C3_se2_isometry"]
    if [parse_frac(x) for x in c3["rotation_cs"]] != [Fraction(3, 5), Fraction(4, 5)]:
        fail("witness.json C3 rotation_cs drift")
    if [parse_frac(x) for x in c3["translation_v"]] != [Fraction(7, 4), Fraction(-3, 4)]:
        fail("witness.json C3 translation_v drift")
    if (parse_frac(c3["primary_transformed"]["cx"]), parse_frac(c3["primary_transformed"]["cy"])) != (Fraction(51, 32), Fraction(11, 32)):
        fail("witness.json C3 primary_transformed drift")
    if (parse_frac(c3["benchmark_transformed"]["cx"]), parse_frac(c3["benchmark_transformed"]["cy"])) != (Fraction(1157, 500), Fraction(1, 500)):
        fail("witness.json C3 benchmark_transformed drift")

    # Check Paper 7 & provenance tags
    if not data.get("paper7_mdc_summary") or not data.get("provenance_tags", {}).get("imported") or not data.get("provenance_tags", {}).get("omega_established"):
        fail("witness.json missing paper7_mdc_summary or provenance_tags")

    print(f"[witness.json] PASS: zero drift against exact Fraction values, quadrature, and live .om binaries")


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact Python oracle for ym2d_continuation_tiebreaker")
    parser.add_argument("--search-bin", type=Path, default=None, help="Path to compiled omega_probe_search binary")
    parser.add_argument("--controls-bin", type=Path, default=None, help="Path to compiled omega_benchmark_and_controls binary")
    args = parser.parse_args()

    exp_dir = Path(__file__).resolve().parent
    search_om = exp_dir / "src" / "omega_probe_search.om"
    controls_om = exp_dir / "src" / "omega_benchmark_and_controls.om"
    witness_path = exp_dir / "witness.json"

    # 1. Zero benchmark leakage audit
    audit_zero_benchmark_leakage(search_om)

    # 2. Exact pi enclosure check
    verify_pi_enclosure()

    # 3. Independent exact Fraction grid search
    grid_res = run_exact_grid_search()

    # 4. Run binaries (compiling into TemporaryDirectory if omitted)
    with tempfile.TemporaryDirectory() as tmpdir_str:
        tmpdir = Path(tmpdir_str)
        search_bin = args.search_bin
        if search_bin is None:
            search_bin = tmpdir / "omega_probe_search"
            compile_om_if_needed(search_om, search_bin)

        controls_bin = args.controls_bin
        if controls_bin is None:
            controls_bin = tmpdir / "omega_benchmark_and_controls"
            compile_om_if_needed(controls_om, controls_bin)

        verify_search_binary(search_bin, grid_res)
        verify_controls_and_benchmark(controls_bin)

    # 5. Numerical 1D Weyl-angle & 2D independent-integral quadrature
    quad_res = verify_weyl_quadrature()

    # 6. Static witness.json drift validation (read-only)
    validate_witness_json(witness_path, grid_res, quad_res)

    print("ALL PYTHON EXACT ORACLE CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
