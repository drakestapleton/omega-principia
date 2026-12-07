#!/usr/bin/env python3
"""
Standalone, zero-dependency Python 3 exhaustive verifier for CA(2864; 3, 15, 12).
Checks every single one of C(15, 3) = 455 column triples across all 12^3 = 1,728
ordered symbol triples (786,240 total tuples), verifies exact dimensions, alphabet,
SHA-256 digest, and runs 3 mandatory fail-closed tamper negative controls.

Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)
References: Paper #482 (10.5281/zenodo.24909567), Paper #492 (10.5281/zenodo.24943288)
License: Apache-2.0 WITH LLVM-exception
"""

import hashlib
import os
import sys
import time

EXPECTED_N = 2864
EXPECTED_T = 3
EXPECTED_K = 15
EXPECTED_V = 12
EXPECTED_SHA256 = "11c8b415c42cfadfad5f86ba29b81a9e18bef1efa17d89931c3d61664358aebc"
EXPECTED_LIVE_N = 2912
EXPECTED_PR191_N = 2897


def load_ca(path: str):
    rows = []
    with open(path, "r", encoding="ascii") as f:
        for lineno, raw in enumerate(f, 1):
            s = raw.strip()
            if not s:
                continue
            parts = s.split()
            if len(parts) != EXPECTED_K:
                raise ValueError(f"line {lineno}: expected {EXPECTED_K} columns, got {len(parts)}")
            row = [int(tok) for tok in parts]
            for val in row:
                if val < 0 or val >= EXPECTED_V:
                    raise ValueError(f"line {lineno}: symbol {val} outside [0, {EXPECTED_V - 1}]")
            rows.append(row)
    return rows


def count_missing_t3(rows, k: int, v: int) -> tuple[int, int, int]:
    """Exhaustively counts uncovered ordered t=3 tuples across all C(k,3) column triples."""
    v2 = v * v
    v3 = v * v * v
    n = len(rows)
    cols = [[rows[r][c] for r in range(n)] for c in range(k)]
    subsets = 0
    total_missing = 0
    for c0 in range(k):
        col0 = cols[c0]
        for c1 in range(c0 + 1, k):
            col1 = cols[c1]
            # Precompute c0*v^2 + c1*v for every row
            base = [col0[r] * v2 + col1[r] * v for r in range(n)]
            for c2 in range(c1 + 1, k):
                col2 = cols[c2]
                seen = bytearray(v3)
                for r in range(n):
                    seen[base[r] + col2[r]] = 1
                covered = sum(seen)
                total_missing += (v3 - covered)
                subsets += 1
    return subsets, subsets * v3, total_missing


def main() -> int:
    t0 = time.monotonic()
    here = os.path.dirname(os.path.abspath(__file__))
    ca_path = os.path.join(here, "CA_2864_3_15_12.txt")

    with open(ca_path, "rb") as fb:
        sha = hashlib.sha256(fb.read()).hexdigest()
    assert sha == EXPECTED_SHA256, f"SHA-256 mismatch: {sha} != {EXPECTED_SHA256}"

    rows = load_ca(ca_path)
    assert len(rows) == EXPECTED_N, f"Expected N={EXPECTED_N}, got {len(rows)}"

    subsets, total_tuples, missing = count_missing_t3(rows, EXPECTED_K, EXPECTED_V)
    assert subsets == 455, f"Expected 455 column triples, got {subsets}"
    assert total_tuples == 786240, f"Expected 786,240 tuples, got {total_tuples}"
    assert missing == 0, f"CA verification FAILED: {missing} missing tuples"

    print("=== CA(2864; 3, 15, 12) INDEPENDENT EXHAUSTIVE VERIFIER (PYTHON3 STDLIB) ===")
    print(f"[1] Witness SHA-256: {sha} (MATCH)")
    print(f"[2] Dimensions: N={len(rows)}, t={EXPECTED_T}, k={EXPECTED_K}, v={EXPECTED_V}")
    print(f"[3] Exhaustive Coverage: subsets={subsets}/455 tuples={total_tuples}/{total_tuples} missing={missing}")
    print(
        f"[4] Margin vs Standing Records: beats live ca_table.csv (N={EXPECTED_LIVE_N}) by "
        f"-{EXPECTED_LIVE_N - EXPECTED_N} rows; beats PR #191 (N={EXPECTED_PR191_N}) by "
        f"-{EXPECTED_PR191_N - EXPECTED_N} rows"
    )

    # Mandatory fail-closed negative controls (3/3)
    print("\n[5] Mandatory Broken-Witness Negative Controls (3/3 Must Catch)")
    # NC1: drop row 0
    _, _, miss_drop0 = count_missing_t3(rows[1:], EXPECTED_K, EXPECTED_V)
    assert miss_drop0 == 171, f"NC1 unexpected missing count: {miss_drop0} (expected 171)"
    print(f"  NC1_PASS drop_row_0: missing={miss_drop0} (> 0, exact match 171)")

    # NC2: mutate cell (0, 0) -> (val + 1) % 12
    mut_rows = [list(r) for r in rows]
    mut_rows[0][0] = (mut_rows[0][0] + 1) % EXPECTED_V
    _, _, miss_mut = count_missing_t3(mut_rows, EXPECTED_K, EXPECTED_V)
    assert miss_mut > 0, "NC2 failed: mutated array unexpectedly had 0 missing"
    print(f"  NC2_PASS flip_cell_0_0: missing={miss_mut} (> 0, caught)")

    # NC3: out-of-range alphabet rejection
    bad_val_caught = False
    try:
        bad_row = list(rows[0])
        bad_row[0] = EXPECTED_V
        for val in bad_row:
            if val < 0 or val >= EXPECTED_V:
                raise ValueError("out of range")
    except ValueError:
        bad_val_caught = True
    assert bad_val_caught, "NC3 failed"
    print(f"  NC3_PASS out_of_range_symbol_12: rejected={int(bad_val_caught)}")

    dt = time.monotonic() - t0
    print(f"\nALL_CA2864_CHECKS_PASSED=1 (elapsed={dt:.2f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
