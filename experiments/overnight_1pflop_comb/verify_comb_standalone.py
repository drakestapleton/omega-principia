#!/usr/bin/env python3
r"""
Zero-dependency standalone brute-force verifier for combinatorial world records
in experiments/overnight_1pflop_comb/:
  1. Signed Difference Sets SDS(v, k, lambda, G) over finite abelian groups G
     (exact group-ring identity D * D^{-1} = (k - lambda)*0 + lambda*G, i.e.
      sum_{g in G} x[g] * x[g + d] == lambda for all d in G \ {0}, x in {-1, 0, +1}^G).
  2. Unrestricted q-ary error-correcting codes A_q(n, d).

Usage:
  python3 verify_comb_standalone.py records/sds_live2026_records_w1.json [--negative-control]
"""

import itertools
import json
import math
import sys
from pathlib import Path


def decode_group_elem(idx: int, mods: list[int]) -> tuple[int, ...]:
    coords = []
    cur = idx
    for m in reversed(mods):
        coords.append(cur % m)
        cur //= m
    return tuple(reversed(coords))


def encode_group_elem(coords: tuple[int, ...], mods: list[int]) -> int:
    val = 0
    for c, m in zip(coords, mods):
        val = val * m + c
    return val


def verify_sds_record(rec: dict, verbose: bool = True) -> tuple[bool, str]:
    mods = rec["group_mods"]
    v = rec["v"]
    k = rec["k"]
    lam = rec["lambda"]
    P_idx = rec["P_indices"]
    N_idx = rec["N_indices"]

    prod = 1
    for m in mods:
        if not isinstance(m, int) or m <= 0:
            return False, f"invalid group modulus {m}"
        prod *= m
    if prod != v:
        return False, f"prod(mods)={prod} != v={v}"

    if len(P_idx) + len(N_idx) != k:
        return False, f"|P|+|N|={len(P_idx)+len(N_idx)} != k={k}"

    if len(set(P_idx)) != len(P_idx):
        return False, "duplicate element in P"
    if len(set(N_idx)) != len(N_idx):
        return False, "duplicate element in N"
    if set(P_idx) & set(N_idx):
        return False, "P and N are not disjoint"

    for g in P_idx + N_idx:
        if not isinstance(g, int) or g < 0 or g >= v:
            return False, f"element index {g} out of range [0, {v})"

    # Check algebraic necessary identity (|P| - |N|)^2 == lambda*(v - 1) + k
    s = len(P_idx) - len(N_idx)
    if s * s != lam * (v - 1) + k:
        return False, f"sum-square mismatch: ({s})^2 != {lam}*{v-1}+{k}"

    # Build exact group map x: G -> {-1, 0, +1}
    elems = list(itertools.product(*[range(m) for m in mods]))
    x = {e: 0 for e in elems}
    for g in P_idx:
        x[decode_group_elem(g, mods)] = 1
    for g in N_idx:
        x[decode_group_elem(g, mods)] = -1

    # Verify optional coordinate representation matches mixed-radix decoding
    if "P_coords" in rec:
        expected_P = [list(decode_group_elem(g, mods)) for g in P_idx]
        if rec["P_coords"] != expected_P:
            return False, "P_coords mismatch"
    if "N_coords" in rec:
        expected_N = [list(decode_group_elem(g, mods)) for g in N_idx]
        if rec["N_coords"] != expected_N:
            return False, "N_coords mismatch"

    # Exhaustive brute-force group-ring autocorrelation over all d in G
    zero = tuple(0 for _ in mods)
    a0 = sum(x[e] * x[e] for e in elems)
    if a0 != k:
        return False, f"A(0)={a0} != k={k}"

    mismatches = 0
    first_bad = None
    for d in elems:
        if d == zero:
            continue
        acc = 0
        for e in elems:
            ed = tuple((e[i] + d[i]) % mods[i] for i in range(len(mods)))
            acc += x[e] * x[ed]
        if acc != lam:
            mismatches += 1
            if first_bad is None:
                first_bad = (d, acc)

    if mismatches > 0:
        return False, f"{mismatches} autocorrelation mismatches (first: d={first_bad[0]} got {first_bad[1]} != {lam})"

    return True, f"PASS v={v} k={k} lam={lam} G={mods} |P|={len(P_idx)} |N|={len(N_idx)} all {v-1} shifts=={lam}"


def run_sds_negative_controls(rec: dict) -> tuple[bool, list[str]]:
    logs = []
    v = rec["v"]
    P = list(rec["P_indices"])
    N = list(rec["N_indices"])
    used = set(P) | set(N)
    zeros = [g for g in range(v) if g not in used]

    mutants = []
    # 1. Drop one +1 element (breaks |P|+|N|=k and autocorrelation)
    m1 = dict(rec, P_indices=P[:-1], P_coords=rec["P_coords"][:-1] if "P_coords" in rec else None)
    mutants.append(("drop_P", m1))

    # 2. Flip one +1 to -1 (preserves k, breaks s and autocorrelation)
    m2 = dict(rec, P_indices=P[:-1], N_indices=N + [P[-1]])
    m2.pop("P_coords", None)
    m2.pop("N_coords", None)
    mutants.append(("flip_sign", m2))

    # 3. Swap one +1 with a 0 element (preserves |P|, |N|, k, breaks autocorrelation)
    if zeros:
        m3 = dict(rec, P_indices=P[:-1] + [zeros[0]])
        m3.pop("P_coords", None)
        mutants.append(("swap_P_zero", m3))

    # 4. Wrong lambda (lam + 1)
    m4 = dict(rec, **{"lambda": rec["lambda"] + 1})
    mutants.append(("wrong_lambda", m4))

    # 5. Overlap P and N (disjointness violation)
    m5 = dict(rec, N_indices=N[:-1] + [P[0]])
    m5.pop("N_coords", None)
    mutants.append(("overlap_PN", m5))

    all_rejected = True
    for name, mut in mutants:
        ok, msg = verify_sds_record(mut, verbose=False)
        if ok:
            all_rejected = False
            logs.append(f"  NEG_CTRL FAIL (unexpectedly accepted): {name} -> {msg}")
        else:
            logs.append(f"  NEG_CTRL REJECTED (expected): {name} -> {msg}")
    return all_rejected, logs


def verify_code_record(rec: dict) -> tuple[bool, str]:
    q = rec["q"]
    n = rec["n"]
    d = rec["d"]
    words = rec["codewords"]
    M = len(words)
    if M == 0:
        return False, "empty code"
    for idx, w in enumerate(words):
        if len(w) != n:
            return False, f"word {idx} len {len(w)} != {n}"
        for sym in w:
            if not isinstance(sym, int) or sym < 0 or sym >= q:
                return False, f"word {idx} invalid symbol {sym}"
    min_d = n + 1
    for i in range(M):
        wi = words[i]
        for j in range(i + 1, M):
            wj = words[j]
            hd = sum(1 for a, b in zip(wi, wj) if a != b)
            if hd < min_d:
                min_d = hd
            if hd < d:
                return False, f"d_H(w[{i}], w[{j}]) = {hd} < {d}"
    return True, f"PASS A_{q}({n},{d}) >= {M} (min_d={min_d})"


def main() -> int:
    args = sys.argv[1:]
    neg_ctrl = "--negative-control" in args
    files = [a for a in args if not a.startswith("-")]
    if not files:
        print("Usage: verify_comb_standalone.py <record.json> [...] [--negative-control]")
        return 2

    total_pass = 0
    total_fail = 0
    total_neg_ok = 0
    total_neg_bad = 0

    for fp in files:
        data = json.loads(Path(fp).read_text())
        records = data if isinstance(data, list) else [data]
        for rec in records:
            rid = rec.get("id", fp)
            if "group_mods" in rec and "P_indices" in rec:
                ok, msg = verify_sds_record(rec)
                print(f"[{rid}] {msg}")
                if ok:
                    total_pass += 1
                else:
                    total_fail += 1
                if neg_ctrl:
                    nok, nlogs = run_sds_negative_controls(rec)
                    if nok:
                        total_neg_ok += len(nlogs)
                    else:
                        total_neg_bad += 1
                        for line in nlogs:
                            print(line)
            elif "codewords" in rec:
                ok, msg = verify_code_record(rec)
                print(f"[{rid}] {msg}")
                if ok:
                    total_pass += 1
                else:
                    total_fail += 1
            else:
                print(f"[{rid}] FAIL: unknown record format")
                total_fail += 1

    print(
        f"SUMMARY: records_pass={total_pass} records_fail={total_fail} "
        f"neg_ctrl_rejected={total_neg_ok} neg_ctrl_unexpected_pass={total_neg_bad}"
    )
    return 0 if (total_fail == 0 and total_neg_bad == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
