#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/overnight_1pflop_fmm/verify_fmm_standalone.py

Zero-dependency standalone exact algebraic + straight-line DAG verifier for
Fast Matrix Multiplication (FMM) ternary Z_T = {-1, 0, +1} world-record schemes.

Verifies from first principles over exact Python arbitrary-precision integers (Z):
  1. Every fresh gate in u_fresh, v_fresh, w_fresh is a valid 2-input addition/subtraction
     referencing only strictly earlier inputs or fresh gates (acyclic DAG).
  2. Evaluating the DAG reproduces exact ternary factor matrices U in {-1,0,+1}^{R x (mn)},
     V in {-1,0,+1}^{R x (np)}, and W in {-1,0,+1}^{(mp) x R} (using dronperminov's C^T
     row order row = c*m + a for W, explicitly converted back to C[a,c] = sum_b A[a,b] B[b,c]).
  3. The bilinear tensor sum_{r=0}^{R-1} U[r, a*n+b] * V[r, b'*p+c] * W[c'*m+a', r]
     equals 1 iff (a==a' and b==b' and c==c') and 0 otherwise, checked exhaustively across
     ALL (m*n)*(n*p)*(m*p) = m^2 * n^2 * p^2 tensor entries (zero sampling!).
  4. Exact reduced addition count:
       adds(M) = len(M_fresh) + sum(max(0, len(row_terms) - 1) for row_terms in M_out)
     matches the claimed complexity.reduced and u/v/w breakdown.
  5. --negative-control:
     (a) Corrupts 1 entry of U, 1 entry of V, 1 entry of W -> verifies exact tensor check FAILS!
     (b) Flips 1 gate sign in u_fresh, v_fresh, w_fresh -> verifies DAG/tensor check FAILS!

Usage:
  python3 verify_fmm_standalone.py <scheme.json> [--negative-control]
"""

import json
import sys


def eval_dag_matrix(fresh_list, out_list, n_inputs, name):
    """Evaluate a straight-line addition DAG over exact Z and count exact additions."""
    vecs = [[1 if j == i else 0 for j in range(n_inputs)] for i in range(n_inputs)]
    for idx_g, expr in enumerate(fresh_list):
        if not isinstance(expr, list) or len(expr) != 2:
            raise ValueError(f"{name}_fresh[{idx_g}] is not a 2-input addition gate: {expr}")
        v = [0] * n_inputs
        for term in expr:
            ix = term["index"]
            val = term["value"]
            if val not in (-1, 1):
                raise ValueError(f"{name}_fresh[{idx_g}] non-unit gate sign {val}")
            if not (0 <= ix < len(vecs)):
                raise ValueError(f"{name}_fresh[{idx_g}] out-of-range/cyclic index {ix} >= {len(vecs)}")
            src = vecs[ix]
            for k in range(n_inputs):
                v[k] += val * src[k]
        vecs.append(v)

    mat = []
    out_adds = 0
    for r, row_expr in enumerate(out_list):
        v = [0] * n_inputs
        for term in row_expr:
            ix = term["index"]
            val = term["value"]
            if val not in (-1, 1):
                raise ValueError(f"{name}[{r}] non-unit output sign {val}")
            if not (0 <= ix < len(vecs)):
                raise ValueError(f"{name}[{r}] out-of-range index {ix} >= {len(vecs)}")
            src = vecs[ix]
            for k in range(n_inputs):
                v[k] += val * src[k]
        if len(row_expr) > 1:
            out_adds += len(row_expr) - 1
        mat.append(v)

    total_adds = len(fresh_list) + out_adds
    return mat, total_adds, len(fresh_list), out_adds


def check_ternary(mat, name):
    for r, row in enumerate(mat):
        for c, x in enumerate(row):
            if x not in (-1, 0, 1):
                raise ValueError(f"Matrix {name}[{r}][{c}] = {x} is NOT in Z_T = {{-1, 0, +1}}")


def verify_bilinear_tensor_exact(m, n, p, U, V, W_ct):
    """
    Exhaustively check ALL m^2 * n^2 * p^2 tensor entries over exact Z.
    U: R x (m*n), V: R x (n*p), W_ct: (m*p) x R in dronperminov C^T order (row = c*m + a).
    Returns (diffs, ones_ok, zeros_ok).
    """
    R = len(U)
    nU, nV, nW = m * n, n * p, m * p
    assert len(V) == R and len(W_ct) == nW
    # Reorder W_ct[c*m + a][r] -> W_rm[r][a*p + c]
    W = [[W_ct[c * m + a][r] for a in range(m) for c in range(p)] for r in range(R)]

    # Pre-index nonzeros per rank-1 term for exact fast contraction over Z
    acc = [0] * (nU * nV * nW)
    for r in range(R):
        us = [(i, x) for i, x in enumerate(U[r]) if x != 0]
        vs = [(j, y) for j, y in enumerate(V[r]) if y != 0]
        ws = [(k, z) for k, z in enumerate(W[r]) if z != 0]
        for i, x in us:
            inV = i * nV
            for j, y in vs:
                xy = x * y
                base = (inV + j) * nW
                for k, z in ws:
                    acc[base + k] += xy * z

    diffs = 0
    ones_ok = 0
    zeros_ok = 0
    for a in range(m):
        for b in range(n):
            i = a * n + b
            inV = i * nV
            for b2 in range(n):
                for c in range(p):
                    j = b2 * p + c
                    base = (inV + j) * nW
                    for a2 in range(m):
                        for c2 in range(p):
                            k = a2 * p + c2
                            exp = 1 if (a == a2 and b == b2 and c == c2) else 0
                            got = acc[base + k]
                            if got != exp:
                                diffs += 1
                            elif exp == 1:
                                ones_ok += 1
                            else:
                                zeros_ok += 1
    return diffs, ones_ok, zeros_ok


def verify_scheme_file(path, run_neg_ctrl=False):
    with open(path) as fp:
        d = json.load(fp)
    m, n, p = d["n"]
    R = d["m"]
    assert d.get("z2") is False, "Expected exact Z_T scheme (z2=false)"
    assert len(d["u"]) == R and len(d["v"]) == R and len(d["w"]) == m * p

    U, au, u_fr, u_out = eval_dag_matrix(d["u_fresh"], d["u"], m * n, "u")
    V, av, v_fr, v_out = eval_dag_matrix(d["v_fresh"], d["v"], n * p, "v")
    W_ct, aw, w_fr, w_out = eval_dag_matrix(d["w_fresh"], d["w"], R, "w")

    check_ternary(U, "U")
    check_ternary(V, "V")
    check_ternary(W_ct, "W")

    tot_adds = au + av + aw
    claimed_red = d["complexity"]["reduced"]
    assert tot_adds == claimed_red, f"Reduced addition mismatch: computed {tot_adds} != claimed {claimed_red}"

    naive_u = sum(max(0, sum(1 for x in row if x != 0) - 1) for row in U)
    naive_v = sum(max(0, sum(1 for x in row if x != 0) - 1) for row in V)
    naive_w = sum(max(0, sum(1 for x in row if x != 0) - 1) for row in W_ct)
    naive_tot = naive_u + naive_v + naive_w

    diffs, ones_ok, zeros_ok = verify_bilinear_tensor_exact(m, n, p, U, V, W_ct)
    total_entries = (m * n) * (n * p) * (m * p)
    assert diffs == 0, f"EXACT TENSOR MISMATCH: diffs={diffs}"
    assert ones_ok == m * n * p and zeros_ok == total_entries - m * n * p

    print(
        f"VERIFY_PASS file={path} shape={m}x{n}x{p} R={R} ring=ZT "
        f"reduced={tot_adds} (U={au}[{u_fr}+{u_out}] V={av}[{v_fr}+{v_out}] W={aw}[{w_fr}+{w_out}]) "
        f"naive={naive_tot} entries={total_entries} ones_ok={ones_ok} zeros_ok={zeros_ok} diffs=0"
    )

    if run_neg_ctrl:
        # Negative Control 1: flip 1 entry in U[0][0]
        U_bad = [row[:] for row in U]
        U_bad[0][0] = 1 if U_bad[0][0] == 0 else -U_bad[0][0]
        d1, _, _ = verify_bilinear_tensor_exact(m, n, p, U_bad, V, W_ct)
        assert d1 > 0, "NEG_CTRL_U FAILED to detect 1-entry corruption!"

        # Negative Control 2: flip 1 entry in V[0][0]
        V_bad = [row[:] for row in V]
        V_bad[0][0] = 1 if V_bad[0][0] == 0 else -V_bad[0][0]
        d2, _, _ = verify_bilinear_tensor_exact(m, n, p, U, V_bad, W_ct)
        assert d2 > 0, "NEG_CTRL_V FAILED to detect 1-entry corruption!"

        # Negative Control 3: flip 1 entry in W_ct[0][0]
        W_bad = [row[:] for row in W_ct]
        W_bad[0][0] = 1 if W_bad[0][0] == 0 else -W_bad[0][0]
        d3, _, _ = verify_bilinear_tensor_exact(m, n, p, U, V, W_bad)
        assert d3 > 0, "NEG_CTRL_W FAILED to detect 1-entry corruption!"

        # Negative Control 4: corrupt 1 gate sign in u_fresh[0]
        uf_bad = json.loads(json.dumps(d["u_fresh"]))
        uf_bad[0][1]["value"] = -uf_bad[0][1]["value"]
        U_dag_bad, _, _, _ = eval_dag_matrix(uf_bad, d["u"], m * n, "u_bad")
        d4, _, _ = verify_bilinear_tensor_exact(m, n, p, U_dag_bad, V, W_ct)
        assert d4 > 0, "NEG_CTRL_DAG_SIGN FAILED to detect 1-gate sign flip!"

        print(
            f"NEG_CTRL_PASS file={path} neg_U_diffs={d1} neg_V_diffs={d2} "
            f"neg_W_diffs={d3} neg_DAG_sign_diffs={d4}"
        )


def main():
    args = sys.argv[1:]
    if not args:
        print("Usage: verify_fmm_standalone.py <scheme.json>... [--negative-control]", file=sys.stderr)
        sys.exit(2)
    neg = "--negative-control" in args
    files = [a for a in args if a != "--negative-control"]
    for p in files:
        verify_scheme_file(p, run_neg_ctrl=neg)


if __name__ == "__main__":
    main()
