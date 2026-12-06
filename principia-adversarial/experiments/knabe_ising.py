#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Finite-size (Knabe-type) gap criteria for the heat-bath generator H = sum_i (1 - E_i),
exercised on the 2D Ising model, where the answer is known (J_c = 0.440687).

EXPLORATORY TOOLING (numpy/scipy float64).  Tests KnabeGibbsBridge.lean numerically.

  pair criterion : gap(H) >= 1 - 4 c(J),  c = max over boundary fields of the maximal
                   correlation of a nearest-neighbour pair given the rest.
  block criterion: gap(H) >= 1 - (m/m2)(1 - gamma_B), gamma_B = min over boundary conditions
                   of the gap of sum_{i in B}(1 - E_i).  2x2 blocks: m/m2 = 4/2; 2x3 with 3x2: 12/7; 3x3: 9/6.
Also computes the TRUE gap of H on small periodic tori to check the bounds.
"""
import sys, itertools, numpy as np
from scipy.sparse.linalg import eigsh
from scipy.sparse import coo_matrix, identity

def states(n):
    return np.array(list(itertools.product([1, -1], repeat=n)))

def block_gap(J, bonds, fields, S):
    """smallest nonzero eigenvalue of sum_i (1 - E_i) in L2(pi), pi ~ exp(J sum s_i s_j + sum h_i s_i)."""
    n = S.shape[1]; dim = S.shape[0]
    logw = sum(J * S[:, i] * S[:, j] for i, j in bonds) + S @ fields
    w = np.exp(logw - logw.max())
    H = n * np.eye(dim)
    pw = 2 ** (n - 1 - np.arange(n))
    code = ((1 - S) // 2) @ pw
    for i in range(n):
        flip = code ^ (1 << (n - 1 - i))
        tot = w + w[flip]
        H[np.arange(dim), np.arange(dim)] -= w / tot
        H[np.arange(dim), flip] -= np.sqrt(w * w[flip]) / tot
    ev = np.linalg.eigvalsh(H)
    return ev[1]

def pair_c(J):
    best = 0.0
    for h1 in (-3, -1, 1, 3):
        for h2 in (-3, -1, 1, 3):
            S = states(2)
            w = np.exp(J * S[:, 0] * S[:, 1] + J * h1 * S[:, 0] + J * h2 * S[:, 1]); w /= w.sum()
            m1 = w @ S[:, 0]; m2 = w @ S[:, 1]
            cov = w @ (S[:, 0] * S[:, 1]) - m1 * m2
            best = max(best, abs(cov) / np.sqrt((1 - m1 ** 2) * (1 - m2 ** 2)))
    return best

def grid_block(a, b):
    idx = lambda x, y: x * b + y
    bonds = [(idx(x, y), idx(x + 1, y)) for x in range(a - 1) for y in range(b)] + \
            [(idx(x, y), idx(x, y + 1)) for x in range(a) for y in range(b - 1)]
    nout = []
    for x in range(a):
        for y in range(b):
            nout.append((x == 0) + (x == a - 1) + (y == 0) + (y == b - 1))
    return bonds, nout

def gamma_block(J, a, b):
    bonds, nout = grid_block(a, b)
    S = states(a * b)
    choices = [list(range(-k, k + 1, 2)) for k in nout]
    best = 9.0; arg = None
    for f in itertools.product(*choices):
        g = block_gap(J, bonds, J * np.array(f, float), S)
        if g < best:
            best, arg = g, f
    return best, arg

def torus_gap(J, L):
    n = L * L; dim = 2 ** n
    idx = lambda x, y: (x % L) * L + (y % L)
    codes = np.arange(dim)
    spins = 1 - 2 * ((codes[:, None] >> (n - 1 - np.arange(n))) & 1)
    logw = np.zeros(dim)
    for x in range(L):
        for y in range(L):
            logw += J * spins[:, idx(x, y)] * (spins[:, idx(x + 1, y)] + spins[:, idx(x, y + 1)])
    w = np.exp(logw - logw.max())
    rows = []; cols = []; vals = []
    diag = np.full(dim, float(n))
    for i in range(n):
        flip = codes ^ (1 << (n - 1 - i))
        tot = w + w[flip]
        diag -= w / tot
        rows.append(codes); cols.append(flip); vals.append(-np.sqrt(w * w[flip]) / tot)
    H = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(dim, dim)).tocsr()
    H = H + coo_matrix((diag, (codes, codes)), shape=(dim, dim)).tocsr()
    if dim <= 1024:
        return np.linalg.eigvalsh(H.toarray())[1]
    ev = eigsh(H, k=2, which='SA', tol=1e-9, ncv=24, return_eigenvectors=False)
    return np.sort(ev)[1]

def bisect(f, lo, hi, target, it=22):
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        if f(mid) > target: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    print("# 2D Ising, heat-bath generator H = sum_i (1 - E_i); J_c = 0.440687")
    if mode in ("all", "table"):
        print("# J  c_pair  bound_pair=1-4c  gamma_2x2  bound_2x2=1-2(1-g)  true_gap_3x3torus  true_gap_4x4torus")
        for J in (0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40):
            c = pair_c(J); g2, _ = gamma_block(J, 2, 2)
            print(f"{J:.2f}  {c:.5f}  {1-4*c:+.5f}  {g2:.5f}  {1-2*(1-g2):+.5f}  {torus_gap(J,3):.5f}  {torus_gap(J,4):.5f}", flush=True)
    if mode in ("all", "thresholds"):
        jp = bisect(lambda J: -4 * pair_c(J), 0.01, 0.6, -1.0)
        print(f"threshold pair   (4 c = 1)        J* = {jp:.5f}", flush=True)
        j2 = bisect(lambda J: gamma_block(J, 2, 2)[0], 0.01, 0.8, 0.5)
        print(f"threshold 2x2    (gamma = 1/2)    J* = {j2:.5f}   worst bc {gamma_block(j2,2,2)[1]}", flush=True)
    if mode in ("all", "t23"):
        # 2x3 AND 3x2 blocks together: every site lies in m = 12 blocks, every nearest-neighbour
        # pair in m2 = 7 blocks, so the requirement is gamma > 1 - 7/12 = 5/12.
        j23 = bisect(lambda J: gamma_block(J, 2, 3)[0], 0.01, 0.8, 5.0 / 12.0, it=14)
        print(f"threshold 2x3+3x2 (gamma = 5/12)  J* = {j23:.5f}   worst bc {gamma_block(j23,2,3)[1]}", flush=True)
    if mode in ("all", "t33"):
        j3 = bisect(lambda J: gamma_block(J, 3, 3)[0], 0.25, 0.60, 1.0 / 3.0, it=8)
        print(f"threshold 3x3    (gamma = 1/3)    J* = {j3:.4f} (8 bisection steps)   worst bc {gamma_block(j3,3,3)[1]}", flush=True)
