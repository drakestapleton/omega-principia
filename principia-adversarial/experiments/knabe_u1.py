#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Finite-size (Knabe-type) criteria for compact U(1) lattice gauge theory in 4 D.

EXPLORATORY TOOLING (numpy/scipy float64, angle grids).  NOT rigorous: the supremum over
boundary conditions is searched numerically (grid for the pair, sampled for the plaquette
block), so block thresholds below are OPTIMISTIC estimates.

4 D geometry: a link has z = 18 neighbours (links sharing a plaquette); plaquette blocks have
m = 6, m2 = 1.  Wilson weight exp(beta cos(theta_p)); the 5 outside staples of a link act as a
field a cos(theta - phi) with 0 <= a <= 5 beta.

  pair criterion : 18 * c(beta) < 1,   c = sup_fields maximal correlation of two links of a plaquette
  block criterion: gamma_plaq(beta) > 5/6, gamma = inf_fields gap of sum_{l in p}(1 - E_l)
The 4 D compact U(1) theory deconfines at beta_c ~ 1.01 and is gapless beyond, so every valid
criterion MUST fail before beta_c.
"""
import sys, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

def maxcorr(beta, a1, a2, delta, n=64):
    t = 2 * np.pi * np.arange(n) / n
    T1, T2 = np.meshgrid(t, t, indexing='ij')
    P = np.exp(beta * np.cos(T1 + T2) + a1 * np.cos(T1) + a2 * np.cos(T2 - delta)); P /= P.sum()
    m1 = P.sum(1); m2 = P.sum(0)
    Q = P / np.sqrt(m1[:, None] * m2[None, :])
    return np.linalg.svd(Q, compute_uv=False)[1]

def pair_sup(beta, na=11, nd=9):
    best = (0.0, None)
    for a1 in np.linspace(0, 5 * beta, na):
        for a2 in np.linspace(0, a1, max(2, int(round(na * a1 / (5 * beta))) + 1)) if a1 > 0 else [0.0]:
            for d in np.linspace(0, np.pi, nd):
                c = maxcorr(beta, a1, a2, d)
                if c > best[0]: best = (c, (a1 / beta, a2 / beta, d))
    return best

def block_gap(beta, a, phi, n=12):
    t = 2 * np.pi * np.arange(n) / n
    g = np.meshgrid(t, t, t, t, indexing='ij')
    logw = beta * np.cos(g[0] + g[1] - g[2] - g[3]) + sum(a[i] * np.cos(g[i] - phi[i]) for i in range(4))
    w = np.exp(logw - logw.max()); sw = np.sqrt(w); shape = w.shape
    marg = [w.sum(axis=i, keepdims=True) for i in range(4)]
    def H(v):
        f = v.reshape(shape) / sw
        out = 4 * f
        for i in range(4):
            out = out - (w * f).sum(axis=i, keepdims=True) / marg[i]
        return (out * sw).ravel()
    op = LinearOperator((n ** 4, n ** 4), matvec=H, dtype=float)
    ev = eigsh(op, k=2, which='SA', tol=1e-7, ncv=20, return_eigenvectors=False)
    return np.sort(ev)[1]

def block_inf(beta, nrand, rng, n=12):
    cands = [(np.zeros(4), np.zeros(4))]
    for s in (0.5, 1.0, 1.5, 2.0, 3.0, 5.0):
        cands.append((np.full(4, s * beta), np.array([np.pi, 0, 0, 0])))      # frustrated: pins theta_p = pi
        cands.append((np.full(4, s * beta), np.zeros(4)))                      # aligned
        cands.append((np.array([s, s, 0, 0]) * beta, np.array([np.pi, 0, 0, 0])))
        cands.append((np.full(4, s * beta), np.array([np.pi / 2, 0, 0, 0])))
    for _ in range(nrand):
        cands.append((rng.uniform(0, 5 * beta, 4), rng.uniform(0, 2 * np.pi, 4)))
    best = (9.0, None)
    for a, phi in cands:
        gp = block_gap(beta, a, phi, n)
        if gp < best[0]: best = (gp, (np.round(a / beta, 2).tolist(), np.round(phi, 2).tolist()))
    return best

if __name__ == "__main__":
    mode = sys.argv[1]
    from scipy.special import iv
    if mode == "pair":
        print("# U(1) 4D pair criterion.  c0 = zero-field value I1/I0; c_sup = grid sup over fields (a1,a2<=5beta, phase)")
        print("# beta  c0  c_sup  18*c0  18*c_sup  argmax(a1/beta,a2/beta,delta)")
        for beta in (0.02, 0.04, 0.05, 0.06, 0.08, 0.10, 0.12, 0.15, 0.20, 0.30, 0.50, 1.00):
            c0 = iv(1, beta) / iv(0, beta); cs, arg = pair_sup(beta)
            print(f"{beta:.2f}  {c0:.5f}  {cs:.5f}  {18*c0:.4f}  {18*cs:.4f}  {tuple(round(float(x),2) for x in arg)}", flush=True)
        lo, hi = 0.01, 0.3
        for _ in range(12):
            mid = (lo + hi) / 2
            if 18 * pair_sup(mid)[0] < 1: lo = mid
            else: hi = mid
        print(f"threshold zero-field 18*I1/I0=1: beta = 0.1113;  with field sup: beta* = {lo:.4f}")
    if mode == "block":
        rng = np.random.default_rng(20261206)
        nrand = int(sys.argv[2]) if len(sys.argv) > 2 else 24
        print(f"# U(1) 4D plaquette-block criterion: need gamma > 5/6 = 0.83333.  grid n=12 per angle, {nrand} random + 25 structured boundary fields")
        print("# beta  gamma_zero_field  gamma_min_found  bound=1-6(1-gamma_min)  argmin(a/beta, phi)")
        for beta in (0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.40, 0.50, 0.70, 1.00):
            g0 = block_gap(beta, np.zeros(4), np.zeros(4))
            gm, arg = block_inf(beta, nrand, rng)
            print(f"{beta:.2f}  {g0:.5f}  {gm:.5f}  {1-6*(1-gm):+.4f}  {arg}", flush=True)
