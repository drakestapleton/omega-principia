#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Is ZERO boundary field the worst case for the two-link maximal correlation? SU(2) test.

EXPLORATORY TOOLING (numpy float64 quadrature on S^3 x S^3).  Numerical evidence only.

Two links of a common plaquette, conditional law given all other links:
  p(U1,U2) ~ exp( (beta/2) tr(U1 W U2) + (beta/2) s1 tr(U1) + (beta/2) s2 tr(U2) ),
after absorbing the staple directions by translations; W = diag(e^{i alpha}, e^{-i alpha}),
0 <= s_i <= 5 (five outside staples; a sum of SU(2) matrices is a nonnegative multiple of one).
Zero field: maximal correlation = I_2(beta)/I_1(beta) (fundamental character coefficient).
"""
import numpy as np
from scipy.special import iv

def s3_grid(nc, nt, nph):
    x, wx = np.polynomial.legendre.leggauss(nc); chi = 0.5 * np.pi * (x + 1); wchi = 0.5 * np.pi * wx * np.sin(chi) ** 2
    y, wy = np.polynomial.legendre.leggauss(nt); ct = y
    ph = 2 * np.pi * (np.arange(nph) + 0.5) / nph
    C, T, P = np.meshgrid(chi, ct, ph, indexing='ij')
    W = (wchi[:, None, None] * wy[None, :, None] * np.ones(nph)[None, None, :]).ravel()
    st = np.sqrt(1 - T ** 2)
    q = np.stack([np.cos(C), np.sin(C) * st * np.cos(P), np.sin(C) * st * np.sin(P), np.sin(C) * T], -1).reshape(-1, 4)
    return q, W / W.sum()

def qmul(a, b):
    a0, a1, a2, a3 = [a[..., i] for i in range(4)]; b0, b1, b2, b3 = [b[..., i] for i in range(4)]
    return np.stack([a0*b0 - a1*b1 - a2*b2 - a3*b3, a0*b1 + a1*b0 + a2*b3 - a3*b2,
                     a0*b2 - a1*b3 + a2*b0 + a3*b1, a0*b3 + a1*b2 - a2*b1 + a3*b0], -1)

q, w = s3_grid(10, 6, 10)
def maxcorr(beta, s1, s2, alpha):
    Wq = np.array([np.cos(alpha), 0, 0, np.sin(alpha)])
    WU2 = qmul(Wq[None, :], q)                                   # (n,4)
    tr12 = 2 * (q[:, None, 0] * WU2[None, :, 0] - (q[:, None, 1:] * WU2[None, :, 1:]).sum(-1))  # tr(U1 W U2)
    logp = 0.5 * beta * (tr12 + s1 * 2 * q[:, None, 0] + s2 * 2 * q[None, :, 0])
    P = np.exp(logp - logp.max()) * w[:, None] * w[None, :]; P /= P.sum()
    m1 = P.sum(1); m2 = P.sum(0)
    return np.linalg.svd(P / np.sqrt(m1[:, None] * m2[None, :]), compute_uv=False)[1]

print(f"# SU(2) two-link maximal correlation; quadrature nodes per S^3 = {len(w)}")
print("# beta  exact_zero_field=I2/I1  numeric_zero_field  sup_over_fields  argmax(s1,s2,alpha)  zero_field_is_max")
rng = np.random.default_rng(7)
for beta in (0.5, 1.0, 2.0, 4.0):
    c0 = maxcorr(beta, 0, 0, 0); best = (c0, (0, 0, 0))
    for s1 in (0, 0.25, 1, 2.5, 5):
        for s2 in (0, 0.25, 1, 2.5, 5):
            if s2 > s1: continue
            for al in (0, np.pi / 2, np.pi):
                c = maxcorr(beta, s1, s2, al)
                if c > best[0] + 1e-9: best = (c, (s1, s2, round(al, 2)))
    for _ in range(20):
        s1, s2, al = rng.uniform(0, 5), rng.uniform(0, 5), rng.uniform(0, np.pi)
        c = maxcorr(beta, s1, s2, al)
        if c > best[0] + 1e-9: best = (c, (round(s1, 2), round(s2, 2), round(al, 2)))
    print(f"{beta:.2f}  {iv(2,beta)/iv(1,beta):.5f}  {c0:.5f}  {best[0]:.5f}  {best[1]}  {best[1]==(0,0,0)}", flush=True)
