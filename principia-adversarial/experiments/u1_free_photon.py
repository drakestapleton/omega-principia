#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""One-step plaquette 'contraction' in a GAPLESS gauge theory: free lattice photon in 4 D.

EXPLORATORY TOOLING (numpy), a model calculation, not a theorem about compact U(1).

Gaussian lattice Maxwell theory, S = (beta/2) sum_p (d theta)_p^2, on Ls^3 x Lt.
Field-strength correlator of the spatial (1,2) plaquette at time separation t:
  C_F(t) = (1/beta) (1/V) sum_{k != 0} cos(k4 t) (khat1^2 + khat2^2) / khat^2,  khat = 2 sin(k/2).
For the Wilson plaquette cos(theta_p) of a Gaussian field the connected correlator is
  C_cos(t) = exp(-sigma^2) (cosh(C_F(t)) - 1)  ->  (1/2) C_F(t)^2  as beta -> infinity,
so the cos-plaquette one-step ratio tends to (C_F(1)/C_F(0))^2.
The theory is massless: in infinite volume C_F(t) ~ t^-4 and C_F(t+1)/C_F(t) -> 1.
"""
import numpy as np

def cf(Ls, Lt, tmax):
    ks = 2 * np.pi * np.arange(Ls) / Ls; kt = 2 * np.pi * np.arange(Lt) / Lt
    s = (2 * np.sin(ks / 2)) ** 2; st = (2 * np.sin(kt / 2)) ** 2
    num = s[:, None, None] + s[None, :, None] + 0 * s[None, None, :]
    den3 = s[:, None, None] + s[None, :, None] + s[None, None, :]
    A = np.zeros(Lt)
    for i, x in enumerate(st):
        den = den3 + x
        with np.errstate(divide='ignore', invalid='ignore'):
            r = np.where(den > 0, num / den, 0.0)
        A[i] = r.sum() / Ls ** 3
    return np.array([np.sum(np.cos(kt * t) * A) / Lt for t in range(tmax + 1)])

print("# free lattice photon, C_F(t)*beta for spatial plaquette, time separation t")
for Ls, Lt in [(16, 64), (24, 96), (32, 128)]:
    c = cf(Ls, Lt, 12)
    rF = c[1:] / c[:-1]
    print(f"Ls={Ls} Lt={Lt}  beta*C_F(0)={c[0]:.6f}  beta*C_F(1)={c[1]:.6f}")
    print("   r_F(t)   t=0..9 :", " ".join(f"{x:.4f}" for x in rF[:10]))
    print("   r_cos(t) t=0..9 (beta->inf, = r_F^2):", " ".join(f"{x*x:.4f}" for x in rF[:10]))
    for beta in (1.5, 2.0, 4.0):
        cc = np.cosh(c / beta) - 1
        print(f"   beta={beta}: Gaussian-model cos-plaquette r(0)={cc[1]/cc[0]:.5f}  r(1)={cc[2]/cc[1]:.5f}  r(5)={cc[6]/cc[5]:.5f}")
print("# power-law check (massless): t^4 * beta*C_F(t) on the largest lattice")
c = cf(32, 128, 12)
print("  ", " ".join(f"{(t**4)*c[t]:.4f}" for t in range(1, 13)))
