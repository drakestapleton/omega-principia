#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""SU(3) single-link character coefficients u_lambda(beta) for the Wilson weight exp((beta/3) Re tr g).

EXPLORATORY TOOLING (numpy float64 quadrature on the maximal torus; periodic trapezoid rule,
spectrally accurate for these analytic integrands).

u_lambda = <chi_lambda/d_lambda> under exp((beta/3) Re tr g) dg.  These are
  (i)  the eigenvalues of the normalized single-link kinetic operator K_hat on the lambda-isotypic
       component: ||Q0 K_hat Q0|| on gauge-invariant states is max_lambda u_lambda^min(4,L)
       (a plaquette loop for L >= 4; a winding loop on smaller tori);
  (ii) the ZERO-FIELD maximal correlation of two links sharing a plaquette (pair criterion):
       c0(beta) = u_3(beta).  NOTE: zero field is NOT the worst case for SU(3)
       (see su3_central_field.py), so 18 u_3(beta) < 1 is not a sufficient criterion.
"""
import numpy as np
n = 360
t = 2 * np.pi * (np.arange(n) + 0.5) / n
a, b = np.meshgrid(t, t, indexing='ij'); c = -(a + b)
z = [np.exp(1j * a), np.exp(1j * b), np.exp(1j * c)]
haar = abs(z[0] - z[1]) ** 2 * abs(z[0] - z[2]) ** 2 * abs(z[1] - z[2]) ** 2
tr = z[0] + z[1] + z[2]
chi3 = tr
chi8 = abs(tr) ** 2 - 1
chi6 = (tr ** 2 + (z[0] ** 2 + z[1] ** 2 + z[2] ** 2)) / 2
chi10 = (tr ** 3 + 3 * tr * (z[0] ** 2 + z[1] ** 2 + z[2] ** 2) + 2 * (z[0] ** 3 + z[1] ** 3 + z[2] ** 3)) / 6
chi15 = chi6 * np.conj(tr) - tr           # 6 x 3bar = 15 + 3
print("# beta  u_3  u_8  u_6  u_10  u_15   18*u_3   u_3^4   [Haar check <|tr|^2>=", f"{(haar*abs(tr)**2).sum()/haar.sum():.6f}]")
def us(beta):
    w = haar * np.exp(beta / 3 * tr.real); Z = w.sum()
    return [((w * ch).sum() / Z).real / d for ch, d in ((chi3, 3), (chi8, 8), (chi6, 6), (chi10, 10), (chi15, 15))]
for beta in (0.1, 0.25, 0.451, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 4.0, 5.7, 6.0, 8.0, 12.0):
    u = us(beta)
    print(f"{beta:6.3f}  " + "  ".join(f"{x:.6f}" for x in u) + f"   {18*u[0]:.4f}   {u[0]**4:.3e}")
lo, hi = 0.1, 3.0
for _ in range(40):
    mid = (lo + hi) / 2
    if 18 * us(mid)[0] < 1: lo = mid
    else: hi = mid
print(f"zero-field pair threshold 18*u_3(beta)=1 at beta = {lo:.5f}")
print("ordering check u_3 >= u_8, u_6, u_10, u_15 on beta grid 0.05..30:",
      all(us(bb)[0] >= max(us(bb)[1:]) - 1e-12 for bb in np.linspace(0.05, 30, 120)))
