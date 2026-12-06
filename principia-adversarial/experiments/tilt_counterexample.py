#!/usr/bin/env python3
"""EXPLORATORY TOOLING (python3 + numpy).  Not a proof.

Shows that for a GENERIC positive kernel K(x,y), multiplying by a product tilt a(x) b(y) can
INCREASE the maximal correlation of the joint law.  Hence the zero-field extremality conjecture
of OPERATOR-BRIDGE.md (C3) cannot follow from a general principle about product tilts; it must
use the specific exp(Re tr(U S)) structure.

Maximal correlation of a joint pmf p(x,y) = second singular value of p(x,y)/sqrt(p_X(x) p_Y(y)).
"""
import numpy as np

def maxcorr(p):
    p = p / p.sum()
    px = p.sum(1); py = p.sum(0)
    m = p / np.sqrt(np.outer(px, py))
    s = np.linalg.svd(m, compute_uv=False)
    return s[1]

# explicit example: nearly-decoupled kernel with one strongly coupled 2x2 corner
K = np.array([[2.0, 1.0, 1.0],
              [1.0, 2.0, 1.0],
              [1.0, 1.0, 1.0]])
a = np.array([1.0, 1.0, 0.01])
b = np.array([1.0, 1.0, 0.01])
r0 = maxcorr(K)
r1 = maxcorr(K * np.outer(a, b))
print("# kernel K =", K.tolist())
print("# tilt a =", a.tolist(), " b =", b.tolist())
print(f"maxcorr_untilted {r0:.6f}")
print(f"maxcorr_tilted   {r1:.6f}")
print("tilt_increases_maxcorr", bool(r1 > r0 + 1e-9))

# random search summary (seeded)
rng = np.random.default_rng(20261206)
inc = 0; n = 2000; worst = 0.0
for _ in range(n):
    Kr = np.exp(rng.normal(size=(3, 3)))
    ar = np.exp(2 * rng.normal(size=3)); br = np.exp(2 * rng.normal(size=3))
    d = maxcorr(Kr * np.outer(ar, br)) - maxcorr(Kr)
    inc += d > 1e-9; worst = max(worst, d)
print(f"random_3x3_trials {n}  tilt_increased_in {inc}  largest_increase {worst:.4f}")
