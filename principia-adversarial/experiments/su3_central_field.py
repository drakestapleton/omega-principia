#!/usr/bin/env python3
"""EXPLORATORY TOOLING (python3 + numpy).  Float64 numerics, not a proof.

Test of the zero-field extremality conjecture for SU(3) (OPERATOR-BRIDGE.md, C3).

Two links U1, U2 sharing a plaquette, joint conditional law
    p(U1,U2)  ~  exp( (beta/3) Re tr(U1 U2) + Re(c1 tr U1) + Re(c2 tr U2) ),
i.e. CENTRAL boundary fields S_i = conj(c_i) * 1.  With central fields everything is a class
function, so the maximal correlation RESTRICTED TO CLASS FUNCTIONS is a 2-D torus computation
(Weyl integration formula) and is a rigorous-in-principle LOWER bound on the true maximal
correlation rho(beta, S1, S2).  Orbital integral via characters:
    int chi_nu(t1 g t2 g^-1) dg = chi_nu(t1) chi_nu(t2) / d_nu .

Physically admissible fields: S = (beta/3) * (sum of the 5 other staples), staples in SU(3).
Central staples 1, w, w^2 (w = exp(2 pi i/3)) give c = (beta/3) (n0 + n1 w + n2 w^2), n0+n1+n2 = 5.

Sanity anchors:  c1 = c2 = 0   ->  rho = u_3(beta)  (fundamental character coefficient);
                 c1 = c2 = -s, s -> infinity  ->  rho -> tanh(3 beta / 4)  (two-point centre mixture).
"""
import sys, itertools
import numpy as np

def torus(n):
    a = (np.arange(n) + 0.5) * 2 * np.pi / n          # half-step offset
    A, B = np.meshgrid(a, a, indexing="ij")
    z = np.stack([np.exp(1j * A), np.exp(1j * B), np.exp(-1j * (A + B))]).reshape(3, -1)
    vd = (z[0] - z[1]) * (z[0] - z[2]) * (z[1] - z[2])
    w = np.abs(vd) ** 2
    keep = w > 1e-12 * w.max()                          # drop Weyl-chamber walls (zero weight)
    z = z[:, keep]; w = w[keep]
    return z, w / w.sum()

def hsym(z, kmax):
    # complete homogeneous symmetric polynomials h_0..h_kmax of (z1,z2,z3)
    e1 = z.sum(0); e2 = z[0]*z[1] + z[0]*z[2] + z[1]*z[2]; e3 = np.ones_like(e1)  # det = 1
    h = [np.ones_like(e1), e1]
    for k in range(2, kmax + 1):
        h.append(e1*h[k-1] - e2*h[k-2] + (e3*h[k-3] if k >= 3 else 0))
    return h

def chars(z, pmax):
    h = hsym(z, 2 * pmax + 2)
    H = lambda k: h[k] if k >= 0 else 0 * h[0]
    out = {}
    for p in range(pmax + 1):
        for q in range(pmax + 1 - p):
            out[(p, q)] = H(p + q) * H(q) - H(p + q + 1) * H(q - 1)   # Jacobi-Trudi, lambda=(p+q,q,0)
    return out

def dim(p, q): return (p + 1) * (q + 1) * (p + q + 2) // 2

def setup(beta, n=30, pmax=7):
    z, w = torus(n)
    ch = chars(z, pmax)
    x3 = ch[(1, 0)]
    boltz = np.exp(beta / 3 * x3.real)
    coef = {k: float(np.real(np.sum(w * boltz * np.conj(v)))) for k, v in ch.items()}
    K = np.zeros((z.shape[1], z.shape[1]))
    for k, v in ch.items():
        K += coef[k] / dim(*k) * np.real(np.outer(v, v))
    u3 = coef[(1, 0)] / (3 * coef[(0, 0)])
    tail = max(abs(coef[k]) for k in coef if k[0] + k[1] == pmax)
    return w, x3, K, u3, tail, K.min()

def rho_class(w, x3, K, c1, c2):
    e1 = np.real(c1 * x3); e2 = np.real(c2 * x3)
    f1 = w * np.exp(e1 - e1.max()); f2 = w * np.exp(e2 - e2.max())
    k1 = f1 > 1e-280; k2 = f2 > 1e-280                 # drop points of numerically zero weight
    f1 = f1[k1]; f2 = f2[k2]; K = K[np.ix_(k1, k2)]
    P = f1[:, None] * K * f2[None, :]
    P /= P.sum()
    p1 = P.sum(1); p2 = P.sum(0)
    M = P / np.sqrt(np.outer(p1, p2))
    s = np.linalg.svd(M, compute_uv=False)
    return s[1], s[0]

if __name__ == "__main__":
    om = np.exp(2j * np.pi / 3)
    lattice = sorted({(n0, n1, 5 - n0 - n1) for n0 in range(6) for n1 in range(6 - n0)})
    print("# SU(3) two-link maximal correlation on CLASS FUNCTIONS, central boundary fields (lower bound on rho)")
    print("# grid 30x30 torus points, characters (p,q) with p+q<=7")
    print("# anchors:  beta  u3_exact_from_coeffs  rho(c=0)  rho(c=-40,-40)  tanh(3beta/4)  [top sv, min K, char tail]")
    for beta in (0.2, 0.451, 0.9289):
        w, x3, K, u3, tail, kmin = setup(beta)
        r0, s0 = rho_class(w, x3, K, 0, 0); rinf, _ = rho_class(w, x3, K, -40, -40)
        print(f"{beta:.4f}  {u3:.6f}  {r0:.6f}  {rinf:.6f}  {np.tanh(0.75*beta):.6f}  [{s0:.6f}, {kmin:.3e}, {tail:.1e}]")
    print("# admissible central fields c = (beta/3)(n0 + n1 w + n2 w^2), n0+n1+n2=5, independently on each link")
    print("# beta  u3=rho(0,0)  rho_max_admissible  ratio  18*u3  18*rho_max  argmax (n0,n1,n2) for link1 / link2")
    rows = []
    for beta in (0.05, 0.0742, 0.10, 0.15, 0.20, 0.25, 0.30, 0.40, 0.451, 0.60, 0.75, 0.9289):
        # coarse 18x18 grid to locate the maximizer over all 231 unordered pairs of admissible fields,
        # then the maximizer is re-evaluated on the 30x30 grid.
        wc, x3c, Kc, _, _, _ = setup(beta, n=18, pmax=5)
        best = (-1, None)
        for n1, n2 in itertools.combinations_with_replacement(lattice, 2):
            c1 = beta / 3 * (n1[0] + n1[1] * om + n1[2] * om ** 2)
            c2 = beta / 3 * (n2[0] + n2[1] * om + n2[2] * om ** 2)
            r, _ = rho_class(wc, x3c, Kc, c1, c2)      # tilt exp(Re(c tr U)), i.e. S = c*1
            if r > best[0]: best = (r, (n1, n2))
        n1, n2 = best[1]
        w, x3, K, u3, tail, kmin = setup(beta)
        c1 = beta / 3 * (n1[0] + n1[1] * om + n1[2] * om ** 2)
        c2 = beta / 3 * (n2[0] + n2[1] * om + n2[2] * om ** 2)
        rmax, _ = rho_class(w, x3, K, c1, c2)
        rows.append((beta, u3, rmax))
        print(f"{beta:.4f}  {u3:.6f}  {rmax:.6f}  {rmax/u3:.3f}  {18*u3:.4f}  {18*rmax:.4f}  {n1} / {n2}   [coarse-grid value {best[0]:.6f}]", flush=True)
    # threshold where 18 * rho_max_admissible = 1 (linear interpolation between bracketing rows)
    for (b0, _, r0), (b1, _, r1) in zip(rows, rows[1:]):
        if 18 * r0 < 1 <= 18 * r1:
            bs = b0 + (1 - 18 * r0) * (b1 - b0) / (18 * r1 - 18 * r0)
            print(f"# 18*rho_max_admissible = 1 between beta={b0} and {b1}; interpolated beta* ~ {bs:.3f}")
    print("zero_field_is_maximal_for_all_beta", all(abs(r - u) < 1e-6 for _, u, r in rows))
