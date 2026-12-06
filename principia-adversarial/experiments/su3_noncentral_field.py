#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""EXPLORATORY TOOLING (python3 + numpy).  Monte Carlo quadrature, float64.  Not a proof.

SU(3) two-link maximal correlation rho(beta, S1, S2) for GENERAL (non-central) boundary fields.

Joint conditional law of two links sharing a plaquette (the other two links of that plaquette are
absorbed by a change of variables):
    p(U1,U2) ~ k(U1 U2) w1(U1) w2(U2),   k(V) = exp((beta/3) Re tr V),   w_i(U) = exp(Re tr(U S_i)),
    S_i = (beta/3) * (A_i1 + ... + A_i5),  A_ik in SU(3)  (the five other staples of link i).
Every 10-tuple of staples is realizable on a lattice of side >= 3: each staple contains a "far"
link that occurs in no other staple of either link.

Method.  k is replaced by its character expansion through the irreps 1, 3, 3bar, 8, 6, 6bar:
    k2(V) = c0 + c3 (chi3 + conj) + c8 (|chi3|^2 - 1) + c6 (chi6 + conj),  chi6 = (tr(V)^2 + tr(V^2))/2,
which is BILINEAR in a 262-dimensional feature vector phi(U) = [1, U, conj U, U(x)U, conj, U(x)conj U]:
    k2(U1 U2) = phi(U1)^T P phi(U2).
The joint law then has finite rank w.r.t. the product of the tilted one-link measures nu1 x nu2, and
the squared singular values of the conditional-expectation operator are EXACTLY the eigenvalues of
    M = P G2 P^T G1,     G_i = nu_i( phi phi^T / m_i ),   m_1 = phi^T P nu2(phi),  m_2 = phi^T P^T nu1(phi).
No restriction to a subspace of test functions is made.  The only approximations are
  (a) the degree-2 truncation of k (quantified in `validate`), and
  (b) the one-link integrals nu_i(.) are Monte Carlo averages over N Haar samples.  With the same
      samples used throughout, the result is the exact maximal correlation of a discretized law;
      its statistical error and bias are measured in `validate` against two exactly known cases.

usage:  su3_noncentral_field.py validate
        su3_noncentral_field.py search  <beta> [<beta> ...]
        su3_noncentral_field.py scalar
        su3_noncentral_field.py refine  <beta> <steps> <n_random_starts> <n_scalar_starts>
"""
import sys, time
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from su3_central_field import torus, chars, setup as class_setup, rho_class

NF = 262

def haar_su3(n, rng):
    z = (rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3))) / np.sqrt(2)
    q, r = np.linalg.qr(z)
    d = np.einsum("nii->ni", r); q = q * (d / np.abs(d))[:, None, :]
    det = np.linalg.det(q)
    return q / (det ** (1.0 / 3.0))[:, None, None]

def feats(U):
    n = len(U); f1 = U.reshape(n, 9); c1 = f1.conj()
    f2 = (f1[:, :, None] * f1[:, None, :]).reshape(n, 81)
    f3 = (f1[:, :, None] * c1[:, None, :]).reshape(n, 81)
    return np.concatenate([np.ones((n, 1), complex), f1, c1, f2, f2.conj(), f3], axis=1)

def char_coeffs(beta, n=36):
    z, w = torus(n); ch = chars(z, 2)
    boltz = np.exp(beta / 3 * ch[(1, 0)].real)
    c = {k: float(np.real(np.sum(w * boltz * np.conj(v)))) for k, v in ch.items()}
    return c[(0, 0)], c[(1, 0)], c[(1, 1)], c[(2, 0)]

def pairing(beta):
    c0, c3, c8, c6 = char_coeffs(beta)
    ij = lambda i, j: 3 * i + j
    P = np.zeros((NF, NF))
    P[0, 0] = c0 - c8
    R = range(3)
    for i in R:
        for j in R:
            P[1 + ij(i, j), 1 + ij(j, i)] = c3
            P[10 + ij(i, j), 10 + ij(j, i)] = c3
            for k in R:
                for l in R:
                    a = ij(i, j) * 9 + ij(k, l)
                    for off in (19, 100):
                        P[off + a, off + ij(j, i) * 9 + ij(l, k)] += c6 / 2
                        P[off + a, off + ij(l, i) * 9 + ij(j, k)] += c6 / 2
                    P[181 + a, 181 + ij(j, i) * 9 + ij(l, k)] = c8
    return P, (c0, c3, c8, c6)

class Solver:
    def __init__(self, beta, n, seed, chunk=50000):
        self.beta = beta; self.P, self.coef = pairing(beta)
        rng = np.random.default_rng(seed)
        self.U = [haar_su3(min(chunk, n - s), rng) for s in range(0, n, chunk)]
        self.F = [feats(u) for u in self.U]
        self.n = n

    def _w(self, S):
        return [np.exp(np.real(np.einsum("nij,ji->n", u, S))) for u in self.U]

    def rho(self, S1, S2, full=False):
        P = self.P
        w1 = self._w(S1); w2 = self._w(S2)
        z1 = sum(x.sum() for x in w1); z2 = sum(x.sum() for x in w2)
        mu1 = sum(x @ f for x, f in zip(w1, self.F)) / z1
        mu2 = sum(x @ f for x, f in zip(w2, self.F)) / z2
        v1 = P @ mu2; v2 = P.T @ mu1
        G1 = np.zeros((NF, NF), complex); G2 = np.zeros((NF, NF), complex); mmin = np.inf
        for f, a, b in zip(self.F, w1, w2):
            m1 = np.real(f @ v1); m2 = np.real(f @ v2); mmin = min(mmin, m1.min(), m2.min())
            X = f * np.sqrt(a / m1)[:, None]; G1 += X.T @ X
            X = f * np.sqrt(b / m2)[:, None]; G2 += X.T @ X
        M = P @ (G2 / z2) @ P.T @ (G1 / z1)
        ev = np.linalg.eigvals(M); ev = ev[np.argsort(-ev.real)]
        lam = ev / ev[0].real
        r = float(np.sqrt(max(lam[1].real, 0.0)))
        if full: return r, lam[:24], mmin
        return r

def field(beta, staples):            # staples: array (5,3,3) of SU(3) matrices
    return beta / 3 * staples.sum(0)

def central(n0, n1, n2):
    om = np.exp(2j * np.pi / 3); I = np.eye(3)
    return np.array([I] * n0 + [om * I] * n1 + [om ** 2 * I] * n2, dtype=complex)

def expm_herm(H):
    e, v = np.linalg.eigh(H); return (v * np.exp(1j * e)) @ v.conj().T

def rand_herm(rng):
    a = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); h = (a + a.conj().T) / 2
    return h - np.trace(h).real / 3 * np.eye(3)

def validate():
    print("# ---- validation of the non-central solver ----")
    beta = 0.451
    P, (c0, c3, c8, c6) = pairing(beta)
    rng = np.random.default_rng(1); U1 = haar_su3(4000, rng); U2 = haar_su3(4000, rng)
    V = U1 @ U2; t = np.einsum("nii->n", V); t2 = np.einsum("nij,nji->n", V, V)
    k2 = c0 + 2 * c3 * t.real + c8 * (abs(t) ** 2 - 1) + 2 * c6 * ((t * t + t2) / 2).real
    bil = np.real(np.einsum("na,ab,nb->n", feats(U1), P, feats(U2)))
    kex = np.exp(beta / 3 * t.real)
    print(f"bilinear form vs character formula, max abs diff over 4000 pairs: {np.max(abs(bil-k2)):.2e}")
    for b in (0.451, 0.70, 0.9289):
        Pb, (d0, d3, d8, d6) = pairing(b)
        kk = d0 + 2 * d3 * t.real + d8 * (abs(t) ** 2 - 1) + 2 * d6 * ((t * t + t2) / 2).real
        ke = np.exp(b / 3 * t.real)
        print(f"beta={b}: degree-2 truncation of k, max relative error over 4000 pairs: {np.max(abs(kk-ke)/ke):.2e}; min k2 = {kk.min():.4f}")
    h = haar_su3(200000, np.random.default_rng(2)); tr = np.einsum("nii->n", h)
    print(f"Haar sampler: E|tr|^2 = {np.mean(abs(tr)**2):.4f} (1), E[(Re tr)^3] = {np.mean(tr.real**3):.4f} (0.25), E[tr] = {abs(np.mean(tr)):.4f} (0)")
    print("# truncation effect on the exactly solvable class-function problem (central fields, torus quadrature):")
    print("# beta  field  rho_class(char degree<=2)  rho_class(char degree<=7)")
    for b in (0.451, 0.70, 0.9289):
        for nm, c in (("0", 0.0), ("5b/3", 5 * b / 3)):
            w, x3, K2, _, _, _ = class_setup(b, n=30, pmax=2); w, x3, K7, _, _, _ = class_setup(b, n=30, pmax=7)
            print(f"{b:.4f}  {nm:5s}  {rho_class(w,x3,K2,c,c)[0]:.6f}  {rho_class(w,x3,K7,c,c)[0]:.6f}")
    print("# Monte Carlo error: zero field (exact rho = u_3, 18-fold degenerate) and central field 5b/3")
    print("#   (class-function value is a lower bound for the full rho).  3 independent seeds per N.")
    print("# beta  N  field  rho_seed1 rho_seed2 rho_seed3  mean  exact_or_class_bound  lambda0_imag  min_m  sec/eval")
    for b in (0.451, 0.70):
        w, x3, K7, u3, _, _ = class_setup(b, n=30, pmax=7)
        cls = rho_class(w, x3, K7, 5 * b / 3, 5 * b / 3)[0]
        for n in (40000, 200000):
            for nm, st, ref in (("zero", None, u3), ("5b/3*1", central(5, 0, 0), cls)):
                vals = []; t0 = time.time()
                for seed in (11, 12, 13):
                    s = Solver(b, n, seed)
                    S = np.zeros((3, 3)) if st is None else field(b, st)
                    r, lam, mmin = s.rho(S, S, full=True); vals.append(r)
                dt = (time.time() - t0) / 3
                print(f"{b:.3f}  {n}  {nm:7s}  " + " ".join(f"{v:.6f}" for v in vals) + f"  {np.mean(vals):.6f}  {ref:.6f}  {abs(lam[0].imag):.1e}  {mmin:.3f}  {dt:.1f}", flush=True)
    b = 0.451; s = Solver(b, 200000, 21); S = field(b, central(5, 0, 0))
    r, lam, _ = s.rho(S, S, full=True)
    print("# spectrum sqrt(lambda_1..12) at beta=0.451, central field 5b/3 (N=200000):")
    print("#  " + " ".join(f"{np.sqrt(max(x.real,0)):.5f}" for x in lam[1:13]))

def fmt_staples(st):
    return "\n".join("#   link%d staple%d: " % (i + 1, k + 1) + " ".join(f"{z.real:+.6f}{z.imag:+.6f}j" for z in st[i, k].ravel())
                     for i in range(2) for k in range(5))

def scalar_staples(t):
    """Five SU(3) staples whose sum is t*1, 1 <= t <= 5: two identities + the three cyclic
    permutations of diag(e^{ia}, e^{-ia}, 1) with 1 + 2 cos a = t - 2."""
    a = np.arccos(np.clip((t - 3) / 2, -1, 1)); d = np.exp(1j * np.array([a, -a, 0.0]))
    return np.array([np.eye(3), np.eye(3)] + [np.diag(np.roll(d, k)) for k in range(3)], dtype=complex)

def scalar_scan():
    """Real scalar fields S_1 = S_2 = (beta/3) t 1, 1 <= t <= 5 (realized by `scalar_staples`; non-central
    for non-integer t).  Class-function maximal correlation by torus quadrature: deterministic, a lower
    bound on the full rho.  Locates the maximizing t and the coupling where 18*rho_class = 1."""
    from scipy.optimize import minimize_scalar, brentq
    def best(beta):
        w, x3, K, u3, _, _ = class_setup(beta, n=30, pmax=7)
        f = lambda t: -rho_class(w, x3, K, t * beta / 3, t * beta / 3)[0]
        r = minimize_scalar(f, bounds=(1, 5), method="bounded", options={"xatol": 1e-4}); r5 = -f(5.0)
        return (5.0, r5, r5, u3) if r5 >= -r.fun else (r.x, -r.fun, r5, u3)
    print("# SU(3), real scalar fields S_1 = S_2 = (beta/3) t 1, 1 <= t <= 5: class-function rho, 30x30 torus quadrature, characters to degree 7")
    print("# beta | maximizing t | rho_class(t*) | rho_class(t=5, central) | ratio | 18*rho_class(t*) | field strength s* = t* beta/3")
    for b in (0.30, 0.451, 0.55, 0.60, 0.62, 0.64, 0.65, 0.68, 0.70, 0.72, 0.75, 0.80, 0.9289):
        t, r, r5, u3 = best(b)
        print(f"{b:.4f} | {t:.3f} | {r:.6f} | {r5:.6f} | {r/r5:.4f} | {18*r:.4f} | {t*b/3:.3f}", flush=True)
    print(f"18*rho_class(best scalar) = 1 at beta = {brentq(lambda b: 18*best(b)[1]-1, 0.68, 0.75, xtol=1e-5):.4f}")
    print(f"18*rho_class(t=5)         = 1 at beta = {brentq(lambda b: 18*best(b)[2]-1, 0.68, 0.75, xtol=1e-5):.4f}")
    print("# grid convergence at beta = 0.70 (n = torus points per direction, pmax = character degree): t = 4.5, 4.75, 5.0")
    for n, pm in ((18, 7), (30, 7), (40, 9), (54, 9)):
        w, x3, K, u3, _, _ = class_setup(0.70, n=n, pmax=pm)
        v = [rho_class(w, x3, K, t * 0.70 / 3, t * 0.70 / 3)[0] for t in (4.5, 4.75, 5.0)]
        print(f"n={n} pmax={pm}: " + " ".join(f"{x:.7f}" for x in v) + f"   ratio(4.5/5) = {v[0]/v[2]:.5f}")
    # complex scalar fields: two identity staples + the three cyclic permutations of diag(e^{ia}, e^{ib}, e^{-i(a+b)})
    # sum to z*1 with z = 2 + e^{ia} + e^{ib} + e^{-i(a+b)}.  Link 2 gets conj(z) or z.  18x18 torus grid.
    om = np.exp(2j * np.pi / 3); g = np.linspace(-1.2, 1.2, 25)
    print("# complex scalar fields z*1 (25x25 grid in (a,b), |a|,|b| <= 1.2), and the central pair (4,0,1)/(4,1,0)")
    for b in (0.70, 0.75):
        w, x3, K, u3, _, _ = class_setup(b, n=18, pmax=7); bb = {}
        for a1 in g:
            for a2 in g:
                z = 2 + np.exp(1j * a1) + np.exp(1j * a2) + np.exp(-1j * (a1 + a2))
                for lab, z2 in (("conj", np.conj(z)), ("same", z)):
                    r = rho_class(w, x3, K, z * b / 3, z2 * b / 3)[0]
                    if lab not in bb or r > bb[lab][0]: bb[lab] = (r, z)
        t, r, r5, _ = best(b); c41 = rho_class(w, x3, K, (4 + om ** 2) * b / 3, (4 + om) * b / 3)[0]
        print(f"beta={b}: best real scalar {r:.6f} | best complex, link2=conj: {bb['conj'][0]:.6f} at z={bb['conj'][1]:.3f} | link2=same: "
              f"{bb['same'][0]:.6f} at z={bb['same'][1]:.3f} | central (4,0,1)/(4,1,0): {c41:.6f}", flush=True)
    def c41f(b):
        w, x3, K, _, _, _ = class_setup(b, n=18, pmax=7)
        return rho_class(w, x3, K, (4 + om ** 2) * b / 3, (4 + om) * b / 3)[0]
    print(f"central (4,0,1)/(4,1,0) overtakes the best real scalar at beta = {brentq(lambda b: c41f(b) - best(b)[1], 0.70, 0.80, xtol=1e-4):.3f}")
    print(f"18*rho_class(central (4,0,1)/(4,1,0)) = 1 at beta = {brentq(lambda b: 18 * c41f(b) - 1, 0.68, 0.75, xtol=1e-5):.4f}")

def refine(beta, steps=480, n_rand=3, n_scal=2, n_search=40000, n_final=400000):
    """Second-stage search.  (i) exact (quadrature) class-function scan of the real scalar fields
    S_i = (beta/3) t_i 1, 1 <= t_i <= 5, which are realizable by NON-central staples for non-integer t;
    (ii) long hill-climbs in staple space from Haar-random starts and from the best scalar field;
    (iii) re-evaluation of every endpoint on fresh samples, PAIRED with the central (5,0,0)/(5,0,0)
    configuration on the same sample, so that the ratio is free of most of the Monte Carlo noise."""
    t0 = time.time(); rng = np.random.default_rng(int(round(beta * 1e4)) + 4242)
    w, x3, K7, u3, _, _ = class_setup(beta, n=30, pmax=7)
    print(f"# SU(3) non-central boundary fields, second stage (refine), beta = {beta};  exact u_3 = {u3:.6f}")
    ts = np.arange(1.0, 5.0001, 0.25)
    grid = np.array([[rho_class(w, x3, K7, t1 * beta / 3, t2 * beta / 3)[0] for t2 in ts] for t1 in ts])
    i1, i2 = np.unravel_index(np.argmax(grid), grid.shape); c55 = grid[-1, -1]
    print("# (i) real scalar fields S_i = (beta/3) t_i 1: class-function rho by 30x30 torus quadrature (no Monte Carlo)")
    print("diagonal t1=t2=t:  " + "  ".join(f"{t:.2f}:{grid[k, k]:.6f}" for k, t in enumerate(ts)))
    print(f"scalar_max  t1 = {ts[i1]:.2f}, t2 = {ts[i2]:.2f}  rho_class = {grid[i1, i2]:.6f}   vs t1=t2=5 (central): {c55:.6f}"
          f"   ratio {grid[i1, i2]/c55:.4f}   18*rho_class = {18*grid[i1, i2]:.4f}", flush=True)
    sv = Solver(beta, n_search, 100)
    ev = lambda st: sv.rho(field(beta, st[0]), field(beta, st[1]))
    cen = np.array([central(5, 0, 0), central(5, 0, 0)]); scal = np.array([scalar_staples(ts[i1]), scalar_staples(ts[i2])])
    rc = ev(cen)
    print(f"# (ii) hill-climbs, {steps} steps each, search sample N = {n_search} (seed 100, common random numbers)")
    print(f"search-sample values: central (5,0,0)/(5,0,0) {rc:.6f}   best scalar {ev(scal):.6f}", flush=True)
    starts = [("Haar-random", haar_su3(10, rng).reshape(2, 5, 3, 3)) for _ in range(n_rand)] + [("best scalar", scal)] * n_scal
    ends = []
    for c, (lab, st) in enumerate(starts):
        st = st.astype(complex).copy(); r = ev(st); r_start = r; trace = []; acc = 0
        for it in range(steps):
            eps = 0.6 * (0.08 / 0.6) ** (it / max(steps - 1, 1))            # 0.6 -> 0.08 geometrically
            i, k = rng.integers(2), rng.integers(5); new = st.copy()
            new[i, k] = expm_herm(eps * rand_herm(rng)) @ st[i, k]
            rn = ev(new)
            if rn > r: st, r, acc = new, rn, acc + 1
            if (it + 1) % max(steps // 6, 1) == 0: trace.append(r)
        ends.append((f"climb {c+1} from {lab}", st, r))
        m1, m2 = st[0].sum(0) / 5, st[1].sum(0) / 5
        print(f"climb {c+1} [{lab}]: {r_start:.6f} -> " + " ".join(f"{x:.6f}" for x in trace) + f"  ({acc} accepted)"
              f"  search-sample ratio to central {r/rc:.4f}   [{time.time()-t0:.0f}s]")
        print("#    singular values of the mean staple: link 1 " + " ".join(f"{x:.3f}" for x in np.linalg.svd(m1, compute_uv=False))
              + " | link 2 " + " ".join(f"{x:.3f}" for x in np.linalg.svd(m2, compute_uv=False))
              + " | eig(mean1 mean2) " + " ".join(f"{z.real:+.3f}{z.imag:+.3f}j" for z in np.linalg.eigvals(m1 @ m2)), flush=True)
    names = ["central (5,0,0)/(5,0,0)", f"scalar t=({ts[i1]:.2f},{ts[i2]:.2f})"] + [e[0] for e in ends]
    sts = [cen, scal] + [e[1] for e in ends]; seeds = (201, 202, 203)
    vals = np.zeros((len(sts), len(seeds)))
    for j, seed in enumerate(seeds):
        big = Solver(beta, n_final, seed)
        for a, st in enumerate(sts): vals[a, j] = big.rho(field(beta, st[0]), field(beta, st[1]))
        del big
    print(f"# (iii) re-evaluation on fresh samples, N = {n_final}, seeds 201-203 (independent of the search sample)")
    print("# configuration | rho seed1 seed2 seed3 | mean | 18*mean | paired ratio to central per seed | mean ratio +- std")
    for a in range(len(sts)):
        q = vals[a] / vals[0]
        print(f"{names[a]} | " + " ".join(f"{v:.6f}" for v in vals[a]) + f" | {vals[a].mean():.6f} | {18*vals[a].mean():.4f} | "
              + " ".join(f"{x:.4f}" for x in q) + f" | {q.mean():.4f} +- {q.std():.4f}")
    bi = int(np.argmax(vals.mean(1))); bm = vals[bi].mean(); q = vals[bi] / vals[0]
    print(f"RESULT beta={beta}  worst_found rho = {bm:.6f} (+-{vals[bi].std():.6f} over seeds)  18*rho = {18*bm:.4f}  "
          f"ratio to zero field u_3: {bm/u3:.3f}  paired ratio to central (5,0,0)/(5,0,0): {q.mean():.4f} +- {q.std():.4f}  [{names[bi]}]")
    print("# staples of the worst configuration found (row-major 3x3, re+imj):")
    print(fmt_staples(sts[bi]))
    print(f"# elapsed {time.time()-t0:.0f}s", flush=True)

def search(beta, n_search=40000, n_final=400000, n_random=100, climbs=4, steps=70):
    t0 = time.time(); rng = np.random.default_rng(int(round(beta * 1e4)) + 7)
    w, x3, K7, u3, _, _ = class_setup(beta, n=30, pmax=7)
    sv = Solver(beta, n_search, 100)
    ev = lambda st: sv.rho(field(beta, st[0]), field(beta, st[1]))
    print(f"# SU(3) non-central boundary-field search, beta = {beta}")
    print(f"# zero-field exact rho = u_3 = {u3:.6f}  (18*u_3 = {18*u3:.4f});  search sample N = {n_search} (fixed seed: common random numbers)")
    r0 = ev(np.zeros((2, 5, 3, 3), complex))
    print(f"zero_field_MC  rho = {r0:.6f}   (MC bias at this N: {100*(r0/u3-1):+.1f}%)", flush=True)
    pool = []                                           # (rho, label, staples)
    # 1. all pairs of central staple configurations (full rho, not only class functions)
    lat = sorted({(a, b, 5 - a - b) for a in range(6) for b in range(6 - a)})
    best = (-1, None)
    for i, a in enumerate(lat):
        for b in lat[i:]:
            st = np.array([central(*a), central(*b)]); r = ev(st)
            pool.append((r, f"central {a}/{b}", st))
            if r > best[0]: best = (r, f"{a}/{b}")
    print(f"central_pairs  evaluated 231  best rho = {best[0]:.6f}  at {best[1]}   [{time.time()-t0:.0f}s]", flush=True)
    # 2. aligned family: all five staples equal on each link; by symmetry S1 = c*1, S2 = c*diag(torus)
    best = (-1, None); ng = 7
    for ia in range(ng):
        for ib in range(ng):
            a, b = 2 * np.pi * ia / ng, 2 * np.pi * ib / ng
            G = np.diag(np.exp(1j * np.array([a, b, -a - b])))
            st = np.array([central(5, 0, 0), np.array([G] * 5)], dtype=complex); r = ev(st)
            pool.append((r, f"aligned torus ({ia},{ib})/{ng}", st))
            if r > best[0]: best = (r, f"({ia},{ib})/{ng}")
    print(f"aligned_torus  evaluated {ng*ng}  best rho = {best[0]:.6f}  at angles 2pi*{best[1]}   [{time.time()-t0:.0f}s]", flush=True)
    # 3. Haar-random staples ("typical" boundary)
    rr = []
    for _ in range(n_random):
        st = haar_su3(10, rng).reshape(2, 5, 3, 3); r = ev(st); rr.append(r); pool.append((r, "random", st))
    rr = np.array(rr)
    print(f"random_staples evaluated {n_random}  rho: mean {rr.mean():.6f}  std {rr.std():.6f}  min {rr.min():.6f}  max {rr.max():.6f}"
          f"   ratio_to_zero_field_MC: mean {rr.mean()/r0:.3f} max {rr.max()/r0:.3f}   [{time.time()-t0:.0f}s]", flush=True)
    # 4. hill-climbing from the best structured candidates and from random starts
    pool.sort(key=lambda x: -x[0])
    starts = [pool[0], pool[1]] + [(None, "random start", haar_su3(10, rng).reshape(2, 5, 3, 3)) for _ in range(climbs - 2)]
    finals = []
    for ci, (r, lab, st) in enumerate(starts):
        st = st.astype(complex).copy(); r = ev(st) if r is None else r; r_start = r; acc = 0
        for it in range(steps):
            eps = 0.6 if it < steps // 3 else (0.3 if it < 2 * steps // 3 else 0.12)
            i, k = rng.integers(2), rng.integers(5); new = st.copy()
            if rng.random() < 0.15 and it < steps // 2: new[i, k] = haar_su3(1, rng)[0]
            else: new[i, k] = expm_herm(eps * rand_herm(rng)) @ st[i, k]
            rn = ev(new)
            if rn > r: st, r, acc = new, rn, acc + 1
        finals.append((r, f"climb from [{lab}]", st))
        print(f"hill_climb {ci+1}  start [{lab}] rho = {r_start:.6f}  ->  {r:.6f}  ({acc} accepted of {steps})   [{time.time()-t0:.0f}s]", flush=True)
    # 5. independent re-evaluation of the leading candidates on large fresh samples
    cands = sorted(finals + pool[:2], key=lambda x: -x[0])[:3]
    zero = np.zeros((2, 5, 3, 3), complex); cen = np.array([central(5, 0, 0), central(5, 0, 0)])
    names = ["zero field", "central (5,0,0)/(5,0,0)"] + [c[1] for c in cands]
    sts = [zero, cen] + [c[2] for c in cands]
    vals = np.zeros((len(sts), 3))
    for j, seed in enumerate((201, 202, 203)):
        big = Solver(beta, n_final, seed)
        for a, st in enumerate(sts): vals[a, j] = big.rho(field(beta, st[0]), field(beta, st[1]))
        del big
    cls55 = rho_class(w, x3, K7, 5 * beta / 3, 5 * beta / 3)[0]
    print(f"# re-evaluation on fresh samples, N = {n_final}, seeds 201-203 (independent of the search sample)")
    print("# candidate | rho seed1 seed2 seed3 | mean | 18*mean | search-sample value | reference")
    refs = [f"exact u_3 = {u3:.6f}", f"class-function lower bound {cls55:.6f}"] + [""] * len(cands)
    srch = [r0, ev(cen)] + [c[0] for c in cands]
    for a in range(len(sts)):
        print(f"{names[a]} | " + " ".join(f"{v:.6f}" for v in vals[a]) + f" | {vals[a].mean():.6f} | {18*vals[a].mean():.4f} | {srch[a]:.6f} | {refs[a]}")
    bi = 2 + int(np.argmax(vals[2:].mean(1))); bm = vals[bi].mean()
    print(f"RESULT beta={beta}  worst_found rho = {bm:.6f} (+-{vals[bi].std():.6f} over seeds)  18*rho = {18*bm:.4f}  "
          f"ratio to zero field u_3: {bm/u3:.3f}  ratio to central (5,0,0)/(5,0,0): {bm/vals[1].mean():.3f}  [{names[bi]}]")
    print("# staples of the worst configuration found (row-major 3x3, re+imj):")
    print(fmt_staples(sts[bi]))
    print(f"# elapsed {time.time()-t0:.0f}s", flush=True)

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "validate":
        validate()
    elif mode == "scalar":           # exact (quadrature) scan of real scalar fields; no Monte Carlo
        scalar_scan()
    elif mode == "refine":           # long hill-climbs + interior scalar fields; fresh-sample paired re-evaluation
        beta, steps, n_rand, n_scal = float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        refine(beta, steps, n_rand, n_scal)
    elif mode == "search":
        for b in sys.argv[2:]:
            search(float(b))
