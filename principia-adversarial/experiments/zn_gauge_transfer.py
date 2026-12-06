#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exact (float64) transfer-operator spectra of Z_N lattice gauge theory in 2+1 D on an LxL torus.

EXPLORATORY TOOLING (numpy/scipy), not a formal verification.

Model: Wilson action S = -beta * sum_p Re(omega^{U_p}), isotropic, temporal gauge.
Gauge-invariant slice Hilbert space in the electric (flux) basis: closed Z_N flux = curl of a
height field h on plaquettes (mod global shift) + winding sector w in Z_N^2 (electric-flux /
torelon sectors).  T = M K M with
  K  diagonal:  prod over links of khat(e_link), e_link = h_p - h_p' (+ twist),
  M  = tensor product over plaquettes of the circulant exp((beta/2) Re S_p).
The global-shift-invariant ("charge 0") subspace is the gauge-theory Hilbert space.

Reported per beta:
  q_vac   = lambda_1/lambda_0 in the w=0 sector                (glueball sector)
  q_w     = lambda_0(w)/lambda_0(0) for w != 0                  (torelon sectors)
  q_full  = max of the above = ||Q T Q|| on the full Hilbert space
  r_t     = C(t+1)/C(t) for the centered single-plaquette operator Re S_p, t = 0..3
"""
import sys, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

def build(N, L, beta, w):
    n = L * L
    idx = lambda x, y: (x % L) * L + (y % L)
    u = np.arange(N)
    khat = np.array([np.sum(np.exp(beta * np.cos(2 * np.pi * u / N)) * np.cos(2 * np.pi * e * u / N))
                     for e in range(N)])
    khat = khat / khat[0]
    shape = (N,) * n
    g = np.indices(shape, dtype=np.int8)
    K = np.ones(shape)
    for x in range(L):
        for y in range(L):
            p = idx(x, y)
            q = idx(x + 1, y); tw = w[0] if x == L - 1 else 0
            K *= khat[(g[p] - g[q] + tw) % N]
            q = idx(x, y + 1); tw = w[1] if y == L - 1 else 0
            K *= khat[(g[p] - g[q] + tw) % N]
    lam = np.exp(0.5 * beta * np.cos(2 * np.pi * np.arange(N) / N))
    col = np.real(np.fft.ifft(lam)) / lam[0]
    mm = np.array([[col[(a - b) % N] for b in range(N)] for a in range(N)])
    return K, mm

def apply_M(v, mm, n):
    for ax in range(n):
        v = np.moveaxis(np.tensordot(mm, v, axes=([1], [ax])), 0, ax)
    return v

def proj0(v, N, n):
    out = v.copy()
    for c in range(1, N):
        out += np.roll(v, c, axis=tuple(range(n)))
    return out / N

def sector(N, L, beta, w, k):
    n = L * L; shape = (N,) * n; dim = N ** n
    K, mm = build(N, L, beta, w)
    def T(v):
        v = proj0(v.reshape(shape), N, n)
        v = apply_M(K * apply_M(v, mm, n), mm, n)
        return proj0(v, N, n).ravel()
    op = LinearOperator((dim, dim), matvec=T, dtype=float)
    if dim <= 600:
        A = np.array([T(e) for e in np.eye(dim)]); A = (A + A.T) / 2
        vals, vecs = np.linalg.eigh(A)
    else:
        vals, vecs = eigsh(op, k=k, which='LA', tol=1e-11)
    o = np.argsort(-vals)
    return vals[o][:k], vecs[:, o][:, :k], T

def run(N, L, betas):
    n = L * L; shape = (N,) * n
    print(f"# Z_{N} gauge theory, 2+1 D, {L}x{L} spatial torus, slice dim (per winding sector) = {N**(n-1)}")
    print("# beta  q_vac  q_torelon_max  q_full  r0  r1  r2  r3  C(0)")
    for beta in betas:
        vals, vecs, T = sector(N, L, beta, (0, 0), 3)
        lam0 = vals[0]; om = vecs[:, 0]; q_vac = vals[1] / lam0
        qw = 0.0
        for w in [(1, 0), (0, 1), (1, 1)] + ([(1, 2)] if N > 2 else []):
            vw, _, _ = sector(N, L, beta, w, 1)
            qw = max(qw, vw[0] / lam0)
        O = lambda v: (0.5 * (np.roll(v.reshape(shape), 1, axis=0) + np.roll(v.reshape(shape), -1, axis=0))).ravel()
        f = O(om); mean = om @ f; f = f - mean * om
        C = []; g = f.copy()
        for t in range(5):
            C.append(f @ g); g = T(g) / lam0
        r = [C[t + 1] / C[t] for t in range(4)]
        print(f"{beta:5.2f}  {q_vac:.6f}  {qw:.6f}  {max(q_vac, qw):.6f}  " + "  ".join(f"{x:.6f}" for x in r) + f"  {C[0]:.6e}", flush=True)

if __name__ == "__main__":
    N = int(sys.argv[1]); L = int(sys.argv[2])
    betas = [float(b) for b in sys.argv[3:]] or [0.3, 0.5, 0.7, 0.9, 1.1, 1.3, 1.6, 2.0, 2.5, 3.0]
    run(N, L, betas)
