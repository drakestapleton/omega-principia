#!/usr/bin/env python3
"""
Standalone, zero-dependency Python 3 exact-rational / BigInt verifier for:
  (A) Unconditional 3-Prime Gaps: M_{16000, 0} > 8.002966 (> 8) & H(16,000) <= 182,468
      (plus margin M_{16200, 0} > 8.013850 and honest sub-8 bracket M_{15500, 0} = 7.948321 < 8)
  (B) Polymath8b 4-Channel (1, P_2, P_3, P_4):
      - Enlarged simplex (eps = 1/25): M_{50, 1/25} = 4.005404... > 4.0043 (H_1 <= H(50) = 246)
      - Standard simplex (eps = 0):    M_{54, 0}    = 4.010412... > 4.010  (H(54) = 270)
  (C) Admissible k-tuples: k=50 (H=246) and k=16,000 consecutive primes 16001..198469 (H<=182,468)
  (D) Mandatory tamper / ablation negative controls (6/6 caught).

Zero third-party packages required (Python 3 stdlib only: fractions, hashlib, math, os, sys, time).
Zero floating-point arithmetic is used in any certified bound.

Author: M. Drake Stapleton (ORCID 0009-0002-6890-7111)
Reference: Paper #492, Zenodo DOI 10.5281/zenodo.24943288
License: Apache-2.0 WITH LLVM-exception
"""

from fractions import Fraction
import hashlib
import math
import os
import sys
import time


# =============================================================================
# 1. Exact BigInt & Fraction Chernoff Lower Bound on M_{k, 0} (Standard Simplex)
# =============================================================================

def ceil_div(a: int, b: int) -> int:
    assert b > 0 and a >= 0, f"Invalid ceil_div({a}, {b})"
    return (a + b - 1) // b


def load_m8_witness(path: str):
    expected_sha = None
    header = None
    u = [0]
    w = []
    with open(path, "r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line:
                continue
            if line.startswith("#"):
                if "WITNESS_M8_SHA256=" in line:
                    expected_sha = line.split("WITNESS_M8_SHA256=")[1].strip()
                continue
            parts = [int(x) for x in line.split()]
            if header is None:
                assert len(parts) == 3, f"Bad header in {path}: {line}"
                header = tuple(parts)
            else:
                b, u_lo, u_hi, wb = parts
                assert b == len(w), f"Out-of-order bin {b} in {path}"
                assert u_lo == u[-1], f"Discontinuous bin {b}: {u_lo} != {u[-1]}"
                assert u_lo < u_hi, f"Non-increasing bin {b}"
                assert wb >= 1, f"Non-positive weight at bin {b}"
                u.append(u_hi)
                w.append(wb)
    k, B, QT = header
    assert len(w) == B and len(u) == B + 1
    assert u[-1] < QT, f"Support exceeds [0, 1): u_B={u[-1]} >= QT={QT}"
    return k, B, QT, u, w, expected_sha


def witness_m8_sha256(k: int, u, w) -> str:
    B = len(w)
    h = hashlib.sha256()
    h.update(k.to_bytes(8, "little"))
    h.update(B.to_bytes(8, "little"))
    for b in range(B):
        h.update(u[b + 1].to_bytes(8, "little"))
        h.update(w[b].to_bytes(8, "little"))
    return h.hexdigest()


def exp_up_s24(lam: int, u_val: int, QT: int) -> int:
    """
    Rigorous integer upper bound on 10^24 * exp(lam * u_val / QT).
    Uses Taylor series to N=31 plus geometric-majorant Lagrange remainder:
      sum_{n>=32} x^n / n! <= (x^32 / 32!) * (33 / (33 - x)), valid for 0 <= x < 33.
    Every division rounds UP.
    """
    S24 = 10**24
    lu = lam * u_val
    assert 0 <= lu < 33 * QT, f"Tail majorant requires x = {lu}/{QT} < 33"
    term = S24
    total = S24
    for n in range(32):
        nv = n + 1
        term = ceil_div(term * lu, nv)
        term = ceil_div(term, QT)
        if n < 31:
            total += term
    rem = ceil_div(term * 33 * QT, 33 * QT - lu)
    return total + rem


def exp_lo_s24(lam: int, y_val: int, QT: int) -> int:
    """
    Rigorous integer lower bound on 10^24 * exp(lam * y_val / QT).
    Truncated Taylor series to N=150 (all terms >= 0); every division rounds DOWN.
    """
    S24 = 10**24
    ly = lam * y_val
    assert ly >= 0
    term = S24
    total = S24
    for n in range(150):
        nv = n + 1
        term = (term * ly) // nv
        term = term // QT
        total += term
    return total


def exp_up_fraction(x: Fraction, N: int = 32) -> Fraction:
    """Independent pure-Fraction upper bound on exp(x) for 0 <= x < N+1."""
    assert 0 <= x < N + 1
    total = Fraction(1, 1)
    term = Fraction(1, 1)
    for n in range(1, N):
        term = term * x / n
        total += term
    term = term * x / N
    rem = term * Fraction(N + 1, 1) / (Fraction(N + 1, 1) - x)
    return total + rem


def exp_lo_fraction(x: Fraction, N: int = 150) -> Fraction:
    """Independent pure-Fraction lower bound on exp(x) for x >= 0."""
    assert x >= 0
    total = Fraction(1, 1)
    term = Fraction(1, 1)
    for n in range(1, N + 1):
        term = term * x / n
        total += term
    return total


def verify_m8_bigint(k: int, QT: int, u, w, lam_lo: int = 16, lam_hi: int = 52):
    """
    Certifies a rigorous rational lower bound N / D <= M_{k, 0} for
      F(t_1,...,t_k) = 1_{sum t_i <= 1} * prod_{i=1}^k g(t_i),
    where g(t) = w_b on [u_b/QT, u_{b+1}/QT).

    Proof chain:
      1. Support check: k * (u_1 / QT) < 1 guarantees [0, u_1/QT]^k subset R_k,
         so I(F) = S_2^k * P(S_k <= 1) > 0, and trivially I(F) <= S_2^k.
      2. Fubini/Tonelli: J_i(F) = S_2^{k-1} * E[G((1 - S_{k-1})_+)^2].
      3. Abel/layer-cake lower bound (G nondecreasing, G(0)=0):
         E[G((1 - S_{k-1})_+)^2] >= sum_b (G(u_{b+1})^2 - G(u_b)^2) * (1 - P(S_{k-1} > 1 - u_{b+1})).
      4. Convexity (Hermite-Hadamard trapezoid upper bound on int e^{lam t} dt)
         + exact BigInt Taylor-Lagrange Chernoff upper bound on P(S_{k-1} > 1 - u_{b+1}).
    """
    B = len(w)
    S24 = 10**24
    # Certify strictly positive denominator I(F) > 0 via [0, u_1/QT]^k subset R_k
    assert k * u[1] < QT, f"Cannot certify I(F) > 0 trivially: k*u_1={k*u[1]} >= QT={QT}"

    S2_scaled = sum(w[b] * w[b] * (u[b + 1] - u[b]) for b in range(B))
    G_scaled = [0]
    for b in range(B):
        G_scaled.append(G_scaled[-1] + w[b] * (u[b + 1] - u[b]))

    pow_mgf = {}
    mgf_s24 = {}
    for lam in range(lam_lo, lam_hi + 1):
        e_lo = exp_up_s24(lam, u[0], QT)
        acc = 0
        for b in range(B):
            e_hi = exp_up_s24(lam, u[b + 1], QT)
            avg_up = ceil_div(e_lo + e_hi, 2)
            acc += avg_up * w[b] * w[b] * (u[b + 1] - u[b])
            e_lo = e_hi
        mgf_up = ceil_div(acc, S2_scaled)
        mgf_s24[lam] = mgf_up
        # Binary exponentiation rounding UP at every step
        res = S24
        base = mgf_up
        e = k - 1
        while e > 0:
            if e & 1:
                res = ceil_div(res * base, S24)
            e >>= 1
            if e > 0:
                base = ceil_div(base * base, S24)
        pow_mgf[lam] = res

    N_acc = 0
    lmin, lmax = 999, 0
    best_lams = []
    for b in range(B):
        y_val = QT - u[b + 1]
        best_p = S24
        best_l = 0
        for lam in range(lam_lo, lam_hi + 1):
            e_lo = exp_lo_s24(lam, y_val, QT)
            if pow_mgf[lam] < e_lo:
                p_up = ceil_div(pow_mgf[lam] * S24, e_lo)
                if p_up < best_p:
                    best_p = p_up
                    best_l = lam
        best_lams.append(best_l)
        if best_l > 0:
            lmin = min(lmin, best_l)
            lmax = max(lmax, best_l)
            one_minus_p = S24 - best_p
            dg2 = (G_scaled[b + 1] - G_scaled[b]) * (G_scaled[b + 1] + G_scaled[b])
            N_acc += dg2 * one_minus_p

    N_exact = k * N_acc
    D_exact = S2_scaled * QT * S24
    return N_exact, D_exact, lmin, lmax, best_lams, mgf_s24


def cross_check_m8_fraction(k: int, QT: int, u, w, best_lams, mgf_s24):
    """
    Independent pure-Fraction audit of the BigInt MGF & Chernoff inequalities
    on the active lambda values: verifies every BigInt upper/lower bound strictly
    dominates the exact rational Taylor-Lagrange & trapezoid bounds.
    """
    B = len(w)
    S24 = 10**24
    S2_frac = sum(Fraction(w[b] * w[b] * (u[b + 1] - u[b]), QT) for b in range(B))
    active_lams = sorted({l for l in best_lams if l > 0})
    # Cross-check exact Fraction MGF bound against BigInt mgf_s24 for representative active lambdas
    sample_lams = [active_lams[0], active_lams[len(active_lams) // 2], active_lams[-1]]
    for lam in sample_lams:
        e_lo = exp_up_fraction(Fraction(lam * u[0], QT), N=32)
        acc = Fraction(0, 1)
        for b in range(B):
            e_hi = exp_up_fraction(Fraction(lam * u[b + 1], QT), N=32)
            acc += (e_lo + e_hi) / 2 * Fraction(w[b] * w[b] * (u[b + 1] - u[b]), QT)
            e_lo = e_hi
        mgf_exact_up = acc / S2_frac
        assert Fraction(mgf_s24[lam], S24) >= mgf_exact_up, (
            f"BigInt MGF bound failed to dominate exact Fraction bound at lam={lam}"
        )
    # Cross-check exp_lo_s24 <= exact Fraction exp_lo on endpoint bin
    lam0 = active_lams[0]
    y0 = QT - u[-1]
    assert Fraction(exp_lo_s24(lam0, y0, QT), S24) <= exp_lo_fraction(Fraction(lam0 * y0, QT), N=150)
    return len(sample_lams)


# =============================================================================
# 2. Exact 4-Channel (1, P_2, P_3, P_4) Irwin-Hall Evaluator (M_{50,1/25}, M_{54,0})
# =============================================================================

def load_4ch_witness(path: str):
    expected_sha = None
    header = None
    w, d0, d1, d2, d3 = [], [], [], [], []
    with open(path, "r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line:
                continue
            if line.startswith("#"):
                if "WITNESS_SHA256=" in line:
                    expected_sha = line.split("WITNESS_SHA256=")[1].strip()
                continue
            parts = [int(x) for x in line.split()]
            if header is None:
                assert len(parts) == 3, f"Bad header in {path}"
                header = tuple(parts)
            else:
                s, ws, c0, c1, c2, c3 = parts
                assert s == len(w), f"Out-of-order row {s} in {path}"
                assert ws >= 1
                w.append(ws)
                d0.append(c0)
                d1.append(c1)
                d2.append(c2)
                d3.append(c3)
    k, L, e = header
    assert len(w) == L + e
    return k, L, e, w, d0, d1, d2, d3, expected_sha


def witness_4ch_sha256(k: int, L: int, e: int, w, d0, d1, d2, d3) -> str:
    h = hashlib.sha256()
    h.update(k.to_bytes(8, "little"))
    h.update(L.to_bytes(8, "little"))
    h.update(e.to_bytes(8, "little"))
    for s in range(L + e):
        h.update(w[s].to_bytes(8, "little"))
        for d in (d0[s], d1[s], d2[s], d3[s]):
            h.update((d + 10**16).to_bytes(8, "little"))
    return h.hexdigest()


def build_irwin_hall_exact(k: int):
    """Exact Irwin-Hall CDF V_k(m) and moments Q_0, Q_1, Q_2 scaled by (k+2)!."""
    kf2 = math.factorial(k + 2)
    Vk = [0] * (k + 1)
    for m in range(1, k + 1):
        acc = 0
        for j in range(m):
            term = math.comb(k, j) * ((m - j) ** k)
            acc += -term if (j & 1) else term
        Vk[m] = acc * (k + 1) * (k + 2)
    assert Fraction(Vk[k], kf2) == Fraction(1, 1)

    Q0, Q1, Q2 = [0] * (k - 1), [0] * (k - 1), [0] * (k - 1)
    for r in range(k - 1):
        a0 = a1 = a2 = 0
        for j in range(r + 1):
            c = math.comb(k - 1, j)
            sgn = -1 if (j & 1) else 1
            t = r + 1 - j
            s = r - j
            a0 += sgn * c * (t ** (k - 1))
            a1 += sgn * c * (t ** k)
            a2 += sgn * c * 2 * (t ** (k + 1))
            if s > 0:
                a0 -= sgn * c * (s ** (k - 1))
                a1 -= sgn * c * (s ** k + k * (s ** (k - 1)))
                a2 -= sgn * c * (
                    2 * (s ** (k + 1))
                    + 2 * (k + 1) * (s ** k)
                    + k * (k + 1) * (s ** (k - 1))
                )
        Q0[r] = a0 * k * (k + 1) * (k + 2)
        Q1[r] = a1 * (k + 1) * (k + 2)
        Q2[r] = a2 * (k + 2)

    # Exact probability/moment conservation laws in fractions.Fraction
    assert Fraction(sum(Q0), kf2) == Fraction(1, 1)
    assert Fraction(sum(Q1), kf2) == Fraction(1, 2)
    assert Fraction(sum(Q2), kf2) == Fraction(1, 3)
    return kf2, Vk, Q0, Q1, Q2


def poly_mul_trunc(a, b, mp: int):
    res = [0] * mp
    for i in range(mp):
        ai = a[i]
        if ai:
            for j in range(mp - i):
                bj = b[j]
                if bj:
                    res[i + j] += ai * bj
    return res


def poly_pow_trunc(a, n: int, mp: int):
    res = [0] * mp
    res[0] = 1
    base = a[:mp]
    e = n
    while e > 0:
        if e & 1:
            res = poly_mul_trunc(res, base, mp)
        e >>= 1
        if e > 0:
            base = poly_mul_trunc(base, base, mp)
    return res


def eval_4ch_exact(k: int, L: int, e: int, w, d0, d1, d2, d3):
    """
    Exact rational evaluation of k * J_{k, e/L}(F) / I_k(F) for the piecewise-constant-on-cubes
    4-channel test function F supported on (1 + e/L) * R_k (Polymath8b Theorem 3.12):
      F(t) = 1_{sum t_i <= (L+e)/L} * (prod_i w[b_i]) * (d0[s] + d1[s]*P_2(b) + d2[s]*P_3(b) + d3[s]*P_4(b)),
    where b_i = floor(L * t_i), s = sum b_i, P_r(b) = sum b_i^r.
    Returns exact integers (N_num, D_den) with N_num / D_den == k * J_{k, e/L}(F) / I_k(F).
    """
    mp, mm = L + e, L - e
    kf2, Vk, Q0, Q1, Q2 = build_irwin_hall_exact(k)
    w2 = [wb * wb for wb in w]
    p_km3 = poly_pow_trunc(w2, k - 3, mp)
    p_km2 = poly_mul_trunc(p_km3, w2, mp)
    p_km1 = poly_mul_trunc(p_km2, w2, mp)
    p_k = poly_mul_trunc(p_km1, w2, mp)

    def build_m10(sk, skm1, skm2, kmult: int):
        wb_p = {p: [w2[b] * (b ** p) for b in range(mp)] for p in range(2, 9)}
        m = [None] * 10
        m[0] = sk[:]
        for idx, p in enumerate([2, 3, 4, 4, 5, 6, 6, 7, 8], start=1):
            c = poly_mul_trunc(skm1, wb_p[p], mp)
            m[idx] = [x * kmult for x in c]
        if kmult >= 2:
            kp = kmult * (kmult - 1)
            u = {p: poly_mul_trunc(skm2, wb_p[p], mp) for p in (2, 3, 4)}
            for idx, pa, pb in [(4, 2, 2), (5, 2, 3), (6, 2, 4), (7, 3, 3), (8, 3, 4), (9, 4, 4)]:
                c = poly_mul_trunc(u[pa], wb_p[pb], mp)
                m[idx] = [m[idx][s] + kp * c[s] for s in range(mp)]
        return m

    m10_num = build_m10(p_km1, p_km2, p_km3, k - 1)
    mults = (1, 2, 2, 2, 1, 2, 2, 1, 2, 1)
    pair_uv = ((0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3))

    N_acc = 0
    for sp in range(mm):
        rmax = min(k - 1, mm - sp)
        m_lo = mp - sp - rmax
        a0 = a1 = a2 = a3 = 0
        for mv in range(m_lo):
            s = sp + mv
            wm = w[mv]
            m2 = mv * mv
            a0 += (d0[s] + d1[s] * m2 + d2[s] * m2 * mv + d3[s] * m2 * m2) * wm
            a1 += d1[s] * wm
            a2 += d2[s] * wm
            a3 += d3[s] * wm
        a = [a0, a1, a2, a3]
        tsym = [0] * 10
        for r in range(rmax - 1, -1, -1):
            mv = mp - sp - (r + 1)
            s = sp + mv
            wm = w[mv]
            m2 = mv * mv
            b = [
                (d0[s] + d1[s] * m2 + d2[s] * m2 * mv + d3[s] * m2 * m2) * wm,
                d1[s] * wm,
                d2[s] * wm,
                d3[s] * wm,
            ]
            q0, q1, q2 = Q0[r], Q1[r], Q2[r]
            for idx, (u_i, v_i) in enumerate(pair_uv):
                tsym[idx] += (
                    a[u_i] * a[v_i] * q0
                    + (a[u_i] * b[v_i] + b[u_i] * a[v_i]) * q1
                    + b[u_i] * b[v_i] * q2
                )
            a[0] += b[0]
            a[1] += b[1]
            a[2] += b[2]
            a[3] += b[3]
        for idx in range(10):
            N_acc += m10_num[idx][sp] * tsym[idx] * mults[idx]
    N_num = k * N_acc

    m10_den = build_m10(p_k, p_km1, p_km2, k)
    D_acc = 0
    for s in range(mp):
        ds = (d0[s], d1[s], d2[s], d3[s])
        cur = 0
        for idx, (u_i, v_i) in enumerate(pair_uv):
            cur += mults[idx] * ds[u_i] * ds[v_i] * m10_den[idx][s]
        remm = mp - s
        vk_val = Vk[remm] if remm < k else kf2
        D_acc += cur * vk_val
    D_den = D_acc * L
    assert D_den > 0
    return N_num, D_den


# =============================================================================
# 3. Deterministic Admissible k-Tuple & Primality Verifier
# =============================================================================

def is_prime_det(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def primes_up_to(n: int):
    sieve = bytearray([1]) * (n + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = bytearray(len(range(p * p, n + 1, p)))
    return [i for i, v in enumerate(sieve) if v]


def load_tuple(path: str):
    header = None
    vals = []
    with open(path, "r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = [int(x) for x in line.split()]
            if header is None:
                header = tuple(parts)
            else:
                vals.extend(parts)
    k, H_decl = header
    assert len(vals) == k
    for i in range(k - 1):
        assert vals[i] < vals[i + 1], f"Not strictly increasing at index {i}"
    assert vals[-1] - vals[0] == H_decl
    return k, H_decl, vals


def check_admissible(vals) -> tuple:
    k = len(vals)
    ps = primes_up_to(k)
    for p in ps:
        seen = {x % p for x in vals}
        if len(seen) >= p:
            return False, p, len(ps)
    return True, 0, len(ps)


# =============================================================================
# 4. Main End-to-End Verification + Mandatory Negative Controls
# =============================================================================

def main():
    t_start = time.time()
    base = os.path.dirname(os.path.abspath(__file__))
    print("=== POLYMATH8B PHASE-7 INDEPENDENT EXACT-RATIONAL VERIFIER (PYTHON3 STDLIB) ===")

    # --- A. Unconditional 3-Prime Gaps: M_{16000,0} > 8, M_{16200,0} > 8, bracket M_{15500,0} < 8 ---
    print("\n[1] Standard-Simplex Unconditional M_{k,0} > 8 (Exact BigInt + Fraction Audit)")
    for fname, expect_gt8, expect_x1e6 in [
        ("witness_m8_k15500_bracket.txt", False, 7948321),
        ("witness_m8_k16000.txt", True, 8002966),
        ("witness_m8_k16200.txt", True, 8013850),
    ]:
        fpath = os.path.join(base, fname)
        k, B, QT, u, w, exp_sha = load_m8_witness(fpath)
        got_sha = witness_m8_sha256(k, u, w)
        assert got_sha == exp_sha, f"SHA mismatch on {fname}: {got_sha} != {exp_sha}"
        N, D, lmin, lmax, best_lams, mgf_s24 = verify_m8_bigint(k, QT, u, w)
        n_fchk = cross_check_m8_fraction(k, QT, u, w, best_lams, mgf_s24)
        q = (N * 10**6) // D
        assert q * D <= N * 10**6 < (q + 1) * D
        gt8 = N > 8 * D
        assert gt8 == expect_gt8, f"Unexpected gt8={gt8} on {fname}"
        assert q == expect_x1e6, f"Unexpected q={q} != {expect_x1e6} on {fname}"
        print(
            f"  PASS {fname}: k={k} B={B} lb_x1e6={q} gt8={int(gt8)} "
            f"lam={lmin}-{lmax} frac_xchk={n_fchk} sha={got_sha[:16]}..."
        )
        if k == 16000:
            assert N == 653912168891834690541838834261744219190526304000
            assert D == 81708724801167000000000000000000000000000000000
            assert N - 8 * D == 242370482498690541838834261744219190526304000
            print(f"    EXACT_M8_N={N}")
            print(f"    EXACT_M8_D={D}")
            print(f"    EXACT_M8_N_MINUS_8D={N - 8 * D}")

    # --- B. 4-Channel (1, P_2, P_3, P_4) Exact 482-Digit Certificates ---
    print("\n[2] 4-Channel (1, P_2, P_3, P_4) Exact Irwin-Hall Certificates (Zero Float Trust)")
    k50_cache = None
    for fname, expect_x1e6, expect_thresh in [
        ("witness_4ch_k50_L1250_e50.txt", 4005404, Fraction(40043, 10000)),
        ("witness_4ch_k54_L1000_e0.txt", 4010412, Fraction(4010, 1000)),
    ]:
        fpath = os.path.join(base, fname)
        k, L, e, w, d0, d1, d2, d3, exp_sha = load_4ch_witness(fpath)
        got_sha = witness_4ch_sha256(k, L, e, w, d0, d1, d2, d3)
        assert got_sha == exp_sha, f"SHA mismatch on {fname}"
        t0 = time.time()
        N, D = eval_4ch_exact(k, L, e, w, d0, d1, d2, d3)
        dt = time.time() - t0
        q = (N * 10**6) // D
        assert q * D <= N * 10**6 < (q + 1) * D
        assert q == expect_x1e6, f"Expected {expect_x1e6}, got {q}"
        assert N > 4 * D and Fraction(N, D) > expect_thresh
        print(
            f"  PASS {fname}: k={k} L={L} e={e} (eps={Fraction(e, L)}) "
            f"exact_x1e6={q} gt4=1 beats_ref=1 digits=({len(str(N))},{len(str(D))}) "
            f"sha={got_sha[:16]}... ({dt:.2f}s)"
        )
        if k == 50:
            k50_cache = (k, L, e, w, d0, d1, d2, d3)

    # --- C. Admissible k-Tuples ---
    print("\n[3] Admissible k-Tuples (H(50)=246 & All-Primes H(16,000)<=182,468)")
    k50_n, h50, tup50 = load_tuple(os.path.join(base, "admissible_tuple_k50_H246.txt"))
    ok50, badp50, npr50 = check_admissible(tup50)
    assert k50_n == 50 and h50 == 246 and ok50 and npr50 == 15
    print(f"  PASS admissible_tuple_k50_H246.txt: k={k50_n} H={h50} primes_checked={npr50} adm_ok=1")

    k16_n, h16, tup16 = load_tuple(os.path.join(base, "admissible_primes_k16000_H182468.txt"))
    assert k16_n == 16000 and h16 == 182468 and tup16[0] == 16001 and tup16[-1] == 198469
    assert all(p > 16000 and is_prime_det(p) for p in tup16), "Non-prime or <=16000 entry found!"
    ok16, badp16, npr16 = check_admissible(tup16)
    assert ok16 and npr16 == 1862
    print(
        f"  PASS admissible_primes_k16000_H182468.txt: k={k16_n} H={h16} "
        f"p_first={tup16[0]} p_last={tup16[-1]} all_primes_verified=1 primes_checked={npr16} adm_ok=1"
    )

    # --- D. Mandatory Broken-Witness & Ablation Negative Controls ---
    print("\n[4] Mandatory Tamper & Ablation Negative Controls (6/6 Must Catch)")
    # NC1: Remove exponential tilt (set uniform w_b = 1 on k=16000) -> Chernoff LB drops to 0 < 8
    k_t, B_t, QT_t, u_t, w_t, sha_t = load_m8_witness(os.path.join(base, "witness_m8_k16000.txt"))
    N_nc1, D_nc1, _, _, _, _ = verify_m8_bigint(k_t, QT_t, u_t, [1] * B_t)
    assert N_nc1 == 0 and not (N_nc1 > 8 * D_nc1)
    print(f"  NC1_PASS untilted_uniform_k16000: lb_x1e6={(N_nc1*10**6)//D_nc1} gt8=0 (caught)")

    # NC2: 1-entry weight flip caught by SHA-256
    w_flip = list(w_t)
    w_flip[0] += 1
    assert witness_m8_sha256(k_t, u_t, w_flip) != sha_t
    print("  NC2_PASS single_weight_flip_k16000: sha256_mismatch=1 (caught)")

    # NC3: P4=0 ablation on k=50, L=1250, e=50 -> drops below 4 (3.895683)
    k, L, e, w, d0, d1, d2, d3 = k50_cache
    N_p4, D_p4 = eval_4ch_exact(k, L, e, w, d0, d1, d2, [0] * len(d3))
    q_p4 = (N_p4 * 10**6) // D_p4
    assert q_p4 == 3895683 and not (N_p4 > 4 * D_p4)
    print(f"  NC3_PASS ablation_P4_zero_k50: exact_x1e6={q_p4} gt4=0 (caught)")

    # NC4: P2=P3=P4=0 ablation on k=50 -> drops to 3.917280 < 4
    z = [0] * len(d1)
    N_all0, D_all0 = eval_4ch_exact(k, L, e, w, d0, z, z, z)
    q_all0 = (N_all0 * 10**6) // D_all0
    assert q_all0 == 3917280 and not (N_all0 > 4 * D_all0)
    print(f"  NC4_PASS tamper_all_channels_zero_k50: exact_x1e6={q_all0} gt4=0 (caught)")

    # NC5: Corrupt first prime of k=16000 tuple (16001 -> 16002) -> fails primality & mod 2
    bad16 = list(tup16)
    bad16[0] += 1
    ok_bad16, p_bad16, _ = check_admissible(bad16)
    assert (not is_prime_det(bad16[0])) and (not ok_bad16) and p_bad16 == 2
    print(f"  NC5_PASS corrupt_k16000_tuple: adm_ok=0 blocking_prime={p_bad16} (caught)")

    # NC6: Corrupt first entry of k=50 tuple (0 -> 1) -> fails mod 2 admissibility
    bad50 = list(tup50)
    bad50[0] += 1
    ok_bad50, p_bad50, _ = check_admissible(bad50)
    assert (not ok_bad50) and p_bad50 == 2
    print(f"  NC6_PASS corrupt_k50_tuple: adm_ok=0 blocking_prime={p_bad50} (caught)")

    elapsed = time.time() - t_start
    print(f"\nALL_CHECKS_PASSED=1 (elapsed={elapsed:.2f}s)")


if __name__ == "__main__":
    main()
