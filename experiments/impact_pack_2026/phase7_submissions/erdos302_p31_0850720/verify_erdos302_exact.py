#!/usr/bin/env python3
"""
Standalone, zero-dependency Python 3 exact-rational verifier for Open Erdos Problem #302:
  limsup_{N -> inf} f_{302}(N) / N
    <= 597,512,912,903,715,422,577,670,181,727,436,800 /
       702,361,488,515,940,586,102,881,998,133,470,437
     = 0.8507199251... < 0.850720

Zero solver trust, zero floating-point arithmetic, zero third-party packages (stdlib only).
Independently verifies from `erdos302_p31_dual_witness.txt`:
  1. Divisor-box constants for P_31 = {2,3,5,7,11,13,17,19,23,29,31}, e = (9,6,4,3,2,2,2,2,1,1,1).
  2. ALL 112,476 deduplicated gadgets (every vertex divides M and <= 3,000,000):
       - Triples (rhs=1): exact 1/a = 1/b + 1/c (a*(b+c) == b*c)
       - 5-vertex Kites (rhs=2): distinctness + exhaustive 5-vertex removal check (tau >= 2)
       - 8-vertex Crowns (rhs=3): 6 witness triples + exhaustive 28-pair hitting-set check (tau >= 3)
       - 10-vertex Super-Crowns (rhs=4): 8 witness triples + exhaustive 120-triple check (tau >= 4)
  3. ALL 31 exact-phase jumps (K <= 190): independent exact branch-and-bound proof that no
     hitting set of size (tau_j - 1) exists for D(M) cap [1, K_j].
  4. ALL 173 dual-packing jumps (198 <= K <= 2,999,808): independent weak LP duality check
     confirming max_v(g) <= K_j, y_g > 0, exact vertex loads, ml = max load, tw = sum y_g * rhs_g,
     and ceil(tw / ml) >= tau_j.
  5. Exact `fractions.Fraction` Self-Similar Divisor-Box Bootstrap identity (zero float trust),
     confirming < 0.850720, < 140803024/163562355 (0.860852), < 9/10, and honestly > 0.8500.
  6. 6/6 mandatory broken-witness negative controls.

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

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
EXPS   = (9, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1)
K_MAX  = 3_000_000

CROWN_EDGES = ((0, 1, 3), (1, 2, 4), (2, 3, 4), (2, 5, 6), (3, 5, 7), (4, 6, 7))
SC10_PAIRS  = ((0, 1), (0, 3), (0, 6), (5, 6), (5, 7), (6, 7))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_unit_frac_triple(x: int, y: int, z: int) -> bool:
    """Exact check for distinct positive integers satisfying 1/a = 1/b + 1/c."""
    if x <= 0 or y <= 0 or z <= 0:
        return False
    a, b, c = sorted((x, y, z))
    return a < b < c and a * (b + c) == b * c


def verify_kite(verts) -> bool:
    """Exhaustively verifies 5 distinct vertices have hitting number tau >= 2."""
    if len(verts) != 5 or len(set(verts)) != 5:
        return False
    for rem in range(5):
        rem_v = [verts[i] for i in range(5) if i != rem]
        found = False
        for i in range(4):
            for j in range(i + 1, 4):
                for k in range(j + 1, 4):
                    if is_unit_frac_triple(rem_v[i], rem_v[j], rem_v[k]):
                        found = True
                        break
                if found:
                    break
            if found:
                break
        if not found:
            return False
    return True


def verify_crown8(verts) -> bool:
    """Verifies 8 distinct vertices form the 6 Crown triples and have zero 2-vertex hitting sets."""
    if len(verts) != 8 or len(set(verts)) != 8:
        return False
    for i, j, k in CROWN_EDGES:
        if not is_unit_frac_triple(verts[i], verts[j], verts[k]):
            return False
    for x in range(8):
        for y in range(x + 1, 8):
            if all(x in e or y in e for e in CROWN_EDGES):
                return False
    return True


def verify_sc10(verts, pair_id: int, check_all_120: bool = True) -> bool:
    """Verifies 10 distinct vertices form the 8 Super-Crown triples and have zero 3-vertex hitting sets."""
    if len(verts) != 10 or len(set(verts)) != 10:
        return False
    if not (0 <= pair_id < len(SC10_PAIRS)):
        return False
    pi, pj = SC10_PAIRS[pair_id]
    edges = CROWN_EDGES + ((8, 9, pi), (8, 9, pj))
    for i, j, k in edges:
        if not is_unit_frac_triple(verts[i], verts[j], verts[k]):
            return False
    if check_all_120:
        for x in range(10):
            for y in range(x + 1, 10):
                for z in range(y + 1, 10):
                    if all(x in e or y in e or z in e for e in edges):
                        return False
    return True


def verify_sc10_custom_pair(pi: int, pj: int) -> bool:
    """Structural check: returns True iff no 3 of 10 indices hit all 8 edges (6 Crown + wing on {pi,pj})."""
    edges = CROWN_EDGES + ((8, 9, pi), (8, 9, pj))
    for x in range(10):
        for y in range(x + 1, 10):
            for z in range(y + 1, 10):
                if all(x in e or y in e or z in e for e in edges):
                    return False
    return True


def build_divisors_up_to(M_primes, M_exps, kmax: int):
    divs = [1]
    for p, e in zip(M_primes, M_exps):
        cur = []
        pw = 1
        for _ in range(e):
            pw *= p
            if pw > kmax:
                break
            for d in divs:
                v = d * pw
                if v <= kmax:
                    cur.append(v)
        divs.extend(cur)
    divs.sort()
    return divs


def exact_has_hitting_set_le(n_verts: int, triples, max_size: int) -> bool:
    """
    Independent exact branch-and-bound solver returning True iff the 3-uniform hypergraph
    on {0..n_verts-1} admits a hitting set of size <= max_size.
    Proves tau >= max_size + 1 when it returns False.
    """
    # state[v]: 0 = chosen in hitting set, 1 = undecided, 2 = forbidden
    state = [1] * n_verts

    def dfs(budget: int) -> bool:
        # Scan active triples; compute greedy disjoint packing lower bound and unit/pair clauses
        deg = [0] * n_verts
        deg2 = [0] * n_verts
        used_pack = [False] * n_verts
        pack_lb = 0
        active_cnt = 0
        forced_v = -1
        has_size2 = False

        for a, b, c in triples:
            sa, sb, sc = state[a], state[b], state[c]
            if sa == 0 or sb == 0 or sc == 0:
                continue
            free = 0
            fv = -1
            if sa == 1:
                free += 1
                fv = a
            if sb == 1:
                free += 1
                fv = b
            if sc == 1:
                free += 1
                fv = c
            if free == 0:
                return False
            active_cnt += 1
            if free == 1:
                forced_v = fv
            if not (used_pack[a] or used_pack[b] or used_pack[c]):
                pack_lb += 1
                used_pack[a] = used_pack[b] = used_pack[c] = True
            if free == 2:
                has_size2 = True
            if sa == 1:
                deg[a] += 1
                if free == 2:
                    deg2[a] += 1
            if sb == 1:
                deg[b] += 1
                if free == 2:
                    deg2[b] += 1
            if sc == 1:
                deg[c] += 1
                if free == 2:
                    deg2[c] += 1

        if active_cnt == 0:
            return True
        if pack_lb > budget:
            return False
        if budget == 0:
            return False

        if forced_v >= 0:
            state[forced_v] = 0
            ok = dfs(budget - 1)
            state[forced_v] = 1
            return ok

        best_v = -1
        best_sc = 0
        for v in range(n_verts):
            if state[v] == 1:
                sc = (deg2[v] * 1024 + deg[v]) if has_size2 else deg[v]
                if sc > best_sc:
                    best_sc = sc
                    best_v = v
        if best_v < 0:
            return False

        # Branch 1: include best_v
        state[best_v] = 0
        if dfs(budget - 1):
            state[best_v] = 1
            return True
        # Branch 2: forbid best_v
        state[best_v] = 2
        ok = dfs(budget)
        state[best_v] = 1
        return ok

    return dfs(max_size)


def main():
    t0 = time.time()
    base = os.path.dirname(os.path.abspath(__file__))
    wpath = os.path.join(base, "erdos302_p31_dual_witness.txt")

    print("=== OPEN ERDOS #302 PHASE-7 INDEPENDENT ZERO-TRUST VERIFIER (PYTHON3 STDLIB) ===")

    # 1. Compute exact box constants
    assert all(is_prime(p) for p in PRIMES) and len(set(PRIMES)) == len(PRIMES)
    M = 1
    Q = 1
    phi_Q = 1
    MQ = 1
    C_num = 1
    for p, e in zip(PRIMES, EXPS):
        M *= p ** e
        Q *= p
        phi_Q *= (p - 1)
        MQ *= p ** (e + 1)
        C_num *= (p ** (e + 1) - 1)
    S_tail_num = sum(MQ // (p ** (e + 1)) for p, e in zip(PRIMES, EXPS))
    assert M == 3529687638875637919680000
    assert Q == 200560490130 and phi_Q == 30656102400
    assert MQ == 707915882858700383287434372758400000
    assert C_num == 702380289218625131793804479692800000
    assert S_tail_num == 5554394342759797184552374624929563
    print(f"[1] Box Constants P_31 Verified: M={M}, Q={Q}, phi(Q)={phi_Q}")

    # Build exact prefix divisors & triples for exact B&B phase (K <= 190)
    small_divs = build_divisors_up_to(PRIMES, EXPS, 200)
    div_idx = {d: i for i, d in enumerate(small_divs)}
    small_triples = []
    for ic, c in enumerate(small_divs):
        for ia in range(ic):
            a = small_divs[ia]
            diff = c - a
            if (a * c) % diff == 0:
                b = (a * c) // diff
                if a < b < c and b in div_idx:
                    small_triples.append((ia, div_idx[b], ic))

    # 2. Stream-parse & zero-trust audit EVERY gadget and EVERY jump from witness file
    raw_bytes = open(wpath, "rb").read()
    wsha = hashlib.sha256(raw_bytes).hexdigest()
    print(f"[2] Witness file SHA-256: {wsha} ({len(raw_bytes):,} bytes)")

    # gadget store: gid -> (rhs, max_v, verts_tuple)
    gadgets = {}
    g_counts = {1: 0, 2: 0, 3: 0, 4: 0}
    sample_crown = None
    sample_sc10 = None
    jumps = []  # (K, tau, src)
    exact_jumps = 0
    dual_jumps = 0
    total_dual_nnz = 0
    last_dual_check = None

    for raw_line in raw_bytes.decode("ascii").splitlines():
        if not raw_line or raw_line[0] == "#":
            continue
        toks = raw_line.split()
        tag = toks[0]
        if tag == "G":
            gid = int(toks[1])
            kind = int(toks[2])
            extra = int(toks[3])
            verts = tuple(int(x) for x in toks[4:])
            assert gid == len(gadgets) + 1, f"Non-sequential gid {gid}"
            # Verify every vertex is a positive divisor of M within [1, K_MAX]
            for v in verts:
                assert 1 <= v <= K_MAX and (M % v == 0), f"Invalid divisor {v} in gadget {gid}"
            if kind == 1:
                assert len(verts) == 3 and is_unit_frac_triple(*verts), f"Bad triple gid={gid}"
                rhs = 1
            elif kind == 2:
                assert verify_kite(verts), f"Bad kite gid={gid}"
                rhs = 2
            elif kind == 3:
                assert verify_crown8(verts), f"Bad crown8 gid={gid}"
                rhs = 3
                if sample_crown is None:
                    sample_crown = verts
            elif kind == 4:
                assert verify_sc10(verts, extra, check_all_120=True), f"Bad sc10 gid={gid}"
                rhs = 4
                if sample_sc10 is None:
                    sample_sc10 = (verts, extra)
            else:
                raise AssertionError(f"Unknown gadget kind {kind}")
            gadgets[gid] = (rhs, max(verts), verts)
            g_counts[kind] += 1

        elif tag == "E":
            j_idx = int(toks[1])
            K = int(toks[2])
            tau = int(toks[3])
            assert j_idx == len(jumps), f"Jump index mismatch {j_idx} != {len(jumps)}"
            assert 1 <= K <= 200 and M % K == 0
            if jumps:
                assert K > jumps[-1][0] and tau > jumps[-1][1]
            # Independently prove tau(D(M) cap [1, K]) >= tau via exact branch-and-bound!
            n_v = sum(1 for d in small_divs if d <= K)
            sub_tri = [t for t in small_triples if t[2] < n_v]
            assert not exact_has_hitting_set_le(n_v, sub_tri, tau - 1), (
                f"Exact B&B REFUTED jump E {j_idx}: K={K} admits hitting set of size <= {tau-1}!"
            )
            jumps.append((K, tau, 0))
            exact_jumps += 1

        elif tag == "D":
            j_idx = int(toks[1])
            K = int(toks[2])
            tau = int(toks[3])
            decl_tw = int(toks[4])
            decl_ml = int(toks[5])
            decl_nnz = int(toks[6])
            pairs = toks[7:]
            assert j_idx == len(jumps), f"Jump index mismatch {j_idx} != {len(jumps)}"
            assert 1 <= K <= K_MAX and M % K == 0
            assert len(pairs) == decl_nnz
            if jumps:
                assert K > jumps[-1][0] and tau > jumps[-1][1]

            load = {}
            tw = 0
            for p_str in pairs:
                g_s, y_s = p_str.split(":")
                gid = int(g_s)
                yv = int(y_s)
                assert yv > 0, f"Non-positive dual weight {yv}"
                rhs, mv, verts = gadgets[gid]
                assert mv <= K, f"Out-of-range gadget gid={gid} max_v={mv} > K={K}"
                tw += yv * rhs
                for v in verts:
                    load[v] = load.get(v, 0) + yv
            ml = max(load.values()) if load else 0
            assert ml > 0 and tw == decl_tw and ml == decl_ml, (
                f"Dual mismatch at j={j_idx}: got ({tw},{ml}) != ({decl_tw},{decl_ml})"
            )
            # Weak LP Duality: ml * |X| >= tw => |X| >= ceil(tw / ml) >= tau
            cert_tau = (tw + ml - 1) // ml
            assert cert_tau >= tau, f"Weak LP duality failed at j={j_idx}: ceil({tw}/{ml})={cert_tau} < {tau}"
            jumps.append((K, tau, 1))
            dual_jumps += 1
            total_dual_nnz += decl_nnz
            last_dual_check = (K, tau, tw, ml, pairs)

    assert len(jumps) == 204 and exact_jumps == 31 and dual_jumps == 173
    print(
        f"[3] Zero-Trust Gadget Audit PASSED: tri={g_counts[1]} kites={g_counts[2]} "
        f"crowns8={g_counts[3]} sc10={g_counts[4]} (total={len(gadgets)}, all 120-triple checked, 0 errors)"
    )
    print(
        f"[4] All 204 Prefix Jumps Certified: exact_bb={exact_jumps} (K<=190), "
        f"weak_lp_dual={dual_jumps} (K<=2,999,808, max_tau={jumps[-1][1]}, total_nnz={total_dual_nnz})"
    )

    # 3. Exact Fraction Self-Similar Divisor-Box Bootstrap
    sum_M_div_K = 0
    prev_tau = 0
    for K, tau, _ in jumps:
        assert M % K == 0
        sum_M_div_K += (tau - prev_tau) * (M // K)
        prev_tau = tau
    N_raw = C_num - phi_Q * sum_M_div_K
    D_raw = MQ - S_tail_num
    assert sum_M_div_K == 3420766767627632572630443
    assert N_raw == 597512912903715422577670181727436800
    assert D_raw == 702361488515940586102881998133470437
    assert math.gcd(N_raw, D_raw) == 1

    # Also compute independently via fractions.Fraction directly from C, D_in, S_tail
    C_frac = Fraction(1, 1)
    S_tail_frac = Fraction(0, 1)
    for p, e in zip(PRIMES, EXPS):
        C_frac *= (1 - Fraction(1, p ** (e + 1)))
        S_tail_frac += Fraction(1, p ** (e + 1))
    D_in_frac = Fraction(phi_Q, Q) * sum(
        Fraction(jumps[i][1] - (jumps[i - 1][1] if i > 0 else 0), jumps[i][0])
        for i in range(len(jumps))
    )
    alpha_ub = (C_frac - D_in_frac) / (1 - S_tail_frac)
    assert alpha_ub == Fraction(N_raw, D_raw)
    assert alpha_ub < Fraction(850720, 1_000_000)
    assert alpha_ub < Fraction(20710489936391081692926641602560, 24309860970118413268388371757707)
    assert alpha_ub < Fraction(140803024, 163562355)
    assert alpha_ub < Fraction(9, 10)
    # Honest boundary: strictly above 0.8500
    assert alpha_ub > Fraction(85, 100)

    ub_x1e6 = (N_raw * 10**6) // D_raw
    assert ub_x1e6 == 850719
    print(f"[5] Exact Rational Bootstrap PASSED (fractions.Fraction == BigInt, gcd=1):")
    print(f"    N_exact = {N_raw}")
    print(f"    D_exact = {D_raw}")
    print(f"    alpha <= {N_raw / D_raw:.10f} < 0.850720 (ub_x1e6={ub_x1e6}, beats 0.860852 by -10,133 ppm, beats Phase 6 by -1,218 ppm)")

    # 4. Mandatory 6/6 Broken-Witness Negative Controls
    print("\n[6] Mandatory Broken-Witness Negative Controls (6/6 Must Catch)")
    # NC1: Invalid unit-fraction triple (2, 3, 5)
    assert not is_unit_frac_triple(2, 3, 5)
    print("  NC1_PASS bad_triple_(2,3,5): rejected=1")

    # NC2: Collapsed kite (duplicate vertex)
    assert not verify_kite((2, 3, 6, 4, 2))
    print("  NC2_PASS collapsed_kite_dup_vertex: rejected=1")

    # NC3: Collapsed 8-vertex Crown (v[5] := v[0])
    bad_c8 = list(sample_crown)
    bad_c8[5] = bad_c8[0]
    assert not verify_crown8(tuple(bad_c8))
    print("  NC3_PASS collapsed_crown8_v5_eq_v0: rejected=1")

    # NC4: Invalid Crown pair {A, H} = (0, 7) has 3-vertex hitting set {0, 7, 2}
    assert not verify_sc10_custom_pair(0, 7)
    print("  NC4_PASS bad_sc10_pair_AH_(0,7): 3hit_found_rejected=1")

    # NC5: Inflating tau on final jump by +1 violates Weak LP Duality (ceil(tw/ml) < tau+1)
    K_last, tau_last, tw_last, ml_last, _ = last_dual_check
    assert (tw_last + ml_last - 1) // ml_last < tau_last + 1
    # And exact B&B catches claiming tau(6) >= 2 (since {6} hits (2,3,6) with size 1!)
    n_v6 = sum(1 for d in small_divs if d <= 6)
    sub_tri6 = [t for t in small_triples if t[2] < n_v6]
    assert exact_has_hitting_set_le(n_v6, sub_tri6, 1)
    print(f"  NC5_PASS inflated_dual_tau_and_fake_exact_K6: dual_rejected=1 exact_bb_rejected=1")

    # NC6: Honest rejection of fake < 0.8500 claim
    assert not (alpha_ub < Fraction(85, 100))
    print("  NC6_PASS honest_above_08500: alpha_lt_08500=0 (honest)")

    elapsed = time.time() - t0
    print(f"\nALL_ERDOS302_CHECKS_PASSED=1 (elapsed={elapsed:.2f}s)")


if __name__ == "__main__":
    main()
