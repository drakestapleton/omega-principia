#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the 9 binary constant-weight code
lower bounds A(n, 4, w) >= M (2026-12-01).

Checks:
  1. All 31 component partitions (28 frozen .pk files + 3 weight-2 edge-colorings):
     - exact colex length C(n, k),
     - exact pairwise distance-2 neighbor check (0 violations),
     - exact (k-1)-shadow uniqueness check (0 collisions),
     - exact class size vectors matching manifest.json.
  2. All 9 product-partition lower bounds:
     - exact parity & layer weight conditions (k1 + k2 = w, k1 % 2 = par, k1 distinct),
     - exact dot-product layer sums matching claimed M > live_2026_12_01_record.
  3. Explicit full-codeword (w-1)-shadow materialization check on A(25,4,12),
     A(26,4,12), A(27,4,10), and A(28,4,9) (or all 9 with --all-explicit).
  4. 4 adversarial broken-model negative controls (injected distance-2 collisions rejected).
"""

import json
import os
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
COMP_DIR = os.path.join(ROOT, "components")


def decode_char(ch: str) -> int:
    o = ord(ch)
    if 48 <= o <= 57:
        return o - 48
    if 65 <= o <= 90:
        return o - 55
    return 0


def colex_masks(n: int, k: int) -> list[int]:
    return [m for m in range(1 << n) if m.bit_count() == k]


def count_dist2_bad(n: int, k: int, col: list[int]) -> int:
    masks = colex_masks(n, k)
    assert len(col) == len(masks)
    m2i = {m: i for i, m in enumerate(masks)}
    bad = 0
    for i, m in enumerate(masks):
        ci = col[i]
        if ci == 0:
            continue
        for a in range(n):
            if not (m & (1 << a)):
                continue
            m1 = m ^ (1 << a)
            for b in range(n):
                if m & (1 << b):
                    continue
                m2 = m1 ^ (1 << b)
                if m2 > m and col[m2i[m2]] == ci:
                    bad += 1
    return bad


def verify_shadow_unique(n: int, k: int, col: list[int]) -> bool:
    masks = colex_masks(n, k)
    m2i = {m: i for i, m in enumerate(masks)}
    for s in range(1 << n):
        if s.bit_count() != k - 1:
            continue
        seen = 0
        for i in range(n):
            if s & (1 << i):
                continue
            c = col[m2i[s | (1 << i)]]
            if c > 0:
                if seen & (1 << c):
                    return False
                seen |= 1 << c
    return True


def make_k2_classes(n: int) -> list[list[int]]:
    if n % 2 == 0:
        m = n - 1
        cls = [[] for _ in range(m)]
        for c in range(m):
            cls[c].append((1 << c) | (1 << m))
            for d in range(1, n // 2):
                a = (c + d) % m
                b = (c - d) % m
                cls[c].append((1 << a) | (1 << b))
        return cls
    cls = [[] for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            cls[(i + j) % n].append((1 << i) | (1 << j))
    return cls


def main() -> int:
    all_explicit = "--all-explicit" in sys.argv
    man = json.load(open(os.path.join(COMP_DIR, "manifest.json")))

    comp_classes: dict[str, list[list[int]]] = {}
    comp_sizes: dict[str, list[int]] = {}
    comp_cols: dict[str, tuple[int, int, list[int]]] = {}

    print("=== [1/4] Verifying all 28 non-trivial component partitions ===")
    for name, info in man["components"].items():
        n, k, K, expected_sizes = info["n"], info["k"], info["K"], info["sizes"]
        pk = open(os.path.join(COMP_DIR, f"{name}.pk")).read().strip()
        masks = colex_masks(n, k)
        assert len(pk) == len(masks), f"{name}: length mismatch"
        col = [decode_char(ch) for ch in pk]
        bad = count_dist2_bad(n, k, col)
        assert bad == 0, f"{name}: found {bad} distance-2 collisions"
        assert verify_shadow_unique(n, k, col), f"{name}: shadow collision"
        cls = [[] for _ in range(K)]
        for i, c in enumerate(col):
            if c > 0:
                assert 1 <= c <= K
                cls[c - 1].append(masks[i])
        sizes = [len(c) for c in cls]
        assert sizes == expected_sizes, f"{name}: sizes {sizes} != {expected_sizes}"
        comp_classes[name] = cls
        comp_sizes[name] = sizes
        comp_cols[name] = (n, k, col)
        print(f"  PASS {name:12s} J({n:2d},{k}) K={K:2d} sum={sum(sizes):4d} bad=0")

    print("=== [2/4] Verifying 3 weight-2 edge-coloring partitions ===")
    for nm, n in [("K_even_12", 12), ("K_odd_13", 13), ("K_even_14", 14)]:
        cls = make_k2_classes(n)
        masks = colex_masks(n, 2)
        m2i = {m: i for i, m in enumerate(masks)}
        col = [0] * len(masks)
        for ci, c in enumerate(cls):
            for m in c:
                assert col[m2i[m]] == 0
                col[m2i[m]] = ci + 1
        assert count_dist2_bad(n, 2, col) == 0
        assert verify_shadow_unique(n, 2, col)
        comp_classes[nm] = cls
        comp_sizes[nm] = [len(c) for c in cls]
        print(f"  PASS {nm:12s} J({n:2d},2) K={len(cls):2d} sum={sum(comp_sizes[nm]):4d} bad=0")

    def get_classes(tag: str, n: int) -> list[list[int]]:
        comp = tag.endswith("_c")
        base = tag[:-2] if comp else tag
        full_mask = (1 << n) - 1
        if base == "triv0":
            cls = [[0]]
        elif base == "triv1":
            cls = [[1 << i] for i in range(n)]
        elif base in ("K_even", "K_odd"):
            cls = comp_classes[f"{base}_{n}"]
        else:
            cls = comp_classes[base]
        if comp:
            cls = [[full_mask ^ m for m in c] for c in cls]
        return cls

    print("=== [3/4] Verifying all 9 product-partition world records ===")
    explicit_targets = {"A_25_4_12", "A_26_4_12", "A_27_4_10", "A_28_4_9"}
    grand_total = 0
    for name, n, w, n1, n2, par, live, src, layers in man["records"]:
        assert n1 + n2 == n
        seen_k1 = set()
        tot = 0
        for k1, k2, p1, p2 in layers:
            assert k1 + k2 == w and k1 % 2 == par and k1 not in seen_k1
            seen_k1.add(k1)
            c1 = get_classes(p1, n1)
            c2 = get_classes(p2, n2)
            tot += sum(len(a) * len(b) for a, b in zip(c1, c2))
        assert tot > live, f"{name}: {tot} <= {live}"
        grand_total += tot
        msg = f"  PASS {name:10s} live={live:>9d} ({src:2s}) -> ours={tot:>9d} (+{tot - live:3d})"
        if all_explicit or name in explicit_targets:
            seen_shadows = set()
            count = 0
            for k1, k2, p1, p2 in layers:
                c1 = get_classes(p1, n1)
                c2 = get_classes(p2, n2)
                for a, b in zip(c1, c2):
                    for x in a:
                        for y in b:
                            u = x | (y << n1)
                            assert u.bit_count() == w
                            tmp = u
                            while tmp:
                                lsb = tmp & -tmp
                                sh = u ^ lsb
                                if sh in seen_shadows:
                                    raise AssertionError(f"Explicit shadow collision in {name}")
                                seen_shadows.add(sh)
                                tmp ^= lsb
                            count += 1
            assert count == tot and len(seen_shadows) == tot * w
            msg += f" [EXPLICIT {count:,} words, {len(seen_shadows):,} unique (w-1)-shadows OK]"
        print(msg)

    print("=== [4/4] Verifying 4 adversarial broken-model negative controls ===")
    for idx, cname in enumerate(["OUR_K7", "OUR_K5", "OUR_M1", "LS13"], start=1):
        n, k, col = comp_cols[cname]
        bad_col = list(col)
        masks = colex_masks(n, k)
        m2i = {m: i for i, m in enumerate(masks)}
        m0 = masks[0]
        c0 = bad_col[0] if bad_col[0] > 0 else 1
        bad_col[0] = c0
        injected = False
        for i in range(n):
            if m0 & (1 << i):
                for j in range(n):
                    if not (m0 & (1 << j)):
                        bad_col[m2i[m0 ^ (1 << i) ^ (1 << j)]] = c0
                        injected = True
                        break
                if injected:
                    break
        b = count_dist2_bad(n, k, bad_col)
        assert b > 0 and not verify_shadow_unique(n, k, bad_col)
        print(f"  PASS NEG_CTRL_{idx} ({cname}): injected collision detected (bad={b})")

    print(f"ALL_CHECKS_PASS total_codewords={grand_total}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
