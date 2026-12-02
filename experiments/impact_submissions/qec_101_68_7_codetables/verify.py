#!/usr/bin/env python3
"""Zero-dependency standalone verifier for [[101, 68, 7]]_2 quantum stabilizer code."""
import pathlib, sys, time

def main() -> None:
    t0 = time.perf_counter()
    path = pathlib.Path(__file__).with_name("stabilizers_101_68_7.txt")
    xs, zs = [], []
    for line in path.read_text().splitlines():
        if line.startswith("GEN "):
            x_s, z_s = [p.strip() for p in line[4:].split("|")]
            assert len(x_s) == 101 and len(z_s) == 101
            xs.append(int(x_s, 2))
            zs.append(int(z_s, 2))
    n, r = 101, len(xs)
    assert r == 33, f"expected 33 generators, got {r}"

    # 1. Pairwise symplectic commutation
    for i in range(r):
        for j in range(i + 1, r):
            assert (((xs[i] & zs[j]) ^ (zs[i] & xs[j])).bit_count() & 1) == 0, f"non-commuting ({i},{j})"

    # 2. Exact GF(2) rank = 33
    rows = [(xs[i] << n) | zs[i] for i in range(r)]
    rank = 0
    for col in range(2 * n):
        bit = 1 << col
        piv = next((i for i in range(rank, r) if rows[i] & bit), -1)
        if piv < 0:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(r):
            if i != rank and (rows[i] & bit):
                rows[i] ^= rows[rank]
        rank += 1
    assert rank == 33, f"rank={rank} != 33"

    # 3. Single-qubit syndromes (X, Z, Y) for all 101 qubits (303 operators)
    # Pauli P = (px, pz) has syndrome bit i = popcount((xs[i] & pz) ^ (zs[i] & px)) & 1
    sx, sz, sy = [0] * n, [0] * n, [0] * n
    for q in range(n):
        bit = 1 << (n - 1 - q)
        ax = az = 0
        for i in range(r):
            if zs[i] & bit:
                ax |= 1 << i
            if xs[i] & bit:
                az |= 1 << i
        sx[q], sz[q], sy[q] = ax, az, ax ^ az
    single = [(sx[q], sz[q], sy[q]) for q in range(n)]

    # Exhaustive non-degenerate d >= 7 check: all weight <= 3 Paulis have distinct non-zero syndromes
    seen = {0}
    for q in range(n):
        for s in single[q]:
            assert s not in seen, f"weight-1 syndrome collision at q={q}"
            seen.add(s)
    for i in range(n):
        si = single[i]
        for j in range(i + 1, n):
            sj = single[j]
            for a in si:
                for b in sj:
                    s = a ^ b
                    assert s not in seen, f"weight-2 collision ({i},{j})"
                    seen.add(s)
    # Weight-3: check all C(101,3)*27 = 4,499,550 syndromes are distinct and disjoint from weight <= 2
    w3_count = 0
    for i in range(n):
        si = single[i]
        for j in range(i + 1, n):
            pij = [a ^ b for a in si for b in single[j]]
            for k in range(j + 1, n):
                sk = single[k]
                for ab in pij:
                    for c in sk:
                        s = ab ^ c
                        if s in seen:
                            raise AssertionError(f"weight-3 collision at ({i},{j},{k})")
                        seen.add(s)
                        w3_count += 1

    dt = time.perf_counter() - t0
    print(f"PASS [[{n},{n-r},7]]_2: r={r}, rank={rank}, comm=OK, distinct_w<=3_syndromes={len(seen)} (w3={w3_count}) -> d>=7 in {dt:.3f}s")

if __name__ == "__main__":
    main()
