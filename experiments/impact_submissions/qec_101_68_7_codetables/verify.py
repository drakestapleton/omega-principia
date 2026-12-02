#!/usr/bin/env python3
"""Zero-dependency standalone verifier for [[101,68,7]]_2, [[104,71,7]]_2, and [[244,218,5]]_2."""
import pathlib, re, time

SPECS = [
    ("QEC_101_68_7", 101, 68, 7, "stabilizers_101_68_7.txt"),
    ("QEC_104_71_7", 104, 71, 7, "stabilizers_104_71_7.txt"),
    ("QEC_244_218_5", 244, 218, 5, "stabilizers_244_218_5.txt"),
]

def verify_code(name: str, n: int, k: int, d: int, txt_path: pathlib.Path, magma_text: str) -> None:
    t0 = time.perf_counter()
    xs, zs, x_strs, z_strs = [], [], [], []
    for line in txt_path.read_text().splitlines():
        if line.startswith("GEN "):
            x_s, z_s = [p.strip() for p in line[4:].split("|")]
            assert len(x_s) == n and len(z_s) == n
            x_strs.append(x_s)
            z_strs.append(z_s)
            xs.append(int(x_s, 2))
            zs.append(int(z_s, 2))
    r = n - k
    assert len(xs) == r, f"{name}: expected {r} generators, got {len(xs)}"

    # Cross-check Magma .m generator rows match .txt bit-for-bit
    mx = re.search(rf"{name}_X := \[(.*?)\];", magma_text, re.S)
    mz = re.search(rf"{name}_Z := \[(.*?)\];", magma_text, re.S)
    assert mx and mz, f"{name}: missing in verify_codetables_records.m"
    assert re.findall(r'"([01]+)"', mx.group(1)) == x_strs, f"{name}: Magma X mismatch"
    assert re.findall(r'"([01]+)"', mz.group(1)) == z_strs, f"{name}: Magma Z mismatch"

    # 1. Pairwise symplectic commutation
    for i in range(r):
        for j in range(i + 1, r):
            assert (((xs[i] & zs[j]) ^ (zs[i] & xs[j])).bit_count() & 1) == 0, f"{name}: non-commuting ({i},{j})"

    # 2. Exact GF(2) rank = r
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
    assert rank == r, f"{name}: rank {rank} != {r}"

    # 3. Exhaustive pure distance check on weight <= (d-1)//2
    col_x = [0] * n
    col_z = [0] * n
    for i in range(r):
        xb, zb = xs[i], zs[i]
        bit = 1 << i
        for q in range(n):
            shift = n - 1 - q
            if (xb >> shift) & 1:
                col_z[q] |= bit
            if (zb >> shift) & 1:
                col_x[q] |= bit
    single = [(col_z[q], col_x[q], col_x[q] ^ col_z[q]) for q in range(n)]

    t = (d - 1) // 2
    seen = {0}
    checked = 1
    if t >= 1:
        for q1 in range(n):
            for s1 in single[q1]:
                assert s1 not in seen, f"{name}: weight-1 collision"
                seen.add(s1)
                checked += 1
    if t >= 2:
        for q1 in range(n):
            for s1 in single[q1]:
                for q2 in range(q1 + 1, n):
                    for s2 in single[q2]:
                        s12 = s1 ^ s2
                        assert s12 not in seen, f"{name}: weight-2 collision"
                        seen.add(s12)
                        checked += 1
    if t >= 3:
        for q1 in range(n):
            for s1 in single[q1]:
                for q2 in range(q1 + 1, n):
                    for s2 in single[q2]:
                        s12 = s1 ^ s2
                        for q3 in range(q2 + 1, n):
                            for s3 in single[q3]:
                                s123 = s12 ^ s3
                                assert s123 not in seen, f"{name}: weight-3 collision"
                                seen.add(s123)
                                checked += 1
    dt = time.perf_counter() - t0
    print(f"PASS {name}: [[{n},{k},{d}]]_2 pure (rank={rank}, {checked:,} distinct Pauli syndromes wt<={t}, Magma parity OK, {dt:.2f}s)")

def main() -> None:
    base = pathlib.Path(__file__).parent
    magma_text = (base / "verify_codetables_records.m").read_text()
    for name, n, k, d, fname in SPECS:
        verify_code(name, n, k, d, base / fname, magma_text)
    print("QEC_CODETABLES_KIT_VERIFY: ALL 3 PASS")

if __name__ == "__main__":
    main()
