#!/usr/bin/env python3
"""Zero-dependency standalone exhaustive verifier for CA(333; 4, 24, 3) and CA(270; 4, 18, 3)."""
import pathlib, time

TARGETS = [
    ("ca_4_24_3_N333.txt", 333, 24, 3, 337),
    ("ca_4_18_3_N270.txt", 270, 18, 3, 271),
]

def verify_ca4(path: pathlib.Path, N: int, k: int, v: int) -> int:
    rows = [[int(x) for x in ln.split()] for ln in path.read_text().splitlines() if ln.strip()]
    assert len(rows) == N, f"{path.name}: expected {N} rows, got {len(rows)}"
    masks = [[0] * v for _ in range(k)]
    for r, row in enumerate(rows):
        assert len(row) == k, f"{path.name} row {r}: expected {k} cols"
        bit = 1 << r
        for c, sym in enumerate(row):
            assert 0 <= sym < v, f"{path.name} ({r},{c}): invalid symbol {sym}"
            masks[c][sym] |= bit

    checked = 0
    for c0 in range(k):
        m0 = masks[c0]
        for c1 in range(c0 + 1, k):
            m1 = masks[c1]
            p01 = [a & b for a in m0 for b in m1]
            assert all(p01), f"missing 2-way tuple on ({c0},{c1})"
            for c2 in range(c1 + 1, k):
                m2 = masks[c2]
                p012 = [ab & c for ab in p01 for c in m2]
                assert all(p012), f"missing 3-way tuple on ({c0},{c1},{c2})"
                for c3 in range(c2 + 1, k):
                    m3 = masks[c3]
                    for abc in p012:
                        if not (abc & m3[0]) or not (abc & m3[1]) or not (abc & m3[2]):
                            raise AssertionError(f"missing 4-way tuple on ({c0},{c1},{c2},{c3})")
                    checked += 81
    return checked

def main() -> None:
    t0 = time.perf_counter()
    base = pathlib.Path(__file__).parent
    for fname, N, k, v, prev in TARGETS:
        checked = verify_ca4(base / fname, N, k, v)
        print(f"PASS CA({N}; 4, {k}, {v}) (prev {prev}, {N-prev:+d}): {checked:,}/{checked:,} 4-way tuples covered (0 missing)")
    dt = time.perf_counter() - t0
    print(f"ALL COVERING ARRAYS PASS in {dt:.3f}s")

if __name__ == "__main__":
    main()
