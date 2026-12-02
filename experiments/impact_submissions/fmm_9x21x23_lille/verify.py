#!/usr/bin/env python3
"""Zero-dependency standalone exact-integer verifier for <9x21x23: 2486> over Z[1/2]."""
import json, pathlib, time

SHIFT = 24  # 2^24 = 16,777,216 >> max L1 entry magnitude (checked explicitly below)

def parse_scaled(entries: list, scale: int) -> list[tuple[int, int]]:
    out = []
    for idx, val in entries:
        if "/" in val:
            n_s, d_s = val.split("/")
            d = int(d_s)
            assert scale % d == 0, f"non-dyadic entry {val}"
            out.append((idx, int(n_s) * (scale // d)))
        else:
            out.append((idx, int(val) * scale))
    return out

def main() -> None:
    t0 = time.perf_counter()
    data = json.loads(pathlib.Path(__file__).with_name("9x21x23_m2486_certified.json").read_text())
    m, n, p = data["format"]
    r = data["rank"]
    assert (m, n, p) == (9, 21, 23) and r == 2486
    dU, dV, dW, D = data["denominators"]["dU"], data["denominators"]["dV"], data["denominators"]["dW"], data["denominators"]["D"]
    assert dU * dV * dW == D

    u_s = [parse_scaled(row, dU) for row in data["u_sparse"]]
    v_s = [parse_scaled(row, dV) for row in data["v_sparse"]]
    w_s = [parse_scaled(row, dW) for row in data["w_sparse"]]
    assert len(u_s) == len(v_s) == len(w_s) == r

    # Exact carry-free base-(2^24) packing of W[t] (207 coordinates) into a single signed int.
    # Verify exact L1 bound: sum_t |U[t,a]*V[t,b]*W[t,c]| < 2^23 guarantees zero carry between slots.
    max_u = max(abs(v) for row in u_s for _, v in row)
    max_v = max(abs(v) for row in v_s for _, v in row)
    max_w = max(abs(v) for row in w_s for _, v in row)
    assert r * max_u * max_v * max_w < (1 << (SHIFT - 1)), "L1 bound exceeds carry-free window"

    w_pack = [sum(wv << (SHIFT * c) for c, wv in wt) for wt in w_s]
    by_a: list[list[tuple[int, int]]] = [[] for _ in range(m * n)]
    for t, ut in enumerate(u_s):
        for a, uv in ut:
            by_a[a].append((t, uv))

    nv = n * p
    for a in range(m * n):
        i, j = divmod(a, n)
        acc = [0] * nv
        for t, uv in by_a[a]:
            wp = w_pack[t]
            for b, vv in v_s[t]:
                acc[b] += (uv * vv) * wp
        for b in range(nv):
            j2, k = divmod(b, p)
            exp = (D << (SHIFT * (k * m + i))) if j2 == j else 0
            assert acc[b] == exp, f"Brent mismatch at a=({i},{j}), b=({j2},{k})"

    dt = time.perf_counter() - t0
    print(f"PASS <{m}x{n}x{p}: {r}> over Z[1/2] (D={D}): all {m*n*n*p*m*p:,} Brent equations exact (0 failed) in {dt:.3f}s")

if __name__ == "__main__":
    main()
