#!/usr/bin/env python3
"""Zero-dependency standalone exact-integer verifier for <9x21x23:2486> and <6x15x17:978> (.json + .exp)."""
import json, pathlib, re, time

SHIFT = 24
TERM_RE = re.compile(r"([+-]?)\s*(?:\((\d+/\d+)\)\*|(\d+)\*)?([abc])(\d+)_(\d+)")

def parse_scaled(entries, scale):
    out = []
    for idx, val in entries:
        if "/" in val:
            n_s, d_s = val.split("/")
            d = int(d_s)
            assert scale % d == 0
            out.append((idx, int(n_s) * (scale // d)))
        else:
            out.append((idx, int(val) * scale))
    return out

def parse_exp_factor(expr, prefix, cols_dim, scale):
    out = []
    for m in TERM_RE.finditer(expr):
        sgn_s, frac_s, int_s, pfx, r_s, c_s = m.groups()
        assert pfx == prefix
        sign = -1 if sgn_s == "-" else 1
        if frac_s:
            num, den = map(int, frac_s.split("/"))
            assert scale % den == 0
            coef = sign * num * (scale // den)
        elif int_s:
            coef = sign * int(int_s) * scale
        else:
            coef = sign * scale
        idx = (int(r_s) - 1) * cols_dim + (int(c_s) - 1)
        out.append((idx, coef))
    return out

def verify_pair(json_path: pathlib.Path, exp_path: pathlib.Path, exp_fmt, exp_rank):
    t0 = time.perf_counter()
    data = json.loads(json_path.read_text())
    m, n, p = data["format"]
    r = data["rank"]
    assert (m, n, p) == exp_fmt and r == exp_rank
    dU, dV, dW, D = data["denominators"]["dU"], data["denominators"]["dV"], data["denominators"]["dW"], data["denominators"]["D"]
    assert dU * dV * dW == D

    u_s = [parse_scaled(row, dU) for row in data["u_sparse"]]
    v_s = [parse_scaled(row, dV) for row in data["v_sparse"]]
    w_s = [parse_scaled(row, dW) for row in data["w_sparse"]]
    assert len(u_s) == len(v_s) == len(w_s) == r

    exp_lines = [ln.strip() for ln in exp_path.read_text().splitlines() if ln.strip() and not ln.startswith("#")]
    assert len(exp_lines) == r, f"exp rank {len(exp_lines)} != {r}"
    for t, ln in enumerate(exp_lines):
        assert ln.startswith("(") and ln.endswith(")")
        parts = ln[1:-1].split(")*(")
        assert len(parts) == 3, f"bad triad at line {t}"
        assert parse_exp_factor(parts[0], "a", n, dU) == u_s[t], f"U mismatch at triad {t}"
        assert parse_exp_factor(parts[1], "b", p, dV) == v_s[t], f"V mismatch at triad {t}"
        assert parse_exp_factor(parts[2], "c", m, dW) == w_s[t], f"W mismatch at triad {t}"

    max_u = max(abs(v) for row in u_s for _, v in row)
    max_v = max(abs(v) for row in v_s for _, v in row)
    max_w = max(abs(v) for row in w_s for _, v in row)
    assert r * max_u * max_v * max_w < (1 << (SHIFT - 1)), "L1 bound exceeds carry-free window"

    w_pack = [sum(wv << (SHIFT * c) for c, wv in wt) for wt in w_s]
    by_a = [[] for _ in range(m * n)]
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
    print(f"PASS <{m}x{n}x{p}:{r}> over Z[1/2] (D={D}, {m*n*n*p*m*p:,} Brent eqs, .json + .exp exact parity, {dt:.3f}s)")

def main():
    base = pathlib.Path(__file__).parent
    verify_pair(base / "9x21x23_m2486_certified.json", base / "9x21x23_m2486.exp", (9, 21, 23), 2486)
    verify_pair(base / "6x15x17_m978_certified.json", base / "6x15x17_m978.exp", (6, 15, 17), 978)
    print("FMM_LILLE_KIT_VERIFY: ALL 2 PASS")

if __name__ == "__main__":
    main()
