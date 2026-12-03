#!/usr/bin/env python3
"""
Convert any flat FMM witness (Z_T or Z[1/2]) in this submission bundle into
Alexandre Sedoglavic's exact Lille / Maple TriadSet (.mpl) tensor format.

Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111, drake@aienos.com)
Usage:
    python3 export_to_lille_mpl.py schemes_Zhalf/WR_19x15x29_r4687_Zhalf.txt out.mpl
"""
import sys

def parse_part(part):
    toks = part.split()
    cnt = int(toks[0])
    entries = []
    if cnt == 0:
        return entries
    if ":" in toks[1]:
        for tok in toks[1:]:
            i_s, v_s = tok.split(":")
            entries.append((int(i_s), int(v_s)))
    else:
        for j in range(cnt):
            entries.append((int(toks[1 + 2 * j]), int(toks[2 + 2 * j])))
    return entries

def load_witness(path):
    with open(path) as fh:
        lines = [l.strip() for l in fh if l.strip() and not l.startswith("#")]
    dims = list(map(int, lines[0].split()))
    m, n, p, R = dims[:4]
    scale = dims[4] if len(dims) >= 5 else 1
    body = lines[1:]
    terms = []
    if "|" in body[0]:
        for line in body:
            parts = [s.strip() for s in line.split("|")]
            terms.append((parse_part(parts[0]), parse_part(parts[1]), parse_part(parts[2])))
    else:
        for r in range(R):
            terms.append((parse_part(body[3 * r]), parse_part(body[3 * r + 1]), parse_part(body[3 * r + 2])))
    return m, n, p, R, scale, terms

def fmt_matrix(rows, cols, entries, denom=1):
    mat = [[0] * cols for _ in range(rows)]
    for idx, val in entries:
        r, c = divmod(idx, cols)
        mat[r][c] = val
    def fmt_val(v):
        if denom == 1 or v == 0:
            return str(v)
        from math import gcd
        g = gcd(abs(v), denom)
        vn, dn = v // g, denom // g
        return str(vn) if dn == 1 else f"{vn}/{dn}"
    row_strs = ["[" + ",".join(fmt_val(x) for x in row) + "]" for row in mat]
    return f"Matrix({rows}, {cols}, [" + ",".join(row_strs) + "])"

def fmt_matrix_transposed(m, p, entries, denom=1):
    # Lille convention: third factor of Triad is C (p x m), transposed in verification
    mat = [[0] * m for _ in range(p)]
    for idx, val in entries:
        i, j = divmod(idx, p)
        mat[j][i] = val
    def fmt_val(v):
        if denom == 1 or v == 0:
            return str(v)
        from math import gcd
        g = gcd(abs(v), denom)
        vn, dn = v // g, denom // g
        return str(vn) if dn == 1 else f"{vn}/{dn}"
    row_strs = ["[" + ",".join(fmt_val(x) for x in row) + "]" for row in mat]
    return f"Matrix({p}, {m}, [" + ",".join(row_strs) + "])"

def export_mpl(in_path, out_path):
    m, n, p, R, scale, terms = load_witness(in_path)
    with open(out_path, "w") as f:
        A_rows = ",".join("[" + ",".join(f"A_{i}_{k}" for k in range(1, n + 1)) + "]" for i in range(1, m + 1))
        B_rows = ",".join("[" + ",".join(f"B_{k}_{j}" for j in range(1, p + 1)) + "]" for k in range(1, n + 1))
        C_rows = ",".join("[" + ",".join(f"C_{j}_{i}" for i in range(1, m + 1)) + "]" for j in range(1, p + 1))
        f.write(f"# Lille/Maple TriadSet FMM Tensor <{m}, {n}, {p} : {R}> (scale={scale})\n")
        f.write(f"A:=Matrix({m}, {n}, [{A_rows}]):\n")
        f.write(f"B:=Matrix({n}, {p}, [{B_rows}]):\n")
        f.write(f"C:=Matrix({p}, {m}, [{C_rows}]):\n")
        f.write("Tensor:=TriadSet([\n")
        for idx, (u_e, v_e, w_e) in enumerate(terms):
            u_str = fmt_matrix(m, n, u_e, denom=1)
            v_str = fmt_matrix(n, p, v_e, denom=1)
            w_str = fmt_matrix_transposed(m, p, w_e, denom=scale)
            comma = "," if idx < R - 1 else ""
            f.write(f"  Triad([{u_str}, {v_str}, {w_str}]){comma}\n")
        f.write("]):\n")
        f.write(
            f"map(expand, A.B - add(LinearAlgebra:-Trace(LinearAlgebra:-Transpose(op([1,i,1,1],Tensor)).A)"
            f"*LinearAlgebra:-Trace(LinearAlgebra:-Transpose(op([1,i,1,2],Tensor)).B)"
            f"*LinearAlgebra:-Transpose(op([1,i,1,3],Tensor)), i=1..{R}));\n"
        )

if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("Usage: export_to_lille_mpl.py <input_witness.txt> <output.mpl>")
        sys.exit(1)
    export_mpl(sys.argv[1], sys.argv[2])
    print(f"Exported {sys.argv[1]} -> {sys.argv[2]}")
