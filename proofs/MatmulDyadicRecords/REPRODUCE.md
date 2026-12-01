# Reproducibility & Verification Guide — Paper #71 (`matmul_dyadic_world_records`)

**Title:** Two Global World-Record Dyadic Z[1/2] Matrix Multiplication Decompositions (<9x21x23:2486> and <6x15x17:978>): Pure-Omega Oblique Projection and Zero-Gap Lean 4.36.0 Formalization  
**Author:** M. Drake Stapleton (ORCID: `0009-0002-6890-7111`)  
**Source Repository:** https://github.com/drakestapleton/omega-principia (canonical mirror: https://interplane.io/drakestapleton/omega-principia, branch `main`)  
**Self-Contained Archive:** Every file required to verify all theorems, capsules, `.om` engines, and expanded `.json.gz` witnesses is attached directly in this Zenodo deposit; all commands below execute locally in the unpacked Zenodo download directory with zero external fetches.  
**Dual License:** Manuscript text and figures are licensed under `CC-BY-4.0` (Zenodo metadata); attached `.om` and `.lean` source code files carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`.

---

## 1. Epistemic Scope Separation

1. **Standalone Lean 4.36.0 Kernel Proofs (Zero Mathlib):** All five attached `.lean` files (`MatMulUBSoundness.lean`, `MatMulUBSparse.lean`, `MatMulUBGMP.lean`, `MatMul_6_15_17_R978.lean`, `MatMul_9_21_23_R2486.lean`) total **`228` `theorem` declarations** = **`89` public `theorem`** + **`139` `private theorem`** (`0` `lemma`, `9` broken-model negative controls `neg_ctrl_*`, `0 sorry`, `0 admit`, `0 native_decide`, `#print axioms` strictly subset of `[propext, Classical.choice, Quot.sound]`). The two headline theorems prove universal bilinear matrix multiplication over $\mathbb{Q}$ (`IsBilinearMatMulQ`, zero semantic gap) for $\langle 6\times 15\times 17 : 978\rangle$ (`D = 32`) and $\langle 9\times 21\times 23 : 2486\rangle$ (`D = 1024`). Both hold over the dyadic ring $\mathbb{Z}[1/2]$ (every field of characteristic $\ne 2$); characteristic-$2$ reduction is not claimed. Novelty is strictly audited against the seven checked public FMM catalogs + full monotone/direct-sum/Kronecker closure up to `M=25` + live `fmm.univ-lille.fr` + `palomar-registry.org/recent.json` (recent 200-entry feed, not exhaustive) + `quantavane.com/results/records.json` as of `2026-12-01`.
2. **CPU-Reproducible Pure Seeded Omega (`OM-2`) Units & `.omp` Capsule:** All attached `.om` units compile deterministically with pinned seeded `omc` (zero C, zero `gcc`, zero CUDA) on Apple Silicon (`Darwin/arm64`) or Linux (`aarch64` / `x86_64`). `omsci_matmul_dyadic_world_records.om` (`58,045` B source; `57,592` B Linux AArch64 ELF; `82,720` B macOS ARM64 Mach-O) re-checks all `13,788` base-atom Brent equations, both $\Pi\cdot E = 2I$ oblique projections, all `54` Khatri–Rao nullspace rows, all `56` dropped-row eliminations, `5/5` runtime negative controls, and `6/6` capsule guards in `~40 ms` on CPU, sealing `matmul_dyadic_world_records.omp` (`672 B`, SHA-256 `b19fc6dacfeb6f59fce41e01f891176e12a31a11f184622af7aa76dd9ec7687b`). No GPU computation is claimed.
3. **Explicit Expanded Witnesses (`.json.gz`):** `6x15x17_m978_certified.json.gz` (`62,974` nnz, `D = 16`, `dU=1, dV=8, dW=2`) and `9x21x23_m2486_certified.json.gz` (`292,938` nnz, `D = 512`, `dU=2, dV=16, dW=16`) provide the fully expanded rank-`978` and rank-`2486` sparse dyadic tensors (exact parity with the Lean compositional proofs up to the trivial uniform factor `D_lean / D_json = 2`).

---

## 2. Verify Archive Integrity (`SHA256SUMS.txt`)

Every non-manifest file in this Zenodo deposit (including `.pdf`, `.tex`, `.omp`, all 5 `.lean`, both `.json.gz`, all 4 `.om`, `REPRODUCE.md`, Wolfram receipt, and `CITATION.cff`) is covered by `SHA256SUMS.txt`:

```sh
shasum -a 256 -c SHA256SUMS.txt
# On Linux: sha256sum -c SHA256SUMS.txt
```

---

## 3. Verify All 5 Standalone Lean 4.36.0 Files (From Scratch, Flat Directory)

Requires official **Lean 4.36.0** (`leanprover/lean4` commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, zero Mathlib):

```sh
lean --version
# Build modules in strict dependency order:
lean -o MatMulUBSoundness.olean MatMulUBSoundness.lean
LEAN_PATH=. lean -o MatMulUBSparse.olean MatMulUBSparse.lean
LEAN_PATH=. lean -o MatMulUBGMP.olean MatMulUBGMP.lean
LEAN_PATH=. lean MatMul_6_15_17_R978.lean
LEAN_PATH=. lean MatMul_9_21_23_R2486.lean
```

Audit exact public vs. private theorem counts and zero-sorry / zero-`native_decide` hygiene:

```sh
grep -hE '^theorem '         MatMul*.lean | wc -l   # Expect:  89
grep -hE '^private theorem ' MatMul*.lean | wc -l   # Expect: 139 (total = 228)
grep -hE '\b(sorry|admit|native_decide)\b' MatMul*.lean || echo "CLEAN: 0 hits"
```

---

## 4. Verify Pure Seeded `OM-2` Units & 672-Byte `OMSC01` Capsule (`.omp`)

Using pinned seeded `omc` (`https://interplane.io/omega/downloads/`):

On **macOS Apple Silicon (`Darwin/arm64`)**:
```sh
for unit in omsci_matmul_dyadic_world_records omsci_matmul_dyadic_world_records_publish omsci_matmul_oblique_v4 omsci_core; do
  { printf 'target a64macos\n'; cat "${unit}.om"; } | omc > "/tmp/${unit}"
  chmod +x "/tmp/${unit}" && codesign -s - -f "/tmp/${unit}"
done
```
*(On **Linux AArch64**, omit `target a64macos` and `codesign`: `omc < "${unit}.om" > "/tmp/${unit}" && chmod +x "/tmp/${unit}"`. On **Linux x86_64 / WSL 2**, use `target x86linux` and omit `codesign`.)*

Run the 40-ms pure-`OM-2` compositional verifier, reproduce the 672-byte capsule bit-for-bit, and run intact + 1-bit tamper controls:

```sh
# 1. Live compositional verification + 5/5 runtime negative controls + 6/6 capsule guards:
/tmp/omsci_matmul_dyadic_world_records < /dev/null

# 2. Reproduce matmul_dyadic_world_records.omp bit-for-bit:
printf 'CAPS' | /tmp/omsci_matmul_dyadic_world_records > /tmp/rebuilt.omp
cmp matmul_dyadic_world_records.omp /tmp/rebuilt.omp && echo "CAPSULE_BIT_EXACT: PASS"

# 3. Verify intact capsule via omsci_core (must exit 0):
{ printf 'VERI'; cat matmul_dyadic_world_records.omp; } | /tmp/omsci_core

# 4. 1-bit tamper negative control at byte 192 (must fail closed with rc=61):
cp matmul_dyadic_world_records.omp /tmp/tampered.omp
printf '\000' | dd of=/tmp/tampered.omp bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
{ printf 'VERI'; cat /tmp/tampered.omp; } | /tmp/omsci_core ; echo "core_tamper_rc=$?"
{ printf 'TEX!'; cat /tmp/tampered.omp; } | /tmp/omsci_matmul_dyadic_world_records_publish > /tmp/tampered.tex ; echo "pub_tamper_rc=$?"

# 5. Reproduce LaTeX manuscript bit-for-bit from the verified capsule:
{ printf 'TEX!'; cat matmul_dyadic_world_records.omp; } | /tmp/omsci_matmul_dyadic_world_records_publish > /tmp/rebuilt.tex
cmp matmul_dyadic_world_records.tex /tmp/rebuilt.tex && echo "TEX_BIT_EXACT: PASS"
```

*(Note: `omsci_matmul_oblique_v4.om` (`42,767` B source) is the discovery search engine; it reads a binary little-endian `uint64` Kronecker parent tensor stream from stdin — `n1, n2, n3, R0, cmd, axis, topk, tgt_rec` followed by `R0` sparse terms — and outputs improved schemes.)*

---

## 5. Independent Exact Replay of Expanded `.json.gz` Witnesses (Python 3)

```sh
python3 - <<'PY'
import gzip, json, random
from fractions import Fraction

for path, expect_dims, expect_R, expect_D in [
    ("6x15x17_m978_certified.json.gz",  [6, 15, 17],   978,  16),
    ("9x21x23_m2486_certified.json.gz", [9, 21, 23], 2486, 512),
]:
    d = json.loads(gzip.open(path, "rt").read())
    m, n, p = d["format"]
    R = d["rank"]
    den = d["denominators"]
    dU, dV, dW, D = den["dU"], den["dV"], den["dW"], den["D"]
    assert [m, n, p] == expect_dims and R == expect_R and D == expect_D and dU * dV * dW == D
    def scale(rows, sc):
        out = []
        for row in rows:
            erow = []
            for idx, val in row:
                f = Fraction(val) * sc
                assert f.denominator == 1
                erow.append((idx, f.numerator))
            out.append(erow)
        return out
    U, V, W = scale(d["u_sparse"], dU), scale(d["v_sparse"], dV), scale(d["w_sparse"], dW)
    rng = random.Random(20261201)
    for _ in range(3):
        A = [rng.randint(-5, 5) for _ in range(m * n)]
        B = [rng.randint(-5, 5) for _ in range(n * p)]
        C = [0] * (m * p)
        for r in range(R):
            au = sum(A[idx] * val for idx, val in U[r])
            bv = sum(B[idx] * val for idx, val in V[r])
            prod = au * bv
            for idx, val in W[r]:
                C[idx] += prod * val
        for i in range(m):
            for k in range(p):
                ref = sum(A[i * n + j] * B[j * p + k] for j in range(n))
                assert C[k * m + i] == D * ref
    print(f"PASS {path}: <{m}x{n}x{p}:{R}> D={D} (3/3 exact integer matmul trials)")
PY
```
