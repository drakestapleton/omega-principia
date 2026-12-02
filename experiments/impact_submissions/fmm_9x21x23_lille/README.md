# Turnkey Submission Kit: Fast Matrix Multiplication `<9x21x23: 2486>` over `Z[1/2]`

**Maintainer Target:** `fmm.univ-lille.fr` Fast Matrix Multiplication Leaderboard  
**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Zenodo Preprint & Archive (Paper #71):** [DOI 10.5281/zenodo.24733821](https://zenodo.org/records/24733821)  
**Lean 4.36.0 Proof:** `proofs/MatmulDyadicRecords/MatMul_9_21_23_R2486.lean` (`IsBilinearMatMulQ` over `Q` / `Z[1/2]`, `0 sorry`, `0 native_decide`, standard core axioms)

## Standing-Table Comparison (`fmm.univ-lille.fr` / `gsidebottom/mat_mul`)

| Format `(m, n, p)` | Prior SOTA (Dec 1, 2026) | My Certified Rank | Ring | Improvement |
|---|---:|---:|---|---:|
| `<9 x 21 x 23>` | `2490` (`gsidebottom/mat_mul/oblique/9x21x23_2490_dyadic`) | **`2486`** | `Z[1/2]` (`D = 512`) | **`-4` multiplications** |

## 3-Second Zero-Dependency Verification

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
```

`verify.py` (59 lines, Python 3 stdlib only, runs in `~1.39 s`) parses all `2,486` sparse dyadic rank-1 terms `(U, V, W)` scaled by `(dU=2, dV=16, dW=16, D=512)`, verifies the exact `L1` carry-free bound `< 2^23`, and checks all **`18,896,409` Brent equations** (`9*21 * 21*23 * 9*23`) deterministically with exact integer arithmetic (`0` failed equations, `0` probabilistic sampling).

## Kit Contents

- `9x21x23_m2486_certified.json` — Complete expanded rank-2486 sparse dyadic `Z[1/2]` tensor decomposition (`292,938` nonzeros)
- `verify.py` — 59-line zero-dependency exact-integer Python 3 verifier (`~1.39 s`)
- `SUBMISSION_EMAIL.md` — Ready-to-send submission email for the `fmm.univ-lille.fr` maintainers
- `SHA256SUMS.txt` — SHA-256 manifest for all kit files

- **Lean 4 Audit Details:** `#print axioms` (`axioms: [propext, Classical.choice, Quot.sound]`) (`0 sorry`, `0 native_decide`); `9/9` broken-model negative controls (`neg_ctrl_*` / `negative_controls`) formally refuted.
