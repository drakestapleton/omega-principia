# Turnkey Submission Kit: Strength-4 Ternary Covering Arrays `CA(333; 4, 24, 3)` and `CA(270; 4, 18, 3)`

**Maintainer Target:** Prof. Charles J. Colbourn's Covering Array Tables (`coveringarraytools.org`)  
**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Zenodo Preprints & Archives:**
- Paper #128 (`CA(333; 4, 24, 3)`): [DOI 10.5281/zenodo.24749025](https://zenodo.org/records/24749025)
- Paper #135 (`CA(270; 4, 18, 3)`): [DOI 10.5281/zenodo.24749963](https://zenodo.org/records/24749963)

**Lean 4.36.0 Proofs:**
- `proofs/CanWorldRecordsW1.lean` (`IsCoveringArray4 333 24 3`, zero Mathlib, `0 sorry`, `0 native_decide`, `6/6` `neg_ctrl_*`)
- `proofs/CanWorldRecordsW2a.lean` (`IsCoveringArray4 270 18 3`, zero Mathlib, 29 theorems, `0 sorry`, `0 native_decide`, `6/6` `neg_ctrl_*`)

## Standing-Table Comparison (`coveringarraytools.org`, commit `2b6a78d`)

| Parameters `(t, k, v)` | Standing `CAN(t, k, v)` UB | My Certified Record `N` | Improvement | 4-Way Tuples Verified |
|---|---:|---:|---:|---:|
| `(4, 24, 3)` | `337` | **`333`** | **`-4` rows** | `860,706 / 860,706` (0 missing) |
| `(4, 18, 3)` | `271` | **`270`** | **`-1` row** | `247,860 / 247,860` (0 missing) |

## 3-Second Zero-Dependency Verification

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
```

`verify.py` (50 lines, Python 3 stdlib only, runs in `~0.06 s`) exhaustively verifies every single one of the `860,706` four-way tuples for `CA(333; 4, 24, 3)` and every single one of the `247,860` four-way tuples for `CA(270; 4, 18, 3)` (`1,108,566` total interactions, `0` missing).

## Kit Contents

- `ca_4_24_3_N333.txt` — Explicit `333 x 24` ternary covering array over `{0, 1, 2}`
- `ca_4_18_3_N270.txt` — Explicit `270 x 18` ternary covering array over `{0, 1, 2}`
- `verify.py` — 50-line zero-dependency exhaustive Python 3 verifier (`~0.06 s`)
- `SUBMISSION_EMAIL.md` — Ready-to-send email to Prof. Charles J. Colbourn
- `SHA256SUMS.txt` — SHA-256 manifest for all kit files

- **Lean 4 Audit Details:** `#print axioms` (`axioms: [propext, Classical.choice, Quot.sound]`) (`0 sorry`, `0 native_decide`); `6/6` broken-model negative controls (`neg_ctrl_*` / `negative_controls`) formally refuted per proof.
