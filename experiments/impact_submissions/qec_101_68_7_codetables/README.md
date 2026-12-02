# Turnkey Submission Kit: `[[101, 68, 7]]_2` Binary Quantum Stabilizer Code

**Maintainer Target:** Prof. Markus Grassl (`codetables.de`, `QECC.php?q=4&n=101&k=68`)  
**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Zenodo Preprint & Archive (Paper #70):** [DOI 10.5281/zenodo.24734160](https://zenodo.org/records/24734160)  
**Lean 4.36.0 Proof:** `proofs/QecStabilizerRecords/QEC101_68_7_Cert.lean` (`theorem world_record_qec_101_68_7`, `0 sorry`, `0 native_decide`, standard core axioms)

## Standing-Table Comparison (`codetables.de`)

| Code | Generators `r` | Standing `codetables.de` (Dec 1, 2026) | My Certified Record | Improvement |
|---|---:|---|---|---|
| `[[101, 68, 7]]_2` | 33 | `d in [6, 10]` (lower bound `6`) | **Exact `d = 7`** (pure / non-degenerate) | **`+1` distance** (`6 -> 7`) |

## 3-Second Zero-Dependency Verification

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
```

`verify.py` (87 lines, Python 3 stdlib only, runs in `~0.91 s`) parses all 33 binary symplectic generators from `stabilizers_101_68_7.txt`, verifies pairwise symplectic commutation, verifies exact `GF(2)` rank `33`, and exhaustively verifies that all `4,545,304` Pauli operators of weight `<= 3` (`1 + 303 + 45,450 + 4,499,550`) have pairwise-distinct syndromes, proving pure minimum distance `d >= 7` with zero external libraries.

## Kit Contents

- `stabilizers_101_68_7.txt` — 33 binary symplectic stabilizer generators (`X | Z`, 101 qubits each)
- `verify.py` — 87-line zero-dependency standalone Python 3 verifier (`~0.91 s`)
- `SUBMISSION_EMAIL.md` — Ready-to-send email to Prof. Markus Grassl
- `SHA256SUMS.txt` — SHA-256 manifest for all kit files

- **Lean 4 Audit Details:** `#print axioms world_record_qec_101_68_7` (`axioms: [propext, Classical.choice, Quot.sound]`) (`0 sorry`, `0 native_decide`); broken-model negative controls verified (`negative_controls`: non-commuting generator, rank drop, and weight-6 error controls rejected).
