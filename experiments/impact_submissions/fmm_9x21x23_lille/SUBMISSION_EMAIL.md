**To:** FMM Leaderboard Maintainers (`fmm.univ-lille.fr`)  
**Subject:** New Bilinear Rank Record for `<9x21x23>`: Rank 2486 over Z[1/2] (improves 2490 by -4)

Dear FMM Leaderboard Maintainers,

I am writing to submit an explicit exact bilinear matrix multiplication algorithm for **`<9 x 21 x 23>`** of rank **`2486`** over the dyadic ring **`Z[1/2]`** (denominators `dU = 2`, `dV = 16`, `dW = 16`, `D = 512`), improving the standing record of `2490` (`gsidebottom/mat_mul/oblique/9x21x23_2490_dyadic`) by **`-4` multiplications**.

### Summary of the Witness
- **Format & Rank:** `<9 x 21 x 23 : 2486>` over `Z[1/2]` (valid over every field of characteristic `!= 2`; derived from `(3x3x6:40) x (3x7x4:63) = <9x21x24:2520>` via oblique projection on axis 2).
- **Standing Comparison:** `2486 < 2490` (`-4` rank reduction).
- **Preprint & Full Archive:** M. Drake Stapleton, *Two Global World-Record Dyadic Z[1/2] Matrix Multiplication Decompositions (`<9x21x23:2486>` and `<6x15x17:978>`)*, Zenodo DOI `10.5281/zenodo.24733821` (`https://zenodo.org/records/24733821`).
- **Formal Machine-Checked Proof:** `proofs/MatmulDyadicRecords/MatMul_9_21_23_R2486.lean` (zero-Mathlib Lean 4.36.0 proof of universal `IsBilinearMatMulQ`, `0 sorry`, `0 native_decide`).

### Instant 1.4-Second Exact Verification (Zero Dependencies)
I have attached the explicit sparse decomposition (`9x21x23_m2486_certified.json`, `292,938` nonzeros), a 59-line zero-dependency exact-integer Python 3 verifier (`verify.py`), and `SHA256SUMS.txt`. Running `verify.py` verifies all `18,896,409` Brent equations deterministically in `~1.4 s`:

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
```

Please let me know if you need the decomposition converted to the `.exp` / `.fmm` text format used by your ingestion pipeline; I will gladly provide it.

Best regards,  
M. Drake Stapleton  
ORCID: 0009-0002-6890-7111  
drake@aienos.com

- **Lean 4 Audit Details:** `#print axioms` (`axioms: [propext, Classical.choice, Quot.sound]`) (`0 sorry`, `0 native_decide`); `9/9` broken-model negative controls (`neg_ctrl_*` / `negative_controls`) formally refuted.
