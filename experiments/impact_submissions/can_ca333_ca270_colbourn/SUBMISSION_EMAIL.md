**To:** Charles J. Colbourn (`coveringarraytools.org` / Covering Array Tables)  
**Subject:** Two New Strength-4 Ternary Covering Array Upper Bounds: CA(333; 4, 24, 3) (-4) and CA(270; 4, 18, 3) (-1)

Dear Professor Colbourn,

I am writing to submit two explicit strength-4 ternary covering arrays that improve the current upper bounds in the Covering Array Tables (`coveringarraytools.org`, commit `2b6a78d`):

1. **`CA(333; 4, 24, 3)`** — improves `CAN(4, 24, 3) <= 337` by **`-4` rows** (exhaustively covers all `C(24, 4) * 3^4 = 860,706` four-way interactions).
2. **`CA(270; 4, 18, 3)`** — improves `CAN(4, 18, 3) <= 271` by **`-1` row** (exhaustively covers all `C(18, 4) * 3^4 = 247,860` four-way interactions).

### Preprints & Formal Verification
- **`CA(333; 4, 24, 3)`:** Zenodo DOI `10.5281/zenodo.24749025` (`https://zenodo.org/records/24749025`), Lean 4.36.0 proof `proofs/CanWorldRecordsW1.lean` (`0 sorry`, `0 native_decide`, zero Mathlib).
- **`CA(270; 4, 18, 3)`:** Zenodo DOI `10.5281/zenodo.24749963` (`https://zenodo.org/records/24749963`), Lean 4.36.0 proof `proofs/CanWorldRecordsW2a.lean` (29 theorems, `0 sorry`, `0 native_decide`, zero Mathlib).

### Instant Verification (< 0.1 s, Zero Dependencies)
I have attached both plain-text arrays (`ca_4_24_3_N333.txt` and `ca_4_18_3_N270.txt`), a 50-line zero-dependency Python 3 exhaustive verifier (`verify.py`), and `SHA256SUMS.txt`. Running `verify.py` exhaustively checks all `1,108,566` four-way tuples across both arrays in `0.06 s`:

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 verify.py
```

Thank you for maintaining the Covering Array Tables.

Best regards,  
M. Drake Stapleton  
ORCID: 0009-0002-6890-7111  
drake@aienos.com

- **Lean 4 Audit Details:** `#print axioms` (`axioms: [propext, Classical.choice, Quot.sound]`) (`0 sorry`, `0 native_decide`); `6/6` broken-model negative controls (`neg_ctrl_*` / `negative_controls`) formally refuted per proof.
