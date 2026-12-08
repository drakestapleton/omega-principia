---
audit_metadata:
  stem: quadratic_reciprocity_four_squares
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/QuadraticReciprocityFourSquaresLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 160
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: QuadraticReciprocityFourSquares.neg_ctrl_01_false_qr_sign_3_7
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_02_false_qr_sign_11_19
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_03_false_qr_always_symmetric
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_04_false_supp1_neg_one_mod7
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_05_false_supp1_neg_one_mod11
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_06_false_supp1_universal
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_07_false_supp2_two_mod3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_08_false_supp2_two_mod5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_09_false_supp2_universal
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_10_false_eisenstein_offset_5_11
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_11_false_fermat_2sq_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_12_false_fermat_2sq_19
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_13_false_fermat_2sq_47
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_14_false_fermat_all_odd_primes
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_15_false_three_sq_7
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_16_false_three_sq_15
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_17_false_three_sq_28
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_18_false_three_sq_60
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_19_false_lagrange_three_squares
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuadraticReciprocityFourSquares.neg_ctrl_20_false_euler_quat_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `quadratic_reciprocity_four_squares`

- **Title:** Exact Zero-Float Crown Jewels of Elementary Number Theory: Universal Gauss Quadratic Reciprocity, Fermat Two-Square (`Z[i]` Descent), Lagrange Four-Square (Euler Quaternion Descent), and Legendre Three-Square Obstruction
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **License:** `Apache-2.0 WITH LLVM-exception` (Pure-OM-2 & Lean 4 code / `.cff`); `cc-by-4.0` Zenodo publication metadata
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + stock Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Universal Gauss Quadratic Reciprocity, both supplementary laws (`(-1/p)` and `(2/p)`), Fermat's Christmas Two-Square Theorem (`p = a^2 + b^2 <-> p == 1 mod 4`), Lagrange's 1770 Four-Square Theorem (`∀ n, ∃ a b c d, a^2+b^2+c^2+d^2 = n`), and Legendre's Three-Square Obstruction (`∀ k m, ¬∃ a b c, a^2+b^2+c^2 = 4^k(8m+7)`) are proved **100% unconditionally** in standalone zero-Mathlib Lean 4 (`crown_jewels_number_theory_master`). Legendre's converse sufficiency for three squares (`n != 4^k(8m+7)` via ternary quadratic forms / Dirichlet's theorem), higher cubic/biquadratic/Artin reciprocity laws, and modular-form formulas for representation counts `r_2(n), r_4(n)` remain **strictly outside** this elementary scope.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_quadratic_reciprocity_four_squares.om` | `CLEAN` | `0` | `90` | `10` | `0` | `0` | `0` | `0` | `PASS` (`33540` B) | `15560ac6bc769a2432b2f6fe09eca1127ecf143da40503ffa2ed59e9735488a2` |
| `src/omsci_quadratic_reciprocity_four_squares_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`29264` B) | `bb0bc522df128c493fa3ad82052fc9fd80d9902c9c68fdf6711491bc1e940da2` |
| `experiments/quadratic_reciprocity_four_squares/quad_reciprocity_four_sq_cert.om` | `CLEAN` | `0` | `55` | `10` | `0` | `0` | `0` | `0` | `PASS` (`19080` B) | `7373b8ba689dfcede0a56cd19f980eb613f406be797ef85aa5e7829684683e52` |

- **Spark Linux `omc` Hygiene Check:** `0` variables named `rem`, `0` lines with `>= 3` `get` calls, `0` lines with `>= 3` `mul` calls, `max_regs <= 10` across all `.om` files; both `a64macos` and stock Linux AArch64 `omc` compilations pass cleanly.

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/quadratic_reciprocity_four_squares.omp` (`672` bytes, SHA-256 `11c8051d933fa4f004c31959373f05310b4032348e32aa517aa92b022db1bb0f`)
- **`omh08_x0`:** `0xd2ff6270f905095f`
- **`root_digest`:** `0x4470706387c95b7b`
- **`WITNESS_FNV64`:** `0x8092ddb844260890` (100% bit-exact parity across `src/omsci_quadratic_reciprocity_four_squares.om`, `experiments/quadratic_reciprocity_four_squares/quad_reciprocity_four_sq_cert.om`, and `verify_qr_four_sq_exact.py`)
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xd2ff6270f905095f` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_quadratic_reciprocity_four_squares.om` (invoked with `< /dev/null`):**
  - **Pillar 1 (Gauss Quadratic Reciprocity, Gauss Lemma & Eisenstein Lattice Identity):** First `50` odd primes (`3..233`), `50/50` First Supplement `(-1/p)`, `50/50` Second Supplement `(2/p)`, and all `C(50,2) = 1,225` unordered pairs `(p,q)` verified with `1,225/1,225` exact 3-way agreement (`Euler == Gauss == Eisenstein`), `1,225/1,225` Eisenstein rectangle identities `S(p,q) + S(q,p) = ((p-1)/2)*((q-1)/2)`, and `1,225/1,225` Gauss reciprocity checks.
  - **Pillar 2 (Gaussian Integer `Z[i]` Euclidean GCD & Fermat Two-Square Theorem):** All `80/80` primes `p == 1 (mod 4)` up to `1,000` (with Wilson half-factorial congruence `(((p-1)/2)!)^2 == -1 (mod p)` and exact nearest-integer `Z[i]` GCD `zgcd(p, 0, x, 1)` yielding `a^2 + b^2 = p`), `79/79` consecutive Brahmagupta-Fibonacci norm compositions, and `50/50` primes `q == 3 (mod 4) < 500` exhaustively confirmed non-representable as a sum of two squares.
  - **Pillar 3 (Euler Quaternion Descent, Lagrange Four-Square & Legendre Three-Square Obstruction):** Euler quaternion infinite descent for all `1,228` odd primes `<= 10,000` (`94/94` odd primes `<= 500` with `max_descent = 4`), constructive Lagrange four-square decompositions verified `a^2 + b^2 + c^2 + d^2 = n` for all `10,001/10,001` integers `n = 0..10,000` via Euler four-square composition, and exhaustive Legendre three-square obstruction verified for all `32/32` integers `4^k(8m+7) <= 200`.
  - **Pillar 4 (Controls & Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/quadratic_reciprocity_four_squares/verify_qr_four_sq_exact.py` (SHA-256 `dc999df78c1570f6cf3c9e3dae445f8e514bfd722cac47d21f2f55466e73608c`): `PYTHON_ORACLE_PARITY: PASS (pairs=1225, p1mod4=80, p3mod4_blocked=50, odd_p500=94, max_descent=4, n_0_10000=10001, legendre3_blocked=32, neg_controls=16/16, digest=0x8092ddb844260890)`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/QuadraticReciprocityFourSquaresLaw.lean` (SHA-256 `9f00ada778296d6a90f76cfef6617966f95e5d357e2ac584cd63468e2fcc3c79`)
- **Command:** `lean -DwarningAsError=true proofs/QuadraticReciprocityFourSquaresLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `160/160` verified public theorems (`140` universal, structural, and certificate theorems across Sections 1–7 + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS in Section 8), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`160/160` public theorems, standard core axioms only: `3` completely axiom-free `[]`, `14` `[propext]`, `62` `[propext, Quot.sound]`, `81` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/quadratic_reciprocity_four_squares.omp` | `672` B, `verify-capsule rc=0` | `11c8051d933fa4f004c31959373f05310b4032348e32aa517aa92b022db1bb0f` |
| `paper/quadratic_reciprocity_four_squares.tex` | `PLURAL_PRONOUN_COUNT=0` | `aa576f6aee808693b36483987a8e1ae7fa1974c4510585f9a845981f33a69ea4` |
| `paper/quadratic_reciprocity_four_squares.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `6e83a0b0bb935dd35b65c84c666caf62fb17e7440d6dca1d0e8bb210bac3e345` |
| `paper/quadratic_reciprocity_four_squares.zenodo.json` | `jq .` valid, `ZENO == ZEN1 == ZND1`, `PLURAL_PRONOUN_COUNT=0` | `72beb0d434b9b7f274ce49b312291510b26cff3f141de52b929ef50313f0205b` |
| `paper/quadratic_reciprocity_four_squares.cff` | `PLURAL_PRONOUN_COUNT=0` | `3ab06495fc5bc6bb781d3acd17635845958461c1e3278f370bcd9dd9b5117566` |
