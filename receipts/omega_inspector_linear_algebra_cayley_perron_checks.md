---
audit_metadata:
  stem: linear_algebra_cayley_perron
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/LinearAlgebraCayleyPerronLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 128
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_ch2_wrong_det_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_ch2_wrong_tr_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_ch3_wrong_e2_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_det2_not_additive
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_mul2_not_commutative
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_tr2_not_multiplicative
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_newton2_missing_factor2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_gershgorin_needs_nonzero_eigvec
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_gershgorin_strict_ineq_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_levy_weak_sdd_singular
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_sylvester_pos_diag_insufficient
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_sylvester_3x3_missing_d2_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_ldlt_zero_pivot_not_strict_pd
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_ldlt_neg_pivot_not_psd
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_collatz_wielandt_needs_pos_x
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_cw_step_mono_needs_nonneg_A
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_stochastic_neg_entry_breaks_unit_bound
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LinearAlgebraCayleyPerronLaw.neg_ctrl_perron_nonneg_allows_zero_eig
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `linear_algebra_cayley_perron` (Paper #549)

- **Title:** Exact Zero-Float Matrix Analysis: Universal Cayley-Hamilton, Faddeev-LeVerrier, Gershgorin Circle, Levy-Desplanques Diagonal Dominance, Sylvester-Cholesky Positive-Definiteness, Collatz-Wielandt Perron-Frobenius Bounds, and 128-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Infinite-dimensional compact-operator spectral theory, general `n x n` Cayley-Hamilton for arbitrary symbolic `n` via module determinant tricks, and continuous Brouwer-fixed-point existence of the Perron eigenvector (proved here via universal Collatz-Wielandt bounds given a positive eigenvector plus exact rational power-iteration sign brackets) remain **outside** this finite algebraic scope. All universal `forall n >= 1` Gershgorin (row & column), Levy-Desplanques injectivity, Collatz-Wielandt rational/integer sandwiches, power-iteration monotonicity, `n`-dimensional `LDL^T` positive-definiteness, universal `2x2` / `3x3` Cayley-Hamilton, Faddeev-LeVerrier, and Sylvester (`<->`) theorems, plus all `66` exact zero-float matrix certifications and `16/16` runtime negative controls are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_linear_algebra_cayley_perron.om` | `CLEAN` | `0` | `140` | `10` | `0` | `0` | `0` | `0` | `PASS` (`63992` B) | `351bf06d05b1afceac9dcf90541c0eba35054a23789c38635a2511737f25fda9` |
| `src/omsci_linear_algebra_cayley_perron_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`29664` B) | `0212f695135b960a87a6de1d7c75dbbb05b3c360bc341aafafa965e1f069c308` |
| `experiments/linear_algebra_cayley_perron/linear_algebra_cert.om` | `CLEAN` | `0` | `100` | `10` | `0` | `0` | `0` | `0` | `PASS` (`49600` B) | `b5028a9e92def62af72066997bf41cbca613f474fb27919f8d083086ace6a6e5` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/linear_algebra_cayley_perron.omp` (`672` bytes, SHA-256 `6d7e89d2810a654285ea1f7895315273ffad8f8b87461f0c8eb4f261b76e20e3`)
- **`omh08_x0`:** `0xcc50cd589d64252d`
- **`root_digest`:** `0xaf802ff2aaadf719`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xcc50cd589d64252d` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_linear_algebra_cayley_perron.om`:**
  - **Pillar 1 (Faddeev-LeVerrier, Cayley-Hamilton, Adjugate, Bareiss Det & Newton Trace Identities):** `18/18` matrices (`n=2..6`) PASS (`p1_hash=16085968225189239078`): `[[4,1],[2,3]]`, `Fib2`, `60*H_3` (`det=100`), `Companion(1,2,3)`, `Circulant(4,1,2)`, `ShearConj[1,3,7]`, `Pascal P_4`, `420*H_4` (`det=5145`), `T_4(-1,4,-1)`, `Companion(1,2,3,4)`, `12*L_4`, `Circulant(5,1,-1,1)`, `Pascal P_5`, `T_5(-1,3,-1)`, `Companion5`, `Pascal P_6` (`det=1`), `T_6(-1,4,-1)` (`det=2911`), `60*L_6` (`det=935550000`).
  - **Pillar 2 (Exact Rational `LDL^T` Cholesky & Sylvester SPD Criterion):** `14/14` SPD matrices (`n=2..6`) PASS (`p2_hash=4140667206158299635`), including `[[4,2],[2,5]]`, `60*H_3`, `T_3(-1,3,-1)`, `P_4`, `420*H_4`, `T_4(-1,3,-1)`, `12*L_4`, `Gram4` (`B^T B`), `P_5`, `2520*H_5` (`D=[2520,210,14,9/10,2/35]`, `Delta=[2520,529200,7408800,6667920,381024]`), `T_5(-1,3,-1)`, `P_6`, `60*L_6`, `T_6(-1,4,-1)`.
  - **Pillar 3 (Levy-Desplanques SDD & Gershgorin Circle Containment):** `12/12` SDD matrices (`n=3..6`, `det != 0`) + `12/12` shear-conjugated exact integer-eigenvalue matrices (`n=2..6`, exact root product match + disk containment `|lambda - A_ii| <= R_i`) PASS (`p3_hash=2977216974733235734`).
  - **Pillar 4 (Perron-Frobenius Collatz-Wielandt Bracketing & 8-Limb Base-10^9 BigInt Charpoly Sign Change):** `10/10` strictly positive matrices (`n=2..5`, relative width `< 1e-5`, exact `p_A(lo)*p_A(hi) <= 0` via 8-limb BigInt) PASS (`p4_hash=4415826546155770479`): `PF1 Fib^2` (`[610/233, 987/377]`), `PF2 PosSym3`, `PF3 Leslie3`, `PF4 PageRank3` (`rho=20`), `PF5 Asym3`, `PF6 PageRank4` (`rho=20`), `PF7 Pascal P_4`, `PF8 Asym4`, `PF9 Leslie5`, `PF10 Net5`.
  - **Pillar 5 (Runtime Negative Controls & Capsule Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Exact-Fraction Cross-Check:** `experiments/linear_algebra_cayley_perron/verify_linear_algebra_exact.py` (SHA-256 `bf86f8ce3be786de1d62715a48f02dfab18658a44da0eb222e6ea8c4d623d7a5`): `PYTHON_EXACT_FRACTION_ORACLE=PASS`, `BIT_EXACT_PARITY=PASS` across all `4` pillar FNV-1a hashes, `66/66` matrices, and `16/16` runtime negative controls.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/LinearAlgebraCayleyPerronLaw.lean` (SHA-256 `f2072d8cdbc03be1e87757675d3cab0b4ea1467ab5d7870ff57beff22eb5ef58`)
- **Command:** `lean -DwarningAsError=true proofs/LinearAlgebraCayleyPerronLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `128/128` verified public theorems (`110` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS; plus `8` private helpers), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` deprecated `if_pos`/`if_neg`, `0` recursive `unfold`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`128/128` public theorems, standard core axioms only: `17` completely axiom-free `[]`, `32` `[propext, Quot.sound]`, `79` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/linear_algebra_cayley_perron.omp` | `672` B, `verify-capsule rc=0` | `6d7e89d2810a654285ea1f7895315273ffad8f8b87461f0c8eb4f261b76e20e3` |
| `paper/linear_algebra_cayley_perron.tex` | `PLURAL_PRONOUN_COUNT=0` | `56f23994202f90833a05fdea224a5f3f4e45a04bdd7d91ac2fe8aecaec5e382c` |
| `paper/linear_algebra_cayley_perron.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `869ea12cd065a65453cfa1306beb7389e039c7748e39b27272ffaed8881746e3` |
| `paper/linear_algebra_cayley_perron.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `2576e360b0a8bccca09280825b4b1de49b4be40c56e2e70d87bf10fdd1799b62` |
| `paper/linear_algebra_cayley_perron.cff` | `PLURAL_PRONOUN_COUNT=0` | `ebbe018d738ac6e6397c38697c26ed994755f30fea46e6fadfcbccaf80fd12e1` |
