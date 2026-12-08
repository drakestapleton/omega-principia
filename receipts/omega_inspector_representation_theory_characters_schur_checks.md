---
audit_metadata:
  stem: representation_theory_characters_schur
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/RepresentationTheorySchurMcKayLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 153
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Quot.sound
  broken_model_controls:
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_01_s3_bad_row_orth
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_02_s3_bad_col_orth
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_03_q8_2d_not_real
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_04_d4_2d_not_quaternionic
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_05_a4_complex_not_real
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_06_2I_dim7_violates_burnside
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_07_D4_broken_edge
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_08_E6_self_loop
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_09_E7_broken_branch
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_10_E8_broken_branch
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_11_s3_broken_matrix_hom
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_12_q8_broken_matrix_hom
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_13_a5_wrong_cg_3x3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_14_a5_wrong_cg_5x5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_15_a5_3_3p_not_nonorth
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_16_s5_reg_transp_not_120
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_17_2I_spin4_not_real
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RepresentationTheorySchurMcKayLaw.neg_ctrl_18_2I_spin6_not_real
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `representation_theory_characters_schur`

- **Title:** Exact Zero-Float Finite-Group Representation Theory, Schur Orthogonality, Frobenius-Schur Indicators, and the ADE McKay Correspondence: A 153-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Infinite compact-Lie-group Peter-Weyl theory, modular representation theory in characteristic `p | |G|` (Brauer characters / decomposition matrices), the general classification of all finite subgroups of `SU(2)` (arbitrary `A_n~` and `D_n~` families beyond the four explicit binary polyhedral groups `D4~, E6~, E7~, E8~`), and the geometric resolution of Kleinian quotient singularities `C^2 / Gamma` remain **strictly outside** this exact finite-group algebraic scope. All algebraic-ring laws (`Z[i], Z[omega], Z[phi], Z[sqrt(2)]`), universal trace conjugacy invariance, universal row-to-column orthogonality duality, universal multiplicity extraction and irreducibility criterion, universal Burnside / regular-rep / divisibility corollaries, universal McKay Cartan-kernel and adjacency-symmetry laws, explicit matrix homomorphism closures (`740` pairs), all `8` Pillar-2 character tables (`380` Schur orthogonality checks, `38` Frobenius-Schur indicators, `4` `A_5` Clebsch-Gordan decompositions), and all `4` ADE McKay correspondences (`219` exact tensor-product cells, `29` Cartan-kernel checks) are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_representation_theory_characters_schur.om` | `CLEAN` | `0` | `120` | `10` | `0` | `0` | `0` | `0` | `PASS` (`58116` B) | `939afd111fe01e8828546c9a5c35098a88657c2083e9b58fe257afed18c1fb47` |
| `src/omsci_representation_theory_characters_schur_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`31364` B) | `070c0a5358d915ec660ee5d0e12c54d7c0780cabb792525b4b072f521d8d9509` |
| `experiments/representation_theory_characters_schur/rep_theory_cert.om` | `CLEAN` | `0` | `81` | `10` | `0` | `0` | `0` | `0` | `PASS` (`42140` B) | `1a378a5b8b1f6454c8d985cc635297e48dc6008d106c000acc536e93231af54f` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/representation_theory_characters_schur.omp` (`672` bytes, SHA-256 `fe0f043ea92f0aab7ab86a360a983aaa5ca494129e207d5608269f0de22f4a0c`)
- **`omh08_x0`:** `0xd066e889abd886c1`
- **`root_digest`:** `0x965c25d6f18b2089`
- **`CERT_HASH_MOD`:** `124986856` (bit-exact parity between `src/omsci_representation_theory_characters_schur.om` and `experiments/representation_theory_characters_schur/rep_theory_cert.om`)
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xd066e889abd886c1` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_representation_theory_characters_schur.om`:**
  - **Pillar 1 (Exact Matrix Irreps & Homomorphism Closure):** `740` ordered group-product pairs and elementwise trace checks across `4` groups: `S_3` (`36` pairs, 2D over `Z`), `D_4` (`64` pairs, 2D over `Z`), `Q_8` (`64` pairs, 2D over `Z[i]`), and `S_4` (`576` pairs across 2D quotient, 3D standard, 3D sign-standard, and sign over `Z`).
  - **Pillar 2 (Exact Character Tables, Schur Orthogonality, Burnside, Regular Rep, Frobenius-Schur & `A_5` Clebsch-Gordan):** `8` groups (`S_3, D_4, Q_8, A_4, S_4, D_5, A_5, S_5`) over `Z`, `Z[omega]`, and `Z[phi]`: `190` row orthogonality checks, `190` column orthogonality checks, `8/8` Burnside sum-of-squares, `8/8` regular representation checks, `38/38` Frobenius-Schur indicators (separating isospectral `D_4` real `+1` vs `Q_8` quaternionic `-1` 2D irreps, plus `A_4` complex `0`), and `4/4` `A_5` Clebsch-Gordan decompositions over `Z[phi]`.
  - **Pillar 3 (Exact ADE McKay Correspondence):** `4` binary polyhedral subgroups of `SU(2)`: `Q_8 <-> D4~` (`|G|=8`, `Z`, `d=[1,1,1,1,2]`, `25` tensor cells), `2T <-> E6~` (`|G|=24`, `Z[omega]`, `d=[1,1,1,2,2,2,3]`, `49` tensor cells), `2O <-> E7~` (`|G|=48`, `Z[sqrt(2)]`, `d=[1,1,2,2,2,3,3,4]`, `64` tensor cells), and `2I = SL(2,5) <-> E8~` (`|G|=120`, `Z[phi]`, `d=[1,2,2,3,3,4,4,5,6]`, `81` tensor cells), totaling `219/219` exact tensor-product cells, `29/29` Cartan-kernel checks `A*d = 2*d`, adjacency symmetry, zero self-loops, and full orthogonality + Frobenius-Schur indicators.
  - **Pillar 4 (Controls & Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/representation_theory_characters_schur/verify_rep_theory_exact.py` (SHA-256 `f01fb8d35200ff729e21a5bcf7055041be2ea0d2f115f1e83a835e9bad0b0438`): `PYTHON_ORACLE_VERDICT=PASS` (`groups=4 pairs=740`, `groups=8 row_orth=190 col_orth=190 a5_cg=4`, `graphs=4`, `rejected=16/16`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/RepresentationTheorySchurMcKayLaw.lean` (SHA-256 `bf355771cd099a6ff28512e114eec398b32d3e0a423fab73692dee7978b3d543`)
- **Command:** `lean -DwarningAsError=true proofs/RepresentationTheorySchurMcKayLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `153/153` verified public theorems (`135` algebraic-ring, universal, and certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS, plus `8` private helper lemmas), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` calls, `0` recursive `unfold`.
- `#print axioms: [propext, Quot.sound]` (`153/153` public theorems, standard core axioms only with zero `Classical.choice`: `86` completely axiom-free `[]`, `3` `[propext]`, `64` `[propext, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/representation_theory_characters_schur.omp` | `672` B, `verify-capsule rc=0` | `fe0f043ea92f0aab7ab86a360a983aaa5ca494129e207d5608269f0de22f4a0c` |
| `paper/representation_theory_characters_schur.tex` | `PLURAL_PRONOUN_COUNT=0` | `2c2a381eb9bb5fe490efea81c5f19353cd64753b66c5207f20c5bd3cedd36316` |
| `paper/representation_theory_characters_schur.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `501ffe7d226e8c888c8b9b450a3163d0dfdfd2a78269caaf495ebf17cf88ab88` |
| `paper/representation_theory_characters_schur.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `1aaeb8cb58c6309f1357ad0df9747fc0fb3d05f9cc1450fd9b4acbbc525e2409` |
| `paper/representation_theory_characters_schur.cff` | `PLURAL_PRONOUN_COUNT=0` | `f4cb35cd11d0ef921b56988b5acd193a387e82d131954bbd3e8ab61b7906f604` |
