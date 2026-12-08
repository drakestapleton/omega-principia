---
audit_metadata:
  stem: sphere_packing_delsarte_leech
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/SpherePackingDelsarteLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 168
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: SpherePackingDelsarte.neg_ctrl_F8_pos_at_three_quarters
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_F24_pos_at_three_quarters
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_F2_pos_at_three_quarters
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_F8_pos_below_neg_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_F24_pos_below_neg_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_F3_pos_at_three_quarters
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_F4_pos_at_three_quarters
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_negative_gegenbauer_coeff_breaks_bound
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_non_psd_kernel_breaks_bound
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_e8_odd_minus_nonintegral
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_e8_collision_dot_gt_4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_golay_weight1_not_codeword
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_golay_weight4_not_codeword
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_leech_norm2_single4_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_leech_shape2_odd_minus_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_leech_shape3_wrong_sign_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_e8_tampered_gram_not_unimodular
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SpherePackingDelsarte.neg_ctrl_d2_deg3_nonsharp
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `sphere_packing_delsarte_leech` (Paper #539)

- **Title:** Exact Zero-Float Sphere Packing and Kissing Numbers: E8 and Leech Lambda24 Lattices, Extended Binary Golay G24, Delsarte-Gegenbauer Proofs K(2)=6, K(8)=240, K(24)=196560, and 168-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Within finite-degree Gegenbauer linear-programming theory, sharp kissing numbers `K(2)=6` (`A_2`), `K(8)=240` (`E_8`), and `K(24)=196,560` (`Lambda_24`), exact Delsarte upper bounds `K(3) <= 13` and `K(4) <= 25`, and exact lattice/code constructions (`A_2`, `D_4`, `E_8`, `G_24`, `Lambda_24`) are `100%` unconditionally certified. Non-Delsarte sharp kissing refinements `K(3)=12` (Schutte-van der Waerden) and `K(4)=24` (Musin 2008), as well as full Euclidean sphere-packing density optimality in `R^8` (Viazovska 2017) and `R^24` (Cohn-Kumar-Miller-Radchenko-Viazovska 2017) via quasimodular-form radial Schwartz magic functions, lie strictly outside this finite-degree Gegenbauer LP scope.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_sphere_packing_delsarte_leech.om` | `CLEAN` | `0` | `129` | `11` | `0` | `0` | `0` | `0` | `PASS` (`47764` B) | `aae4f79e97cf1cb5dd2c6f4076a5a5f8c678a9c2cc0fb2cd389d694ab2e58a1e` |
| `src/omsci_sphere_packing_delsarte_leech_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`29196` B) | `59e14c6c2fedf1b6134d18d742e0d85c3fee685c237fee2c3d7aebe2ec983355` |
| `experiments/sphere_packing_cohn_elkies/sphere_packing_cert.om` | `CLEAN` | `0` | `93` | `11` | `0` | `0` | `0` | `0` | `PASS` (`35380` B) | `43e56f16a70e6b3bea985852637d379598abd6b57d8fc76bc495302efb9bad94` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/sphere_packing_delsarte_leech.omp` (`672` bytes, SHA-256 `48e5cdb3c666b4e6208946fac349c4d56917a6cf6754b599e83da0c5c48a7bda`)
- **`omh08_x0`:** `0x9db9e96b086cc5d9`
- **`root_digest`:** `0x8aed710e4644754a`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x9db9e96b086cc5d9` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes across `ZENO`, `ZEN1`, `TEX1`, and `CFF1`.
- **Runtime suites verified inside `src/omsci_sphere_packing_delsarte_leech.om`:**
  - Root lattices:
    - `A_2` (`6` roots, `36` ordered pairs, max distinct dot `1`, Bareiss Gram `det=3`)
    - `D_4` (`24` roots, `576` ordered pairs, max distinct dot `1`, Bareiss Gram `det=4`)
    - `E_8` (`240 = 112 + 128` roots, all `57,600` ordered pairs verified with exact global histogram `240/13440/30240/13440/240`, max distinct dot `4`, Bareiss `8x8` even Gram `det=1`)
  - Extended Binary Golay code `G_24` (`12x12` self-orthogonality, `4,096` codewords, exact weight enumerator `wt0=1, wt8=759, wt12=2576, wt16=759, wt24=1`, `759` octads, `0` weight-4 codewords).
  - Leech lattice `Lambda_24` (exhaustive zero norm-2 check: `48` single-`+-4` rejected + `10,626` weight-4 supports rejected; `196,560` minimal norm-4 vectors = `1,104` shape-1 + `97,152` shape-2 + `98,304` shape-3; exact `3`-shape inner-product shell parity `1/4600/47104/93150/47104/4600/1`; `24x24` even Gram Bareiss `det=1`).
  - All `5` exact zero-float Gegenbauer LP certificates (`43/43` strictly positive normalized coefficients + exact monomial reconstruction):
    - `d=2`: `F_2(1) = 6/1` (`K(2) <= 6`, sharp match with `A_2`)
    - `d=3`: `F_3(1) = 47840625/3449611` (`K(3) <= 13`)
    - `d=4`: `F_4(1) = 2314125/89203` (`K(4) <= 25`)
    - `d=8`: `F_8(1) = 240/1` (`K(8) <= 240`, sharp match with `E_8`)
    - `d=24`: `F_24(1) = 196560/1` (`K(24) <= 196,560`, sharp match with `Lambda_24`)
  - `16/16` runtime negative controls PASS (`nc_mask = 65535`).
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/sphere_packing_cohn_elkies/verify_sphere_packing_exact.py` (SHA-256 `e790be420cfc741e912275ca0d6c18f6f549fcb0cd03a551ecf1e8c053c2fee1`): `CROSS_CHECK_PASS matched_keys=55 matched_coeffs=43 neg_controls=16`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/SpherePackingDelsarteLaw.lean` (SHA-256 `ab18b1fb6d819d38e70002070c80539051f717188750ad594705522071589fa1`)
- **Command:** `lean -DwarningAsError=true proofs/SpherePackingDelsarteLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `168/168` verified theorems (`150` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`168/168` theorems, standard core axioms only: `19` completely axiom-free `[]`, `23` `[propext]`, `27` `[propext, Quot.sound]`, `99` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/sphere_packing_delsarte_leech.omp` | `672` B, `verify-capsule rc=0` | `48e5cdb3c666b4e6208946fac349c4d56917a6cf6754b599e83da0c5c48a7bda` |
| `paper/sphere_packing_delsarte_leech.tex` | `PLURAL_PRONOUN_COUNT=0` | `fbf9509f123225b1667a981ec3d75435ba866904b26ce38e427b90023f08273a` |
| `paper/sphere_packing_delsarte_leech.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `deafb6a9e299f645b37a1c419cea906483e0e0a580a207b4e104edb889d573c7` |
| `paper/sphere_packing_delsarte_leech.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `5a5d9fdf4b7ecc99e9bdf0b5653cc3c4e69921dc7073a9bd9ec14b501352b801` |
| `paper/sphere_packing_delsarte_leech.cff` | `PLURAL_PRONOUN_COUNT=0` | `2e0b19e8618d85a8108a6ace45fcb2f94b4ac92535f7b1542d0703a80ce2bad5` |
