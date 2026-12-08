---
audit_metadata:
  stem: relativity_maxwell_lorentz
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/RelativityMaxwellLorentzLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 98
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: RelativityMaxwellLorentz.neg_ctrl_01_galilean_boost_violates_eta
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_02_superluminal_negative_gamma_denom
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_03_galilean_vel_add_exceeds_c
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_04_parity_reflection_det_neg_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_05_time_reversal_not_orthochronous
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_06_boosts_fail_commutativity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_07_euclidean_twin_claim_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_08_galilean_field_transform_breaks_I1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_09_wrong_boost_sign_breaks_I2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_10_non_antisymmetric_F_breaks_tracelessness
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_11_non_4d_breaks_tracelessness
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_12_non_null_field_cannot_saturate_DEC
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_13_naive_bevatron_4m_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_14_naive_pair_prod_2m_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_15_wrong_compton_sign_breaks_mass_shell
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RelativityMaxwellLorentz.neg_ctrl_16_nonconserved_momentum_breaks_mandelstam
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `relativity_maxwell_lorentz` (Paper #538)

- **Title:** Exact Zero-Float Special Relativity and Covariant Electromagnetism: Pythagorean SO+(1,3) Boosts, Thomas-Wigner Rotation, Twin Paradox, Maxwell Stress-Energy Dominant Energy Condition, Bevatron Kinematics, and 98-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Curved-spacetime general-relativistic electrodynamics (Einstein-Maxwell PDEs) and quantum electrodynamics (QED loop corrections) remain **strictly outside** this flat-Minkowski exact classical covariant scope. All finite-precision-free flat-Minkowski `SO+(1,3)` Lorentz group laws, velocity-addition group axioms, Thomas-Wigner polar decomposition, Twin Paradox / Minkowski reversed triangle inequality, covariant Maxwell stress-energy tracelessness and Dominant Energy Condition theorems, relativistic particle thresholds, and 28 runtime verification suites are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_relativity_maxwell_lorentz.om` | `CLEAN` | `0` | `117` | `11` | `0` | `0` | `0` | `0` | `PASS` (`43308` B) | `18d6ed5a6b60471072934db2bfb73831a93bd12a3acb31fbed0816ad9f2d92d4` |
| `src/omsci_relativity_maxwell_lorentz_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30172` B) | `1800a49939f8c9177d195eec449b935e2d26984c2976a05c7777b25db03032df` |
| `experiments/relativity_maxwell_lorentz/lorentz_maxwell_cert.om` | `CLEAN` | `0` | `79` | `11` | `0` | `0` | `0` | `0` | `PASS` (`28056` B) | `480d2088015a04e51c1fa955426425c06e34540f43b4b0b6f8ee9d9382163d7a` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/relativity_maxwell_lorentz.omp` (`672` bytes, SHA-256 `51fe83e02009870863bdf19528ec0464c60a1025f0d716482a0867ec74b32baa`)
- **`omh08_x0`:** `0x580dfbaa41c94929`
- **`root_digest`:** `0x18a5c49de023bb69`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x580dfbaa41c94929` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_relativity_maxwell_lorentz.om` (`28/28` suites PASS):**
  - **Pillar 1 (`SO+(1,3)`, Velocity Addition, Thomas-Wigner, Twin Paradox):**
    - `30` Pythagorean rational `SO+(1,3)` boosts (`10` triples x `3` axes; `M^T eta M = r^2 eta`, Bareiss `det = r^4`, orthochronous `M_00 > 0`).
    - `100` relativistic velocity-addition & collinear boost-composition pairs (`< c`).
    - Thomas-Wigner non-commutativity, `SO+(1,3)` closure (`r^2=144, det=20736`), exact polar decomposition `(cos, sin) = (35/37, 12/37)`, plus `100` orthogonal Pythagorean Wigner rotation triples.
    - `10` symmetric + `1` asymmetric Twin Paradox turnaround worldlines (`2r < 2q`, `16+9=25 < 20+15=35`).
  - **Pillar 2 (Covariant Maxwell Field Tensor `F^{mu nu}` & Stress-Energy `4 T^{mu nu}`):**
    - `180` boosted Maxwell frames (`6` field classes x `30` boosts): `F'^{mu nu}` antisymmetry, `I1' = r^4 I1`, `I2' = r^4 I2`, `4 T^{mu nu}` symmetry, 4D conformal tracelessness, tensor covariance `T' = r^2 L T L^T`, and Dominant Energy Condition master identity `(4T^{00})^2 - |4S|^2 = 4 I1'^2 + 16 I2'^2 >= 0`.
    - `31` null plane-wave saturation frames (`I1 = I2 = 0`, gap `= 0`).
    - Pure-`E` (`B'=0, r^2 E'_y=64`) and pure-`B` (`E'=0, r^2 B'_z=64`) frame elimination at `beta = 3/5`.
  - **Pillar 3 (Relativistic Kinematics & Thresholds):**
    - `14` exact Compton scattering cases (`7` angles x `2` `(m, omega)` pairs: massless scattered photon, exact recoil mass shell, wavelength shift, Mandelstam sum rule `s+t+u = 2m^2`).
    - Electron pair-production thresholds (`gamma + e- -> 3e`: `s=9m^2, E_gamma=4m` vs CM `gamma + gamma -> e- e+`: `s=4m^2, E_cm=2m`).
    - Bevatron antiproton threshold (`p + p -> 3p + pbar`: `s=16m^2, E_lab=7m, K_lab=6m`, exact `Z[sqrt(3)]` witness).
    - Unequal-mass Mandelstam sum rule (`s+t+u = 160`).
  - **Pillar 4 (Controls & Guards):**
    - `16/16` runtime negative controls PASS (`nc_mask = 65535`).
    - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/relativity_maxwell_lorentz/verify_lorentz_maxwell.py` (SHA-256 `28263577c9eb743a6e632d969f8619c8d9bfcc48043e7e538efa9e5a20425ba9`): `ORACLE_SUMMARY total_checks=458 neg_ctrl=16 status=ALL_PASS` (`0` drift against compiled pure-OM-2 binary).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/RelativityMaxwellLorentzLaw.lean` (SHA-256 `b308c8dd241222ca849556017b2c8285f3b02d052f8a1b9975c94da6b07284d8`)
- **Command:** `lean -DwarningAsError=true proofs/RelativityMaxwellLorentzLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `98/98` verified theorems (`82` universal/structural/certificate theorems + `16` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`98/98` theorems, standard core axioms only: `10` completely axiom-free `[]`, `4` `[propext]`, `11` `[propext, Quot.sound]`, `73` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/relativity_maxwell_lorentz.omp` | `672` B, `verify-capsule rc=0` | `51fe83e02009870863bdf19528ec0464c60a1025f0d716482a0867ec74b32baa` |
| `paper/relativity_maxwell_lorentz.tex` | `PLURAL_PRONOUN_COUNT=0` | `878f1bfcb36b14e1d0ff9f4507583e86505a067a10036cfc40d5fe1562ac2b7b` |
| `paper/relativity_maxwell_lorentz.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `3f38b89eb74efe755691c595210eb26c32081198891d1584a7a971f81d44df0b` |
| `paper/relativity_maxwell_lorentz.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `95d5ccd6f55cc6514c608475b951a3c0039c3e9d069db67b3954eb28da51208f` |
| `paper/relativity_maxwell_lorentz.cff` | `PLURAL_PRONOUN_COUNT=0` | `dcd1047031506a0594fe69028055941512abc4abb50d8977b08972d8db0ee86c` |
