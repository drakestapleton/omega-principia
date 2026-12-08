---
audit_metadata:
  stem: particle_physics_su3_eightfold
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/ParticlePhysicsSU3EightfoldLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 178
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_01_broken_octet_gmo_perturbed_lambda
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_02_wrong_octet_linear_mass_sum
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_03_broken_meson_gmo_wrong_coeff
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_04_broken_decuplet_omega_tamper
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_05_non_decuplet_line_breaks_equal_spacing
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_06_broken_coleman_glashow_tamper
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_07_fractional_baryon_charge_gmn_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_08_wrong_u_quark_charge_gmn_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_09_strong_strangeness_violation_omega_decay
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_10_baryon_number_violation_proton_decay
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_11_charge_violation_delta_pp_decay
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_12_weak_delta_s_eq_3_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_13_wrong_su3_casimir_claims
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_14_wrong_tensor_product_dimension_3cubed
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_15_broken_gell_mann_trace_norm
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_16_wrong_su3_commutator_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_17_two_gen_ckm_cannot_violate_cp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_18_non_unitary_3x3_ckm_tamper_fails_unitarity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_19_real_3x3_ckm_cannot_violate_cp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ParticlePhysicsSU3Eightfold.neg_ctrl_20_swapped_jarlskog_quartet_sign_mismatch
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `particle_physics_su3_eightfold`

- **Title:** Exact Zero-Float Particle Physics Symmetries: SU(3) Flavor Eightfold Way, Gell-Mann-Okubo Mass Laws, Decuplet Omega- Equal-Spacing Prediction, Coleman-Glashow Sum Rule, and Kobayashi-Maskawa / CKM Jarlskog CP Invariance
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + stock Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Non-perturbative lattice QCD hadron mass spectra, chiral perturbation theory loops, `eta`–`eta'` mixing angles, `4`th-generation extensions, and running electroweak radiative corrections remain **strictly outside** this exact symmetry-algebraic scope. All `Z[i, sqrt(3)]` and `3x3` matrix Lie-bracket laws, the complete `su(3)` Gell-Mann algebra (`64` commutators/anticommutators, `4,096` Jacobi tuples, `81` Fierz identities, exact Casimirs, `27x27` `C2_total`, and Dynkin tensor sum rules), Gell-Mann-Nishijima additivity and hadron weight/selection laws, universal Gell-Mann-Okubo baryon/meson/decuplet equal-spacing laws and PDG integer cross-multiplied bounds, universal Coleman-Glashow `U`-spin and constituent-quark Coulomb sum rules, the universal `2`-generation Kobayashi-Maskawa no-go theorem (`J = 0`), the universal `3`-generation Jarlskog all-`9`-quartet and `6`-unitarity-triangle equal-area theorem, and constructive `N_gen = 3` CP-violation witnesses are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_particle_physics_su3_eightfold.om` | `CLEAN` | `0` | `168` | `10` | `0` | `0` | `0` | `0` | `PASS` (`73840` B) | `e81e441cfcd40f098e2100fb6a0d22a1e38bad365e1dc536a802d5e030371312` |
| `src/omsci_particle_physics_su3_eightfold_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`32860` B) | `4227261b690975df6a49329f9aca7e947bcf80c5a617a89b0b576a24cd33d7e1` |
| `experiments/particle_physics_su3_eightfold/particle_su3_cert.om` | `CLEAN` | `0` | `126` | `10` | `0` | `0` | `0` | `0` | `PASS` (`56820` B) | `b675dcff272140ba9c70cd347dc9b7b341c7827703b0cf84158b3b4973a4ae63` |

- **Spark Linux `omc` safety gate on both `src/omsci_particle_physics_su3_eightfold*.om` files:** `0` variables named `rem`, `0` lines with `>= 2` `get` calls, `0` lines with `>= 3` `mul` calls, `max_regs <= 10`, stock Linux AArch64 `omc` PASS, and macOS `target a64macos` `omc` PASS.

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/particle_physics_su3_eightfold.omp` (`672` bytes, SHA-256 `80c39a98ee452ca5fa163b675bd9aebe9c88043d95ff2e7b127088295ff94536`)
- **`omh08_x0`:** `0xd6c0dface35f01c1`
- **`root_digest`:** `0xb05b12678282c473`
- **`cert_hash_mod`:** `655713494` (`CKM_JARLSKOG_SUM=1480`, `SUMMARY pass=58 fail=0`)
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xd6c0dface35f01c1` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_particle_physics_su3_eightfold.om` (`58/58` PASS, `fail=0`):**
  - **Pillar 1 (Exact `SU(3)` Lie Algebra over `Z[i, sqrt(3)]`, `19` checks):** `8` Hermitian traceless scaled Gell-Mann matrices `L_a = 3*lambda_a`, trace norm `Tr(L_a L_b) = 18*delta_ab`, all `64` commutators and anticommutators, all `4,096` Jacobi tuples, all `81` Fierz completeness identities, exact Casimirs `C2(3) = 4/3`, `C2(8) = 3`, `C2(10) = 6`, full `27x27` `C2_total = 3*I + P12 + P13 + P23` (traces `108, 504, 2592`, minimal polynomial `C2*(C2-3)*(C2-6) = 0`, `10` symmetric decuplet eigenvectors), and Dynkin `(p,q)` dimensions, Casimirs, and tensor sum rules.
  - **Pillar 2 (Gell-Mann-Nishijima, Hadrons & Selection Rules, `7` checks):** `6` light quarks/antiquarks matching Cartan `L_3, L_8`, `9` pseudoscalar mesons, all `27` `qqq` states, `8` octet baryons (`2` center states), `10` decuplet baryons (`4+3+2+1=10`, linear isospin law `2I = 2 + Y`), `6` strong reactions (including `1964` Brookhaven `K- + p -> Omega- + K+ + K0`), and `5` weak `|Delta S| = 1` decays plus `Omega-` kinematic stability (`1672 < 1315 + 494` MeV).
  - **Pillar 3 (Universal Gell-Mann-Okubo, Decuplet `Omega-` & Coleman-Glashow, `7` checks):** Universal baryon octet, meson octet, and decuplet equal-spacing laws across `81` parameter points; PDG baryon octet (`4514` vs `4541` MeV, `< 0.6%`), PDG `Omega-` predictions (`1681` and `1676` vs `1672` MeV, `< 0.6%` and `< 0.3%`), PDG pseudoscalar meson (`984,064` vs `919,956` MeV^2, `< 7%`), and Coleman-Glashow EM sum rule across `16` quark-Coulomb parameter sets + PDG (`-8.14` vs `-8.08` MeV, `< 0.8%`).
  - **Pillar 4 (Exact `3`-Gen Cayley CKM & `2`-Gen KM No-Go, `7` checks):** `6` exact `3x3` unitary CKM matrices via Cayley transform over `Z[i]` (`N in {26, 29, 34, 26, 194, 9}`, `J_num in {8, 40, -40, 32, 1440, 0}`, `CKM_JARLSKOG_SUM=1480`), all `54` Jarlskog quartets + antisymmetry, Gaussian and Pythagorean rephasing invariance, and `6` complex `2x2` unitary Cabibbo matrices with `J = 0`.
  - **Pillar 5 (Controls & Guards, `18` checks + `6` guards):** `18/18` runtime negative controls PASS (`nc_mask = 262143`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/particle_physics_su3_eightfold/verify_particle_su3_exact.py` (SHA-256 `3e2d0b7673dff7b40cc2456918e27505317e06fb0d082da7dce97f840e460e18`): `PYTHON_EXACT_FRACTION_ORACLE_PARITY=BIT_EXACT_PASS` (`P1=19, P2=7, P3=7, P4=7, P5=18, CKM_JARLSKOG_SUM=1480, pass=58 fail=0`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/ParticlePhysicsSU3EightfoldLaw.lean` (SHA-256 `35f7dfdd99aa6494f2862e4599834a6e1ce655a5e70effe92867bc8c997b639e`)
- **Command:** `lean -DwarningAsError=true proofs/ParticlePhysicsSU3EightfoldLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `178/178` verified public theorems (`158` algebraic-ring, universal, and certificate theorems + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS, backed by `4` private associativity lemmas), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`178/178` public theorems, standard Lean 4 core axioms only: `21` completely axiom-free `[]`, `12` `[propext]`, `2` `[Quot.sound]`, `140` `[propext, Quot.sound]`, and `3` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/particle_physics_su3_eightfold.omp` | `672` B, `verify-capsule rc=0` | `80c39a98ee452ca5fa163b675bd9aebe9c88043d95ff2e7b127088295ff94536` |
| `paper/particle_physics_su3_eightfold.tex` | `PLURAL_PRONOUN_COUNT=0` | `e8a033b43a8151b677a020c9385d41ed2e31fa67a36a8abd9ca4e0b77ba95c17` |
| `paper/particle_physics_su3_eightfold.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `46c76cb452bdc63887ae60d967d643ef328b78a046d9f3c7c8519180adb90c68` |
| `paper/particle_physics_su3_eightfold.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `9ee49627ca0fbda0c49134b8139c582df5a9f98475c39410ca46fee6103e858b` |
| `paper/particle_physics_su3_eightfold.cff` | `PLURAL_PRONOUN_COUNT=0` | `348413801c4dce7c4ed92d8881c049c02c11cf3b8ab469119bdf3aa24ab79676` |
