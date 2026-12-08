---
audit_metadata:
  paper_id: paper516_navier_stokes_dyadic_3phase
  stem: navier_stokes_dyadic_3phase
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/NavierStokesDyadicLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 35
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_sign_flipped_flux_breaks_energy
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_shifted_index_flux_breaks_telescoping
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_negative_viscosity_breaks_dissipation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_supercritical_alpha52_violates_unconditional_lyapunov
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_large_reynolds_violates_h12_decay
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_critical_alpha2_cannot_satisfy_viscous_blowup_cone
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_3d_standard_viscosity_outside_cheskidov_cone
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_sub_threshold_initial_data_no_viscous_blowup
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_mixed_sign_breaks_positive_cone_blowup
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_nonzero_boundary_flux_breaks_finite_conservation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_finite_galerkin_cannot_blow_up
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_unbounded_bkm_breaks_gronwall
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_wrong_cayley_sign_breaks_orthogonality
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_alpha94_lies_strictly_in_phase2
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #516 — `navier_stokes_dyadic_3phase`

- **Title:** Exact Three-Phase Regularity, Supercritical Blowup Barriers, and Beale-Kato-Majda Shell Criteria for Dyadic Navier-Stokes Models in Zero-Float Pure Omega and Zero-Sorry Lean 4
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims; zero C/GCC/libc/CUDA/floats/Wolfram).
- **Honest Mathematical Scope Boundary:** **The full 3D physical-space unforced incompressible Navier–Stokes Clay Millennium Problem (Clay A/B) remains OPEN.** Every machine-checked theorem and runtime witness strictly governs the canonical unforced Katz–Pavlović (2005) / Friedlander–Pavlović (2004) / Cheskidov (2008) dyadic shell-cascade models.

## 1. Formal Lean 4 Verification (`proofs/NavierStokesDyadicLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/NavierStokesDyadicLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `35/35` `#print axioms`-audited flagship theorems verified (`21` core theorems + `14/14` broken-model negative controls `neg_ctrl_01..14` refuted, plus `79` supporting arithmetic and $\mathbb{Z}[\sqrt{2}]$ lemmas = `114` total Lean 4 `theorem` declarations: `108` public + `6` private), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (`neg_ctrl_08`, `neg_ctrl_13`, and `neg_ctrl_14` depend on `[]` — zero axioms).
- **SHA-256 (`proofs/NavierStokesDyadicLaw.lean`):** `f85664831c6da63e493ff86f5051d99f51ebc860f50453dc7f79065de30c7c9e` (byte-identical copy of `experiments/navier_stokes_dyadic_regularity/NavierStokesDyadicLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":60,"edges":109,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_navier_stokes_dyadic_3phase.om`; default Linux AArch64 `omc` compile PASS `30160` bytes; `a64macos` compile PASS)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_navier_stokes_dyadic_3phase_publish.om`; default Linux AArch64 `omc` compile PASS `28624` bytes; `a64macos` compile PASS)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x9aba897c64a5fd7f","root_digest":"0x1c92048a4e47af02"}
```
(`paper/navier_stokes_dyadic_3phase.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_navier_stokes_dyadic_3phase < /dev/null`)

```text
OMSC01_NAVIER_STOKES_DYADIC_3PHASE_WITNESS
  scope CPU_HOST_VERIFIED model=KATZ_PAVLOVIC_CHESKIDOV_DYADIC clay_3d_physical_ns=OPEN
  pillar1_flux_dissipation_cayley PASS n16_10k=0/0/0(e2=830294) n32_10k=0/0/0(e2=1648410) zsqrt2_flux=0 nc=4/4
  pillar2_phase1_phase2_zsqrt2 PASS p1_a2=DECAY p2_a94=1022/-218328 p2_3d_l2_zsqrt2=PASS(24<=25,bmr=64>32) p2_3d_l4=632/-3856 nc=4/4
  pillar3_phase3_blowup_riccati PASS p3_a4=93600/130946400 p3_a52_hypo=65000/151735000 riccati=9/10<1 nc=4/4
  pillar4_bkm_lean4_controls PASS bkm_3d=19791872<=73014444032 lean4=35/35(14_NC,114_decls) nc_runtime=16/16 guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x9aba897c64a5fd7f root_digest=0x1c92048a4e47af02
OMSC01_NAVIER_STOKES_DYADIC_3PHASE_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Independent Cross-Check

- `paper/navier_stokes_dyadic_3phase.omp` (`672` bytes): `87e2560509c2c16fe0d50a864d098b9ec935b6bbee9de78203e525a8eda39a6c` (`CAPS` stdout SHA-256 identical)
- `paper/navier_stokes_dyadic_3phase.tex`: `79c93bc1b987ca89703e076e90aca047f999a0159e85ef797582fdb48bd72498`
- `paper/navier_stokes_dyadic_3phase.pdf`: `8c9286321c84c8b1824cd81bbbbeeef5faae1a4ebea74911e1a14deb3c328731` (`tectonic`, `OVERFULL_HBOX=0`)
- `paper/navier_stokes_dyadic_3phase.zenodo.json`: `bd33bccf561cf016f896b7dde406dec6511f40177ac64002868f56deb2b7ae4a` (`jq .` valid)
- `paper/navier_stokes_dyadic_3phase.cff`: `17df8a6ce47ce303a9aaacdfe58a1059fbd51aa2f481e10d8028b623db98c437`
- **Source & Experiment Receipts (`experiments/navier_stokes_dyadic_regularity/RECEIPT.md`):**
  - `ns_dyadic_certifier.om`: `2f5f5c1c29796597cbb9850e64e4d872bba0fb3cdb8531a23ffd3be676f96a3a` (`omega-inspector --strict CLEAN`, `34` functions, `max_regs=11`, `spill_regs=0`)
  - `verify_ns_dyadic.py`: `c8e401ff26ee0f68759196dce5169af09b637c20c55ba52a095bf49e3b84fef2` (`14/14` bit-exact parity lines, `0` exact `Fraction` Cayley energy drift across `200` steps for `N=16, 32`, exact `Q(sqrt(2))` verification, `16/16` independent negative controls)
  - Honest scope: `CPU_HOST_VERIFIED` on Apple Silicon MacBook (`a64macos`); zero GPU claims; physical-space 3D unforced Navier–Stokes Clay Millennium Problem (Clay A/B) remains `OPEN`.
