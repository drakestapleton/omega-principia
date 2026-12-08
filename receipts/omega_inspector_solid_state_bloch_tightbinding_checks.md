---
audit_metadata:
  stem: solid_state_bloch_tightbinding
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/SolidStateBlochTopologicalLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 147
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: SolidStateBlochTopological.neg_ctrl_01_graphene_K_cannot_be_gapped
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_02_graphene_wrong_K_not_dirac
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_03_graphene_Gamma_not_six
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_04_graphene_semenoff_breaks_chiral
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_05_graphene_tampered_H21_breaks_Hsq
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_06_ssh_trivial_cannot_decay
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_07_ssh_trivial_grows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_08_ssh_critical_no_gap
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_09_ssh_dimer_bulk_not_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_10_ssh_wrong_sign_not_interior_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_11_bravais_FCC_not_self_dual
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_12_bravais_BCC_not_self_dual
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_13_bravais_BCC_cannot_beat_FCC
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_14_bravais_SC_coord_not_8
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_15_crystal_5fold_impossible_neg
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_16_crystal_7fold_impossible_neg
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_17_phonon_equal_mass_no_gap
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_18_phonon_k0_no_intermediate_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_19_kp_non_unimodular_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SolidStateBlochTopological.neg_ctrl_20_kp_gap_cannot_be_band
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `solid_state_bloch_tightbinding`

- **Title:** Exact Zero-Float Solid-State Physics, Topological Band Theory, and Crystallography: Graphene Eisenstein Dirac Cones, SSH Topological Edge Zero-Modes, Bravais FCC/BCC Duality, and Exact Bloch Dispersion
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Continuum transcendental dispersion at non-algebraic wavevectors, interacting many-body condensed-matter models (Hubbard, fractional quantum Hall), continuum spin-orbit Chern-number Berry-curvature integrals, full 230-space-group classification beyond the 3D cubic Bravais lattices and crystallographic restriction theorem, and anharmonic phonon-phonon scattering remain **strictly outside** this exact zero-float algebraic scope. All Eisenstein `Z[omega]` graphene Dirac cone / chiral symmetry / Bloch moment laws, universal all-`N >= 1` open-chain SSH topological edge zero-mode decay and boundary coupling laws, 3D Bravais FCC/BCC reciprocal duality, coordination shells, exact packing-fraction-squared hierarchy, universal crystallographic restriction proofs, 1D diatomic phonon acoustic/optical gap laws, and unimodular `SL(2,Z)` / Kronig-Penney Chebyshev transfer-matrix theorems are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_solid_state_bloch_tightbinding.om` | `CLEAN` | `0` | `150` | `10` | `0` | `0` | `0` | `0` | `PASS` (`51628` B) | `0aaace223b5a584dd6b5cf84351ef2e9ec6968918439690d40cee2c3aaf58fee` |
| `src/omsci_solid_state_bloch_tightbinding_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`31836` B) | `5c68a955160d63d397775886c45c7e073109adf9e05b4de4a34339798c79b7a6` |
| `experiments/solid_state_bloch_tightbinding/solid_state_cert.om` | `CLEAN` | `0` | `108` | `10` | `0` | `0` | `0` | `0` | `PASS` (`36828` B) | `dd6998d04c73f915261c49777e026a0063930b5e1053ea5460268634fe729007` |

- **Spark Linux `omc` hygiene (`src/omsci_solid_state_bloch_tightbinding.om` & `src/omsci_solid_state_bloch_tightbinding_publish.om`):** `max_regs <= 10`, `0` variables named `rem`, `0` lines with `>= 2` `get` calls, `0` lines with `>= 3` `mul` calls.

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/solid_state_bloch_tightbinding.omp` (`672` bytes, SHA-256 `9f4b27e7ff32f0561f745a91a74884c379d2ddb62f42aaa0190287e715d013f4`)
- **`omh08_x0`:** `0x27e01cb08c632ed0`
- **`root_digest`:** `0x7dec6313e6e7ebf8`
- **`cert_hash_mod`:** `11809793`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - Human-summary mode (`< /dev/null`): `OMSC01_SOLID_STATE_BLOCH_TIGHTBINDING_WITNESS: PASS` (`rc=0`, all 5 pillars + 6 capsule guards PASS).
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x27e01cb08c632ed0` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on `TEX1`, `ZENO`, and `CFF1`.
- **Runtime suites verified inside `src/omsci_solid_state_bloch_tightbinding.om` (`33/33` checks PASS):**
  - **Pillar 1 (Graphene Eisenstein `Z[omega]` Dirac Cones & Real-Space/Bloch Moments):** `6` Eisenstein units (`|u|^2=1, u^6=1`), `|f(Gamma)|^2=9`, `f(K)=f(K')=0`, `|f(M_j)|^2=1`, `108` chiral symmetry `{H(k), sigma_z}=0` and `H(k)^2 = t^2 |f(k)|^2 I_2` checks (`6x6` grid x `3` hoppings), plus bit-exact real-space vs Bloch spectral moments `Tr(H^m)` (zero odd traces) on `18`-site (`3x3`: `54, 270, 1782`) and `72`-site (`6x6`: `216, 1080, 6696`) honeycombs and `16`-site (`4x4`: `64, 640, 8704`) square lattice in `Z[i]`.
  - **Pillar 2 (Su-Schrieffer-Heeger Topological Insulator):** `60` exact Pythagorean-circle bulk checks (`10` phases x `6` `(v,w)` pairs) with winding invariant `sgn(w-v)`, dimerized open chains across `5` sizes (`N=4,6,8,12,16`, exact 2 zero modes + `+-w` bulk dimers), and `20` open-chain topological edge-decay checks (`5` sizes x `4` pairs) verifying strict geometric attenuation `-(v/w)^n`, zero interior residual, exact boundary residual `(-1)^(N-1) v^N`, and exact hybridization coupling `(-1)^(N-1) w^(N-1) v^N`.
  - **Pillar 3 (3D Bravais Crystallography & Crystallographic Restriction):** Primitive determinants `det(SC)=8, det(BCC)=4, det(FCC)=2`, exact reciprocal duality `A_FCC^T A_BCC = A_BCC^T A_FCC = 2 I_3` and `A_SC^T A_SC = 4 I_3`, 1st/2nd coordination shells (`SC=6,12`, `BCC=8,6`, `FCC=12,6`) + basis generation, exact packing-fraction-squared ratios `1/18 > 3/64 > 1/36` (`eta_FCC^2 = 2 eta_SC^2`), `SL(3,Z)` rotational order witnesses `1,2,3,4,6` (traces `3,-1,0,1,2`), `24`-element proper cubic group `O`, and `201` integer polynomial checks ruling out `5,7,8,12`-fold rotations.
  - **Pillar 4 (1D Diatomic Phonons & Unimodular Kronig-Penney Transfer Matrices):** `8` mass-spring triples (`k=0` acoustic zero + optical root, `k=pi/a` acoustic/optical roots + exact gap `2K(1/M2 - 1/M1) > 0`, `40` strictly positive discriminant checks, monoatomic zero gap), `7` unimodular `SL(2,Z)` matrices rolled to `12` powers (`84` steps verifying `det=1`, Cayley-Hamilton, Chebyshev power identity, band boundedness vs gap strict trace growth), and `6` exact Kronig-Penney delta-barrier cells (`3` band, `3` gap).
  - **Pillar 5 (Controls & Guards):** `18/18` runtime negative controls PASS (`nc_mask = 262143`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/solid_state_bloch_tightbinding/verify_solid_state_exact.py` (SHA-256 `b28d9f0239cb060e7b0519274b4c4b3336d02a1a8db6dc83f746be9a66bb93b9`): `ORACLE_VERDICT=ALL_PASS zero_float=1` (`om2_pass=33`, `om2_fail=0`, `nc=18`, `parity=BIT_EXACT`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/SolidStateBlochTopologicalLaw.lean` (SHA-256 `ff333fbbf14b064f4f1ca39654e8701ce64611008a2f48539d1a243ccb9e257d`)
- **Command:** `lean -DwarningAsError=true proofs/SolidStateBlochTopologicalLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `147/147` verified public theorems (`48` Eisenstein/graphene/square + `28` universal SSH + `26` 3D Bravais/crystallographic restriction + `25` diatomic phonon & Kronig-Penney + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS; `0` private helper theorems), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` calls, `0` `unfold` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`147/147` public theorems, standard core axioms only: `35` completely axiom-free `[]`, `17` `[propext]`, `82` `[propext, Quot.sound]`, `13` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/solid_state_bloch_tightbinding.omp` | `672` B, `verify-capsule rc=0` | `9f4b27e7ff32f0561f745a91a74884c379d2ddb62f42aaa0190287e715d013f4` |
| `paper/solid_state_bloch_tightbinding.tex` | `PLURAL_PRONOUN_COUNT=0` | `21fd2d630f9b5d67e51035d78baaa162bf91a30bad8238790f14fcc23b825717` |
| `paper/solid_state_bloch_tightbinding.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `fd4b6108ca064e83c600957bf19ebf90a573cf8f33a1f05f1bd55a4eec0c0397` |
| `paper/solid_state_bloch_tightbinding.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `3ac54929b18259bcd9371856df3aa6ed564a0a25d5d10141818df4bff8cf4414` |
| `paper/solid_state_bloch_tightbinding.cff` | `PLURAL_PRONOUN_COUNT=0` | `ac3f324b7507316dc4d617ad7dfb4992d2a1801adeb42b8dd6bb08db7a935eb9` |
