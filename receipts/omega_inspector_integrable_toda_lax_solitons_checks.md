---
audit_metadata:
  stem: integrable_toda_lax_solitons
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/IntegrableTodaLaxSolitonLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 137
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: IntegrableTodaLaxSoliton.neg_ctrl_01_nonskew_B_breaks_toda3_flaschka
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_02_nonisospectral_pert_breaks_trace2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_03_asymmetric_B_breaks_tridiagonality
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_04_negated_B_breaks_toda3_diag
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_05_noncommuting_matrices_exist
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_06_broken_lr_shift_breaks_trace2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_07_wrong_toda3_hamiltonian_weights_not_conserved
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_08_wrong_hirota_1sol_dispersion_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_09_wrong_hirota_2sol_A12_one_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_10_wrong_hirota_2sol_unsquared_A12_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_11_wrong_sign_rat_kdv_pde_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_12_wrong_tau_coeff_breaks_rat_kdv_hirota
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_13_perturbed_R4_breaks_unitarity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_14_perturbed_R_breaks_ybe_8x8
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_15_wrong_spectral_arg_u_plus_v_breaks_ybe
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_16_perturbed_T3_breaks_commutativity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_17_wrong_toda4_asymmetric_B_breaks_tridiag
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: IntegrableTodaLaxSoliton.neg_ctrl_18_wrong_toda3_cubic_pert_breaks_conservation
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `integrable_toda_lax_solitons` (Paper #545)

- **Title:** Exact Zero-Float Integrable Systems: Flaschka Toda-Lattice Lax Pairs, 480-Bit Discrete LR Isospectral Flow, Hirota KdV Multi-Solitons, Rational XXX Yang-Baxter Commuting Transfer Matrices, and 137-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Infinite-volume inverse-scattering transforms on Schwartz-class initial data, non-integrable chaotic perturbation stability (KAM theory), and thermodynamic-limit Bethe-ansatz free energy (`L -> infinity`) remain **strictly outside** this finite-dimensional exact algebraic scope. All finite-dimensional Flaschka Toda Lax equations, `m=1..6` trace conservation, fraction-free Bareiss characteristic-polynomial derivative invariance, 480-bit exact rational discrete LR flow, Hirota bilinear 1- and 2-soliton KdV scattering, rational algebraic KdV PDE (`tau_2 = x^3 + 12t`), rational XXX Yang-Baxter equations, and closed spin-chain transfer-matrix commutativity `[T(u), T(v)] = 0` are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_integrable_toda_lax_solitons.om` | `CLEAN` | `0` | `133` | `10` | `0` | `0` | `0` | `0` | `PASS` (`62684` B) | `1f74a02504fb78e480cde38ed613056a8a48452ca9e5b9427001b5bf4118cf3c` |
| `src/omsci_integrable_toda_lax_solitons_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`29896` B) | `7ff3af3a5ac515f00d1feaa5fab6f4f19c3ea0c3965b74a2b5ef2136457d31a3` |
| `experiments/integrable_toda_lax_solitons/toda_lax_soliton_cert.om` | `CLEAN` | `0` | `95` | `10` | `0` | `0` | `0` | `0` | `PASS` (`48220` B) | `67ee2a209b8554dc1492daf62a8c1f69f7a5df4ec7bc9554b9877a1e6eb0d9ef` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/integrable_toda_lax_solitons.omp` (`672` bytes, SHA-256 `a65b16a872fba4fe02fac059641d7d3ef4742d1557cfec442c28356eca04f3c3`)
- **`omh08_x0`:** `0x31f45db28498fea6`
- **`root_digest`:** `0xa2019a267c070d59`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x31f45db28498fea6` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_integrable_toda_lax_solitons.om` (`80/80` checks PASS):**
  - **Pillar 1a (16 checks):** 16 Flaschka Toda-lattice Lax states across `N = 3, 4, 5, 6` (4 states each): strict tridiagonality of `[B, L]`, exact Flaschka equations `dot_b_i = 2(a_i^2 - a_{i-1}^2)` and `dot_a_i = a_i(b_{i+1} - b_i)`, isospectral trace conservation `Tr(L^(m-1) [B, L]) = 0` for `m = 1..6` (`max_trace_entry = 39501`), and fraction-free Bareiss characteristic-polynomial derivative `d/dt det(lambda I - L) = 0` at 6 rational `lambda in {-3/2, -1/2, 1/3, 2/3, 5/2, 7/3}` (`max_bareiss_prod = 59980662`).
  - **Pillar 1b (2 checks):** 480-bit exact signed `BigInt` (`16` limbs base `2^30`) and Euclidean-GCD-reduced `BigFrac` 5-step shifted discrete LR Toda flow verifying `L_f U_f = L_t + sigma I`, strict tridiagonality of `L_{t+1} = U_f L_f - sigma I`, and exact conservation of `Tr(L^1..4)` and `det(L)` at every step:
    - `N = 3` (`b=[2,3,4], a=[1,1], sigma=5`): `Tr1..4 = [9, 33, 135, 585]`, `det = 18` (`max_entry_bits = 60`)
    - `N = 4` (`b=[2,1,3,2], a=[1,1,1], sigma=6`): `Tr1..4 = [8, 24, 80, 284]`, `det = 1` (`max_entry_bits = 90`)
  - **Pillar 2a (18 checks):** 18 Hirota bilinear 1- and 2-soliton KdV wavenumber pairs `(k1, k2)` confirming `P(k_i, -k_i^3) = 0` and all 9 cleared-denominator monomials `e1^a e2^b` (`a, b in {0, 1, 2}`) vanish identically at `A12 = ((k1 - k2)/(k1 + k2))^2`.
  - **Pillar 2b (24 checks):** 24 grid points `(x, t)` of the rational algebraic KdV solution `tau_2(x, t) = x^3 + 12t`, `u(x, t) = 6x(x^3 - 24t)/(x^3 + 12t)^2`, confirming both Hirota's bilinear equation `D_x(D_t + D_x^3)(tau . tau) = 0` and the cleared-denominator KdV PDE residual `u_t - 6 u u_x + u_xxx = 0` (`max_num = 5057372160`).
  - **Pillar 3 (4 suites):** Rational XXX unitarity `R(u) R(-u) = (1 - u^2) I_4` across 13 integer values `u in [-6, 6]`; full `8x8` Yang-Baxter equation `R12(u-v) R13(u) R23(v) = R23(v) R13(u) R12(u-v)` across 30 `(u, v)` pairs; closed XXX transfer-matrix commutativity `[T(u), T(v)] = 0` across 6 spectral pairs on `L = 3` (`8x8`) and `L = 4` (`16x16`).
  - **Pillar 4 (16 runtime NCs + 6 capsule guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/integrable_toda_lax_solitons/verify_toda_lax_exact.py` (SHA-256 `4fba65349a021b90d5ce1f53a5cf9f5f8fb9715b828856d25eaeac6ab0e4f9dc`): `ORACLE ALL PASS` (`Bit-exact OM-2 binary cross-check: 80/80 checks + SUMMARY matched 100%!`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/IntegrableTodaLaxSolitonLaw.lean` (SHA-256 `a12223ed662ba245b85a7a05ea5eacf467d0d2946176ee03ace334fd53cfef5e`)
- **Command:** `lean -DwarningAsError=true proofs/IntegrableTodaLaxSolitonLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `137/137` verified theorems (`119` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`137/137` theorems, standard core axioms only: `15` completely axiom-free `[]`, `12` `[propext]`, `18` `[Quot.sound]`, `13` `[propext, Quot.sound]`, and `79` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/integrable_toda_lax_solitons.omp` | `672` B, `verify-capsule rc=0` | `a65b16a872fba4fe02fac059641d7d3ef4742d1557cfec442c28356eca04f3c3` |
| `paper/integrable_toda_lax_solitons.tex` | `PLURAL_PRONOUN_COUNT=0` | `28048f60a239845a296516174327526b47de8bd65920ebfef5a9eed7a9fcd023` |
| `paper/integrable_toda_lax_solitons.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `80c1effa463af4178c44abb7903925077e0c738e032ee688d2a2699179cac935` |
| `paper/integrable_toda_lax_solitons.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `232514a5c6a37423938f807f34b617f28091be9ca4f2b09411a1a0ba0f3e9820` |
| `paper/integrable_toda_lax_solitons.cff` | `PLURAL_PRONOUN_COUNT=0` | `de02c71b8f03d81c2fd947648679ea6fcd1167e13d42ab7ffbda6a20a9f1b278` |
