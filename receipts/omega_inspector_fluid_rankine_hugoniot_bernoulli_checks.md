---
audit_metadata:
  stem: fluid_rankine_hugoniot_bernoulli
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/FluidMechanicsRankineHugoniotLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 127
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_01_broken_venturi_continuity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_02_broken_bernoulli_head
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_03_inverted_venturi_throat_pressure
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_04_borda_carnot_zero_loss_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_05_torricelli_missing_factor_two
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_06_expansion_shock_violates_lax_7_5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_07_expansion_shock_violates_lax_5_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_08_expansion_shock_violates_lax_4_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_09_shock_exceeds_ceiling_7_5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_10_shock_exceeds_ceiling_5_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_11_shock_exceeds_ceiling_4_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_12_broken_rh_momentum
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_13_broken_rh_energy
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_14_supersonic_downstream_mach_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_15_broken_prandtl_relation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_16_wrong_plane_poiseuille_flux_coeff
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_17_wrong_hagen_poiseuille_flux_coeff
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_18_broken_poiseuille_dissipation_balance
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_19_non_dalembert_wave_fails_pde
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FluidMechanicsRankineHugoniot.neg_ctrl_20_broken_acoustic_impedance_unitarity
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `fluid_rankine_hugoniot_bernoulli`

- **Title:** Exact Zero-Float Fluid Mechanics, Gas Dynamics, and Acoustics: Universal Bernoulli Conservation, Rankine-Hugoniot Normal Shock Jumps and Lax Entropy Condition, Exact Navier-Stokes Poiseuille-Couette Laminar Flow, and d'Alembert Wave Mechanics
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Three-dimensional turbulent Navier-Stokes global existence and smoothness (the Clay Millennium Problem), viscous boundary-layer separation, oblique and curved multi-dimensional shock waves, non-polytropic real-gas equations of state, and nonlinear acoustic steepening or viscous attenuation remain **strictly outside** this exact algebraic laminar/inviscid/linear-acoustic scope. All inviscid Bernoulli, Venturi, Borda-Carnot, and Torricelli laws; arbitrary-`gamma` Rankine-Hugoniot normal-shock conservation, Hugoniot adiabat, Rayleigh line, strong-shock compression ceilings (`4, 6, 7`), involution, Prandtl relation, Bethe-Weyl derivative positivity, and global finite-amplitude Lax entropy inequalities (`gamma in {2, 5/3, 7/5, 4/3}`) plus expansion-shock Second-Law violations; exact Plane Poiseuille, Couette-Poiseuille (including incipient backflow), and Hagen-Poiseuille Navier-Stokes solutions; and degree-4 d'Alembert wave PDE, arbitrary-`N` discrete summation-by-parts acoustic cavity energy conservation, and acoustic impedance reflection/transmission unitarity (`R + T = 1`) and quarter-wave matching are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_fluid_rankine_hugoniot_bernoulli.om` | `CLEAN` | `0` | `123` | `10` | `0` | `0` | `0` | `0` | `PASS` (`46688` B) | `e3dd249e9357d5e3432496f381fd77239779240603c59c21f46985b6214b56eb` |
| `src/omsci_fluid_rankine_hugoniot_bernoulli_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`32368` B) | `8ec41cb2f657b55a4d05632e803413a74de66a44ac0bbf33167db5d162eefb51` |
| `experiments/fluid_rankine_hugoniot_bernoulli/fluid_mechanics_cert.om` | `CLEAN` | `0` | `88` | `9` | `0` | `0` | `0` | `0` | `PASS` (`31708` B) | `5498b17358d3cce8fd1274a0f3c5c66e0271570504d42b6b7492469fb8438f06` |

- **Spark Linux `omc` Safety Audit (`src/omsci_fluid_rankine_hugoniot_bernoulli.om` & `_publish.om`):** `0` variables named `rem`, `0` lines with `>= 2` `get` calls, `0` lines with `>= 3` `mul` calls, `max_regs <= 10`, `reg_warn = 0`, `reg_over = 0`, `spill_regs = 0`.

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/fluid_rankine_hugoniot_bernoulli.omp` (`672` bytes, SHA-256 `31db2328768bb83acea1f96ff27ab002225caa81208a6c759d1104f888334436`)
- **`omh08_x0`:** `0x8438ed21d25b1f7f`
- **`root_digest`:** `0xc02d3a4942ea0d7d`
- **`cert_hash_mod`:** `491775628`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x8438ed21d25b1f7f` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_fluid_rankine_hugoniot_bernoulli.om`:**
  - **Pillar 1 (Inviscid Bernoulli, Venturi, Borda-Carnot & Torricelli):** `12` multi-station Venturi nozzles (`48` stations, `continuity=0`, `head_drift=0`, `throat_drop=12`), `12` Borda-Carnot sudden pipe expansions (`momentum=0`, `head_loss_pos=12`, exact area-ratio identity), and `12` ideal + `12` finite-tank Torricelli efflux configs (`amp_strict=12`).
  - **Pillar 2 (Compressible Rankine-Hugoniot Normal Shocks & 72-Digit BigInt Lax Entropy Law):** `3` ideal polytropic gases (`gamma = 5/3, 7/5, 4/3`, strong-shock ceilings `4, 6, 7`) x `24` supersonic `M_1^2 in (1, 100]` (`72` shocks verifying mass, momentum, energy, Hugoniot adiabat, Rayleigh line, `M_2^2 < 1`, involution, Prandtl relation, strict density ceiling, and overflow-trapping 8-limb base-`10^9` BigInt Lax entropy `P_n^q R_d^p > P_d^q R_n^p`), plus `3 x 8 = 24` subsonic expansion shocks verified to satisfy `P_n > 0`, momentum, and energy while strictly violating the Second Law (`lax_viol=24`).
  - **Pillar 3 (Exact Incompressible Navier-Stokes Laminar Solutions):** `12` Plane Poiseuille configs (`9`-node grid), `12` Couette-Poiseuille configs (including `idx=6` exact zero-bottom-shear incipient backflow `tau_0 = 0`), and `12` Hagen-Poiseuille circular pipe configs (`9`-node radial grid), verifying exact discrete Cartesian/cylindrical Laplacian, no-slip BCs, exact Simpson flux, wall shear balance, and `dissipation = work`.
  - **Pillar 4 (Acoustics, d'Alembert Wave Mechanics, Cavity Energy & Impedance Unitarity):** `12` degree-4 polynomial & discrete d'Alembert wave profiles x `16` spacetime points (`192` checks, `poly_pde=0`, `disc_pde=0`), `6` exact `Z` 1D acoustic cavity profiles x `500` leapfrog steps (`3000` steps, `energy_drift=0`, `recur=6` period-32 recurrence), `4` sub-Courant (`lambda = 1/2`) profiles x `250` steps over `F_{10^9+7}` (`1000` steps, `energy_drift=0`), and `24` acoustic impedance pairs (`R + T = 1`, pressure/velocity continuity, symmetry) + `6` quarter-wave matching triples (`Z_m^2 = Z_1 Z_3`, `R_1 = R_2`).
  - **Pillar 5 (Controls & Guards):** `18/18` runtime negative controls PASS (`nc_mask = 262143`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/fluid_rankine_hugoniot_bernoulli/verify_fluid_exact.py` (SHA-256 `f21c1e59b24475eddcdbd964982b578255a8948f6347eb5ff9e9068b17a90809`): `ALL_EXACT_FRACTION_ORACLE_CHECKS PASS` (`ORACLE_OM2_PARITY checks=30 fail=0 bit_exact=PASS`, including `100` unreduced `Fraction` sub-Courant cavity homomorphism cross-check steps).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/FluidMechanicsRankineHugoniotLaw.lean` (SHA-256 `4eb8e6543ec7b9380b85af76f044be91d3529c2578c8cebb4235b9cc15aa4440`)
- **Command:** `lean -DwarningAsError=true proofs/FluidMechanicsRankineHugoniotLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `127/127` verified public theorems (`11` exact `Int` lemmas + `22` inviscid Bernoulli/Venturi/Borda-Carnot/Torricelli theorems + `34` universal Rankine-Hugoniot/Bethe-Weyl/Lax-entropy theorems + `20` exact Navier-Stokes laminar theorems + `20` d'Alembert/arbitrary-`N` SBP cavity/acoustic impedance theorems + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`127/127` public theorems, standard core axioms only: `42` completely axiom-free `[]`, `4` `[propext]`, `21` `[propext, Quot.sound]`, `60` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/fluid_rankine_hugoniot_bernoulli.omp` | `672` B, `verify-capsule rc=0` | `31db2328768bb83acea1f96ff27ab002225caa81208a6c759d1104f888334436` |
| `paper/fluid_rankine_hugoniot_bernoulli.tex` | `PLURAL_PRONOUN_COUNT=0` | `9284d0b5f34b18f3aa4904118b5422bd99639df749a4486f8e91736c32a17f4e` |
| `paper/fluid_rankine_hugoniot_bernoulli.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `5ef7d76ef6a1d7f7889b9c25b53087ee19ce5228e87ea29560e9e2d1cc156eb6` |
| `paper/fluid_rankine_hugoniot_bernoulli.zenodo.json` | `jq .` valid, `ZENO == ZEN1 == ZND1`, `PLURAL_PRONOUN_COUNT=0` | `1d73eb53dc053db0b7381a2edad95b36a482e0a797c431f4e883ed7cf80d2733` |
| `paper/fluid_rankine_hugoniot_bernoulli.cff` | `PLURAL_PRONOUN_COUNT=0`, `Apache-2.0 WITH LLVM-exception` | `0249cea022ee5724e28785aa7aeac51211fbc4209cdb642746219cf72648011d` |
