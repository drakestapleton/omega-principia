---
audit_metadata:
  stem: su3_temporal_plaq_cube_knabe_opnorm
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/yang_su3_mathlib/SU3PlaquetteCubeKnabeBridge.lean
  lean_companion_file: proofs/SU3PlaquetteCubeKnabeCompanion.lean
  lean_version: "4.32.0 (Mathlib Spark) + 4.32.2/4.36.0 (Standalone Companion)"
  lean_theorems: 37
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  companion_axioms: []
  broken_model_controls:
    - name: SU3PlaquetteCubeKnabeBridge.neg_ctrl_01_L2_torus_double_plaquette_collision
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeBridge.neg_ctrl_02_collinear_2x1_rect_violates_commuting_weight_ceiling
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeBridge.neg_ctrl_03_uncompleted_boundary_undercounts_spatial_pair
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeBridge.neg_ctrl_04_plaq4_temp2_threshold_sharp_saturation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeBridge.neg_ctrl_05_higher_cell_thresholds_sharp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeBridge.neg_ctrl_06_crossing_rung_1056_1060_fails_asymmetric_temporal_criterion
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeBridge.neg_ctrl_07_physical_beta6_outside_certified_ir_cover
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_01_L2_wraparound_double_cover
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_02_collinear_2x1_rect_overcounts_commuting_pairs
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_03_missing_boundary_completion_undercounts
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_04_plaq4_temp2_saturation_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_05_higher_cell_thresholds_sharp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_06_crossing_rung_1056_1060_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_07_rung_1096_passes_unfixed_56_but_fails_temp2_hybrid
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3PlaquetteCubeKnabeCompanion.neg_ctrl_08_physical_beta6_open_canyon
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Dual-Lean Verification Receipt — `su3_temporal_plaq_cube_knabe_opnorm`

- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed)
- **Hardware Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero Monte Carlo, zero C, zero `gcc`, zero Wolfram)
- **Claim Boundary:** Fixed lattice spacing $a > 0$; physical $\beta = 6.0$, finite crossover canyon $(1.0560, 19/25)$, and Clay Millennium continuum limit $a \to 0$ remain **explicitly OPEN**.

## 1. Static `omega-inspector scan --strict` Audits

| File | Verdict | `rc` | `max_regs` | `spill_regs` | `reg_over` | `param_over6` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---|
| `src/omsci_su3_temporal_plaq_cube_knabe_opnorm.om` | `CLEAN` | `0` | `11` | `0` | `0` | `0` | `f2ead7d1de4b4a27b6987faacf18de840dd38e75b3c6da3bf6c2b4bb28d1d0ee` |
| `src/omsci_su3_temporal_plaq_cube_knabe_opnorm_publish.om` | `CLEAN` | `0` | `11` | `0` | `0` | `0` | `7ef0c9ddd640252a938bee62d866f82b5f157e6b2ed9a518edbca58ca5ee5ce9` |
| `experiments/ym_overnight_w1_knabe/src/su3_temp_plaq4_knabe_grace20.om` | `CLEAN` | `0` | `14` | `0` | `0` | `0` | `60221f78ab57e6d68884deb57939b33d05166f16a167debd68c49c9a7c4d09bd` |

## 2. 3-Node Bit-Exact `OMSC01` Capsule & Tamper Controls

- **Capsule:** `paper/su3_temporal_plaq_cube_knabe_opnorm.omp` (`672` bytes)
- **`omh08_x0`:** `0x9db281894fdcc068`
- **`root_digest`:** `0x43c814bfebdee25b`
- **Apple Silicon MacBook (`a64macos`):** `227b601b2fe44321eb5eac9d552d507c7a1cca6c4f43021e9a0d60deb27f0ba0`
- **DGX Spark (`aarch64`):** `227b601b2fe44321eb5eac9d552d507c7a1cca6c4f43021e9a0d60deb27f0ba0`
- **Raspberry Pi 5 `hub` (`aarch64`):** `227b601b2fe44321eb5eac9d552d507c7a1cca6c4f43021e9a0d60deb27f0ba0`
- **Parity:** `3-NODE BIT-EXACT PASS`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`; 1-bit byte-64 flip tamper `rc=61 FAIL`; fail-closed publisher tamper `rc=61 FAIL`.
- **Runtime controls:** `16/16` runtime negative controls + `6/6` capsule guards PASS.

## 3. Dual Lean 4 Verification (`sorry_count: 0`, `native_decide_count: 0`)

1. **Mathlib Module #53 (`proofs/yang_su3_mathlib/SU3PlaquetteCubeKnabeBridge.lean`, SHA-256 `21dde52b550d1999ccedfb30d4c0c35eec9fc3b2fb91e6ffe7edb73b343db675`):**
   - Verified on DGX Spark against `leanprover/lean4:v4.32.0` + Mathlib (`8682` Lake jobs): both `lake build SU3PlaquetteCubeKnabeBridge` and `lake env lean -DwarningAsError=true SU3PlaquetteCubeKnabeBridge.lean` exit `0` with `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0`.
   - `#print axioms: [propext, Classical.choice, Quot.sound]` (`23/23` audited theorems: `16` positive + `7` `neg_ctrl_*`).
2. **Standalone Zero-Axiom Companion (`proofs/SU3PlaquetteCubeKnabeCompanion.lean`, SHA-256 `d709ca263730acee164a3608c67a93ba88adc3c49309ab1d2bdc277836e2df79`):**
   - Verified with `lean -DwarningAsError=true` on BOTH MacBook and DGX Spark with byte-identical stdout.
   - `#print axioms: []` (`14/14` theorems: `6` positive + `8` `neg_ctrl_*`, literally zero axioms).

## 4. Live 16-Core DGX Spark Pure-`OM-2` IR Temporal-Gauge Run

- Static AArch64 ELF (zero dynamic section, SHA-256 `2a2caca4c3f2c42b870b6b5d66ebaf2cb646e1abbffc3956764db8e25ccb2d42`), `16` Grace cores, `4m57.2s`.
- Output log: `experiments/ym_overnight_w1_knabe/su3_temp_plaq4_knabe_spark16.txt` (SHA-256 `d770aaf034beb5a37571656697d16858c9cb67a697885931f892d4f1cc0fdbcd`, `SU3_PLAQ4_UNIF_LB_V4_STATUS=PASS checks_passed=45`).
- Certified contiguous 7-rung zero-gap temporal-gauge operator-norm cover: **`β ∈ [0.0000, 1.0560]`** (`2,180,522` positive-rung boxes; top rung `[1.0500, 1.0560]`: `γ_P_lo=0.864236`, `r01_hi=0.225233`, conservative `Γ_lo = +0.006476 > 0`, `μ_lo >= 4.254e-5`, `+126.1%` over Mathlib `0.4670`, `+62.5%` over Deg-14 `0.6500`, `52.8x` over Osterwalder-Seiler `0.020`).
- Exact crossing control `[1.0560, 1.0600]`: `Γ_lo = -0.009452 < 0`; `[1.0880, 1.0960]`: `γ_P_lo = 0.834395 > 5/6` yet `Γ_temp = -0.169027 < 0`; `β = 1.1300`: `γ_P_lo = 0.763266 < 5/6`.

## 5. PDF Typography Gate

- `paper/su3_temporal_plaq_cube_knabe_opnorm.pdf` (SHA-256 `2918286b552465da45b9f2bdf73d0f5494293c0dd5b78042aefb3b768921c94b`): `OVERFULL_HBOX: 0`, `MISSING_CHAR: 0`.
