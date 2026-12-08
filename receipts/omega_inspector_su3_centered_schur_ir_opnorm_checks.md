---
audit_metadata:
  paper_stem: su3_centered_schur_ir_opnorm
  audit_floor: "2026-11-28"
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_verified: true
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_01_dropping_Z_guard_breaks_monotonicity
    - neg_ctrl_02_violating_A_le_Z_reverses_t_monotonicity
    - neg_ctrl_03_violating_MR_le_Z_breaks_cross_box_separation
    - neg_ctrl_04_halmos_bound_is_exact_tight
    - neg_ctrl_05_temporal_crossing_rung_1092_fails
    - neg_ctrl_06_unfixed_plaq4_crossing_1121_and_1140_fail
    - neg_ctrl_07_degree14_crossing_0670_fails
    - neg_ctrl_08_canyon_and_beta6_explicitly_open
    - neg_ctrl_01_dropping_Z_guard_breaks_monotonicity (Companion)
    - neg_ctrl_02_violating_A_le_Z_reverses_t_monotonicity (Companion)
    - neg_ctrl_03_violating_MR_le_Z_breaks_cross_box_separation (Companion)
    - neg_ctrl_04_halmos_exact_tightness_integer_norm (Companion)
    - neg_ctrl_05_temporal_crossing_rung_1092_fails (Companion)
    - neg_ctrl_06_unfixed_plaq4_crossing_1121_and_1140_fail (Companion)
    - neg_ctrl_07_degree14_crossing_0670_fails (Companion)
    - neg_ctrl_08_canyon_and_beta6_explicitly_open (Companion)
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_centered_schur_ir_opnorm` (Mathlib Module #57)

- **Date:** 2026-12-08
- **Live Zenodo DOI:** `10.5281/zenodo.24968912` (Concept `10.5281/zenodo.24968911`, https://zenodo.org/records/24968912, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **Hardware Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims; executed on Apple Silicon MacBook ARM64, DGX Spark Grace ARM64, and Raspberry Pi 5 ARM64)
- **Open Mathematical Boundaries:** Physical $\beta = 6.0$, the compressed crossover canyon $(1.1205, 17)$ (and operator-norm canyon $(1.0900, 17)$), and the Clay Millennium continuum limit $a \to 0$ remain **explicitly OPEN** and are formally refuted inside both Lean 4 modules.

## 1. Static & 3-Node Bit-Exact `OMSC01` Capsule Audit
- `src/omsci_su3_centered_schur_ir_opnorm.om`: `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=11`, `spill_regs=0`, `reg_over=0`, `param_over6=0`.
- `src/omsci_su3_centered_schur_ir_opnorm_publish.om`: `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=11`, `spill_regs=0`, `reg_over=0`, `param_over6=0`.
- `experiments/ym_overnight_w5_ir_push/src/su3_ir_gap_w5_centered.om`: `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `reg_over=0`, `param_over6=0`; gapless Spark cover log SHA-256 `f74ad47ad66c44c75752db16e27a8b1322a680839b9358eb0a20ab632625fef4`.
- `paper/su3_centered_schur_ir_opnorm.omp` (`672` bytes): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS`, `omh08_x0=0x44c7ce4cae00786d`, `root_digest=0xbc87209ff8bf290d`, 3-node bit-exact SHA-256 `66886e082d6add0028ab70718e73911a612ff7f1ed45b5642446d750f7a486c2` (`MacBook == Spark == Pi 5`), 1-bit tamper fails closed (`rc=61`).

## 2. Dual Lean 4 Formal Verification Audit (`0 sorry`, `0 native_decide`)
- **Mathlib Module #57** (`proofs/yang_su3_mathlib/SU3CenteredSchurOpNormGap.lean`, SHA-256 `d944f10141da57bf98c9626efa28c5852e5f979e49f403fc862fb06020f11ab6`):
  - Verified on DGX Spark via `lake build SU3CenteredSchurOpNormGap` (`8,714` jobs) and `lake env lean -DwarningAsError=true SU3CenteredSchurOpNormGap.lean` (`0` errors, `0` warnings).
  - `18/18` audited theorems (`10` core + `8` `neg_ctrl_*`), `#print axioms: [propext, Classical.choice, Quot.sound]`.
- **Zero-`Classical.choice` Standalone Companion** (`proofs/SU3CenteredSchurOpNormCompanion.lean`, SHA-256 `9dd7c2708d35554d965c13bf11241430a390ebc897cb4d36f06616bb2ad7acb8`):
  - Verified bit-identically on Apple Silicon MacBook (`lean 4.32.2`) and DGX Spark (`lean 4.36.0`) with `-DwarningAsError=true`.
  - `17/17` audited theorems (`9` core + `8` `neg_ctrl_*`), zero `Classical.choice` (`12` pure `[]`, `1` `[propext]`, `4` `[propext, Quot.sound]`).
- **Combined Totals:** `35/35` audited Lean 4 theorems, `16` formal broken-model negative controls refuted (`PASS`), `16` runtime capsule negative controls (`PASS`), `6` capsule tamper/hygiene guards (`PASS`), `0 sorry`, `0 native_decide`.

## 3. Certified Wave 5 IR Records & Sharp Crossing Controls
- **Temporal-Gauge Operator-Norm Mass Gap (ALL `L >= 3`):** `beta in [0, 1.0900]` (`R17 [1.0890, 1.0900]`: `gamma_P = 0.856413`, `r01 <= 0.211750`, `tempG42 = +0.002153 > 0`, `+133.4%` past Mathlib `0.4670`, `+0.0340` past Wave 1 `1.0560`); crossing control `R18 [1.0900, 1.0920]` fails (`tempG42 = -0.005886 < 0`, `NC5` refuted).
- **Unfixed 4-Link Plaquette Knabe (`gamma_P > 5/6`):** `beta in [0, 1.1205]` (`R20 [1.1200, 1.1205]`: `gamma_P = 0.833677 > 5/6`, `+139.9%` past Mathlib `0.4670`); crossing control `R21 [1.1205, 1.1210]` fails (`0.833001 < 5/6`, `NC6` refuted sharp to `0.0005`).
- **Degree-14 2-Link Knabe (`14 * r01 < 1`):** `beta in [0, 0.6690]` (`R15 [0.5600, 0.6690]`: `14 * r01 = 0.9979 < 1`, `+43.25%` past Mathlib `0.4670`); crossing control `R1 [0.5600, 0.6700]` fails (`1.0007 > 1`, `NC7` refuted).
