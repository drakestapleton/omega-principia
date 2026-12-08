---
audit_metadata:
  paper_stem: su3_balaban_sub18_fp_closure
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
    - neg_ctrl_01_one_clique_fp_fails_above_half
    - neg_ctrl_02_zero_penalty_cancellation_fails_at_s1_or_B_gt_2
    - neg_ctrl_03_d504_two_species_fp_rejects_beta_30
    - neg_ctrl_04_weyl_boundary_irreps_21_and_27_refuted
    - neg_ctrl_05_kotecky_preiss_strictly_weaker_than_one_clique_fp
    - neg_ctrl_06_physical_beta6_outside_all_wave2_uv_closures
    - neg_ctrl_07_wrong_sign_b0_destroys_sub20_uv_closure
    - neg_ctrl_01_one_clique_fp_fails_above_half (Companion)
    - neg_ctrl_02_zero_penalty_fails_at_s1 (Companion)
    - neg_ctrl_03_zero_penalty_fails_at_B_gt_2 (Companion)
    - neg_ctrl_04_d504_two_species_fp_rejects_beta_30 (Companion)
    - neg_ctrl_05_weyl_50_refutes_lt_21 (Companion)
    - neg_ctrl_06_weyl_22_refutes_lt_27 (Companion)
    - neg_ctrl_07_kp_strictly_weaker_than_one_clique_fp (Companion)
    - neg_ctrl_08_physical_beta6_outside_all_wave2_uv_closures (Companion)
---

# Omega Inspector & Audit Receipt: `su3_balaban_sub18_fp_closure`

- **Date:** 2026-12-07
- **Live Zenodo DOI:** `10.5281/zenodo.24964423` (Concept `10.5281/zenodo.24964422`, https://zenodo.org/records/24964423, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **Hardware Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; executed on Apple Silicon MacBook ARM64, DGX Spark Grace ARM64, and Raspberry Pi 5 ARM64)
- **Open Boundaries:** Physical `beta = 6.0`, the narrowed crossover canyon `(1.0560, 18)`, and the Clay Millennium continuum limit `a -> 0` remain **explicitly OPEN**.

## 1. Static `omega-inspector scan --strict` Audits

| Source File | Verdict | `max_regs` | `spill_regs` | `reg_over` | `param_over6` |
|---|---|---:|---:|---:|---:|
| `experiments/ym_overnight_w2_uv_fp/src/su3_uv_floor_fp_12irrep.om` | `CLEAN` (`rc=0`) | `14` | `0` | `0` | `0` |
| `src/omsci_su3_balaban_sub18_fp_closure.om` | `CLEAN` (`rc=0`) | `15` | `0` | `0` | `0` |
| `src/omsci_su3_balaban_sub18_fp_closure_publish.om` | `CLEAN` (`rc=0`) | `11` | `0` | `0` | `0` |

## 2. 3-Node Bit-Exact `OMSC01` Capsule Parity

- **Capsule:** `paper/su3_balaban_sub18_fp_closure.omp` (`672` bytes)
- **SHA-256 (MacBook ARM64 == DGX Spark ARM64 == Raspberry Pi 5 ARM64):** `00ea22ba930e520eb0ab12bd46492c53aa656217f139814119a7d62643d92d92`
- **`omh08_x0`:** `0x17061d7ed4a7bea2`
- **`root_digest`:** `0x9f8b7d60a38c3487`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`; 1-bit tamper at byte 64: `rc=61 FAIL` (`ERR_TAMPER`).

## 3. Dual-Node Zero-Float UV Certifier Parity

- **Source:** `experiments/ym_overnight_w2_uv_fp/src/su3_uv_floor_fp_12irrep.om` (zero floats, `SCALE = 10^12`)
- **Bit-Exact SHA-256 (MacBook == Spark):** `fa3a34865fe8248caf3a28086066634b1e3ab596b9cd887a178ba2ac4b8727b0`
- **Certified Floors:**
  - `1`-Clique FP Axial (`delta = 5/4`): `beta_k >= 18` (`L >= 8, inf`, `5.17x` below Mathlib `93`), `beta_k >= 19` (`L = 4`), `beta_k >= 25` (`L = 2` ALL-`M`).
  - Zero-Penalty Block-Clique Mayer FP (`D_bdry = 504`, `|supp| >= 2`): `beta_k >= 41` ALL-`M` (`58.5x` below Mathlib `2,400`).
  - `2`-Species `[Face, Corner]` FP (`D_bdry = 504`): `beta_k >= 33` ALL-`M` (`72.7x` below Mathlib `2,400`).
  - `ALL_WAVE4_UV_GATES_PASS=1` (all `6/6` negative controls pass, rejecting `beta = 6, 12, 16`).

## 4. Dual Lean 4 Formal Verification Audit (`0 sorry`, `0 native_decide`)

- **Mathlib Module #54:** `proofs/yang_su3_mathlib/SU3BalabanSub20FPClosure.lean` (`SHA-256: 31a84b9784fc8d05ea2951acba217ec44085b73e457a5d9bad4cf518707b0e21`)
  - Verified on DGX Spark via `lake build SU3BalabanSub20FPClosure` and `lake env lean -DwarningAsError=true SU3BalabanSub20FPClosure.lean` (`0` errors, `0` warnings).
  - `17/17` audited theorems (`10` positive + `7` `neg_ctrl_*`).
  - `#print axioms: [propext, Classical.choice, Quot.sound]` (`neg_ctrl_04_weyl_boundary_irreps_21_and_27_refuted` depends on no axioms `[]`).
- **Standalone Companion:** `proofs/SU3BalabanSub20FPCompanion.lean` (`SHA-256: 6a917abf005c6d5025a09bb4fa2c543c889428dbf28d3ce437852ae19abb1d4b`)
  - Verified with `-DwarningAsError=true` bit-identically on MacBook and DGX Spark (`14/14` theorems: `6` positive + `8` `neg_ctrl_*`, zero `Classical.choice`: `12` `[]` zero axioms + `2` `[propext, Quot.sound]`).
- **Combined Totals:** `31/31` audited Lean 4 theorems, `15` formal broken-model `neg_ctrl_*` controls, `16` runtime negative controls, `6` capsule guards, `0 sorry`, `0 native_decide`.
