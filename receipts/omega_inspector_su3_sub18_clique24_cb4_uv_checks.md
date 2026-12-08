---
audit_metadata:
  paper_stem: su3_sub18_clique24_cb4_uv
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
    - neg_ctrl_01_disjoint_clique24_strictly_beats_naive_at_beta30
    - neg_ctrl_02_disjoint_clique24_rejects_beta28
    - neg_ctrl_03_kp_fails_at_beta17_while_one_clique_fp_passes
    - neg_ctrl_04_beta16_rejected_even_under_one_clique_fp
    - neg_ctrl_05_dropping_d4_symmetry_breaks_three_eighths_bound
    - neg_ctrl_06_physical_beta6_outside_all_wave6_uv_closures
    - neg_ctrl_07_wrong_sign_b0_destroys_sub18_uv_flow
    - neg_ctrl_08_fixed_spacing_canyon_remains_open
    - neg_ctrl_01_disjoint_clique24_beats_naive_at_beta30 (Companion)
    - neg_ctrl_02_disjoint_clique24_rejects_beta28 (Companion)
    - neg_ctrl_03_kp_fails_at_beta17 (Companion)
    - neg_ctrl_04_beta16_rejected_under_one_clique_fp (Companion)
    - neg_ctrl_05_dropping_d4_symmetry_breaks_bound (Companion)
    - neg_ctrl_06_physical_beta6_outside_wave6 (Companion)
    - neg_ctrl_07_cb3_step3_wrong_coeff_refuted (Companion)
    - neg_ctrl_08_fixed_spacing_canyon_remains_open (Companion)
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_sub18_clique24_cb4_uv` (Mathlib Module #56)

- **Date:** 2026-12-08
- **Live Zenodo DOI:** `10.5281/zenodo.24968327` (Concept `10.5281/zenodo.24968326`, https://zenodo.org/records/24968327, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)

## 1. Execution Scope & Hardware Disclosure
- **Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, zero GPU claims).
- **Nodes Verified (3-Node Bit-Exact Parity):**
  - Apple Silicon MacBook ARM64 (`a64macos`, `omc` + `lean 4.32.2` + `omega-inspector`)
  - DGX Spark Grace ARM64 (`aarch64`, `omc` + `lean 4.32.0` Mathlib + `lean 4.36.0`)
  - Raspberry Pi 5 `hub` ARM64 (`aarch64`, `omc`)
- **Open Mathematical Boundaries (No Overclaiming):** Physical $\beta = 6.0$, the remaining fixed-spacing crossover canyon $(1.1170, 17)$ (and published Wave 1 operator-norm canyon $(1.0560, 17)$), and the Clay Millennium continuum limit $a \to 0$ remain **explicitly OPEN** and are formally refuted inside both Lean 4 modules.

## 2. Static & Capsule Verification (`omega-inspector` + 3-Node Bit-Exact `.omp`)
- `src/omsci_su3_sub18_clique24_cb4_uv.om`: `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=13`, `spill_regs=0`, `reg_over=0`, `param_over6=0`.
- `src/omsci_su3_sub18_clique24_cb4_uv_publish.om`: `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `spill_regs=0`, `reg_over=0`.
- `experiments/ym_overnight_w6_uv_sub16/src/su3_uv_floor_w6_cliquefp.om`: `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, dual-node zero-float bit-exact output SHA-256 `f96bb77a95de6d121e9097d0f4bec0cd1821fd5e3383eab6afba198628bf3429` (`MacBook == Spark`, `ALL_WAVE6_UV_GATES_PASS=1`).
- `paper/su3_sub18_clique24_cb4_uv.omp` (672 bytes): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS`, `omh08_x0=0x6b8adf7e21be4a4a`, `root_digest=0xd2de39ed22123778`, 3-node SHA-256 `c72d64d20ff5484d1f18cdb6c74274c618551f28f025dead219a5d78ef92b0f1` (`MacBook == Spark == Pi 5`), 1-bit tamper test fails closed (`rc=61`).

## 3. Dual Lean 4 Verification (`0 sorry`, `0 native_decide`, Standard Axioms Only)
- **Mathlib Module #56** (`proofs/yang_su3_mathlib/SU3Sub18Clique24CB4UVClosure.lean`, SHA-256 `d498cfc1c1cf121a20fa1f3de3c93c3c06b63065f09a4451decb0fd80986c6e5`):
  - Verified on DGX Spark via `lake build SU3Sub18Clique24CB4UVClosure` (`8713 jobs`) and `lake env lean -DwarningAsError=true SU3Sub18Clique24CB4UVClosure.lean` (`0` errors, `0` warnings).
  - `19/19` audited theorems (`11` core theorems + `8` `neg_ctrl_*`): `0 sorry`, `0 native_decide`.
  - `#print axioms: [propext, Classical.choice, Quot.sound]` across all 19 theorems (standard core axioms only).
- **Zero-`Classical.choice` Standalone Companion** (`proofs/SU3Sub18Clique24CB4Companion.lean`, SHA-256 `8d8b266e7ec927eda8ea343eac584c5189c38fe92dc87aea805230a31f37b621`):
  - Verified bit-identically on Apple Silicon MacBook (`lean 4.32.2`) and DGX Spark (`lean 4.36.0`).
  - `17/17` audited theorems (`9` core theorems + `8` `neg_ctrl_*`): `0 sorry`, `0 native_decide`, zero `Classical.choice` (`16/17` depend on `[]`, `thm_08_cb3_step3_star_identity` depends on `[propext, Quot.sound]`).

- **Combined Totals:** `36/36` audited Lean 4 theorems, `16` formal broken-model negative controls refuted (`PASS`), `7` zero-float `OM-2` negative controls (`PASS`), `16` runtime capsule negative controls (`PASS`), `0 sorry`, `0 native_decide`.

## 4. Broken-Model Negative Controls (`16` Lean + `7` Zero-Float `OM-2` + `16` Runtime Capsule NCs)

| Control ID | Broken-Model / Adversarial Claim Tested | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_disjoint_clique24_strictly_beats_naive_at_beta30` | Naive 2-species FP at $\beta = 30$ fails while Disjoint 2/4-Clique FP closes strictly | Mathlib Module `#56` + Companion | `REFUTED` (rejected broken model: naive FP fails at $\beta = 30$) |
| `neg_ctrl_02_disjoint_clique24_rejects_beta28` | Disjoint 2/4-Clique FP claimed at $\beta = 28$ | Mathlib Module `#56` + Companion | `REFUTED` (rejected broken model: $\beta = 28$ violates face fixed point) |
| `neg_ctrl_03_kp_fails_at_beta17_while_one_clique_fp_passes` | Old Kotecký–Preiss ($1/e$) claimed sufficient at $\beta = 17$ | Mathlib Module `#56` + Companion | `REFUTED` (rejected broken model: $0.4789 > 1/e$, proving 1-Clique FP is necessary) |
| `neg_ctrl_04_beta16_rejected_even_under_one_clique_fp` | Sub-17 ($\beta = 16$) claimed closed under 1-Clique FP | Mathlib Module `#56` + Companion | `REFUTED` (rejected broken model: $1.0408 > 1/2$) |
| `neg_ctrl_05_dropping_d4_symmetry_breaks_three_eighths_bound` | Dropping $D_4$ 4-fold symmetry while claiming $3/8$ induced edge conservation | Mathlib Module `#56` + Companion | `REFUTED` (rejected broken model: 2-neighbor star yields $1/4 < 3/8$) |
| `neg_ctrl_06_physical_beta6_outside_all_wave6_uv_closures` | Physical crossover coupling $\beta = 6.0$ claimed inside UV closure | Mathlib Module `#56` + Companion | `REFUTED` (rejected broken model: $\epsilon_{3\mathrm{ch}}(6) > 1/2$, $\epsilon_{504}(6) > 1/40$) |
| `neg_ctrl_07_wrong_sign_b0_destroys_sub18_uv_flow` | Wrong-sign $b_0$ claimed to preserve Sub-18 RG flow | Mathlib Module `#56` | `REFUTED` (rejected broken model: anti-AF flow breaks RG descent) |
| `neg_ctrl_08_fixed_spacing_canyon_remains_open` | Fixed-spacing canyon $(1.121, 17)$ claimed closed | Mathlib Module `#56` + Companion | `REFUTED` (rejected broken model: $17/1.121 > 15 > 1$, $\beta = 6.0$ strictly inside canyon) |
