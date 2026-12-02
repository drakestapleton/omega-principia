---
title: "Verification Receipt — The Complexity-Barrier Triad: Baker-Gill-Solovay Relativization, Aaronson-Wigderson Algebrization, and MCSP / Natural-Proofs Meta-Complexity"
paper_stem: "pvsnp_algebrization_mcsp_barriers_collider"
lean_version: "4.36.0 (Spark aarch64) + 4.32.2 (MacBook a64macos), standalone zero-Mathlib"
theorem_count: 34
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_bgs_fails_if_q_ge_2n", "neg_ctrl_schwartz_zippel_fails_at_d_eq_q", "neg_ctrl_relativizing_proof_cannot_separate_P_NP", "neg_ctrl_algebrizing_proof_cannot_separate_P_NP", "neg_ctrl_shannon_fails_at_full_count", "neg_ctrl_mle_wrong_sign_fails_boolean_cube", "neg_ctrl_sumcheck_fails_small_field", "neg_ctrl_mcsp_empty_hard_set_not_large"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
dmesg_base: 2936
peak_tflops: 974.290
total_tflops_executed: 230.897
---

# Verification Receipt — The Complexity-Barrier Triad: Baker–Gill–Solovay Relativization, Aaronson–Wigderson Algebrization, and MCSP / Natural-Proofs Meta-Complexity

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/pvsnp_algebrization_mcsp_barriers_collider.omp` (`672`-byte capsule, `omh08_x0=0x893ce80c6bc8956f`, `root_digest=0x9245801638bc0216`, SHA-256 `82796def3118fd7d107738176c274f6948a9f5f62694f3a64520c558ba76c556` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64; `omega-inspector verify-capsule --json`: `rc=0, verdict=PASS`; evidence in `experiments/pvsnp_algebrization_mcsp_barriers_collider/three_node_om2_parity.txt`).
- **Lean 4 Dual-Version Formal Proof:** `proofs/AlgebrizationMcspBarriersLaw.lean` (`34` theorems, `8` formal broken-model `neg_ctrl_*` controls, `0 sorry`, `0 native_decide`, zero warnings on both Lean `4.32.2` MacBook and Lean `4.36.0` Spark, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`; evidence in `experiments/pvsnp_algebrization_mcsp_barriers_collider/lean_dual_version_receipt.txt`).
- **Open Zero-Wolfram Exact-Algebra Receipt:** `receipts/exact_algebra_pvsnp_algebrization_mcsp_barriers_collider_checks.md`.

## Three Machine-Checked Pillars & Verification Matrix

| Pillar / Engine | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (Baker–Gill–Solovay Relativization)** | Universal finite query-counting diagonalization (`bgs_unqueried_string_exists`), two-oracle relativization barrier (`bgs_relativization_barrier`, `bgs_concrete_two_oracle_separation`), polynomial-vs-exponential query thresholds | Lean `4.36.0` + `4.32.2` (`proofs/AlgebrizationMcspBarriersLaw.lean`) + pure-`OM-2` | **PASS** |
| **Pillar 2 (Aaronson–Wigderson Algebrization & MLE)** | Universal integer Schwartz–Zippel non-vanishing (`schwartz_zippel_integer_bound`, `schwartz_zippel_nonzero_count_lb`), sum-check soundness, exact Boolean-cube MLE agreement (`mle2_agrees_on_boolean_cube`, `mle3_agrees_on_all_8_corners`, `mle2_constant_invariant`), AW algebrization barrier (`aw_algebrization_barrier`) | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pillar 3 (MCSP, Shannon Counting & Natural Proofs)** | Universal Shannon hard-function existence and majority-hardness largeness (`shannon_counting_hard_functions_exist`, `shannon_majority_hard_largeness`), polynomial MCSP witness bound (`mcsp_witness_poly_in_N`), Kabanets–Cai natural-proofs link (`mcsp_in_P_implies_natural_proof`) | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Fail-Closed Publisher** | `src/omsci_pvsnp_algebrization_mcsp.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `rc=61`/`rc=64`, `verify-capsule` `PASS`) and `src/omsci_pvsnp_algebrization_mcsp_publish.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | MacBook `a64macos` + DGX Spark `aarch64` + Pi 5 `hub` `aarch64` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_pvsnp_algebrization_mcsp_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls (`pos_f32_hex=0x43800000`, `neg_f32_hex=0xc5800000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`), Stage C `48` SMs / `384` warps / `12,288` threads: **`974.290 TFLOP/s` sustained peak** (8,192 iters; median `950.356 TFLOP/s`), `230.897 TFLOPs` executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2936`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `experiments/pvsnp_algebrization_mcsp_barriers_collider/spark_1pflop_receipt.txt`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Controls
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=974.290` (sustained 8,192-iter peak), `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`, `DMESG_BASE=2936`.
- **Lean 4 Axioms (`proofs/AlgebrizationMcspBarriersLaw.lean`):** `34` theorems, `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Broken-Model Negative Controls (`8/8` refuted as expected in Lean 4):** `neg_ctrl_bgs_fails_if_q_ge_2n`, `neg_ctrl_schwartz_zippel_fails_at_d_eq_q`, `neg_ctrl_relativizing_proof_cannot_separate_P_NP`, `neg_ctrl_algebrizing_proof_cannot_separate_P_NP`, `neg_ctrl_shannon_fails_at_full_count`, `neg_ctrl_mle_wrong_sign_fails_boolean_cube`, `neg_ctrl_sumcheck_fails_small_field`, `neg_ctrl_mcsp_empty_hard_set_not_large`.
