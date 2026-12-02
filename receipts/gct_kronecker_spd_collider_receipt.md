---
title: "Verification Receipt — Geometric Complexity Theory Kronecker/Plethysm Obstructions, Shifted Partial Derivative Certificates, and Mignon-Ressayre / Grenet Determinantal Bounds"
paper_stem: "gct_kronecker_spd_collider"
lean_version: "4.36.0 (Spark aarch64) + 4.32.2 (MacBook a64macos), standalone zero-Mathlib"
theorem_count: 39
sorry_count: 0
native_decide_count: 0
axioms: [propext, Quot.sound]
broken_model_controls: ["neg_ctrl_unshifted_pd_fails_to_separate_det_perm", "neg_ctrl_occurrence_obstruction_fails_when_kron_pos", "neg_ctrl_rank1_product_spd_too_small", "neg_ctrl_det2_perm2_gl_equivalent", "neg_ctrl_char2_det_equals_perm", "neg_ctrl_wrong_kron_triple_vanishes", "neg_ctrl_mignon_ressayre_fails_at_n3_m4"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
dmesg_base: 2939
peak_tflops: 977.698
total_tflops_executed: 230.897
---

# Verification Receipt — Geometric Complexity Theory Kronecker/Plethysm Obstructions, Shifted Partial Derivative Certificates, and Mignon–Ressayre / Grenet Determinantal Bounds

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/gct_kronecker_spd_collider.omp` (`672`-byte capsule, `omh08_x0=0x0b08da38cab9471f`, `root_digest=0x5996993f652aa5b8`, SHA-256 `1ab7e6b7209a68fe02943eabeedc20e7b1eca82ff246e20d0f1ca08cec787eeb` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64; `omega-inspector verify-capsule --json`: `rc=0, verdict=PASS`; evidence in `experiments/gct_kronecker_spd_collider/three_node_om2_parity.txt`).
- **Lean 4 Dual-Version Formal Proof:** `proofs/GctKroneckerSpdLaw.lean` (`39` theorems, `7` formal broken-model `neg_ctrl_*` controls, `0 sorry`, `0 native_decide`, zero warnings on both Lean `4.32.2` MacBook and Lean `4.36.0` Spark, strictly standard core axioms `[propext, Quot.sound]`; evidence in `experiments/gct_kronecker_spd_collider/lean_dual_version_receipt.txt`).
- **Open Zero-Wolfram Exact-Algebra Receipt:** `receipts/exact_algebra_gct_kronecker_spd_collider_checks.md`.

## Three Machine-Checked Pillars & Verification Matrix

| Pillar / Engine | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (GCT Kronecker/Plethysm & BIP Barrier Laws)** | Exact $S_3$ (`27` triples, sum `11`) and $S_4$ (`125` triples, sum `43`) character orthogonality, divisibility, symmetry, conjugate invariance; exact $S_4$ rectangular Kronecker vs. plethysm separation (`gct_s4_rect_kronecker_vs_plethysm`); universal multiplicity-vs-occurrence domination (`multiplicity_strictly_stronger_than_occurrence`) and semigroup ray positivity (`gct_semigroup_ray_positivity`) | Lean `4.36.0` + `4.32.2` (`proofs/GctKroneckerSpdLaw.lean`) + pure-`OM-2` (`src/omsci_gct_kronecker_spd.om`) | **PASS** |
| **Pillar 2 (Universal SPD Certificates & Unshifted PD Barrier)** | Universal $\Sigma\Pi\Sigma\Pi$ SPD lower-bound inversion (`spd_universal_size_lower_bound`), circuit refutation (`spd_circuit_refutation`), $n=2$ full quadratic span `10 > 8` (`spd_n2_det_perm_beats_single_product`), and unshifted PD barrier (`neg_ctrl_unshifted_pd_fails_to_separate_det_perm`) | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pillar 3 (Universal Mignon–Ressayre & Grenet Bounds)** | Universal Hessian-rank bound $n^2 \le 2m$ (`mignon_ressayre_universal_lb`), strict separation $2n < n^2$ for all $n \ge 3$ (`mignon_ressayre_strict_separation_all_n_ge_3`), universal consistency $n^2 \le 2(2^n - 1)$ with Grenet (`mr_le_grenet_universal`), plus $n=2$ GL-equivalence and char-2 collapse controls | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Fail-Closed Publisher** | `src/omsci_gct_kronecker_spd.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `rc=61`/`rc=64` controls, `verify-capsule` `PASS`) and `src/omsci_gct_kronecker_spd_publish.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, 1-bit tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | MacBook `a64macos` + DGX Spark `aarch64` + Pi 5 `hub` `aarch64` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_gct_kronecker_spd_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls (`pos_f32_hex=0x45800000`, `neg_f32_hex=0xc5800000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`), Stage C `48` SMs / `384` warps / `12,288` threads: **`977.698 TFLOP/s` (`0.977 PFLOP/s`) peak**, `230.897 TFLOPs` executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2939`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `experiments/gct_kronecker_spd_collider/spark_1pflop_receipt.txt`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Controls
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=977.698`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`, `DMESG_BASE=2939`.
- **Lean 4 Axioms (`proofs/GctKroneckerSpdLaw.lean`):** `39` theorems, `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Quot.sound]` (subset of `[propext, Classical.choice, Quot.sound]`).
- **Broken-Model Negative Controls (`7/7` refuted as expected in Lean 4):** `neg_ctrl_unshifted_pd_fails_to_separate_det_perm`, `neg_ctrl_occurrence_obstruction_fails_when_kron_pos`, `neg_ctrl_rank1_product_spd_too_small`, `neg_ctrl_det2_perm2_gl_equivalent`, `neg_ctrl_char2_det_equals_perm`, `neg_ctrl_wrong_kron_triple_vanishes`, `neg_ctrl_mignon_ressayre_fails_at_n3_m4`.
