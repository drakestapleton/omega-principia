---
title: "Verification Receipt — Monotone Circuit Lower Bounds, Razborov-Alon-Boppana Sunflower Approximation, Monotone Karchmer-Wigderson Duality, and the Tardos / Lovasz-Theta Gap Barrier"
paper_stem: "monotone_kw_razborov_tardos_collider"
lean_version: "4.36.0 (Spark aarch64) + 4.32.2 (MacBook a64macos), standalone zero-Mathlib"
theorem_count: 37
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_parity_not_monotone", "neg_ctrl_monotone_kw_fails_dominated_pair", "neg_ctrl_sunflower_fails_at_p1", "neg_ctrl_k_coloring_allows_k_clique", "neg_ctrl_monotone_lb_does_not_imply_not_in_P", "neg_ctrl_not_gate_breaks_monotonicity", "neg_ctrl_star_k13_has_no_perfect_matching", "neg_ctrl_tardos_sandwich_forbids_omega_gt_chi"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
dmesg_base: 2934
peak_tflops: 986.215
total_tflops_executed: 230.897
---

# Verification Receipt — Monotone Circuit Lower Bounds, Razborov–Alon–Boppana Sunflower Approximation, Monotone Karchmer–Wigderson Duality, and the Tardos / Lovász-Theta Gap Barrier

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/monotone_kw_razborov_tardos_collider.omp` (`672`-byte capsule, `omh08_x0=0xaba723a51c47e4cf`, `root_digest=0xa912bb3b134cc349`, SHA-256 `0621450dbb76f26449b60d56829224666950b354ae04db85b9e9be230d5886b5` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64; `omega-inspector verify-capsule --json`: `rc=0, verdict=PASS`; evidence in `experiments/monotone_kw_razborov_tardos_collider/three_node_om2_parity.txt`).
- **Lean 4 Dual-Version Formal Proof:** `proofs/MonotoneKwRazborovTardosLaw.lean` (`37` theorems, `8` formal broken-model `neg_ctrl_*` controls, `0 sorry`, `0 native_decide`, zero warnings on both Lean `4.32.2` MacBook and Lean `4.36.0` Spark, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`; evidence in `experiments/monotone_kw_razborov_tardos_collider/lean_dual_version_receipt.txt`).
- **Open Zero-Wolfram Exact-Algebra Receipt:** `receipts/exact_algebra_monotone_kw_razborov_tardos_collider_checks.md`.

## Three Machine-Checked Pillars & Verification Matrix

| Pillar / Engine | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (Erdős–Rado & Razborov–Alon–Boppana)** | Universal Erdős–Rado recurrence (`erdosRado_succ`), positivity, monotonicity; universal RAB gate-by-gate approximation size inversion (`rab_approximation_size_lb`, `rab_circuit_refutation`); universal $k$-clique vs. $(k-1)$-coloring pigeonhole disjointness (`clique_disjoint_from_coloring_pigeonhole`) | Lean `4.36.0` + `4.32.2` (`proofs/MonotoneKwRazborovTardosLaw.lean`) + pure-`OM-2` | **PASS** |
| **Pillar 2 (Universal Monotone KW Duality)** | Universal monotonicity of negation-free formulas (`monotone_formula_is_monotone`); both directions of universal monotone Karchmer–Wigderson communication-depth duality (`monotone_kw_formula_to_protocol`, `monotone_kw_protocol_to_formula`); exact depth-3 $\mathrm{MAJ}_3$ witness | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pillar 3 (CLIQUE vs. MATCHING & Tardos Barrier)** | Integer-scaled Lovász-theta sandwich (`lovasz_sandwich_omega_le_chi`, $C_5$ witness `2000 <= 2236 <= 3000`); $K_{2,2}$ vs. $K_{1,3}$ matching witnesses; universal $m^3 < 2^m$ ($\forall m \ge 10$); formal Tardos barrier (`tardos_gap_coexistence`, `neg_ctrl_monotone_lb_does_not_imply_not_in_P`) | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Fail-Closed Publisher** | `src/omsci_monotone_kw_razborov_tardos.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `rc=61`/`rc=64`, `verify-capsule` `PASS`) and `src/omsci_monotone_kw_razborov_tardos_publish.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | MacBook `a64macos` + DGX Spark `aarch64` + Pi 5 `hub` `aarch64` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_monotone_kw_razborov_tardos_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls (`pos_f32_hex=0x45800000`, `neg_f32_hex=0xc3800000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`), Stage C `48` SMs / `384` warps / `12,288` threads: **`986.215 TFLOP/s` (`0.986 PFLOP/s`) peak**, `230.897 TFLOPs` executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2934`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `experiments/monotone_kw_razborov_tardos_collider/spark_1pflop_receipt.txt`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Controls
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=986.215`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`, `DMESG_BASE=2934`.
- **Lean 4 Axioms (`proofs/MonotoneKwRazborovTardosLaw.lean`):** `37` theorems, `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Broken-Model Negative Controls (`8/8` refuted as expected in Lean 4):** `neg_ctrl_parity_not_monotone`, `neg_ctrl_monotone_kw_fails_dominated_pair`, `neg_ctrl_sunflower_fails_at_p1`, `neg_ctrl_k_coloring_allows_k_clique`, `neg_ctrl_monotone_lb_does_not_imply_not_in_P`, `neg_ctrl_not_gate_breaks_monotonicity`, `neg_ctrl_star_k13_has_no_perfect_matching`, `neg_ctrl_tardos_sandwich_forbids_omega_gt_chi`.
