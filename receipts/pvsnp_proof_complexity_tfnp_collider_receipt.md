---
title: "Verification Receipt — Proof Complexity and Total Search (TFNP / PPAD / PLS / PPA): Sperner Parity, Ben-Sasson-Wigderson Resolution, Cutting Planes, and Sum-of-Squares"
paper_stem: "pvsnp_proof_complexity_tfnp_collider"
lean_version: "4.36.0 (Spark aarch64) + 4.32.2 (MacBook a64macos), standalone zero-Mathlib"
theorem_count: 37
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_sperner_same_endpoints_zero_flips", "neg_ctrl_ppad_cycle_has_no_endpoints", "neg_ctrl_tseitin_even_charge_is_sat", "neg_ctrl_php_equal_pigeons_holes_sat", "neg_ctrl_bsw_zero_width_gap_trivial", "neg_ctrl_non_sos_linear_can_be_negative", "neg_ctrl_pls_constant_potential_never_terminates", "neg_ctrl_tfnp_totality_does_not_force_collapse"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
dmesg_base: 2941
peak_tflops: 988.447
total_tflops_executed: 230.897
---

# Verification Receipt — Proof Complexity and Total Search (`TFNP` / `PPAD` / `PLS` / `PPA`): Sperner Parity, Ben-Sasson–Wigderson Resolution, Cutting Planes, and Sum-of-Squares

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/pvsnp_proof_complexity_tfnp_collider.omp` (`672`-byte capsule, `omh08_x0=0xed040d17d1a4626e`, `root_digest=0xd64c033dd99a2314`, SHA-256 `340b373fbbfce4f13b13307adcd3a5794a240d20647559eae8c2530923528cbe` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64; `omega-inspector verify-capsule --json`: `rc=0, verdict=PASS`; evidence in `experiments/pvsnp_proof_complexity_tfnp_collider/three_node_om2_parity.txt`).
- **Lean 4 Dual-Version Formal Proof:** `proofs/ProofComplexityTfnpLaw.lean` (`37` theorems, `8` formal broken-model `neg_ctrl_*` controls, `0 sorry`, `0 native_decide`, zero warnings on both Lean `4.32.2` MacBook and Lean `4.36.0` Spark, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`; evidence in `experiments/pvsnp_proof_complexity_tfnp_collider/lean_dual_version_receipt.txt`).
- **Open Zero-Wolfram Exact-Algebra Receipt:** `receipts/exact_algebra_pvsnp_proof_complexity_tfnp_collider_checks.md`.

## Three Machine-Checked Pillars & Verification Matrix

| Pillar / Engine | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (`TFNP` / `PPAD` / `PPA` / `PLS` & Sperner)** | Universal 1D Sperner odd-flip parity & panchromatic edge existence (`sperner_1d_parity_law`, `sperner_1d_odd_flips_universal`, `sperner_1d_panchromatic_edge_exists`), `PPA` handshaking pairing, `PPAD` End-of-the-Line balance, `PLS` finite-potential descent termination (`<= V(0)` steps) | Lean `4.36.0` + `4.32.2` (`proofs/ProofComplexityTfnpLaw.lean`) + pure-`OM-2` | **PASS** |
| **Pillar 2 (Resolution, BSW & Tseitin)** | Universal Resolution soundness (`resolution_rule_sound`), Ben-Sasson–Wigderson tree-like width-size exponential lower bound (`bsw_treelike_width_size_lb`), DAG quadratic width exponent, universal odd-charge Tseitin unsatisfiability (`tseitin_odd_charge_unsat_universal`, exhaustive triangle `8/8`) | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pillar 3 (Cutting Planes & Sum-of-Squares)** | Universal $O(n^2)$ Cutting Planes $\mathrm{PHP}_n$ refutation (`cutting_planes_php_contradiction_universal`, concrete `128*129 < 2^32` gap vs. Resolution), universal integer SoS non-negativity (`sos_certificate_nonneg_universal`, `sos_refutes_neg_one`, `sos_explicit_lower_bound_2`), Grigoriev $\lceil n/2\rceil$ degree bound | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Fail-Closed Publisher** | `src/omsci_pvsnp_proof_complexity_tfnp.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `rc=61`/`rc=64`, `verify-capsule` `PASS`) and `src/omsci_pvsnp_proof_complexity_tfnp_publish.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | MacBook `a64macos` + DGX Spark `aarch64` + Pi 5 `hub` `aarch64` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_pvsnp_proof_complexity_tfnp_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls (`pos_f32_hex=0x45800000`, `neg_f32_hex=0xc3800000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`), Stage C `48` SMs / `384` warps / `12,288` threads: **`988.447 TFLOP/s` (`0.988 PFLOP/s`) peak**, `230.897 TFLOPs` executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2941`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `experiments/pvsnp_proof_complexity_tfnp_collider/spark_1pflop_receipt.txt`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Controls
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=988.447`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`, `DMESG_BASE=2941`.
- **Lean 4 Axioms (`proofs/ProofComplexityTfnpLaw.lean`):** `37` theorems, `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Broken-Model Negative Controls (`8/8` refuted as expected in Lean 4):** `neg_ctrl_sperner_same_endpoints_zero_flips`, `neg_ctrl_ppad_cycle_has_no_endpoints`, `neg_ctrl_tseitin_even_charge_is_sat`, `neg_ctrl_php_equal_pigeons_holes_sat`, `neg_ctrl_bsw_zero_width_gap_trivial`, `neg_ctrl_non_sos_linear_can_be_negative`, `neg_ctrl_pls_constant_potential_never_terminates`, `neg_ctrl_tfnp_totality_does_not_force_collapse`.
