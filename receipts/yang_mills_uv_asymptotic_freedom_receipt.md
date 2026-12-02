---
title: "Verification Receipt — 4D SU(N) Perturbative Asymptotic Freedom, Caswell-Banks-Zaks Thresholds, Balaban Large-Field Suppression & Two-Loop UV Bounds (yang_mills_uv_asymptotic_freedom_collider)"
paper_stem: "yang_mills_uv_asymptotic_freedom_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_su2_nf11_loses_asymptotic_freedom", "neg_ctrl_su3_nf17_loses_asymptotic_freedom", "neg_ctrl_su3_nf8_outside_banks_zaks", "neg_ctrl_abelian_u1_no_asymptotic_freedom", "neg_ctrl_balaban_zero_coupling_no_suppression", "neg_ctrl_star_cell_fails_at_beta2", "neg_ctrl_broken_ward_identity_unbalanced_source", "neg_ctrl_uv_energy_strip_vs_hyperboloid"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 975.334
total_tflops_executed: 230.897
---

# Verification Receipt — 4D $SU(N)$ Perturbative Asymptotic Freedom, Caswell–Banks–Zaks Thresholds, Balaban Large-Field Suppression & Two-Loop UV Bounds (`yang_mills_uv_asymptotic_freedom_collider`)

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/yang_mills_uv_asymptotic_freedom_collider.omp` (`672`-byte capsule, `omh08_x0=0x2b0b792ed3b40dc9`, `root_digest=0xa447e22cfd9dac44`, SHA-256 `92720f7e31a75dd33d5cb15e223d9da9d470a91bd85fcef0ef6432a40b520426` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64).
- **`omega-inspector` Audit:**
  - `src/omsci_yang_mills_uv_af.om`: `CLEAN` (`max_regs=11`, `reg_over=0`).
  - `src/omsci_yang_mills_uv_af_sm121_1pflop.om`: `CLEAN` (`max_regs=12`, `reg_over=0`).
  - `src/omsci_yang_mills_uv_af_publish.om`: `CLEAN` (`reg_over=0`, `rc=61` on 1-bit tamper).
  - `omega-inspector verify-capsule paper/yang_mills_uv_asymptotic_freedom_collider.omp`: `PASS` (`rc=0`).
- **Standalone Lean `4.36.0` (`proofs/YangMillsUvAsymptoticFreedomLaw.lean`):** `30/30` theorems (`22` positive + `8` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, `0` errors, `0` warnings, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Live GB10 SM121 Silicon (`src/omsci_yang_mills_uv_af_sm121_1pflop.om`):**
  - `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads.
  - Stage B 3-arm controls PASS (`pos_f32_hex=0x44000000`, `neg_f32_hex=0xc6000000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`).
  - Stage C peak: **`975.334 TFLOP/s` (`0.975 PFLOP/s`)**, `230.897 TFLOPs` total executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2936`).
- **Broken-Model Negative Controls (`broken_model_controls`, `8/8` refuted in Lean 4.36.0):** `neg_ctrl_su2_nf11_loses_asymptotic_freedom`, `neg_ctrl_su3_nf17_loses_asymptotic_freedom`, `neg_ctrl_su3_nf8_outside_banks_zaks`, `neg_ctrl_abelian_u1_no_asymptotic_freedom`, `neg_ctrl_balaban_zero_coupling_no_suppression`, `neg_ctrl_star_cell_fails_at_beta2`, `neg_ctrl_broken_ward_identity_unbalanced_source`, `neg_ctrl_uv_energy_strip_vs_hyperboloid`.
- **Honest Scope Boundary:** Unconditional perturbative/lattice UV theorems, zero-MC verifications, and live GB10 throughput are explicitly separated from the still-open Clay Millennium Problem (Part II bridging the remaining finite crossover canyon uniformly as $a \to 0$).
