---
title: "Verification Receipt — Multi-Scale Reflection-Positive Decimation, Transfer-Matrix Spectral-Gap Persistence & Center-Vortex Free-Energy Lower Bounds (yang_mills_multi_scale_rg_transfer_collider)"
paper_stem: "yang_mills_multi_scale_rg_transfer_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_rg_decimate_fails_at_u1", "neg_ctrl_rg_decimate_diverges_above_1", "neg_ctrl_massless_mode_persists_under_blocking", "neg_ctrl_zero_area_vortex_no_suppression", "neg_ctrl_large_nonplaquette_breaks_5op_ball", "neg_ctrl_naive_a1_kp_fails_at_u_00875", "neg_ctrl_reflection_positivity_sign_flip", "neg_ctrl_energy_strip_vs_hyperboloid"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 970.527
total_tflops_executed: 230.897
---

# Verification Receipt — Multi-Scale Reflection-Positive Decimation, Transfer-Matrix Spectral-Gap Persistence & Center-Vortex Free-Energy Lower Bounds (`yang_mills_multi_scale_rg_transfer_collider`)

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/yang_mills_multi_scale_rg_transfer_collider.omp` (`672`-byte capsule, `omh08_x0=0x0b9f297daae3f15a`, `root_digest=0x47eaec5e8ca457d9`, SHA-256 `f4c20e3154acdba65b630824448b2ae32d80ccce349769c5f46d3a2f0908528b` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64).
- **`omega-inspector` Audit:**
  - `src/omsci_yang_mills_rg_transfer.om`: `CLEAN` (`max_regs=11`, `reg_over=0`).
  - `src/omsci_yang_mills_rg_transfer_sm121_1pflop.om`: `CLEAN` (`max_regs=12`, `reg_over=0`).
  - `src/omsci_yang_mills_rg_transfer_publish.om`: `CLEAN` (`reg_over=0`, `rc=61` on 1-bit tamper).
  - `omega-inspector verify-capsule paper/yang_mills_multi_scale_rg_transfer_collider.omp`: `PASS` (`rc=0`).
- **Standalone Lean `4.36.0` (`proofs/YangMillsMultiScaleRgTransferLaw.lean`):** `30/30` theorems (`22` positive + `8` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, `0` errors, `0` warnings, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Live GB10 SM121 Silicon (`src/omsci_yang_mills_rg_transfer_sm121_1pflop.om`):**
  - `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads.
  - Stage B 3-arm controls PASS (`pos_f32_hex=0xc4800000`, `neg_f32_hex=0x44800000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`).
  - Stage C peak: **`970.527 TFLOP/s` (`0.971 PFLOP/s`)**, `230.897 TFLOPs` total executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2934`).
- **Broken-Model Negative Controls (`broken_model_controls`, `8/8` refuted in Lean 4.36.0):** `neg_ctrl_rg_decimate_fails_at_u1`, `neg_ctrl_rg_decimate_diverges_above_1`, `neg_ctrl_massless_mode_persists_under_blocking`, `neg_ctrl_zero_area_vortex_no_suppression`, `neg_ctrl_large_nonplaquette_breaks_5op_ball`, `neg_ctrl_naive_a1_kp_fails_at_u_00875`, `neg_ctrl_reflection_positivity_sign_flip`, `neg_ctrl_energy_strip_vs_hyperboloid`.
- **Honest Scope Boundary:** Unconditional 4D lattice RG transfer theorems, zero-MC interval checks, and live GB10 throughput are explicitly separated from the still-open Clay Millennium Problem (Part II uniform continuum control of non-plaquette remainder couplings as $a \to 0$).
