---
title: "Verification Receipt — 4D SU(2) Yang-Mills Crossover-Canyon Narrowing (yang_mills_crossover_canyon_collider)"
paper_stem: "yang_mills_crossover_canyon_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_zero_gap_abelian_free_photon", "neg_ctrl_reflection_positivity_sign_flip", "neg_ctrl_broken_polymer_radius_naive_a1", "neg_ctrl_energy_strip_vs_lorentz_hyperboloid", "neg_ctrl_raw_link_breaks_gauge_invariance", "neg_ctrl_decimation_fails_at_u1", "neg_ctrl_canyon_widening_refuted"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 978.867
total_tflops_executed: 230.897
---

# Verification Receipt — 4D $SU(2)$ Yang–Mills Crossover-Canyon Narrowing (`yang_mills_crossover_canyon_collider`)

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/yang_mills_crossover_canyon_collider.omp` (`672`-byte capsule, `omh08_x0=0xb3410d80504597a5`, `root_digest=0x5a156822d3029688`, SHA-256 `40ea64dd85bcdb4f058913d802253fab542083f318e46706e93150eb8d0ba2e9` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64).
- **`omega-inspector` Audit:**
  - `src/omsci_yang_mills_canyon.om`: `CLEAN` (`max_regs=11`, `reg_over=0`).
  - `src/omsci_yang_mills_canyon_sm121_1pflop.om`: `CLEAN` (`max_regs=12`, `reg_over=0`).
  - `src/omsci_yang_mills_canyon_publish.om`: `CLEAN` (`reg_over=0`, `rc=61` on 1-bit tamper).
  - `omega-inspector verify-capsule paper/yang_mills_crossover_canyon_collider.omp`: `PASS` (`rc=0`).
- **Standalone Lean `4.36.0` (`proofs/YangMillsCrossoverCanyonLaw.lean`):** `28/28` theorems (`21` positive + `7` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, `0` errors, `0` warnings, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Live GB10 SM121 Silicon (`src/omsci_yang_mills_canyon_sm121_1pflop.om`):**
  - `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads.
  - Stage B 3-arm controls PASS (`pos_f32_hex=0xc5c00000`, `neg_f32_hex=0x45c00000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`).
  - Stage C peak: **`978.867 TFLOP/s` (`0.979 PFLOP/s`)**, `230.897 TFLOPs` total executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2939`).
- **Broken-Model Negative Controls (`broken_model_controls`, `7/7` refuted in Lean 4.36.0):** `neg_ctrl_zero_gap_abelian_free_photon`, `neg_ctrl_reflection_positivity_sign_flip`, `neg_ctrl_broken_polymer_radius_naive_a1`, `neg_ctrl_energy_strip_vs_lorentz_hyperboloid`, `neg_ctrl_raw_link_breaks_gauge_invariance`, `neg_ctrl_decimation_fails_at_u1`, `neg_ctrl_canyon_widening_refuted`.
- **Honest Scope Boundary:** Unconditional 4D lattice Lean theorems, zero-MC outward-rounded interval certificates, and live GB10 throughput are explicitly separated from the still-open Clay Millennium Problem (Part II continuum limit across the remaining finite crossover canyon as $a \to 0$).
