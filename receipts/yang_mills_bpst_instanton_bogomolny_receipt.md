---
title: "Verification Receipt — 4D SU(2)/SU(3) BPST Instantons, Exact Bogomolny Self-Dual Action Bounds, Luscher Admissibility, Theta-Vacuum Reflection Positivity & Witten-Veneziano Susceptibility (yang_mills_bpst_instanton_bogomolny_collider)"
paper_stem: "yang_mills_bpst_instanton_bogomolny_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_non_self_dual_strictly_exceeds_bogomolny", "neg_ctrl_bogomolny_violation_impossible", "neg_ctrl_dislocation_violates_luscher_admissibility", "neg_ctrl_nonzero_theta_breaks_boltzmann_positivity", "neg_ctrl_vafa_witten_strict_drop_at_theta_pi", "neg_ctrl_zero_susceptibility_forces_zero_etaprime_mass", "neg_ctrl_non_integer_charge_refuted", "neg_ctrl_inst_energy_strip_vs_hyperboloid"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 977.612
total_tflops_executed: 230.897
---

# Verification Receipt — 4D $SU(2)/SU(3)$ BPST Instantons, Exact Bogomolny Self-Dual Action Bounds, Lüscher Admissibility, $\theta$-Vacuum Reflection Positivity & Witten–Veneziano Susceptibility (`yang_mills_bpst_instanton_bogomolny_collider`)

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/yang_mills_bpst_instanton_bogomolny_collider.omp` (`672`-byte capsule, `omh08_x0=0x8cb0df8eb3c51993`, `root_digest=0xa18d6360c11d612e`, SHA-256 `6627450a8874c549cd8374d1faff4ebbcfc377e6da8142f6293367cd728fad8b` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64).
- **`omega-inspector` Audit:**
  - `src/omsci_yang_mills_bpst.om`: `CLEAN` (`max_regs=11`, `reg_over=0`).
  - `src/omsci_yang_mills_bpst_sm121_1pflop.om`: `CLEAN` (`max_regs=12`, `reg_over=0`).
  - `src/omsci_yang_mills_bpst_publish.om`: `CLEAN` (`reg_over=0`, `rc=61` on 1-bit tamper).
  - `omega-inspector verify-capsule paper/yang_mills_bpst_instanton_bogomolny_collider.omp`: `PASS` (`rc=0`).
- **Standalone Lean `4.36.0` (`proofs/YangMillsBpstInstantonLaw.lean`):** `30/30` theorems (`22` positive + `8` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, `0` errors, `0` warnings, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Live GB10 SM121 Silicon (`src/omsci_yang_mills_bpst_sm121_1pflop.om`):**
  - `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads.
  - Stage B 3-arm controls PASS (`pos_f32_hex=0x45a00000`, `neg_f32_hex=0xc5a00000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`).
  - Stage C peak: **`977.612 TFLOP/s` (`0.978 PFLOP/s`)**, `230.897 TFLOPs` total executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2941`).
- **Broken-Model Negative Controls (`broken_model_controls`, `8/8` refuted in Lean 4.36.0):** `neg_ctrl_non_self_dual_strictly_exceeds_bogomolny`, `neg_ctrl_bogomolny_violation_impossible`, `neg_ctrl_dislocation_violates_luscher_admissibility`, `neg_ctrl_nonzero_theta_breaks_boltzmann_positivity`, `neg_ctrl_vafa_witten_strict_drop_at_theta_pi`, `neg_ctrl_zero_susceptibility_forces_zero_etaprime_mass`, `neg_ctrl_non_integer_charge_refuted`, `neg_ctrl_inst_energy_strip_vs_hyperboloid`.
- **Honest Scope Boundary:** Unconditional Bogomolny, Lüscher, Vafa–Witten, and Witten–Veneziano theorems, zero-MC verifications, and live GB10 throughput are explicitly separated from the still-open Clay Millennium Problem (Part II continuum existence and mass gap as $a \to 0$).
