---
title: "Verification Receipt — Certified Dyadic Leray-Hopf Energy Balance, Lions Criticality (alpha_c = 5/4), and BKM-Helicity Laws for 3D Navier-Stokes Shell Models in Pure OM-2 and Lean 4"
paper_stem: "navier_stokes_dyadic_bkm_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_subcritical_alpha1_fails_lions", "neg_ctrl_subcritical_alpha9_8_fails_lions", "neg_ctrl_insufficient_bkm_depletion_fails", "neg_ctrl_wrong_sign_flux_breaks_leray_hopf", "neg_ctrl_subcritical_prodi_serrin_l2_l2_fails", "neg_ctrl_fake_helicity_exceeds_arnold_bound"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 984.155
total_tflops_executed: 230.897
---

# Verification Receipt — `navier_stokes_dyadic_bkm_collider`

- **Strict Claim-to-Proof Honesty:** This work certifies exact algebraic, scaling, and discrete shell-model invariants for the Katz–Pavlović / Tao-averaged dyadic 3D Navier–Stokes system using open, zero-Wolfram oracles. It does **not** claim a solution to the 3D Navier–Stokes global regularity Millennium Prize Problem (which remains open).
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/navier_stokes_dyadic_bkm_collider.omp` (`672`-byte capsule, `omh08_x0=0x9bc3ba7bf686b2df`, `root_digest=0xf2cd4e64124f76e6`, `omega-inspector verify-capsule` `rc=0, PASS`, SHA-256 `6bb25e1829acc0911325189408dadeeafb6bdb06a575bb4750acb15c1c49cf72` bit-identical across MacBook Apple Silicon `a64macos`, DGX Spark Grace `aarch64`, and Raspberry Pi 5 `hub` `aarch64`).

## Verification Matrix

| Engine | Scope / Metric | Evidence File | Verdict |
|---|---|---|---|
| **Open Exact-Algebra Oracle** | Leray–Hopf 10-shell telescoping, Lions $\alpha_c=5/4$, $T^*\le 4/3$, Prodi–Serrin $(3,9)/(4,6)/(5,5)$, BKM $\delta\ge 1/2$, `4,096`-state Arnold helicity | `receipts/exact_algebra_navier_stokes_dyadic_bkm_checks.md` | **PASS** |
| **Standalone Lean 4.36.0** | `26` theorems (`20` positive + `6` `neg_ctrl_*` broken-model negative controls), `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, axioms strictly subset of `[propext, Classical.choice, Quot.sound]` | `proofs/NavierStokesDyadicBkmLaw.lean`, `experiments/navier_stokes_dyadic_bkm_collider/spark_lean436_axioms.txt` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Publisher** | `src/omsci_navier_stokes_dyadic_bkm.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `verify-capsule` `PASS`, `rc=61`/`rc=64`); `src/omsci_navier_stokes_dyadic_bkm_publish.om` (`CLEAN`, `max_regs=11`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | `experiments/navier_stokes_dyadic_bkm_collider/three_node_om2_parity.txt` | **3-NODE BIT-EXACT** |
| **Live Blackwell GB10 SM121 Silicon** | `src/omsci_navier_stokes_dyadic_bkm_sm121_1pflop.om` (`CLEAN`, `max_regs=12`, `reg_over=0`): `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, Stage B 3-arm controls pass, Stage C peak **`984.155 TFLOP/s` (`0.984 PFLOP/s`)**, `230.897 TFLOPs`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2939`, `DMESG_AFTER=2939`) | `experiments/navier_stokes_dyadic_bkm_collider/spark_1pflop_receipt.txt` | **FULL_WORKLOAD_GPU_PASS** |

## Broken-Model Negative Controls (`broken_model_controls`, 6/6 Refuted as Expected)
1. `neg_ctrl_subcritical_alpha1_fails_lions` (classical 3D NS $\alpha = 1$: $2\cdot 4 = 8 < 10$)
2. `neg_ctrl_subcritical_alpha9_8_fails_lions` (subcritical $\alpha = 9/8$: $2\cdot 9 = 18 < 20$)
3. `neg_ctrl_insufficient_bkm_depletion_fails` ($\delta = 1/4$: $10 - 1 = 9 > 8$)
4. `neg_ctrl_wrong_sign_flux_breaks_leray_hopf` (flipped flux sign injects $2 c_0 u_0^2 u_1 > 0$)
5. `neg_ctrl_subcritical_prodi_serrin_l2_l2_fails` ($(2,2)$ fails $2q+3p = pq$: $10 \ne 4$)
6. `neg_ctrl_fake_helicity_exceeds_arnold_bound` (corrupted helicity $H=3, E_2=2, \Omega_2=2$: $9 > 4$)
