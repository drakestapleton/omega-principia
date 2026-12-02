---
title: "Verification Receipt — Certified Jensen Hyperbolicity, Li Positivity, and De Bruijn-Newman Heat-Flow Sensitivity for Riemann xi-Moments in Pure OM-2 and Lean 4"
paper_stem: "riemann_jensen_debruijn_newman_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_complex_quad_violates_turan", "neg_ctrl_complex_cubic_violates_jensen_d3", "neg_ctrl_offline_zero_pair_violates_li_n2", "neg_ctrl_offline_zero_pair_violates_li_n4", "neg_ctrl_offline_zero_pair_violates_li_n6", "neg_ctrl_supercritical_backward_flow_breaks_turan"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 986.986
total_tflops_executed: 230.897
---

# Verification Receipt — `riemann_jensen_debruijn_newman_collider`

- **Strict Claim-to-Proof Honesty:** This work certifies exact finite-shift outward-rounded interval theorems and algebraic laws for Jensen hyperbolicity ($d=2, 3, 4$), Bombieri–Lagarias / Li positivity, and De Bruijn–Newman backward heat-flow sensitivity. It does **not** claim a proof of the Riemann Hypothesis (which remains an open conjecture).
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/riemann_jensen_debruijn_newman_collider.omp` (`672`-byte capsule, `omh08_x0=0xc8344f364ad78aa2`, `root_digest=0x2212b7e328bbec04`, `omega-inspector verify-capsule` `rc=0, PASS`, SHA-256 `3c2a3da42a2ec10713ba573dd953db1e67efb520375f9af5169a14fbc4d2d0b4` bit-identical across MacBook Apple Silicon `a64macos`, DGX Spark Grace `aarch64`, and Raspberry Pi 5 `hub` `aarch64`).

## Verification Matrix

| Engine | Scope / Metric | Evidence File | Verdict |
|---|---|---|---|
| **Wolfram MCP** | 35-digit $\Xi(t)$ integral check, 45-digit $\gamma_0\dots\gamma_{14}$, $d=2,3$ discriminants, $4\times 4$ Hermite $M_{1..4}>0$ for $J^{4,n}$ ($n=0\dots 6$), Stieltjes $\lambda_1\dots\lambda_{12}$ (21-digit $\lambda_1$ check), DBN $t_{\text{crit}}(n)$ | `receipts/wolfram_riemann_jensen_debruijn_newman_checks.md` | **PASS** |
| **Standalone Lean 4.36.0** | `26` theorems (`20` positive + `6` `neg_ctrl_*` broken-model negative controls), `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, axioms strictly subset of `[propext, Classical.choice, Quot.sound]` | `proofs/RiemannJensenLiLaw.lean`, `experiments/riemann_jensen_debruijn_newman_collider/spark_lean436_axioms.txt` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Publisher** | `src/omsci_riemann_jensen_dbn.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `rc=61`/`rc=64` controls); `src/omsci_riemann_jensen_dbn_publish.om` (`CLEAN`, `max_regs=11`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | `experiments/riemann_jensen_debruijn_newman_collider/three_node_om2_parity.txt` | **3-NODE BIT-EXACT** |
| **Live Blackwell GB10 SM121 Silicon** | `src/omsci_riemann_jensen_dbn_sm121_1pflop.om` (`CLEAN`, `max_regs=12`, `reg_over=0`): `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, Stage B 3-arm controls pass, Stage C peak **`986.986 TFLOP/s` (`0.987 PFLOP/s`)**, `230.897 TFLOPs`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2939`, `DMESG_AFTER=2939`) | `experiments/riemann_jensen_debruijn_newman_collider/spark_1pflop_receipt.txt` | **FULL_WORKLOAD_GPU_PASS** |

## Broken-Model Negative Controls (`broken_model_controls`, 6/6 Refuted as Expected)
1. `neg_ctrl_complex_quad_violates_turan` (`X^2+1` yields $\Delta_2 = -1 < 0$)
2. `neg_ctrl_complex_cubic_violates_jensen_d3` (`(X^2+1)(X+1)` scaled yields $\Delta_3 = -48 < 0$)
3. `neg_ctrl_offline_zero_pair_violates_li_n2` (off-critical-line pair $\rho \in \{1/4, 3/4\}$ yields $9\lambda_2^{\text{pair}} = -64 < 0$)
4. `neg_ctrl_offline_zero_pair_violates_li_n4` (same pair yields $81\lambda_4^{\text{pair}} = -6400 < 0$)
5. `neg_ctrl_offline_zero_pair_violates_li_n6` (same pair yields $729\lambda_6^{\text{pair}} = -529984 < 0$)
6. `neg_ctrl_supercritical_backward_flow_breaks_turan` (backward heat flow past $t_{\text{crit}}$ yields $\Delta_2 + t\Delta'_2 < 0$)
