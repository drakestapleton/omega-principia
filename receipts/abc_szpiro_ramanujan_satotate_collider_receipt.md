---
title: "Verification Receipt — Certified ABC-Triple Quality Bounds, Mason-Stothers Polynomial FLT, Frey-Hellegouarch Szpiro Identities, and First-Principles Ramanujan tau(n) / Deligne Bounds in Pure OM-2 and Lean 4"
paper_stem: "abc_szpiro_ramanujan_satotate_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Quot.sound]
broken_model_controls: ["neg_ctrl_noncoprime_abc_rejected", "neg_ctrl_degenerate_frey_disc_zero", "neg_ctrl_mason_flt_cubic_polynomial_refuted", "neg_ctrl_noncoprime_tau_not_multiplicative", "neg_ctrl_fake_tau2_violates_deligne", "neg_ctrl_fake_tau3_violates_691_congruence", "neg_ctrl_subunity_quality_triple_refuted"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 978.043
total_tflops_executed: 230.897
---

# Verification Receipt — `abc_szpiro_ramanujan_satotate_collider`

- **Strict Claim-to-Proof Honesty:** This work certifies exact finite ABC quality inequalities, Mason–Stothers polynomial FLT, the universal Frey–Hellegouarch discriminant identity, and first-principles Ramanujan $\tau(1\dots 16)$ / Hecke / mod-691 / Deligne bounds using open, zero-Wolfram oracles. It does **not** claim a proof of the global ABC or Szpiro Conjecture (which remain open).
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/abc_szpiro_ramanujan_satotate_collider.omp` (`672`-byte capsule, `omh08_x0=0x1a7ea2980d2874d1`, `root_digest=0x8ef300980312b35a`, `omega-inspector verify-capsule` `rc=0, PASS`, SHA-256 `c373d26c8a601d517a58727c6c02f12a28c83b022d4d41e9a35cbdebd2f44d63` bit-identical across MacBook Apple Silicon `a64macos`, DGX Spark Grace `aarch64`, and Raspberry Pi 5 `hub` `aarch64`).

## Verification Matrix

| Engine | Scope / Metric | Evidence File | Verdict |
|---|---|---|---|
| **Open Exact-Algebra Oracle** | Reyssat ($q>1.62$), de Weger ($q>1.50$), Mason–Stothers, Frey $\Delta=16(abc)^2$, Jacobi-squaring $\tau(1..16)$, mod~691, Deligne | `receipts/exact_algebra_abc_szpiro_ramanujan_checks.md` | **PASS** |
| **Standalone Lean 4.36.0** | `30` theorems (`23` positive + `7` `neg_ctrl_*` broken-model negative controls), `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, axioms strictly `[propext, Quot.sound]` | `proofs/AbcSzpiroRamanujanLaw.lean`, `experiments/abc_szpiro_ramanujan_satotate_collider/spark_lean436_axioms.txt` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Publisher** | `src/omsci_abc_szpiro_ramanujan.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `verify-capsule` `PASS`, `rc=61`/`rc=64`); `src/omsci_abc_szpiro_ramanujan_publish.om` (`CLEAN`, `max_regs=11`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | `experiments/abc_szpiro_ramanujan_satotate_collider/three_node_om2_parity.txt` | **3-NODE BIT-EXACT** |
| **Live Blackwell GB10 SM121 Silicon** | `src/omsci_abc_szpiro_ramanujan_sm121_1pflop.om` (`CLEAN`, `max_regs=12`, `reg_over=0`): `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, Stage B 3-arm controls pass, Stage C peak **`978.043 TFLOP/s` (`0.978 PFLOP/s`)**, `230.897 TFLOPs`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2938`, `DMESG_AFTER=2938`) | `experiments/abc_szpiro_ramanujan_satotate_collider/spark_1pflop_receipt.txt` | **FULL_WORKLOAD_GPU_PASS** |

## Broken-Model Negative Controls (`broken_model_controls`, 7/7 Refuted as Expected)
1. `neg_ctrl_noncoprime_abc_rejected` (non-coprime $(2,4,6)$ fails $\gcd = 1$)
2. `neg_ctrl_degenerate_frey_disc_zero` ($a = 0$ collapses $\Delta(E_{0,b}) = 0$)
3. `neg_ctrl_mason_flt_cubic_polynomial_refuted` (cubic polynomial FLT $3d \le 3d - 1$ impossible for $d \ge 1$)
4. `neg_ctrl_noncoprime_tau_not_multiplicative` ($\tau(4) = -1472 \ne 576 = \tau(2)^2$)
5. `neg_ctrl_fake_tau2_violates_deligne` (fake $\tau(2)=91$ violates $91^2 \le 4\cdot 2^{11}$: $8281 > 8192$)
6. `neg_ctrl_fake_tau3_violates_691_congruence` (fake $\tau(3)=253$ fails $\equiv \sigma_{11}(3) \pmod{691}$)
7. `neg_ctrl_subunity_quality_triple_refuted` (sub-unity $(1,2,3)$ has $\operatorname{rad}=6 > 3 = c$)
