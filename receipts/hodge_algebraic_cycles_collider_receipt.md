---
title: "Verification Receipt — Certified Hodge-Diamond Signatures, Fermat Shioda Algebraic-Cycle Decompositions (X_3^4, X_4^2), and Integral-Hodge Torsion Obstructions in Pure OM-2 and Lean 4"
paper_stem: "hodge_algebraic_cycles_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_asymmetric_diamond_fails_conjugation", "neg_ctrl_non_unimodal_violates_hard_lefschetz", "neg_ctrl_positive_definite_violates_hodge_index", "neg_ctrl_x34_non_hodge_31_class_rejected", "neg_ctrl_x42_non_hodge_20_class_rejected", "neg_ctrl_invalid_fermat_char_sum_rejected", "neg_ctrl_integral_hodge_p2_refuted"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 986.607
total_tflops_executed: 230.897
---

# Verification Receipt — `hodge_algebraic_cycles_collider`

- **Strict Claim-to-Proof Honesty:** This work certifies exact Hodge-diamond symmetries/signatures, Hodge Index inequalities, Fermat hypersurface Shioda algebraic-cycle decompositions ($X_3^4$, $X_4^2$), and Kollár / Atiyah–Hirzebruch integral-Hodge torsion obstructions using open, zero-Wolfram oracles. It does **not** claim a proof of the general rational Hodge Conjecture (which remains open).
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/hodge_algebraic_cycles_collider.omp` (`672`-byte capsule, `omh08_x0=0x4938376440bab82a`, `root_digest=0x84d27163767b5b92`, `omega-inspector verify-capsule` `rc=0, PASS`, SHA-256 `20e7087167a6e0a8512ea5e11a399d2e11fc8394db5f4c2e77fb058418969b0c` bit-identical across MacBook Apple Silicon `a64macos`, DGX Spark Grace `aarch64`, and Raspberry Pi 5 `hub` `aarch64`).

## Verification Matrix

| Engine | Scope / Metric | Evidence File | Verdict |
|---|---|---|---|
| **Open Exact-Algebra Oracle** | K3 & $X_3$ diamonds/signatures, Hodge Index, $X_3^4$ (64 tuples, 20 decomposable), $X_4^2$ (81 tuples, Picard rank 20), Kollár obstruction | `receipts/exact_algebra_hodge_algebraic_cycles_checks.md` | **PASS** |
| **Standalone Lean 4.36.0** | `28` theorems (`21` positive + `7` `neg_ctrl_*` broken-model negative controls), `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, axioms strictly subset of `[propext, Classical.choice, Quot.sound]` | `proofs/HodgeAlgebraicCyclesLaw.lean`, `experiments/hodge_algebraic_cycles_collider/spark_lean436_axioms.txt` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Publisher** | `src/omsci_hodge_algebraic_cycles.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `verify-capsule` `PASS`, `rc=61`/`rc=64`); `src/omsci_hodge_algebraic_cycles_publish.om` (`CLEAN`, `max_regs=11`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | `experiments/hodge_algebraic_cycles_collider/three_node_om2_parity.txt` | **3-NODE BIT-EXACT** |
| **Live Blackwell GB10 SM121 Silicon** | `src/omsci_hodge_algebraic_cycles_sm121_1pflop.om` (`CLEAN`, `max_regs=12`, `reg_over=0`): `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, Stage B 3-arm controls pass, Stage C sustained peak **`986.607 TFLOP/s` (`0.987 PFLOP/s`, 8,192 iters)**, `230.897 TFLOPs`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2934`, `DMESG_AFTER=2934`) | `experiments/hodge_algebraic_cycles_collider/spark_1pflop_receipt.txt` | **FULL_WORKLOAD_GPU_PASS** |

## Broken-Model Negative Controls (`broken_model_controls`, 7/7 Refuted as Expected)
1. `neg_ctrl_asymmetric_diamond_fails_conjugation` (asymmetric fake Hodge diamond $h^{2,0}=1 \ne h^{0,2}=0$)
2. `neg_ctrl_non_unimodal_violates_hard_lefschetz` (non-unimodal Betti sequence violates $b_0 \le b_2$)
3. `neg_ctrl_positive_definite_violates_hodge_index` (positive-definite fake surface pairing $2\cdot 2 > 0$)
4. `neg_ctrl_x34_non_hodge_31_class_rejected` (non-Hodge $(3,1)$-class $[2,2,2,2,2,2]$ on $X_3^4$ fails $w=9$)
5. `neg_ctrl_x42_non_hodge_20_class_rejected` (non-Hodge $(2,0)$-class $[3,3,3,3]$ on $X_4^2$ fails $w=8$)
6. `neg_ctrl_invalid_fermat_char_sum_rejected` (invalid tuple $[1,1,1,1,1,2]$ fails $\sum \equiv 0 \pmod 3$)
7. `neg_ctrl_integral_hodge_p2_refuted` (Kollár $p=2$ integral-Hodge obstruction: $\forall k \in \mathbb{Z}, 2k \ne 1$)
