---
title: "Verification Receipt — Certified Finite-Field 2-Descent (rank >= 5), Trivial Torsion, and Hasse-Weil / Mestre-Nagao Invariants for E5: y^2 + y = x^3 - 79x + 342 in Pure OM-2 and Lean 4"
paper_stem: "bsd_higher_rank_regulator_collider"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_singular_nodal_curve_disc_zero", "neg_ctrl_singular_cuspidal_curve_disc_zero", "neg_ctrl_off_curve_point_rejected", "neg_ctrl_dependent_point_drops_f2_rank", "neg_ctrl_fake_trace_violates_hasse_bound", "neg_ctrl_non_root_2torsion_rejected"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 985.960
total_tflops_executed: 230.897
---

# Verification Receipt — `bsd_higher_rank_regulator_collider`

- **Strict Claim-to-Proof Honesty:** This work certifies exact algebraic 2-descent ($\mathbb{F}_2$-rank 5), trivial torsion, and Hasse–Weil / Mestre–Nagao invariants for $E_5 : y^2 + y = x^3 - 79x + 342$ using open, zero-Wolfram oracles. It does **not** claim a proof of the global Birch and Swinnerton-Dyer Millennium Prize Conjecture (which remains open).
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/bsd_higher_rank_regulator_collider.omp` (`672`-byte capsule, `omh08_x0=0x305ead58748fe8ff`, `root_digest=0x8d64b0e4125877a4`, `omega-inspector verify-capsule` `rc=0, PASS`, SHA-256 `75cee04434689ab32df108c5041537b8203261d056f24b6047dc09d57ddf6602` bit-identical across MacBook Apple Silicon `a64macos`, DGX Spark Grace `aarch64`, and Raspberry Pi 5 `hub` `aarch64`).

## Verification Matrix

| Engine | Scope / Metric | Evidence File | Verdict |
|---|---|---|---|
| **Open Exact-Algebra Oracle** | $\Delta=-19{,}047{,}851$, 10 integral points, $\gcd(5,7)=1$, 15 primes Hasse–Weil & $\sum(-a_p)=92$, $M \in \operatorname{GL}_5(\mathbb{F}_2)$ | `receipts/exact_algebra_bsd_higher_rank_checks.md` | **PASS** |
| **Standalone Lean 4.36.0** | `26` theorems (`20` positive + `6` `neg_ctrl_*` broken-model negative controls), `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, axioms strictly subset of `[propext, Classical.choice, Quot.sound]` | `proofs/BsdHigherRankLaw.lean`, `experiments/bsd_higher_rank_regulator_collider/spark_lean436_axioms.txt` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Publisher** | `src/omsci_bsd_higher_rank.om` (`omega-inspector` `CLEAN`, `max_regs=11`, `reg_over=0`, `verify-capsule` `PASS`, `rc=61`/`rc=64`); `src/omsci_bsd_higher_rank_publish.om` (`CLEAN`, `max_regs=11`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | `experiments/bsd_higher_rank_regulator_collider/three_node_om2_parity.txt` | **3-NODE BIT-EXACT** |
| **Live Blackwell GB10 SM121 Silicon** | `src/omsci_bsd_higher_rank_sm121_1pflop.om` (`CLEAN`, `max_regs=12`, `reg_over=0`): `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, Stage B 3-arm controls pass, Stage C peak **`985.960 TFLOP/s` (`0.986 PFLOP/s`)**, `230.897 TFLOPs`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2934`, `DMESG_AFTER=2934`) | `experiments/bsd_higher_rank_regulator_collider/spark_1pflop_receipt.txt` | **FULL_WORKLOAD_GPU_PASS** |

## Broken-Model Negative Controls (`broken_model_controls`, 6/6 Refuted as Expected)
1. `neg_ctrl_singular_nodal_curve_disc_zero` ($y^2 = x^3 - 3x + 2$ yields $\Delta = 0$)
2. `neg_ctrl_singular_cuspidal_curve_disc_zero` ($y^2 = x^3$ yields $\Delta = 0$)
3. `neg_ctrl_off_curve_point_rejected` (off-curve $(-10, 12)$ fails $y^2+y=x^3-79x+342$)
4. `neg_ctrl_dependent_point_drops_f2_rank` (dependent column yields non-trivial kernel $[1,1,0,0,1]$)
5. `neg_ctrl_fake_trace_violates_hasse_bound` (fake trace $a_{11} = -7$ violates $a_p^2 \le 4p$: $49 > 44$)
6. `neg_ctrl_non_root_2torsion_rejected` (non-root $e=1$ at $p=11$ fails $4e^3-316e+1369 \equiv 0 \pmod{11}$)
