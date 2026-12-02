---
title: "Verification Receipt — Universal Razborov-Smolensky Polynomial Lower Bounds, Composite-Modulus Z/6Z BBR Barriers (ACC^0), and the Williams Fast-Mobius Circuit-SAT Bridge"
paper_stem: "smolensky_williams_ac0p"
lean_version: "4.36.0 (Spark aarch64) + 4.32.2 (MacBook a64macos), standalone zero-Mathlib"
theorem_count: 58
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_deg_n_zero_error_parity_f3", "neg_ctrl_f2_parity_is_degree_1", "neg_ctrl_z6_not_integral_domain", "neg_ctrl_bbr_or5_fails_at_s6", "neg_ctrl_bbr_or11_fails_at_s12", "neg_ctrl_f2_deg4_cannot_represent_or5", "neg_ctrl_f3_deg2_cannot_weak_or5", "neg_ctrl_smolensky_sharp_beats_classic_n4_d1", "neg_ctrl_mod3_f2_deg1_n4_err_ge_5"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
dmesg_base: 2939
peak_tflops: 985.093
total_tflops_executed: 230.897
---

# Verification Receipt — Universal Razborov–Smolensky Polynomial Lower Bounds, Composite-Modulus `Z/6Z` BBR Barriers (`ACC^0`), and the Williams Fast-Möbius Circuit-SAT Bridge

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/smolensky_williams_ac0p.omp` (`672`-byte capsule, `omh08_x0=0x13936675f57ca1b6`, `root_digest=0xf47c230e65bea6ee`, SHA-256 `06ca8b3dda95aa4af4e67c67e1dd9fe5d59de2a4193f89e04cec66943477631b` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64; `omega-inspector verify-capsule --json`: `rc=0, verdict=PASS`; evidence in `experiments/smolensky_williams_ac0p/three_node_om2_parity.txt`).
- **Lean 4 Dual-Version Formal Proof:** `proofs/SmolenskyWilliamsBridgeLaw.lean` (`58` theorems, `9` formal broken-model `neg_ctrl_*` controls, `0 sorry`, `0 native_decide`, zero warnings on both Lean `4.32.2` MacBook and Lean `4.36.0` Spark, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`; evidence in `experiments/smolensky_williams_ac0p/lean_dual_version_receipt.txt`).

## Three Machine-Checked Pillars & Verification Matrix

| Pillar / Engine | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (Universal Sharp Razborov–Smolensky Bound)** | Universal all-$n$ sharp agreement ceiling `smolensky_universal_sharp_f3` ($\le \sum_{j=0}^{\lfloor(n+d)/2\rfloor}\binom{n}{j}$) + disagreement lower bound `smolensky_universal_classic_and_disagree`; exhaustive exact minimum errors (`PARITY_4` over $\mathbb{F}_3$: `6/16`, `MOD3_4` over $\mathbb{F}_2$: `5/16`, `MAJ_5` over $\mathbb{F}_2$: `10/32`) | Lean `4.36.0` + `4.32.2` (`proofs/SmolenskyWilliamsBridgeLaw.lean`) + pure-`OM-2` (`src/omsci_smolensky_williams.om`) | **PASS** |
| **Pillar 2 (Prime vs. Composite `Z/6Z` BBR Barrier)** | Exact $\mathrm{OR}_n$ degree $\ge n$ over all moduli (`exact_or_degree_ge_n_all_moduli`) vs. universal CRT idempotent weak $\mathrm{OR}_{2^a 3^b - 1}$ in degree $\max(2^a-1, 3^b-1)$ over $\mathbb{Z}/6\mathbb{Z}$ (`bbr_crt_z6_universal`, `bbr_concrete_or5_or11_or71_valid`; verified up to $n=863$, degree `31`, `27.84×` compression) + wraparound negative controls at $S=6, 12$ | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pillar 3 (Williams Fast-Möbius Circuit-SAT Bridge)** | Abstract SAT-to-lower-bound contradiction skeleton (`williams_sat_to_lower_bound_skeleton`) + fast-Möbius multi-point batching dominance (`williams_fast_mobius_batch_dominates`, up to `6,196` monomials / `309.80×` saving at $n=20, d=4$) + exact `n=8` (`256`-entry) $\mathbb{F}_2$ Möbius involution round-trip | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Fail-Closed Publisher** | `src/omsci_smolensky_williams.om` (`omega-inspector` `CLEAN`, `max_regs=14`, `reg_over=0`, `rc=61`/`rc=64` controls, `verify-capsule` `PASS`) and `src/omsci_smolensky_williams_publish.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, 1-bit tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | MacBook `a64macos` + DGX Spark `aarch64` + Pi 5 `hub` `aarch64` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_smolensky_williams_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls (`pos_f32_hex=0x45800000`, `neg_f32_hex=0xc3800000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`), Stage C `48` SMs / `384` warps / `12,288` threads: **`985.093 TFLOP/s` (`0.985 PFLOP/s`) peak**, `230.897 TFLOPs` executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2939`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `experiments/smolensky_williams_ac0p/spark_1pflop_receipt.txt`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Controls
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=985.093`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`, `DMESG_BASE=2939`.
- **Lean 4 Axioms (`proofs/SmolenskyWilliamsBridgeLaw.lean`):** `58` theorems, `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Broken-Model Negative Controls (`9/9` refuted as expected in Lean 4):** `neg_ctrl_deg_n_zero_error_parity_f3`, `neg_ctrl_f2_parity_is_degree_1`, `neg_ctrl_z6_not_integral_domain`, `neg_ctrl_bbr_or5_fails_at_s6`, `neg_ctrl_bbr_or11_fails_at_s12`, `neg_ctrl_f2_deg4_cannot_represent_or5`, `neg_ctrl_f3_deg2_cannot_weak_or5`, `neg_ctrl_smolensky_sharp_beats_classic_n4_d1`, `neg_ctrl_mod3_f2_deg1_n4_err_ge_5`.
