---
title: "Verification Receipt — Valiant Matrix Rigidity, Zero-Square-Root Huang Hypercube Sensitivity, Karchmer-Wigderson Duality, and Razborov-Rudich Non-Naturalness"
paper_stem: "valiant_rigidity_barriers"
lean_version: "4.36.0 (Spark aarch64) + 4.32.2 (MacBook a64macos), standalone zero-Mathlib"
theorem_count: 57
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls:
  - "neg_ctrl_unsigned_cube_fails_huang_sq"
  - "neg_ctrl_half_size_cube_subgraph_zero_deg"
  - "neg_ctrl_rank1_matrix_zero_rigidity"
  - "neg_ctrl_walsh_hadamard_ip3_rank_le_3"
  - "neg_ctrl_k22_free_d2_exceeds_d"
  - "neg_ctrl_alman_williams_diag_shift_collapses_H4"
  - "neg_ctrl_kw_protocol_fails_conflicting_pair"
  - "neg_ctrl_dense_property_fails_non_naturalness"
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
dmesg_base: 2973
peak_tflops: 985.709
total_tflops_executed: 230.897
---

# Verification Receipt — Valiant Matrix Rigidity, Zero-Square-Root Huang Hypercube Sensitivity, Karchmer–Wigderson Duality, and Razborov–Rudich Non-Naturalness

- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/valiant_rigidity_barriers.omp` (`672`-byte capsule, `omh08_x0=0x56c47f5283fbf6fe`, `root_digest=0xda4c7739398a0859`, SHA-256 `6f040722cb8e297a5dfc71a2f2c9e107501a3c00e985355d074eb08b4f3c6dfa` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64; evidence in `experiments/pvsnp_rigidity_barriers/three_node_om2_parity.txt`).
- **Lean 4 Dual-Version Formal Proof:** `proofs/ValiantRigidityBarriersLaw.lean` (`57` theorems, `8` formal broken-model `neg_ctrl_*` controls, `0 sorry`, `0 native_decide`, zero warnings on both Lean `4.32.2` MacBook and Lean `4.36.0` Spark, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`; evidence in `experiments/pvsnp_rigidity_barriers/lean_dual_version_receipt.txt`).
- **Wolfram Symbolic Audit:** `receipts/wolfram_valiant_rigidity_barriers.md` (SSS/Zarankiewicz exact convex bounds, Paley mod-8 splitting, Skew-Paley real-shift immunity, $\operatorname{Mat}_2(\mathbb{F}_2)$ rank-1 eigenvalues, low-rank and VP determinantal log-density gaps).

## Four Machine-Checked Pillars & Verification Matrix

| Pillar / Engine | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (Zero-Square-Root Universal Huang Sensitivity)** | $A_n^2 = n I_{2^n}$, $\operatorname{Tr}(A_n)=0$, $\|A_n\|_F^2 = n 2^n$ for all $n \in \mathbb{N}$; pure-integer cross-multiplication kernel elimination (`int_kernel_exists`); universal induced-subgraph bound $\exists i \in H, \deg_H(i)^2 \ge n$ for all $n \ge 1$ and $2|H| > 2^n$ (`huang_induced_subgraph_sensitivity_universal`); exhaustive check of `1,364` dot products ($Q_1..Q_5$) and `11,496` threshold subgraphs ($Q_3, Q_4$) | Lean `4.36.0` + `4.32.2` (`proofs/ValiantRigidityBarriersLaw.lean`) + pure-`OM-2` (`src/omsci_valiant_rigidity.om`) | **PASS** |
| **Pillar 2 (Universal $K_{2,2}$-Free Rank-1 Rigidity & Exact $\mathbb{F}_2$ Sweeps)** | Universal Reiman bound $2e \le ab + 3$ for $a,b \ge 2$ (`k22_free_rank1_saving_le_3`), exact $R_{\mathrm{PG}(2,q)}^{\mathbb{F}_2}(1) = q(q+1)^2$ (`pg2_rank1_rigidity_identity`), sharp threshold at $d=2$ (`neg_ctrl_k22_free_d2_exceeds_d`), Valiant depth-2 splitting, rank subadditivity, skew-Paley real-shift immunity, SSS/Zarankiewicz MDS $r=1$ thresholds, exhaustive `97,155` 3-spaces at $N=8$ (Steiner off-rowspace gap), `65,535` rank-1 vectors at $N=16$ ($\operatorname{Mat}_2(\mathbb{F}_2)$ rk-1 dominance `R(1)=112`) | Lean `4.36.0` + `4.32.2` + Wolfram + pure-`OM-2` | **PASS** |
| **Pillar 3 (Universal Karchmer–Wigderson Duality)** | Both directions of KW formula-depth / communication-depth duality (`kw_duality_formula_to_protocol`, `kw_duality_protocol_to_formula`), exact depths $\mathrm{MAJ}_3 = 3$, $\mathrm{PARITY}_3 = 4$, conflicting-pair negative control | Lean `4.36.0` + `4.32.2` + pure-`OM-2` | **PASS** |
| **Pillar 4 (Razborov–Rudich Non-Naturalness)** | Exponentially vanishing density for low-rank $\mathbb{F}_2$ matrix varieties (`low_rank_exponentially_non_natural`, $\le 2^{-N^2/2}$) and VP determinantal slices (`algebraic_slice_exponentially_non_natural`), dense-property negative control | Lean `4.36.0` + `4.32.2` + Wolfram | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Fail-Closed Publisher** | `src/omsci_valiant_rigidity.om` (`omega-inspector` `CLEAN`, `reg_over=0`, `rc=61`/`rc=64` controls) and `src/omsci_valiant_rigidity_publish.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, 1-bit tamper `rc=61`, chain-break `rc=65`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | MacBook `a64macos` + DGX Spark `aarch64` + Pi 5 `hub` `aarch64` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_valiant_rigidity_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls (`pos_f32_hex=0xc5000000`, `neg_f32_hex=0x43000000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`), Stage C `48` SMs / `384` warps / `12,288` threads: **`985.709 TFLOP/s` (`0.985 PFLOP/s`) peak**, `230.897 TFLOPs` executed, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2973`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `experiments/pvsnp_rigidity_barriers/spark_1pflop_receipt.txt`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Controls
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=985.709`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`, `DMESG_BASE=2973`.
- **Lean 4 Axioms (`proofs/ValiantRigidityBarriersLaw.lean`):** `57` theorems, `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
- **Broken-Model Negative Controls (`8/8` refuted as expected in Lean 4):** `neg_ctrl_unsigned_cube_fails_huang_sq`, `neg_ctrl_half_size_cube_subgraph_zero_deg`, `neg_ctrl_rank1_matrix_zero_rigidity`, `neg_ctrl_walsh_hadamard_ip3_rank_le_3`, `neg_ctrl_k22_free_d2_exceeds_d`, `neg_ctrl_alman_williams_diag_shift_collapses_H4`, `neg_ctrl_kw_protocol_fails_conflicting_pair`, `neg_ctrl_dense_property_fails_non_naturalness`.
