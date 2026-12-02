---
title: "Paper #77 Verification Receipt — Borda Root-System Embeddings, Asymmetric Balanced Hubs (c = 1/20), and Hilbert Contraction in VP != VNP Over Every Field"
paper_stem: "vpvnp_borda_hilbert_frontier"
zenodo_doi: "10.5281/zenodo.24735778"
zenodo_concept_doi: "10.5281/zenodo.24735777"
zenodo_url: "https://zenodo.org/records/24735778"
lean_version: "4.33.1 (Mathlib + Rust nanoda_bin) + 4.36.0 / 4.32.2 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_rank_violates_hilbert_contraction", "neg_ctrl_rank_metric_mat2_escapes_hilbert", "neg_ctrl_symmetric_hubs_cannot_reach_1_over_20", "neg_ctrl_midpoint_embedding_cannot_reach_1_over_20", "neg_ctrl_sub_borda_diameter_refuted", "neg_ctrl_l1_cut_fails_mu2_mu3_l2_contraction", "neg_ctrl_two_hub_exceeding_4_over_3_refuted"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 978.740
total_tflops_executed: 230.897
nanoda_replay: "PASS (Palomar comparator + lean4export + nanoda_bin + landrun: Your solution is okay!)"
---

# Paper #77 Verification Receipt — Borda Root-System Embeddings, Asymmetric Balanced Hubs (`c = 1/20`), and Hilbert Contraction in `VP ≠ VNP Over Every Field`

- **Live Zenodo Preprint (HTTP 200 verified):** https://zenodo.org/records/24735778 (`10.5281/zenodo.24735778`, Concept DOI `10.5281/zenodo.24735777`, `16`-file self-contained bundle including flat `100%` `SHA256SUMS.txt` and `REPRODUCE.md`)
- **Prior Companion Preprints (HTTP 200 verified):**
  - Dual-Kernel Audit (Paper #72): https://zenodo.org/records/24733989 (`10.5281/zenodo.24733989`)
  - First Frontier Extension (Paper #73): https://zenodo.org/records/24734310 (`10.5281/zenodo.24734310`)
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/vpvnp_borda_hilbert_frontier.omp` (`672`-byte capsule, `omh08_x0=0xac9dc3c0cca7902a`, `root_digest=0x2d65beb9db1c97ae`, SHA-256 `cc9d55505d7b8ac7e0d4529c35d8d78ed624bed6f2239a892073f464d240a7d8` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64).

## Four Machine-Checked Frontier Pillars

| Pillar / Engine | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (Borda Root-System Embedding)** | Dyadic Barycenter Lemma for `hexp` + centered Borda-ramp average over $S_k$ recovering $\operatorname{pvec}(a,b)$ identically, tightening Proposition E.9 from $\sqrt{2k}$ to $\sqrt{\frac{3}{2}\frac{k(k-1)}{k+1}} < \sqrt{\frac{3}{2}k}$; integer Cauchy–Schwarz optimality dual proved in Lean 4 | Lean `4.33.1` + Palomar `comparator` + Rust `nanoda_bin` + `landrun` (`FrontierChallenge.lean` / `FrontierSolution.lean`) + Wolfram (`receipts/wolfram_vpvnp_borda_hilbert_frontier.md`) | **PASS (`Your solution is okay!`)** |
| **Pillar 2 (Asymmetric Hubs, `c = 1/20`, Remark N.6 `1/80`)** | Asymmetric balanced hubs $o_S^+ = +2(1-s)\eta\hat v_S$, $o_S^- = -2s\eta\hat v_S$ cancel $s(1-s)$ ($8/9$ at $s=1/3$); certified parameters $u = 17/120$, $\alpha = 61$, projection padding $1/8$ prove `mainTheoremUltraSharp` & `mainTheoremApproxUltraSharp` at **`c = 1/20`** (`128,000×` vs. `1/1600^2`, `2×` vs. Paper #73's `1/40`) and `remarkN6UltraSharp` (`BorderDetComplex`) at **`c = 1/80`** (`32,000×` vs. `1/1600^2`, `2.5×` vs. `1/200`) over every field of every characteristic; negative controls prove neither Borda+symmetric ($0.048787$) nor midpoint+asymmetric ($0.048365$) reaches $1/20$ | Lean `4.33.1` (`9,028/9,028` jobs) + Rust `nanoda_bin` (`experiments/vpvnp_borda_hilbert_frontier/spark_ext2_nanoda_comparator.txt`) | **PASS (`Your solution is okay!`)** |
| **Pillar 3 (`Mat_2(F_2)` Hilbert Contraction & Upgrade)** | Exact Walsh–Fourier sum-of-squares $\frac{3}{2}D(1)^2 - D(2)^2 = \frac{8}{3}\sum_{\operatorname{rk}(M)=2}\|\hat f(M)\|^2 \ge 0$ proves `euclidean_mat2_contracts` ($D(2) \le \sqrt{3/2}\,D(1)$), `remarkD3_sharp_mu2` (sharpening Remark D.3 to $\mu = 2$), `neg_ctrl_rank_violates_hilbert_contraction` ($D(2)^2 = 2 > 3/2$), and `hilbertian_forces_contracting_and_upgrade` (`AllPricesEuclidean2 K → Paper.Contracting K` with $\mu=2, s=\sqrt{3/2}$, upgrading approximating circuits & `BorderDetComplex` of $\mathrm{HC}_m$ over $K$ to $2^{c(\log_2 m)^2/\log_2\log_2 m}$) | Lean `4.33.1` + Rust `nanoda_bin` (`FrontierChallenge.lean` / `FrontierSolution.lean`) | **PASS (`Your solution is okay!`)** |
| **Pillar 4 (Two-Hub Barrier & $\ell_1$ Cut-Cone Threshold)** | Universal algebraic two-hub barrier ($L^2 \le kM^2 \land k^3 \le M^2 \implies L^6 \le M^8$) and exact $\ell_1$ cut-cone contraction spectrum ($L^1$ ratio $2 - 2^{1-\mu} < 2$ for all $\mu \ge 2$; $L^2$-squared ratio $(2 - 2^{1-\mu})^2 < \mu \iff \mu \ge 4$, failing at $\mu = 2, 3$) | Standalone Lean `4.36.0` / `4.32.2` (`proofs/VpVnpBordaHilbertLaw.lean`, `25` theorems, `6` `neg_ctrl_*`, `0 sorry`, `0 native_decide`, standard core axioms only) | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Fail-Closed Publisher** | `src/omsci_vpvnp_borda_hilbert.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): exhaustive `5,912` Borda perms ($k=2..7$), exact integer $128{,}000\times$/$32{,}000\times$ + both $< 1/20$ negative controls, all `65,536` Boolean cuts on $\operatorname{Mat}_2(\mathbb{F}_2)$, $\ell_1$ threshold $\mu=2..10$, `rc=61`/`rc=64` controls; `src/omsci_vpvnp_borda_hilbert_publish.om` (`CLEAN`, `max_regs=11`, tamper `rc=61`, solo-author `I`/`my`/`me`, `tectonic` `OVERFULL_HBOX: 0`) | MacBook `a64macos` + DGX Spark `aarch64` + Raspberry Pi 5 `hub` `aarch64` (`experiments/vpvnp_borda_hilbert_frontier/spark_om2_and_lean_parity.txt`) | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_vpvnp_borda_hilbert_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls (`pos_f32_hex=0xc5800000`, `neg_f32_hex=0x45800000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`), Stage C `48` SMs / `384` warps / `12,288` threads: **`978.740 TFLOP/s` (`0.979 PFLOP/s`) peak**, `230.897 TFLOPs`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2973`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `experiments/vpvnp_borda_hilbert_frontier/spark_1pflop_receipt.txt`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Control Summary
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=978.740`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`.
- **Lean `4.33.1` + `nanoda` (`FrontierChallenge.lean` / `FrontierSolution.lean`):** `7/7` exported theorems (`mainTheoremUltraSharp`, `mainTheoremApproxUltraSharp`, `remarkN6UltraSharp`, `euclidean_mat2_contracts`, `remarkD3_sharp_mu2`, `hilbertian_forces_contracting_and_upgrade`, `neg_ctrl_rank_violates_hilbert_contraction`) accepted by both Lean `4.33.1` (`9,028/9,028` jobs) and independent Rust `nanoda_bin` with strictly standard core axioms `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 native_decide`.
- **Standalone Lean `4.36.0` / `4.32.2` (`proofs/VpVnpBordaHilbertLaw.lean`):** `25/25` theorems (`19` positive + `6` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Quot.sound]` (subset of `[propext, Classical.choice, Quot.sound]`).
- **Broken-Model Negative Controls (`broken_model_controls`, `7/7` verified in Lean 4):** `neg_ctrl_rank_violates_hilbert_contraction`, `neg_ctrl_rank_metric_mat2_escapes_hilbert`, `neg_ctrl_symmetric_hubs_cannot_reach_1_over_20`, `neg_ctrl_midpoint_embedding_cannot_reach_1_over_20`, `neg_ctrl_sub_borda_diameter_refuted`, `neg_ctrl_l1_cut_fails_mu2_mu3_l2_contraction`, `neg_ctrl_two_hub_exceeding_4_over_3_refuted`.
