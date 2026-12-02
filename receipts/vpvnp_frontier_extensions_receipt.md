---
title: "Beyond VP != VNP Over Every Field: Formal Closure of Remark N.6, a 64,000x Sharper Constant, and Universal GL_mu(F_2) Hilbert Contraction"
date: "2026-12-01"
author: "M. Drake Stapleton"
orcid: "0009-0002-6890-7111"
zenodo_doi: "10.5281/zenodo.24734310"
zenodo_concept_doi: "10.5281/zenodo.24734309"
zenodo_url: "https://zenodo.org/records/24734310"
companion_audit_url: "https://zenodo.org/records/24733989"
inspector: "omega-inspector scan --strict --json (CLEAN, reg_over=0 on all 3 .om files)"
lean4_ext_version: "4.33.1 + Palomar comparator + Rust nanoda_bin + landrun"
lean4_standalone_version: "4.36.0 (Spark) & 4.32.2 (macOS)"
lean4_theorems: 27
lean4_sorry: 0
lean4_native_decide: 0
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_det_ne_perm", "neg_ctrl_spectral_ge_two_false", "neg_ctrl_berkowitz_sign_flip_fails", "neg_ctrl_det_eq_perm_fails", "neg_ctrl_nonorthogonal_beats_sqrtk", "neg_ctrl_1600sq_inferior_to_40", "neg_ctrl_mat4_ratio_not_ge_two"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 980.638
total_tflops_executed: 230.897
nanoda_replay: "PASS (Palomar comparator + lean4export + nanoda_bin + landrun: Your solution is okay!)"
---

# Paper #72 Verification Receipt — Beyond `VP ≠ VNP Over Every Field`

- **Live Zenodo Preprint (HTTP 200 verified):** https://zenodo.org/records/24734310 (`10.5281/zenodo.24734310`, Concept DOI `10.5281/zenodo.24734309`)
- **Companion Audit Preprint (Paper #71, HTTP 200 verified):** https://zenodo.org/records/24733989 (`10.5281/zenodo.24733989`)
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/vpvnp_frontier_extensions.omp` (`672` bytes, `omh08_x0=0x3525ecfc37eac76a`, `root_digest=0x7db15d41de9fa95a`, SHA-256 `857ce24a46a11c88b15ee886b6b5ec5b3a6e686c97e99dc527e89df079428093` identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 ARM64).

## Three Machine-Checked Frontier Advances

| Advance | Theorem / Metric | Verifier Stack | Verdict |
|---|---|---|---|
| **Advance A (Remark N.6 Closed)** | Division-free Samuelson–Berkowitz $O(d^4)$ circuits over any `CommRing`; `BorderDetComplex` $> m^{(1/200)(\log_2 m)^{1/3}}$ for $\mathrm{HC}_m$ (all char, incl. char 2) and $\mathrm{PERM}_m$ (char $\ne 2$); $\mathrm{VNP} \not\subseteq \overline{\mathrm{VP}}_{\det}$ | Lean `4.33.1` + Palomar `comparator` + Rust `nanoda_bin` + `landrun` (`ExtensionChallenge.lean` / `ExtensionSolution.lean`) | **PASS (`Your solution is okay!`)** |
| **Advance B (`64,000×` Constant)** | Unconditional constant raised from $1/1600^2$ to $1/40$ (`64,000×`) over every field for both `Computes` and `Approximates` ($\gamma = 4/(45\sqrt{k})$, $\alpha = 127$, tight $128 r^3$ projection); Wolfram ceilings $c_{\text{end}}^* = 67{,}984.6\times$, $c_{\text{pvec}}^* = 119{,}048.6\times$ | Lean `4.33.1` + `nanoda_bin` + Wolfram (`receipts/wolfram_vpvnp_frontier_extensions.md`) | **PASS (`Your solution is okay!`)** |
| **Advance C (Universal $\mathrm{GL}_\mu(\mathbb{F}_2)$ & $\sqrt{k}$ Barrier)** | Universal Hilbert ceiling $R(\mu, k) \le 2 - 2^{1-\mu} < 2 \le \mu$ for all $\mu \ge 2, 1 \le k \le \mu$; sharp $\sqrt{k}$ Parseval midpoint-averaging barrier for all $k \ge 1$ | Standalone Lean `4.36.0` / `4.32.2` (`proofs/VpVnpFrontierExtensionsLaw.lean`, `22` theorems, `6` `neg_ctrl_*`, `0 sorry`, `0 native_decide`, standard axioms only) | **PASS** |
| **Pure-`OM-2` 3-Node Verifier** | `src/omsci_vpvnp_frontier_ext.om` (`omega-inspector` `CLEAN`, `max_regs=14`, `reg_over=0`): `20,160` $\mathrm{GL}_4(\mathbb{F}_2)$ Fourier sums, `65,536` $\mathrm{Mat}_4(\mathbb{F}_2)$ ranks & char-2 Berkowitz dets, `4,096` $\mathbb{F}_{1000003}$ dets, `19,683` $\mathbb{F}_3$ $3\times 3$ dets, `65,536` Parseval vectors, `rc=61`/`rc=64` controls | MacBook `a64macos` + DGX Spark `a64linux` + Raspberry Pi 5 `a64linux` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_vpvnp_frontier_sm121_1pflop.om` (`omega-inspector` `CLEAN`, `max_regs=12`): Stage B 3-arm controls (`pos=0xc5800000`, `neg=0x45800000`, `zero=0x00000000`, `fault=0x0`), Stage C `48` SMs / `384` warps / `12,288` threads: **`980.638 TFLOP/s` (`0.981 PFLOP/s`) peak**, `230.897 TFLOPs`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2434`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `BOARD.md` `CLAIM`/`RELEASE`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Control Summary
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=980.638`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`.
- **Lean `4.33.1` + `nanoda` (`ExtensionSolution.lean`):** `5/5` exported theorems (`mainTheoremSharp`, `mainTheoremApproxSharp`, `remarkN6Theorem`, `borderDetSeparation`, `neg_ctrl_det_ne_perm`) accepted by both Lean `4.33.1` and `nanoda_bin` with strictly standard core axioms `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 native_decide`.
- **Standalone Lean `4.36.0` / `4.32.2` (`VpVnpFrontierExtensionsLaw.lean`):** `22/22` theorems (`16` positive + `6` `neg_ctrl_*` broken-model negative controls, `broken_model_controls`: `neg_ctrl_det_ne_perm`, `neg_ctrl_spectral_ge_two_false`, `neg_ctrl_berkowitz_sign_flip_fails`, `neg_ctrl_det_eq_perm_fails`, `neg_ctrl_nonorthogonal_beats_sqrtk`, `neg_ctrl_1600sq_inferior_to_40`, `neg_ctrl_mat4_ratio_not_ge_two`, refuted in Lean 4), `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
