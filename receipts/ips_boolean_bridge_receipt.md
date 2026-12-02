---
title: "The Algebraic-to-Boolean Bridge: Ideal Proof System Duality, F_2 Multilinearization Obstructions, and Universal Nullstellensatz Degree Bounds"
date: "2026-12-01"
author: "M. Drake Stapleton"
orcid: "0009-0002-6890-7111"
zenodo_doi: "10.5281/zenodo.24735731"
zenodo_concept_doi: "10.5281/zenodo.24735730"
zenodo_url: "https://zenodo.org/records/24735731"
inspector: "omega-inspector scan --strict --json (CLEAN, reg_over=0 on all 3 .om files)"
lean4_standalone_version: "4.36.0 (Spark) & 4.32.2 (macOS)"
lean4_file: "proofs/IpsBooleanBridgeLaw.lean"
lean4_theorems: 32
lean4_sorry: 0
lean4_native_decide: 0
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls:
  - "neg_ctrl_even_tseitin_c3_no_ips_refutation"
  - "neg_ctrl_dropping_ibool_breaks_subset_sum_unsat"
  - "neg_ctrl_homog_truncation_destroys_bool_eval"
  - "neg_ctrl_f4_extension_violates_ibool"
  - "neg_ctrl_subset_sum_sat_beta2_no_ips"
  - "neg_ctrl_php23_dual_collapses_mod2"
  - "neg_ctrl_tseitin_c3_dual_fails_at_deg4"
  - "neg_ctrl_smolensky_deg1_cannot_compute_parity3_f3"
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 983.498
total_tflops_executed: 230.897
overfull_hbox: 0
capsule_sha256: "a8a6c344b4d9c255f18ec28cd066683744f1ee4ce6d6397b9cc847b1f58f4cc6"
capsule_x0: "0xa409f89f35ad844d"
capsule_root: "0xec98eb1a007b5962"
---

# Paper #76 Verification Receipt — The Algebraic-to-Boolean Bridge (`ips_boolean_bridge`)

- **Live Zenodo Preprint (HTTP 200 verified):** https://zenodo.org/records/24735731 (`10.5281/zenodo.24735731`, Concept DOI `10.5281/zenodo.24735730`, self-contained `11`-file bundle with per-record `SHA256SUMS.txt` + `paper/ips_boolean_bridge.publication.json`)
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/ips_boolean_bridge.omp` (`672`-byte binary, `omh08_x0=0xa409f89f35ad844d`, `root_digest=0xec98eb1a007b5962`, SHA-256 `a8a6c344b4d9c255f18ec28cd066683744f1ee4ce6d6397b9cc847b1f58f4cc6` identical across Apple Silicon MacBook `a64macos`, DGX Spark Grace `aarch64`, and Raspberry Pi 5 `hub` `aarch64`).
- **Companion Wolfram Receipt:** `receipts/wolfram_ips_boolean_bridge.md` (hosted Wolfram MCP `WolframLanguageEvaluator`, raw transcripts in `experiments/ips_boolean_bridge/wolfram_raw.txt`).
- **Lean 4 Parity Receipt:** `experiments/ips_boolean_bridge/lean_parity.txt` (zero warnings, zero errors on both MacBook Lean `4.32.2` and Spark Lean `4.36.0`).
- **1-PFLOP Silicon Receipt:** `experiments/ips_boolean_bridge/spark_1pflop_receipt.txt`.
- **Companion Audit Preprints (HTTP 200 verified):** https://zenodo.org/records/24733989 (`10.5281/zenodo.24733989`), https://zenodo.org/records/24734310 (`10.5281/zenodo.24734310`).

## Verification Matrix

| Pillar / Gate | Scope & Exact Result | Verifier Stack | Verdict |
|---|---|---|---|
| **Pillar 1 (Boolean-to-`F_2` Compiler)** | Gate-preserving `BoolCircuit -> ArithF2Circuit` (`arithOpSize = boolOpSize`), functional `F_2` lower bound implies Boolean lower bound | Lean `4.32.2` & `4.36.0` (`proofs/IpsBooleanBridgeLaw.lean`) | **PASS** |
| **Pillar 2 (`I_Bool` Multilinearization & Obstructions)** | Universal multilinearization invariance (0 axioms); `256`-fn (`n=3`, Lean) & `65,536`-fn (`n=4`, OM-2) Mobius bijection; `HC_3`/`HC_4`/`HC_5` invariants (`⊕-HC_4` rank `6` vs `OR-HC_4` rank `27`); `F_4` obstruction (`6/16 = 3/8` mismatches vs `0/4` on `F_2^2`); homogenization truncation failure | Lean `4.32.2` & `4.36.0` + Wolfram + Pure-`OM-2` | **PASS** |
| **Pillar 3–4 (IPS Soundness, Duality, Universal Bounds)** | IPS soundness + linear-functional duality; universal all-`n` Subset-Sum dual (`d_NS > n`); universal simple-graph star-dual for Tseitin (`d_NS >= 2*delta`, tight at `C_3=4`, `K_4=6`, vs `d_NS(F_2)=1` for every odd-charge assignment `prod chi(v) = -1`); exact `PHP_2^3` separation (`d_NS(F_2)=2` vs `d_NS(F_3)=d_NS(Q)=3`); FSTW `4x4` & `8x8` Cauchy full rank over `F_257` | Lean `4.32.2` & `4.36.0` + Wolfram + Pure-`OM-2` | **PASS** |
| **Pillar 5–6 (Grochow–Pitassi Skeleton & 8 Neg Controls)** | Conditional p-simulation / Grochow–Pitassi implication skeleton (zero overclaiming `P != NP` or `NP != coNP`) + `8/8` broken-model negative controls refuted (incl. Smolensky `F_3` deg-1 `PARITY_3` error `>= 2/8`) | Lean `4.32.2` & `4.36.0` (`32` thms, `0 sorry`, `0 native_decide`, standard axioms) | **PASS** |
| **Pure-`OM-2` 3-Node Verifier & Publisher** | `src/omsci_ips_boolean_bridge.om` (`CLEAN`, `max_regs=11`), `src/omsci_ips_boolean_bridge_publish.om` (`CLEAN`, `max_regs=11`, tamper `rc=61`, `OVERFULL_HBOX: 0`, solo-author `I`/`my`/`me`), `omsci_core VERI PASS`, `omsci_zenodo LIVE1 AUTHORIZED=1` | MacBook `a64macos` + DGX Spark `aarch64` + Pi 5 `aarch64` | **3-NODE BIT-EXACT** |
| **Live GB10 SM121 1-PFLOP Silicon** | `src/omsci_ips_boolean_bridge_sm121_1pflop.om` (`CLEAN`, `max_regs=12`, `reg_over=0`): Stage B 3-arm controls PASS (`pos=0x47600000`, `neg=0xc7600000`, `zero=0x00000000`, `sentinel=0x04f4f403`, `fault=0x0`), Stage C `48` SMs / `384` warps / `12,288` threads: **`983.498 TFLOP/s` (`0.983 PFLOP/s`) peak**, `230.897 TFLOPs`, `payload_bytes=524288`, `workload_kind=gemm`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `nvidia_mods=0`, `XID_DELTA=0` (`DMESG_BASE=2980`) | DGX Spark GB10 VFIO v3 (`PID 105072`, `BOARD.md` `CLAIM`/`RELEASE`) | **FULL_WORKLOAD_GPU_PASS** |

## Lean 4 Axiom, GPU Workload Metadata & Broken-Model Negative Control Summary
- **GPU Full-Workload Metadata:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, `48` SMs / `384` warps / `12,288` threads, `peak_tflops=983.498`, `total_tflops_executed=230.897`, `nvidia_mods=0`, `XID_DELTA=0`.
- **Standalone Lean `4.32.2` & `4.36.0` (`proofs/IpsBooleanBridgeLaw.lean`):** `32/32` theorems (`24` positive + `8` `neg_ctrl_*` broken-model negative controls: `neg_ctrl_even_tseitin_c3_no_ips_refutation`, `neg_ctrl_dropping_ibool_breaks_subset_sum_unsat`, `neg_ctrl_homog_truncation_destroys_bool_eval`, `neg_ctrl_f4_extension_violates_ibool`, `neg_ctrl_subset_sum_sat_beta2_no_ips`, `neg_ctrl_php23_dual_collapses_mod2`, `neg_ctrl_tseitin_c3_dual_fails_at_deg4`, `neg_ctrl_smolensky_deg1_cannot_compute_parity3_f3`, all refuted in Lean 4), `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Classical.choice, Quot.sound]`.
