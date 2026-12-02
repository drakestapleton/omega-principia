---
title: "Track 4 Verification Receipt — Single-Source Pure Seeded Omega (OM-2) vs. Dual-Codebase Rust + Hand-Written WebAssembly Physics Engines"
paper_stem: "holon_omega_bench"
zenodo_doi: "10.5281/zenodo.24754087"
zenodo_concept_doi: "10.5281/zenodo.24754086"
zenodo_url: "https://zenodo.org/records/24754087"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Quot.sound]
broken_model_controls: ["neg_ctrl_nondet_target_breaks_parity", "neg_ctrl_expansive_budget_exceeds_linear", "neg_ctrl_wrong_shift_sign_doubles_excess", "neg_ctrl_abelianized_breaks_casimir", "neg_ctrl_dropped_phase_breaks_clifford", "neg_ctrl_wrong_b3_sign_breaks_asymptotic_freedom"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 524288
gemm_shape: "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, 12,288 threads, driverless ARM SMMUv3/VFIO PID 105072, slice 0x0C000000)"
nvidia_mods: 0
xid_delta: 0
peak_tflops: 992.520
total_tflops_executed: 230.897
---

# Track 4 Verification Receipt — Single-Source Pure Seeded Omega (`OM-2`) vs. Dual-Codebase Rust + Hand-Written WebAssembly Physics Engines

- **Live Zenodo Preprint (HTTP 200 verified):** https://zenodo.org/records/24754087 (`10.5281/zenodo.24754087`, Concept DOI `10.5281/zenodo.24754086`, 10-file self-contained bundle including `.pdf`, `.tex`, `.omp`, `.lean`, all 4 `.om` sources, `REPRODUCE.md`, and 100% per-record `SHA256SUMS.txt`).
- **AGPL-3.0 Quarantine & Clean-Room License:** Zero lines of code or assets copied from GNU AGPL-3.0 `CIRISAI/CIRISHolon`. All new first-party source files carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`. Unmodified `CIRISHolon` (`HEAD 4e0f4b425e77f1b8080b643431e61c3044510b2c`) was executed strictly inside read-only `/tmp/ciris_holon_audit_ro` (with `CARGO_TARGET_DIR=/tmp/ciris_holon_bench_target`) for fair same-machine baseline timing.
- **2-Host / 3-Compiler Bit-Exact `OMSC01` Capsule:** `paper/holon_omega_bench.omp` (`672` bytes, `omh08_x0=0xbac38c96931580db`, `root_digest=0x48d4ed3f76e4325c`, SHA-256 `6d4df80ec8a219758c97cd3732011c582efef67308d62f18da687774f0c24bf6`) verified bit-identical across MacBook Apple Silicon (`omc target a64macos`), DGX Spark Grace AArch64 (`omc`), and DGX Spark Omega NG (`@ng front-ir` -> `@ng opt` -> `@ng a64`), and verified `PASS` (`rc=0`) by `omega-inspector verify-capsule`.
- **Cross-Target Portable Core Parity:** `benchall = 0x2d4409ac88b96b4d` verified bit-exact across Node.js WebAssembly (`4,362 B` MacBook `irwasm` / `4,098 B` Spark `irwasm`, `0` imports, `12` exports), MacBook Apple Silicon Mach-O (`67,584 B`), Spark AArch64 static ELF64 (`23,312 B`), and Spark Omega NG static ELF64 (`20,084 B`).

## Multi-Target Footprint & Throughput Comparison (`med9`)

| Target / Arm | Binary Size (B) | Footprint vs. Holon | Clifford 64 / 256 / 1024 Gates (`ms`) | Full Run (`ms`) & Scope | Status |
|---|---:|---:|---:|---:|---|
| Unmodified `CIRISHolon` `kernel.wasm` | `105,253` | `1.0×` (WASM ref) | — | S0–S4 hand-written WAT (`0` imports) | Baseline |
| Unmodified `CIRISHolon` `holon_render.wasm` | `1,017,721` | `1.0×` (UI WASM) | — | Workbench WASM | Baseline |
| Unmodified `CIRISHolon` `holon-run` (MacBook) | `767,112` | `1.0×` (native ref) | `0.012 / 0.058 / 0.447` (`gates_s`) | `0.042 / 0.604 / 14.610` (full Born sampling) | Baseline |
| `CIRISHolon` `BENCHMARKS.md` Entry 10 (CI AVX2) | — | Published ref | — | `0.083 / 0.615 / 14.234` (Born-vs-Born) | Published |
| **Pure `OM-2` Core WASM (MacBook `irwasm`)** | **`4,362`** | **`24.13×` smaller** | `0.0197` (64q, `d=1280`) | `0.0194` (all 4 physics targets, Node.js) | **BIT-EXACT** |
| **Pure `OM-2` Core WASM (Spark `irwasm`)** | **`4,098`** | **`25.68×` smaller** | — | Cross-host `.wasm` build (`0` imports) | **BIT-EXACT** |
| **Pure `OM-2` Mach-O (MacBook `omc`)** | **`67,584`** | **`11.35×` smaller** | `0.011 / 0.133 / 1.648` (`gates_us`) | `0.011 / 0.147 / 1.853` (init+gates+digest) | **BIT-EXACT** |
| **Pure `OM-2` ELF64 (Spark `omc`, static)** | **`23,312`** | **`32.91×` smaller** | `0.007 / 0.083 / 1.048` (`gates_us`) | `0.008 / 0.094 / 1.206` (init+gates+digest) | **BIT-EXACT** |
| **Pure `OM-2` NG ELF64 (Spark `@ng opt -> a64`)** | **`20,084`** | **`38.19×` smaller** | `0.007 / 0.089 / 0.984` (`gates_us`) | `0.008 / 0.097 / 1.104` (init+gates+digest) | **BIT-EXACT** |
| **Pure `OM-2` GB10 SM121 (`slice 0x0C000000`)** | **`30,084`** | Zero-CUDA VFIO | `992.520 TF/s` (`0.992 PF/s`) peak | `230.897 TF` executed, `XID_DELTA=0` | **FULL_WORKLOAD_GPU_PASS** |

## Four Physics Targets (Bit-Exact Across All CPU & WASM Targets)

| Target | Clean-Room Pure `OM-2` Reading | Reference / Frozen Target | Verdict |
|---|---|---|---|
| **(a) 1+1D Schwinger Gap** | `x=7, mu=0`: `0.648763` (`648762956`); `mu=-1/4`: `0.564190` (`564189584`); `D = 0.084573` | Frozen prediction `0.648763`, `1/sqrt(pi) = 0.564190`, `D = 0.0845734` (bar `[0.082073, 0.087073]`) | **PASS** |
| **(b) SU(2)/SU(3) Casimir** | `C_F(SU(2)) = 0.750000000` (`3/4`), `C_F(SU(3)) = 1.333333333` (`4/3`), ratio `16/9`; Abelian neg ctrl `1/3`, `1/4` | Exact `3/4`, `4/3`, `16/9`; Plant P1 `1/3`, `1/4` | **PASS** |
| **(c) 2-Loop MSSM/SM RGE** | `a1^-1(M_Z) = 59.182`, `a2^-1(M_Z) = 29.738`, `alpha_s(M_Z) = 0.11894` (`a3_inv = 8407946`) | PDG `0.1179 +- 0.0009`, FLAG `0.1183 +- 0.0007`, staked band `[0.1136, 0.1256]` | **PASS** |
| **(d) Column-Major Clifford** | `n=64/256/1024`, `d=1280/5120/20480`, bit-exact digests `0x1f69c5ed10e0bd08`, `0x4cd25b01b680893c`, `0xa086930612b5eee5` | Exact same LCG circuit stream as unmodified `holon-run` | **PASS** |

## Lean 4, `omega-inspector`, & Live GB10 SM121 Audit Summary
- **Standalone Lean `4.36.0` (`proofs/HolonOmegaBenchLaw.lean`):** `24/24` theorems (`18` positive + `6` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, strictly standard core axioms `[propext, Quot.sound]` (`19/24` axiom-free). Verbatim log: `experiments/holon_omega_bench/spark_lean4_verify.txt`.
- **Broken-Model Negative Controls (`6/6` broken-model negative controls refuted in Lean 4):**
  - `neg_ctrl_nondet_target_breaks_parity`: refuted (`REFUTED_AS_EXPECTED`, `refuted: true`)
  - `neg_ctrl_expansive_budget_exceeds_linear`: refuted (`REFUTED_AS_EXPECTED`, `refuted: true`)
  - `neg_ctrl_wrong_shift_sign_doubles_excess`: refuted (`REFUTED_AS_EXPECTED`, `refuted: true`)
  - `neg_ctrl_abelianized_breaks_casimir`: refuted (`REFUTED_AS_EXPECTED`, `refuted: true`)
  - `neg_ctrl_dropped_phase_breaks_clifford`: refuted (`REFUTED_AS_EXPECTED`, `refuted: true`)
  - `neg_ctrl_wrong_b3_sign_breaks_asymptotic_freedom`: refuted (`REFUTED_AS_EXPECTED`, `refuted: true`)
- **`omega-inspector` Static & Capsule Audit:** All 4 `.om` files (`src/omsci_holon_omega_bench_core.om`, `src/omsci_holon_omega_bench.om`, `src/omsci_holon_omega_bench_sm121.om`, `src/omsci_holon_omega_bench_publish.om`) pass `omega-inspector scan --strict --json` (`rc=0`, `CLEAN`, `reg_over=0`, `param_over6=0`). Fail-closed publisher returns `rc=61` with `0` bytes on 1-bit capsule tamper. `tectonic` compiles `paper/holon_omega_bench.pdf` with `OVERFULL_HBOX: 0` and `0` occurrences of `we/our/us/ourselves`.
- **Live Blackwell GB10 SM121 Silicon (`experiments/holon_omega_bench/spark_aarch64_and_gb10_receipt.txt`):** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B NVFP4 E2M1 OMMA.SF.SP.168128`, 48 SMs / 384 warps / 12,288 threads, slice `0x0C000000`, Stage B 3-arm controls `PASS` (`0xc5000000`/`0x45000000`/`0x00000000`, sentinel `0x04f4f403`, `fault=0x00000000`), Stage C peak **`992.520 TFLOP/s` (`0.992 PFLOP/s`)**, `230.897 TFLOPs` executed, `nvidia_mods=0`, `XID_DELTA=0`, VFIO daemon PID `105072` untouched, balanced `~/handoffs/BOARD.md` `CLAIM`/`RELEASE`.

```json
{
  "paper_stem": "holon_omega_bench",
  "lean_version": "4.36.0",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Quot.sound"],
  "broken_model_controls": [
    {"name": "neg_ctrl_nondet_target_breaks_parity", "refuted": true},
    {"name": "neg_ctrl_expansive_budget_exceeds_linear", "refuted": true},
    {"name": "neg_ctrl_wrong_shift_sign_doubles_excess", "refuted": true},
    {"name": "neg_ctrl_abelianized_breaks_casimir", "refuted": true},
    {"name": "neg_ctrl_dropped_phase_breaks_clifford", "refuted": true},
    {"name": "neg_ctrl_wrong_b3_sign_breaks_asymptotic_freedom", "refuted": true}
  ],
  "gpu_scope": "FULL_WORKLOAD_GPU_PASS",
  "workload_kind": "gemm",
  "payload_bytes": 524288,
  "gemm_shape": "8192x64B NVFP4 E2M1 OMMA.SF.SP.168128",
  "xid_delta": 0,
  "nvidia_mods": 0,
  "peak_tflops": 992.520,
  "total_tflops_executed": 230.897
}
```
