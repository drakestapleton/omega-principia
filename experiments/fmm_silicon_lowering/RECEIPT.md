# Pure-Ternary `Z_T = {-1, 0, +1}` Fast Matrix Multiplication Silicon Lowering Receipt (20-Core Grace NEON + 48-SM Blackwell GB10 `HMMA` + Lean 4.36.0)

**Author:** Stapleton, M. Drake (`ORCID 0009-0002-6890-7111`)
**Date:** 2026-12-03
**Swarm Role:** Track 2 (`fmm-silicon`) — Pure-`Z_T` Silicon Lowering & Formal Non-Commutative Block-Lifting
**Status:** VERIFIED (`LEAN_EXIT=0`, `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, zero Mathlib, zero `Classical.choice`, zero custom axioms; `4/4` pure seeded `OM-2` sources `omega-inspector scan --strict --json` CLEAN `rc=0`; `readelf -d` zero dynamic section on all binaries; `3x` deterministic rebuild SHA-256 parity; live 20-core Grace NEON crossover win at `B=256`; live 48-SM Blackwell GB10 `HMMA.16816.F32.BF16` `0-diff` pass)
**GPU Scope:** `scope=FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=8388608`, `gemm_shape=1024x1024x1024_BF16_HMMA16816`, `fault=0x0`, `XID_DELTA=0`, `NVIDIA_MODS=0`, healthy VFIO holder PID `90857` untouched)

---

## 1. Executive Summary: What This Unlocks

Pure-ternary `Z_T = {-1, 0, +1}` Fast Matrix Multiplication schemes (zero denominators, valid over every ring) are not merely algebraic curiosities — they lower cleanly onto both **all 20 ARMv9 Grace CPU cores (`10x Cortex-X925 + 10x Cortex-A725`) via Omega NG 128-bit NEON SIMD (`@ng opt` + `@ng a64`)** and **all 48 Blackwell GB10 SMs via Zero-CUDA `/tmp/omega_vfio_kern.shm` `HMMA.16816.F32.BF16`**, backed by a **zero-Mathlib Lean 4.36.0 non-commutative block-lifting theorem (`block_bilinear_lift_sound`)** proving exact matrix equality for arbitrary `B x B` block sizes `B >= 1`.

1. **20-Core Grace NEON SIMD (`@ng opt` + `@ng a64`, static AArch64 ELF, zero libc/C/gcc):**
   - Lowering the exact Wave 28 outer scheme **`<3, 4, 6 : 54>`** (`54` vs `72` block products, `-25.0%` multiplies) and **Strassen `<2, 2, 2 : 7>`** (`7` vs `8` block products, `-12.5%` multiplies) using an identical register-blocked `4 x 8` 128-bit NEON `fmla v*.4s` inner kernel for both naive and FMM achieves **`0-ULP` bit-exact parity (`diffs=0`)** across all tested block sizes (`B = 32, 64, 128, 256`), rejects 1-bit `W[0]` tampering on every run (`tamper_diffs > 0`), and **cleanly beats equally-optimized 20-core NEON naive GEMM at `B = 256`**:
     - Wave 28 `<3, 4, 6 : 54>` on `(768 x 1024) @ (1024 x 1536)` (`2.42 GFLOPs`): **`57.244 ms` (`42.2 GFLOP/s`) vs naive `63.014 ms` (`38.3 GFLOP/s`) — `1.100x` speedup (`-9.2%` latency)**.
     - Strassen `<2, 2, 2 : 7>` on `(512 x 512) @ (512 x 512)` (`268.4 MFLOPs`): **`12.006 ms` (`22.3 GFLOP/s`) vs naive `12.812 ms` (`20.9 GFLOP/s`) — `1.067x` speedup (`-6.3%` latency)**.
   - Exact `int64` block-FMM verification (`B = 32`) confirms `exact_int64_diffs=0` and `tamper_1bit_diffs > 0` for both `<3, 4, 6 : 54>` and `<2, 2, 2 : 7>`.
2. **48-SM Blackwell GB10 VFIO `HMMA.16816.F32.BF16` (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`, `NVIDIA_MODS=0`):**
   - Pure seeded `OM-2` driver [`fmm_gb10_block_hmma.om`](file:///Users/drakestapleton/workspace/omega-principia/experiments/fmm_silicon_lowering/src/fmm_gb10_block_hmma.om) executes live 48-SM `HMMA.16816.F32.BF16` direct dense GEMM and block-FMM across `512x512x512` (`2.097 MB`), `1024x1024x1024` (`8.389 MB`, `2.15 GFLOPs`), and `384x512x768` (`2.359 MB`) with **`0-diff` exact FP32 parity** on integer-representable BF16 inputs, **`fault=0x00000000`**, and **`tamper_diffs > 0`** on 1-bit `W[0]` tamper.
   - Root-cause telemetry reveals why host-dispatched sequential FMM launches (`5,675 µs` GPU / `164.8 ms` total for 7× `512^3`; `6,396 µs` GPU / `82.0 ms` total for 54× `128^3`) do not yet beat a single direct `1024^3` dense `HMMA` launch (`4,682 µs` GPU / `95.7 ms` total): CTA under-utilization (`gx=8..32 < 48` SMs), ~100 µs/launch VFIO doorbell overhead, and host SHM round-trips.
3. **Standalone Zero-Mathlib Lean 4.36.0 Block-Lifting Theorem (`LEAN_EXIT=0`):**
   - [`FmmBlockLifting.lean`](file:///Users/drakestapleton/workspace/omega-principia/experiments/fmm_silicon_lowering/lean/FmmBlockLifting.lean) proves `nc_bilinear_lift_sound` and `block_bilinear_lift_sound` over arbitrary non-commutative rings `NCRing S` and `B x B` block matrix rings `Mat B R` (`B >= 1`) with zero commutativity assumptions, instantiates `strassen_block_sound`, and refutes `5` literal `neg_ctrl_*` broken models (`0 sorry`, `0 native_decide`, `axioms: [propext, Quot.sound]`).

---

## 2. Pillar 1 — 20-Core Grace NEON SIMD Benchmark & Exact `int64` Parity

### 2.1 Compilation, Static ELF Verification & `3x` Deterministic Rebuild Parity

- **ΩIR Generator:** [`emit_fmm_neon_ir.om`](file:///Users/drakestapleton/workspace/omega-principia/experiments/fmm_silicon_lowering/src/emit_fmm_neon_ir.om) (`SHA-256: ef0257e4017e64d7b4ccb5da4d7507e62d702ca6d3f35e6356c9d4703b80d035`, `omega-inspector --strict --json`: `CLEAN`, `rc=0`, `max_regs=6`, `reg_over=0`).
- **Omega NG Pipeline:**
  - `ngcheck < worker.ir`: `ACCEPT 0170e7ffd68d07ea2643a467b9580e85cda97952fc381327686f6deb8e6e722e fns=15 blocks=136 ops=696`
  - `@ng opt-count`: `opt fns=15 loops=33 inloop=537->518 phi=1 bce=0 hoisted=24 merged=11 rotated=32 preheaders=1`
  - `ngcheck < worker.opt.ir`: `ACCEPT 1ebe6a3779c6e424c6f0cb16c28628e37c9a4c4265364e93e3f7498aedbf62a1 fns=15 blocks=137 ops=686`
  - `@ng a64`: `9,776`-byte static AArch64 ELF (`readelf -d`: `There is no dynamic section in this file.`), verified via `objdump -D -b binary -m aarch64` to emit packed 128-bit NEON `fmla v*.4s` register-blocked `4 x 8` inner kernels in both `@f0` (naive) and `@f1` (FMM).
- **20-Core Grace Coordinator:** [`fmm_grace20_coord.om`](file:///Users/drakestapleton/workspace/omega-principia/experiments/fmm_silicon_lowering/src/fmm_grace20_coord.om) (`SHA-256: d5a648b551efaa9e855f6a31f2c6eec93329cf78ebdeadd3223351551157b245`, `omega-inspector --strict --json`: `CLEAN`, `rc=0`, `max_regs=13`, `reg_over=0`; `readelf -d`: `There is no dynamic section in this file.`). Pins workers `0..9` to `10x Cortex-X925` (`CPUs 5..9, 15..19`) and `10..19` to `10x Cortex-A725` (`CPUs 0..4, 10..14`) with weighted row-strip partitioning (`62.5%` X925 / `37.5%` A725 at `B = 128, 256`).
- **`3x` Deterministic Rebuild SHA-256 Parity (DGX Spark):**
  - `fmm_neon_worker` (`k=1,2,3`): `7e25dc4e8e33880c833aad2f467ca493d91799dc0c0e850e71bcf105b02069e0` (3/3 bit-identical)
  - `fmm_grace20_coord` (`k=1,2,3`): `57802a3e4b9bd56660519fd93f7a4966edbbc231808264f3623d20234dc03b35` (3/3 bit-identical)

### 2.2 Live 20-Core Grace NEON `med9` (`1 warmup + 9 timed`) Results

| Block `B` | Active Cores | Scheme (`Z_T`) | Matrix Shape | Naive `med9` (`µs`) | FMM `med9` (`µs`) | Speedup | Naive GFLOP/s | FMM GFLOP/s | `0-ULP` Diffs | 1-Bit Tamper Diffs |
| ---: | ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `32` | `8` | Wave 28 `<3,4,6:54>` | `(96x128)@(128x192)` | `1,001` | `999` | `1.002x` | `4.7` | `4.7` | `0` | `1,000` |
| `32` | `8` | Strassen `<2,2,2:7>` | `(64x64)@(64x64)` | `1,995` | `1,018` | `1.959x` | `0.2` | `0.5` | `0` | `1,001` |
| `64` | `16` | Wave 28 `<3,4,6:54>` | `(192x256)@(256x384)` | `2,010` | `2,997` | `0.670x` | `18.7` | `12.5` | `0` | `4,031` |
| `64` | `16` | Strassen `<2,2,2:7>` | `(128x128)@(128x128)` | `1,998` | `1,998` | `1.000x` | `2.0` | `2.0` | `0` | `4,043` |
| `128` | `20` | Wave 28 `<3,4,6:54>` | `(384x512)@(512x768)` | `3,997` | `4,920` | `0.812x` | `75.5` | `61.3` | `0` | `16,173` |
| `128` | `20` | Strassen `<2,2,2:7>` | `(256x256)@(256x256)` | `1,001` | `1,003` | `0.998x` | `33.5` | `33.4` | `0` | `16,236` |
| **`256`** | **`20`** | **Wave 28 `<3,4,6:54>`** | **`(768x1024)@(1024x1536)`** | **`63,014`** | **`57,244`** | **`1.100x`** | **`38.3`** | **`42.2`** | **`0`** | **`64,972`** |
| **`256`** | **`20`** | **Strassen `<2,2,2:7>`** | **`(512x512)@(512x512)`** | **`12,812`** | **`12,006`** | **`1.067x`** | **`20.9`** | **`22.3`** | **`0`** | **`65,124`** |

- **Crossover & Root-Cause Analysis:** Below `B* in (128, 256]`, each worker recomputes the `B x B` right-hand linear combination `V_r(B)` across `R = 54` terms (`O(54 * B^2)` NEON vector adds), which costs ~`0.9 ms` at `B = 128` against a `3.997 ms` L2-resident naive GEMM (`75.5 GFLOP/s`). Once `B = 256` (`256 KB` per `f32` block, crossing L1/L2 capacity into DRAM bandwidth), the `O(B^3)` GEMM dominates and `-25.0%` fewer block multiplies (`54` vs `72`) yields a clean **`1.100x` (`-9.2%`)** wall-clock win for Wave 28 `<3, 4, 6 : 54>` and **`1.067x` (`-6.3%`)** for Strassen `<2, 2, 2 : 7>`.
- **Exact `int64` Block-FMM Parity:** [`fmm_int64_block_verify.om`](file:///Users/drakestapleton/workspace/omega-principia/experiments/fmm_silicon_lowering/src/fmm_int64_block_verify.om) (`SHA-256: 13fe31e5e48bcf6b436f3e71fd51c5c87b7e7a971eeb3d51d819a4a71ff31395`, `omega-inspector --strict --json`: `CLEAN`, `rc=0`, `max_regs=11`, `reg_over=0`; `readelf -d`: `There is no dynamic section in this file.`) passed on Spark (`B = 32`):
  - `scheme=<3,4,6:54> exact_int64_diffs=0 tamper_1bit_diffs=1000`
  - `scheme=<2,2,2:7> exact_int64_diffs=0 tamper_1bit_diffs=1001`

---

## 3. Pillar 2 — Live 48-SM Blackwell GB10 VFIO `HMMA.16816.F32.BF16` Benchmark

- **Driver:** [`fmm_gb10_block_hmma.om`](file:///Users/drakestapleton/workspace/omega-principia/experiments/fmm_silicon_lowering/src/fmm_gb10_block_hmma.om) (`SHA-256: 45b898672ae33e9ad3dc7fca4d4d42708092468582c29378aea3dcac71803c86`, `omega-inspector --strict --json`: `CLEAN`, `rc=0`, `max_regs=13`, `reg_over=0`; static ELF `45,424` bytes, `readelf -d`: `There is no dynamic section in this file.`, binary `SHA-256: 7ccad5dbeae180741610356996e2116c533566905b9794cbca4818dc52f85a22`).
- **Serialization & Safety:** Executed under `flock /tmp/math-8h-gpu.lock` with explicit `CLAIM`/`RELEASE` posted to `~/handoffs/BOARD.md`, healthy VFIO holder PID `90857` untouched (`VFIO_HOLDER_90857=ALIVE`), `NVIDIA_MODS=0`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`.

| Workload | Matrix Shape (`M x K x N`) | `payload_bytes` | Dense `gpu_us` | Dense `total_us` | FMM `gpu_us` (sum of `R`) | FMM `total_us` | Exact `0-diff` | 1-Bit Tamper Diffs | Fault |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Strassen `<2,2,2:7>` (`B=256`) | `512 x 512 x 512` | `2,097,152` | `1,657` | `29,843` | `858` (`7x` warm) | `41,285` | `0` | `65,119` | `0x00000000` |
| Strassen `<2,2,2:7>` (`B=512`) | `1024 x 1024 x 1024` | `8,388,608` | `4,682` | `95,715` | `5,675` (`7x 512^3`) | `164,777` | `0` | `260,967` | `0x00000000` |
| Wave 28 `<3,4,6:54>` (`B=128`) | `384 x 512 x 768` | `2,359,296` | `936` | `26,706` | `6,396` (`54x 128^3`) | `81,954` | `0` | `16,173` | `0x00000000` |

- **Honest Engineering Verdict on GB10 SM121 `HMMA`:**
  1. **Bit-Exact Silicon Correctness:** All three workloads achieve `0` diffs across up to `1,048,576` FP32 outputs on live 48-SM `HMMA.16816.F32.BF16` hardware, and 1-bit `W[0]` tampering is caught cleanly (`65,119`, `260,967`, and `16,173` diffs).
  2. **Why Sequential Host-Dispatched FMM Loses on GB10:** Direct `1024 x 1024 x 1024` dense `HMMA` runs in `4,682 µs` (`458.7 GFLOP/s` on the non-SMEM baseline kernel across all 48 SMs), whereas `7` sequential `512^3` Strassen launches take `5,675 µs` (`810.7 µs/launch`) because `512 / 16 = 32` CTAs under-utilizes `48` SMs by `33%`, and `54` sequential `128^3` launches (`gx = 8` CTAs, `83%` idle SMs) hit the `~100 µs/launch` VFIO doorbell floor (`6,396 µs` vs `936 µs`). Host BF16 packing + 512 KB chunked `/tmp/omega_vfio_kern.shm` transfers add `91 ms` (dense) vs `159 ms` (Strassen `7x`).
  3. **Omega Engineering Path to Win on GB10:** Replacing sequential host-dispatched `R` launches with a **single batched 48-SM persistent SM121 kernel** (dispatching all `R` products in 1 launch) plus **device-resident VRAM `Z_T` add/sub kernels** (zero SHM round-trips) eliminates both SM under-utilization and the `R x 100 µs` VFIO launch tax, enabling `Z_T` `<3,4,6:54>` (`-25%` tensor-core cycles) to beat direct dense `HMMA` at `B >= 1024`.

---

## 4. Pillar 3 — Standalone Zero-Mathlib Lean 4.36.0 Block-Lifting Theorem

- **File:** [`FmmBlockLifting.lean`](file:///Users/drakestapleton/workspace/omega-principia/experiments/fmm_silicon_lowering/lean/FmmBlockLifting.lean)
- **SHA-256:** `898d00e17026054eb5a01b6d4466fcddb9e148f1c0a46d9621e8f5e783874f24`
- **Compiler:** Spark `~/.elan/bin/lean` (Lean 4.36.0, aarch64-unknown-linux-gnu)
- **Exit Code:** `LEAN_EXIT=0` (`0` errors, `0` warnings, `0 sorry`, `0 native_decide`, zero Mathlib, zero `Classical.choice`, zero custom axioms)
- **Axioms:** `axioms: [propext, Quot.sound]` (`wave28_346_54_savings` and `neg_ctrl_zt_no_half_denom` depend on zero axioms `[]`)
- **Key Proved Theorems:**
  - `nc_bilinear_lift_sound`: Any pure-`Z_T` bilinear scheme satisfying the exact integer tensor identity computes the exact matrix product over every associative non-commutative ring `NCRing S`.
  - `block_bilinear_lift_sound`: Corollary for `Mat B R` for every block size `B >= 1` and every base ring `R` (including `Int` and `F_2`).
  - `strassen_tensor_valid` & `strassen_block_sound`: Machine-checked block soundness of Strassen `<2, 2, 2 : 7>` for all `B >= 1`.
  - `wave28_346_54_savings`: Exact `-25%` (`18` fewer block multiplications, `54 < 72`) for Wave 28 outer `<3, 4, 6 : 54>`.
- **Broken-Model Negative Controls:** `broken_model_controls: 5` (`negative_controls: 5` literal `neg_ctrl_*` theorems refuted by Lean 4.36.0):
  1. `neg_ctrl_strassen_1bit_tamper_fails`: 1-bit tamper in `W[0]` of Strassen `<2, 2, 2 : 7>` breaks `TensorValid`.
  2. `neg_ctrl_wave28_346_1bit_tamper_fails`: 1-bit tamper in `W[0]` of Wave 28 `<3, 4, 6 : 54>` breaks `TensorValid`.
  3. `neg_ctrl_block_noncomm_2x2`: Explicit `2 x 2` integer matrices `matX, matY : Mat 2 Int` with `matX * matY ≠ matY * matX`.
  4. `neg_ctrl_comm_identity_fails_blocks`: Commutative-only identity `A * B = B * A` fails on `Mat 2 Int`.
  5. `neg_ctrl_zt_no_half_denom`: `∀ x : ZT, 2 * x.toInt ≠ 1` (zero half-denominators, characteristic-free lifting to `Mat B F_2`).

---

## 5. AI Tooling Disclosure

I, M. Drake Stapleton, am the sole human author of this work. I used AI coding and proof-engineering tooling (Antigravity / Gemini) to assist with pure seeded `OM-2` and Omega NG ΩIR authoring, Spark benchmark orchestration, and Lean 4.36.0 proof drafting. Every static ELF binary, 20-core Grace NEON timing run, 48-SM GB10 VFIO `HMMA` run, `omega-inspector` scan, and Lean 4.36.0 theorem was machine-checked independently on live DGX Spark hardware with zero unverified claims.
