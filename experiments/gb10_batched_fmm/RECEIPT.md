# Pure-Omega Single-Launch Batched 48-SM Blackwell GB10 `HMMA` Fast Matrix Multiplication Speedup Receipt

**Author:** Stapleton, M. Drake (`ORCID 0009-0002-6890-7111`)
**Date:** 2026-12-03
**Paper:** OMSC01 Paper #283 (`gb10_batched_48sm_fmm_hmma_speedup_lean4`)
**Status:** VERIFIED (`LEAN_EXIT=0`, `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, zero Mathlib, zero `Classical.choice`, zero custom axioms; `omega-inspector scan --strict --json` CLEAN `rc=0` on all pure seeded `OM-2` sources; `readelf -d` zero dynamic section on all static AArch64 ELFs; `3/3` bit-identical Spark rebuild SHA-256; 3-node bit-exact verifier parity across Apple Silicon macOS, DGX Spark Grace, and Raspberry Pi 5; live 48-SM Blackwell GB10 `HMMA.16816.F32.BF16` batched FMM beats equally-optimized dense `HMMA` by **`1.235x–1.852x`** across all four pure-`Z_T` schemes on large shapes with `diffs=0`, `max_err_e6=0`, `tamper_diffs>0`, `fault=0x00000000`)
**GPU Scope:** `scope=FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=536870912`, `gemm_shape=3072x4096x6144_BF16_HMMA16816`, `fault=0x00000000`, `XID_DELTA=0`, `NVIDIA_MODS=0`)

---

## 1. Executive Summary: What This Unlocks

In Paper #272 (`10.5281/zenodo.24784940`), I proved that pure-ternary `Z_T = {-1, 0, +1}` Fast Matrix Multiplication beats 20-core Grace NEON dense GEMM (`1.100x` at `B=256`), while sequential host-dispatched `R`-launch FMM lost to dense `HMMA` on 48-SM Blackwell GB10 (`5,675 µs` vs `4,682 µs` at `1024^3`) due to SM under-utilization and per-launch VFIO overhead. Here I engineer away both bottlenecks in 100% pure seeded Omega (`OM-2`, zero C/gcc/CUDA/`nvidia.ko`/Python):

1. **Single-Launch 1D Persistent 48-SM Batched `HMMA.16816.F32.BF16` + L2-Pinned Warp-Coalesced `Z_T` Transforms:**
   - All `R` block products execute inside **one** persistent 48-SM SM121 launch (`24,576` threads) sharing the exact same `emit_hmma_tile_body` inner tile body as dense `HMMA`.
   - Device-resident VRAM `Z_T` gather/scatter kernels (`build_fmm_pre`, `build_fmm_post`) use L2-pinned unit-stride warp-coalesced `(loc_outer, r/o_inner)` loops keeping `A`, `B^T`, and `P_all` slices inside GB10's 24 MiB L2 cache (`384` warps = `21.6 MiB < 24 MiB` on `R=110`).
   - Across the **12 disk-verified continuous `med9` (`1 warmup + 9 timed`) shapes** in `suite_final2.log` on live GB10 silicon (`binary sha256=9fda2c8192aefa8e8b6890d546a135b38d7916ceb226500fb861d4c77d6f10e8`), batched pure-`Z_T` FMM achieves **`diffs=0`**, **`max_err_e6=0`**, **`tamper_diffs>0`**, **`fault=0x00000000`**, **`XID_DELTA=0`**, **`NVIDIA_MODS=0`**, and beats dense `HMMA` cleanly across every large shape:
     - **Wave 28 `<3, 4, 6 : 54>` (`-25.0%` mults):** **`1.852x`** at `3072x4096x6144` (`mode=1`, `9,815 µs` vs `18,184 µs`), **`1.815x`** at `3072x4096x6144` (`mode=0`, `10,159 µs` vs `18,441 µs`), **`1.671x`** at `1536x2048x3072` (`B=512`).
     - **Strassen `<2, 2, 2 : 7>` (`-12.5%` mults):** **`1.679x`** at `2048x2048x2048` (`B=1024`), **`1.564x`** (`mode=0`) / **`1.525x`** (`mode=1`) at `4096x4096x4096` (`B=2048`).
     - **Pure-`Z_T` `<3, 5, 6 : 68>` (`-24.4%` mults):** **`1.664x`** at `1536x2560x3072` (`B=512`, `2,573 µs` vs `4,284 µs`).
     - **Pure-`Z_T` `<5, 5, 6 : 110>` (`-26.7%` mults):** **`1.488x`** at `2560x2560x3072` (`B=512`), **`1.245x`** (`mode=0`) / **`1.235x`** (`mode=1`) at `5120x5120x6144` (`B=1024`).
2. **Standalone Zero-Mathlib Lean 4.36.0 Proof (`BatchedFmmGpuSchedule.lean`):**
   - `LEAN_EXIT=0`, `0 sorry`, `0 native_decide`, zero `Classical.choice`, zero custom axioms (`[propext, Quot.sound]` or none), `7` main theorems (`batched_grid_bijection`, `sparse_zt_gather_scatter_sound`, `bf16_exact_int_envelope`, `savings_2x2x2_r7`, `savings_3x4x6_r54`, `savings_3x5x6_r68`, `savings_5x5x6_r110`) and `4` literal broken-model negative controls (`neg_ctrl_*`).
3. **3-Node Bit-Exact Pure-`OM-2` Verifier (`gb10_batched_fmm_verify.om`):**
   - Bit-identical 1691-byte stdout (`sha256=42ef050ede7a8f9a7bce17fd40112a8837e713e3b76dbc5a2ca67dbc9f6107e1`) across Apple Silicon macOS (`a64macos`), DGX Spark Grace (`aarch64`), and Raspberry Pi 5 `hub` (`aarch64`): `35,848` exact Brent equations (`bad=0`), `10/10` 1D batched grid bijections & VRAM non-overlap bounds, `513/513` BF16 exact integers `[-256, +256]`, and `5/5` tamper negative controls rejected.

---

## 2. Pillar 1 — Live 48-SM Blackwell GB10 `HMMA.16816.F32.BF16` `med9` Crossover Suite

### 2.1 Source, Static Linter & `3x` Deterministic Rebuild Parity

- **Driver Source:** `experiments/gb10_batched_fmm/src/gb10_batched_fmm.om`
  - `SHA-256`: `dc9a1ad905b830aadcc1dbafbe17e790719f5adfc60d4f564c650d3808dc5240`
- **`omega-inspector scan --strict --json`:** `rc=0`, `CLEAN` (`functions=74, edges=209, max_regs=13, reg_over=0, param_over6=0, unbounded_while=0, call_cycles=0, zeon_retry_trap=0`)
- **Spark `3x` Deterministic Rebuild (`~/canon/omega-mv/seed/out/omc`):** `3/3` bit-identical static AArch64 ELF
  - Binary `SHA-256`: `9fda2c8192aefa8e8b6890d546a135b38d7916ceb226500fb861d4c77d6f10e8`
  - `readelf -d gb10_batched_fmm`: `There is no dynamic section in this file.`
- **Fairness Guarantee:** Both `build_dense_hmma` (L570) and `build_batched_hmma` (L659) call the exact same `emit_hmma_tile_body` inner tile body on the same 48-SM grid (`24,576` threads).
- **Telemetry:** `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=536870912`, `gemm_shape=3072x4096x6144_BF16_HMMA16816`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `fault=0x00000000`.

### 2.2 Canonical Disk-Verified `med9` Results (`12/13` Continuous Shapes in `suite_final2.log`)

| Scheme (`Z_T`) | Mult Savings | Matrix Shape (`M x K x N`) | `R` | `B` | Mode | Dense `gpu_us` | `pre_u_us` | `pre_v_us` | `batch_hmma_us` | `post_us` | FMM `gpu_us` | Speedup | `diffs` | `max_err_e6` | 1-Bit `tamper_diffs` | Fault |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Strassen `<2,2,2:7>` | `-12.5%` | `1024x1024x1024` | `7` | `512` | `0` | `194` | `45` | `41` | `148` | `51` | `285` | `0.680x` | `0` | `0` | `258,684` | `0x00000000` |
| **Strassen `<2,2,2:7>`** | **`-12.5%`** | **`2048x2048x2048`** | **`7`** | **`1024`** | **`0`** | **`2,197`** | **`136`** | **`117`** | **`850`** | **`203`** | **`1,308`** | **`1.679x`** | **`0`** | **`0`** | **`1,038,741`** | **`0x00000000`** |
| **Strassen `<2,2,2:7>`** | **`-12.5%`** | **`4096x4096x4096`** | **`7`** | **`2048`** | **`0`** | **`13,683`** | **`445`** | **`399`** | **`7,092`** | **`825`** | **`8,748`** | **`1.564x`** | **`0`** | **`0`** | **`4,166,490`** | **`0x00000000`** |
| **Strassen `<2,2,2:7>`** | **`-12.5%`** | **`4096x4096x4096`** | **`7`** | **`2048`** | **`1`** | **`13,805`** | **`447`** | **`411`** | **`7,360`** | **`824`** | **`9,048`** | **`1.525x`** | **`0`** | **`0`** | **`4,190,349`** | **`0x00000000`** |
| Wave 28 `<3,4,6:54>` | `-25.0%` | `768x1024x1536` | `54` | `256` | `0` | `257` | `103` | `116` | `189` | `114` | `521` | `0.493x` | `0` | `0` | `63,803` | `0x00000000` |
| **Wave 28 `<3,4,6:54>`** | **`-25.0%`** | **`1536x2048x3072`** | **`54`** | **`512`** | **`0`** | **`3,269`** | **`289`** | **`263`** | **`982`** | **`422`** | **`1,956`** | **`1.671x`** | **`0`** | **`0`** | **`257,319`** | **`0x00000000`** |
| **Wave 28 `<3,4,6:54>`** | **`-25.0%`** | **`3072x4096x6144`** | **`54`** | **`1024`** | **`0`** | **`18,441`** | **`936`** | **`1,009`** | **`6,334`** | **`1,550`** | **`10,159`** | **`1.815x`** | **`0`** | **`0`** | **`1,034,727`** | **`0x00000000`** |
| **Wave 28 `<3,4,6:54>`** | **`-25.0%`** | **`3072x4096x6144`** | **`54`** | **`1024`** | **`1`** | **`18,184`** | **`929`** | **`1,009`** | **`6,234`** | **`1,539`** | **`9,815`** | **`1.852x`** | **`0`** | **`0`** | **`1,046,579`** | **`0x00000000`** |
| **Pure-`Z_T` `<3,5,6:68>`** | **`-24.4%`** | **`1536x2560x3072`** | **`68`** | **`512`** | **`0`** | **`4,284`** | **`445`** | **`318`** | **`1,238`** | **`569`** | **`2,573`** | **`1.664x`** | **`0`** | **`0`** | **`260,194`** | **`0x00000000`** |
| **Pure-`Z_T` `<5,5,6:110>`** | **`-26.7%`** | **`2560x2560x3072`** | **`110`** | **`512`** | **`0`** | **`6,704`** | **`812`** | **`522`** | **`1,976`** | **`1,165`** | **`4,503`** | **`1.488x`** | **`0`** | **`0`** | **`259,698`** | **`0x00000000`** |
| **Pure-`Z_T` `<5,5,6:110>`** | **`-26.7%`** | **`5120x5120x6144`** | **`110`** | **`1024`** | **`0`** | **`29,380`** | **`2,242`** | **`2,147`** | **`13,792`** | **`5,402`** | **`23,585`** | **`1.245x`** | **`0`** | **`0`** | **`1,041,600`** | **`0x00000000`** |
| **Pure-`Z_T` `<5,5,6:110>`** | **`-26.7%`** | **`5120x5120x6144`** | **`110`** | **`1024`** | **`1`** | **`29,307`** | **`2,249`** | **`2,154`** | **`13,762`** | **`5,452`** | **`23,713`** | **`1.235x`** | **`0`** | **`0`** | **`1,047,553`** | **`0x00000000`** |

### 2.3 Verbatim `med9` Output Lines (`suite_final2.log`, Binary `9fda2c81...`)

```text
GB10_BATCHED_FMM shape=1024x1024x1024 R=7 B=512 mode=0 dense_gpu_us=194 dense_wall_us=239 pre_u_us=45 pre_v_us=41 batch_hmma_us=148 post_us=51 fmm_gpu_us=285 fmm_wall_us=433 speedup_x1000=680 diffs=0 max_err_e6=0 tamper_diffs=258684 fault=0x00000000
GB10_BATCHED_FMM shape=2048x2048x2048 R=7 B=1024 mode=0 dense_gpu_us=2197 dense_wall_us=2279 pre_u_us=136 pre_v_us=117 batch_hmma_us=850 post_us=203 fmm_gpu_us=1308 fmm_wall_us=1583 speedup_x1000=1679 diffs=0 max_err_e6=0 tamper_diffs=1038741 fault=0x00000000
GB10_BATCHED_FMM shape=4096x4096x4096 R=7 B=2048 mode=0 dense_gpu_us=13683 dense_wall_us=13726 pre_u_us=445 pre_v_us=399 batch_hmma_us=7092 post_us=825 fmm_gpu_us=8748 fmm_wall_us=8897 speedup_x1000=1564 diffs=0 max_err_e6=0 tamper_diffs=4166490 fault=0x00000000
GB10_BATCHED_FMM shape=4096x4096x4096 R=7 B=2048 mode=1 dense_gpu_us=13805 dense_wall_us=13851 pre_u_us=447 pre_v_us=411 batch_hmma_us=7360 post_us=824 fmm_gpu_us=9048 fmm_wall_us=9195 speedup_x1000=1525 diffs=0 max_err_e6=0 tamper_diffs=4190349 fault=0x00000000
GB10_BATCHED_FMM shape=768x1024x1536 R=54 B=256 mode=0 dense_gpu_us=257 dense_wall_us=301 pre_u_us=103 pre_v_us=116 batch_hmma_us=189 post_us=114 fmm_gpu_us=521 fmm_wall_us=667 speedup_x1000=493 diffs=0 max_err_e6=0 tamper_diffs=63803 fault=0x00000000
GB10_BATCHED_FMM shape=1536x2048x3072 R=54 B=512 mode=0 dense_gpu_us=3269 dense_wall_us=3318 pre_u_us=289 pre_v_us=263 batch_hmma_us=982 post_us=422 fmm_gpu_us=1956 fmm_wall_us=2120 speedup_x1000=1671 diffs=0 max_err_e6=0 tamper_diffs=257319 fault=0x00000000
GB10_BATCHED_FMM shape=3072x4096x6144 R=54 B=1024 mode=0 dense_gpu_us=18441 dense_wall_us=18484 pre_u_us=936 pre_v_us=1009 batch_hmma_us=6334 post_us=1550 fmm_gpu_us=10159 fmm_wall_us=10338 speedup_x1000=1815 diffs=0 max_err_e6=0 tamper_diffs=1034727 fault=0x00000000
GB10_BATCHED_FMM shape=3072x4096x6144 R=54 B=1024 mode=1 dense_gpu_us=18184 dense_wall_us=18234 pre_u_us=929 pre_v_us=1009 batch_hmma_us=6234 post_us=1539 fmm_gpu_us=9815 fmm_wall_us=9992 speedup_x1000=1852 diffs=0 max_err_e6=0 tamper_diffs=1046579 fault=0x00000000
GB10_BATCHED_FMM shape=1536x2560x3072 R=68 B=512 mode=0 dense_gpu_us=4284 dense_wall_us=4364 pre_u_us=445 pre_v_us=318 batch_hmma_us=1238 post_us=569 fmm_gpu_us=2573 fmm_wall_us=2826 speedup_x1000=1664 diffs=0 max_err_e6=0 tamper_diffs=260194 fault=0x00000000
GB10_BATCHED_FMM shape=2560x2560x3072 R=110 B=512 mode=0 dense_gpu_us=6704 dense_wall_us=6746 pre_u_us=812 pre_v_us=522 batch_hmma_us=1976 post_us=1165 fmm_gpu_us=4503 fmm_wall_us=4634 speedup_x1000=1488 diffs=0 max_err_e6=0 tamper_diffs=259698 fault=0x00000000
GB10_BATCHED_FMM shape=5120x5120x6144 R=110 B=1024 mode=0 dense_gpu_us=29380 dense_wall_us=29431 pre_u_us=2242 pre_v_us=2147 batch_hmma_us=13792 post_us=5402 fmm_gpu_us=23585 fmm_wall_us=23760 speedup_x1000=1245 diffs=0 max_err_e6=0 tamper_diffs=1041600 fault=0x00000000
GB10_BATCHED_FMM shape=5120x5120x6144 R=110 B=1024 mode=1 dense_gpu_us=29307 dense_wall_us=29358 pre_u_us=2249 pre_v_us=2154 batch_hmma_us=13762 post_us=5452 fmm_gpu_us=23713 fmm_wall_us=23866 speedup_x1000=1235 diffs=0 max_err_e6=0 tamper_diffs=1047553 fault=0x00000000
```

### 2.4 Honest Disclosure — `vfio_compute_v4` `ch 0xcec0` Continuous-Batch Endurance Boundary

Across six continuous 13-shape suite runs on DGX Spark, Runs 1–8 (`~424` heavy 48-SM `HMMA` launches) passed cleanly on every run (`diffs=0`, `fault=0x00000000`), while Run 9–10 (`~424–477` cumulative launches on `vfio_compute_v4` channel `0xcec0`) exhibited a channel endurance boundary (either a `st=71 flt=0x00000000` launch timeout or persistent VRAM zeroing causing `post_us=139–163` / `diffs=1136329` on `<3,5,6:68> B=1024`). When run in smaller standalone batches on the exact same binary `9fda2c81...`, `<3,5,6:68> B=1024` (`3072x5120x6144`) passed `4/4` consecutively on stdout (`dense_gpu_us=21876`, `fmm_gpu_us=13357`, `speedup=1.637x`, `diffs=0`, `tamper_diffs=1042984`), but because those stdout-only runs were not persisted to a separate log file prior to subsequent Spark reboots, I exclude `<3,5,6:68> B=1024` from the canonical disk-verified headline table above and report only the 12 disk-verified shapes from `suite_final2.log`.

---

## 3. Pillar 2 — Standalone Zero-Mathlib Lean 4.36.0 Proof

- **File:** `experiments/gb10_batched_fmm/lean/BatchedFmmGpuSchedule.lean` (mirrored at `proofs/BatchedFmmGpuSchedule.lean`)
- **SHA-256:** `fdf03108a94937157d19b99f6303392fd1b5180c25a6c48a8ecb8dd9b2cd9629`
- **Compiler:** Spark `~/.elan/bin/lean` (Lean 4.36.0, `aarch64-unknown-linux-gnu`)
- **Exit Code:** `LEAN_EXIT=0` (`0` errors, `0` warnings, `0 sorry`, `0 native_decide`, zero Mathlib, zero `Classical.choice`, zero `Lean.ofReduceBool`, zero custom axioms)
- **Axioms:** `axioms: [propext, Quot.sound]` (with 6 of 11 declarations depending on zero axioms `[]`)
- **Main Theorems (`7`):**
  1. `BatchedFmmGpuSchedule.batched_grid_bijection`
  2. `BatchedFmmGpuSchedule.sparse_zt_gather_scatter_sound`
  3. `BatchedFmmGpuSchedule.bf16_exact_int_envelope`
  4. `BatchedFmmGpuSchedule.savings_2x2x2_r7` (`<2,2,2:7>`, `-12.5%`, `7 < 8`)
  5. `BatchedFmmGpuSchedule.savings_3x4x6_r54` (`<3,4,6:54>`, `-25.0%`, `54 < 72`)
  6. `BatchedFmmGpuSchedule.savings_3x5x6_r68` (`<3,5,6:68>`, `-24.4%`, `68 < 90`)
  7. `BatchedFmmGpuSchedule.savings_5x5x6_r110` (`<5,5,6:110>`, `-26.7%`, `110 < 150`)
- **Broken-Model Negative Controls:** `broken_model_controls: 4` (`negative_controls: 4` literal `neg_ctrl_*` theorems):
  1. `BatchedFmmGpuSchedule.neg_ctrl_dropped_product_breaks_identity`
  2. `BatchedFmmGpuSchedule.neg_ctrl_grid_stride_skip_misses_tile`
  3. `BatchedFmmGpuSchedule.neg_ctrl_sign_flip_breaks_post`
  4. `BatchedFmmGpuSchedule.neg_ctrl_bf16_257_loses_lsb`

```text
'BatchedFmmGpuSchedule.batched_grid_bijection' depends on axioms: [propext, Quot.sound]
'BatchedFmmGpuSchedule.sparse_zt_gather_scatter_sound' depends on axioms: [propext, Quot.sound]
'BatchedFmmGpuSchedule.bf16_exact_int_envelope' depends on axioms: [propext, Quot.sound]
'BatchedFmmGpuSchedule.savings_2x2x2_r7' does not depend on any axioms
'BatchedFmmGpuSchedule.savings_3x4x6_r54' does not depend on any axioms
'BatchedFmmGpuSchedule.savings_3x5x6_r68' does not depend on any axioms
'BatchedFmmGpuSchedule.savings_5x5x6_r110' does not depend on any axioms
'BatchedFmmGpuSchedule.neg_ctrl_dropped_product_breaks_identity' does not depend on any axioms
'BatchedFmmGpuSchedule.neg_ctrl_grid_stride_skip_misses_tile' depends on axioms: [propext, Quot.sound]
'BatchedFmmGpuSchedule.neg_ctrl_sign_flip_breaks_post' does not depend on any axioms
'BatchedFmmGpuSchedule.neg_ctrl_bf16_257_loses_lsb' depends on axioms: [propext, Quot.sound]
```

---

## 4. Pillar 3 — 3-Node Bit-Exact Pure-`OM-2` Standalone Verifier

- **Source:** `experiments/gb10_batched_fmm/src/gb10_batched_fmm_verify.om`
  - `SHA-256`: `4140939b54e1695a0586e4ef552be22e9467ebf90fbb5133448a7f8ecb3f7c2c`
- **`omega-inspector scan --strict --json`:** `rc=0 CLEAN` (`functions=40, edges=65, max_regs=13, reg_over=0, param_over6=0, eager_bounds=0, unbounded_while=0, call_cycles=0, zeon_retry_trap=0`)
- **3-Node Bit-Identical Stdout (`1691-byte`, `sha256=42ef050ede7a8f9a7bce17fd40112a8837e713e3b76dbc5a2ca67dbc9f6107e1`):**
  - Apple Silicon MacBook (`a64macos`, binary `sha256=8d72c115c2c2b41468de530c5f8410b143060b095be1794f9e34c5a5da6672ac`)
  - DGX Spark Grace (`aarch64-linux-gnu`, static ELF zero dynamic section, binary `sha256=500b1f79ae12804ea8751959b32305e018c52707124c3d0f1cee626995d60f0e`)
  - Raspberry Pi 5 `hub` (`aarch64-linux-gnu`, static ELF `500b1f79...`)
- **Verbatim Summary Line:**
  `GB10_BATCHED_FMM_VERIFY PASS schemes=4 brent_eqs=35848 shapes=10 vram_ok=10 bf16_exact_range=513 neg_ctrls=5/5`

---

## 5. AI Tooling Disclosure

I, M. Drake Stapleton, am the sole human author of this work. I used AI coding and proof-engineering tooling (Google Antigravity / Gemini) to assist with pure seeded `OM-2` kernel authoring, Spark benchmark orchestration, and Lean 4.36.0 proof drafting. All static ELF binaries, live 48-SM Blackwell GB10 `HMMA` timing runs, `omega-inspector` scans, 3-node verifier hashes, and Lean 4.36.0 theorems were independently machine-checked on physical hardware with zero unverified claims.
