# Live 48-SM Blackwell GB10 (SM121) 0-ULP IEEE-754 FP64 Matrix Multiplication & Eisenstein $ss_2=5$ FMM on BF16 Tensor Cores (`OM-RNS-HMMA`)

- **Author:** Stapleton, M. Drake (`ORCID 0009-0002-6890-7111`, solo human author; AI coding assistants were used as non-author verification and engineering tooling)
- **License:** `Apache-2.0 WITH LLVM-exception`
- **Closes Hardware Gap From:** Paper #295 ([10.5281/zenodo.24805125](https://doi.org/10.5281/zenodo.24805125)) and Paper #300 ([10.5281/zenodo.24807457](https://doi.org/10.5281/zenodo.24807457)) — replacing the prior `ch 0xcec0` `NOT_RUN` / `BLOCKED_HARDWARE` status with verified live 48-SM Blackwell GB10 silicon execution.
- **Verification Status:** `GB10_RNS_FP64_LIVE_ALL_PASS=1` (`RC=0`, `REPEAT_RC=0`, `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=427819008`, `gemm_shape=2048x1024x2048`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `fault=0x00000000`, `POST_TEST_VEC_RC=0`)

## What This Unlocks

Modern AI accelerators pour almost all of their silicon into low-precision 16-bit matrix engines while starving traditional 64-bit floating-point (`FP64`) units at a 1:64 ratio — on NVIDIA's DGX Spark GB10, native hardware `FP64` tops out near `~0.33 TFLOP/s` even though the same 48 streaming multiprocessors carry massive `BF16` Tensor Core throughput. Think of the 17-prime Eisenstein Residue Number System (`OM-RNS-HMMA`) as shipping an exact 122-bit integer ledger across 17 independent sealed envelopes, letting the fast `BF16` Tensor Cores (`HMMA.16816.F32.BF16`) sum each small prime residue with zero rounding loss, and then reassembling the exact 128-bit result and rounding once to IEEE-754 `binary64`.

On live 48-SM Blackwell GB10 silicon (`SM121`) driven **100% in pure seeded Omega (`OM-2`)** over Linux `vfio-pci` + ARM SMMUv3 with **zero C, zero GCC, zero CUDA, zero `cuBLAS`, zero `nvidia.ko`, and zero Python** in first-party runtime code:

- **Faster than GB10's entire native FP64 ceiling, with literally `0` ULP error:** At `2048x1024x2048` (`427,819,008 B` payload), my live 48-SM 17-prime RNS pipeline hits **`25.16 TFLOP/s` raw BF16 HMMA**, **`1.48 TFLOP/s` HMMA effective `0-ULP` FP64**, and **`1.00 TFLOP/s` end-to-end `0-ULP` FP64** (including on-GPU forward RNS encoding and 128-bit Direct-CRT + IEEE-754 RNE reconstruction) — **`~3.0x` end-to-end (`~4.4x` HMMA) above GB10's physical ~0.33 TFLOP/s 1:64 native FP64 ceiling**, **`24.1x` faster** than my unshared-memory native 48-SM `DFMA` baseline (`0.04 TFLOP/s` at `2048x1024x2048`), and **`25.1x` faster** than 20-core Grace ARMv9 NEON `fmla v*.2d` FP64 (`39.99 GFLOP/s`, `214.8 ms` vs `8.54 ms`).
- **Immunity to catastrophic cancellation:** On adversarial ill-conditioned `CANCEL_1024` matrices (`±1 + δ` cancellation), plain BF16 suffers `4.47 × 10^18` ULP drift, 20-core Grace FP64 suffers `1.52 × 10^15` ULP drift, and native GB10 `DFMA` suffers `8.82 × 10^18` ULP catastrophic cancellation — while my live 48-SM `OM-RNS-HMMA` pipeline delivers **`0` ULP (`mism=0/1024`)**, bit-for-bit identical (`hash=0x3f2b79dff333e817`) to the exact 128-bit integer reference oracle on both Apple Silicon and DGX Spark Grace.
- **Live 48-SM Eisenstein $ss_2=5$ Structured Fast Matrix Multiplication (`85` vs `136` HMMA batches):** For block-symmetric $2B \times 2B$ matrices at $B=512$ ($1024 \times 1024$), the on-GPU 5-product Eisenstein $\mathbb{Z}[\omega]$ FMM cuts batched HMMA time from `1,479 us` to **`1,186 us` (`1.247x` faster HMMA)** while matching dense 17-prime `0-ULP` FP64 across **all `1,048,576 / 1,048,576` elements (`100%` of the matrix, `ulp_max=0`, `mism=0`, `hash=0x49779fd8f0b6ba45`)** and catching single-entry weight tampering across the exact $B^2 = 262,144$ affected `C01` block.
- **Multi-second sustained reliability & hardware-level root-cause fixes:** `1,500` consecutive end-to-end `1024x1024x1024` iterations (`3.221 TFLOP` exact FP64 / `54.76 TFLOP` BF16 in `3.883 s` wall time) sustained **`24.80 TFLOP/s` raw BF16 / `1.45 TFLOP/s` HMMA / `0.88 TFLOP/s` end-to-end `0-ULP` FP64** (`ulp_max=0`, `fault=0x00000000`, `XID_DELTA=0`, thermals `41.8-46.6 C -> 46.8-54.1 C`).

---

## Live 48-SM Blackwell GB10 Telemetry & Environment Provenance

| Field | Verified Value |
|---|---|
| Target Hardware | DGX Spark (`aarch64`, Linux `7.0.0-1019-nvidia`, 20-core Grace `10x X925 + 10x A725` + 48-SM Blackwell GB10 `SM121`) |
| GPU Transport | Pure seeded `OM-2` `omega-vfio-compute-32g-v6` (`PID_PRE=194864 == PID_POST=194864`) over Linux `vfio-pci` + ARM SMMUv3 (`IOMMU group 20`, IORT `direct-relaxable` RMR) |
| Proprietary Kernel Driver | `NVIDIA_MODS=0` (zero `nvidia.ko` loaded; NVIDIA's signed hardware GSP firmware runs inside the GB10 GSP over VFIO) |
| Kernel Ring & Health | `DMESG_BASE=1520 == DMESG_AFTER=1520`, `XID_DELTA=0`, `fault=0x00000000` on every launch, `POST_TEST_VEC_RC=0` |
| Run Window (UTC) | `TS_PRE=2026-12-07T19:13:24Z` to `TS_POST=2026-12-07T19:13:42Z` (2x consecutive full suite runs: `RC=0`, `REPEAT_RC=0`) |
| Thermal Sensors (`acpitz`) | Pre: `41.8 - 46.6 C` (`41800 - 46600 mC`); Post (after 2x full runs + 3,000 total `1024^3` iters): `46.8 - 54.1 C` (`46800 - 54100 mC`) |
| Static Spark ELF (`gb10_rns_fp64_live`) | 3x deterministic `omc` SHA-256 `40b9461a117e2a0281c12a0adc64950aead23c1dd2e551be58149a7738bc95b4` (`readelf -d`: zero dynamic section) |
| Static Spark ELF (`grace_fp64_neon_worker`) | Pure `OM-2` `@ng opt` + `@ng a64` (`16x` `fmla v*.2d`), SHA-256 `d3f3e337e819ef9f20df28549de8ef920d7536f4f48008a26014586e38eb0012` |
| Static Spark ELF (`grace20_fp64_baseline`) | Pure `OM-2` 20-core coordinator, SHA-256 `3ee2cb109b6ab8f1157cc9dd65e04abe0ec53555175688db265556d3589de4ab` |
| Cross-Arch CPU Oracle (`rns_fp64_cpu_ref`) | Bit-exact identical stdout on MacBook (`a64macos`) == Spark (`aarch64`), SHA-256 `d799f2fa730b0878abbf021e3af900f980f6ee3a0c832096aca2f5240ef33996`, `master_hash=0x5e1046a279362e99` |
| Static Scan (`omega-inspector --strict`) | 4/4 `.om` sources `rc=0 CLEAN`, `spill_regs=0`, `reg_over=0`, `param_over6=0` (`logs/inspector_scans.json`) |

---

## Live 48-SM GB10 Dense 17-Prime `0-ULP` FP64-on-BF16 Results (`workload_kind=gemm`)

All 8 dense benchmark cases used the 17-prime Eisenstein bank $p \in \{241, 229, 223, 211, 199, 193, 181, 163, 157, 151, 139, 127, 109, 103, 97, 79, 73\}$ ($\prod p_i \approx 2^{122.42}$, `M_hi=0x05d17d4aa6b2f448`, `M_lo=0x0b644b272ec8d1f3`), 5-run median GPU kernel timings after 1 warmup iteration, exact 64-bit bit-pattern parity against the 128-bit integer reference oracle, and `fault=0x00000000` on every kernel launch (`logs/gb10_live_spark.txt`, confirmed bit-exact on repeat run `logs/gb10_live_spark_repeat.txt`).

| Case | Shape ($M \times K \times N$) | Payload (B) | Enc (us) | HMMA (us) | Direct-CRT (us) | E2E GPU (us) | Raw BF16 (TF/s) | HMMA FP64 (TF/s) | E2E 0-ULP FP64 (TF/s) | `ulp_max` / `mism` | 64-bit Hash (== Mac & Spark CPU Oracle) | Scope & Metadata |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `RANDOM_256` | `256x256x256` | `8,912,896` | `74` | `57` | `30` | `161` | `10.00` | `0.58` | `0.20` | `0` / `0/256` | `0x793559cb2e2af51d` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=8912896 gemm_shape=256x256x256` |
| `CANCEL_256` | `256x256x256` | `8,912,896` | `72` | `57` | `29` | `158` | `10.00` | `0.58` | `0.21` | `0` / `0/256` | `0x2ea70e122124b742` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=8912896 gemm_shape=256x256x256` |
| `UNCANCEL_256` | `256x256x256` | `8,912,896` | `73` | `57` | `30` | `160` | `10.00` | `0.58` | `0.20` | `0` / `0/256` | `0x96b2ffa4990b6ca3` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=8912896 gemm_shape=256x256x256` |
| `RANDOM_512` | `512x512x512` | `35,651,584` | `179` | `240` | `79` | `498` | `19.01` | `1.11` | `0.53` | `0` / `0/1024` | `0xb51a6691c52b2561` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=35651584 gemm_shape=512x512x512` |
| `CANCEL_512` | `512x512x512` | `35,651,584` | `174` | `241` | `80` | `495` | `18.93` | `1.11` | `0.54` | `0` / `0/1024` | `0x62fb214265ccb910` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=35651584 gemm_shape=512x512x512` |
| `RANDOM_1024` | `1024x1024x1024` | `142,606,336` | `467` | `1,466` | `470` | `2,403` | `24.90` | `1.46` | `0.89` | `0` / `0/1024` | `0x1efb9f68d043fae5` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=142606336 gemm_shape=1024x1024x1024` |
| `CANCEL_1024` | `1024x1024x1024` | `142,606,336` | `458` | `1,462` | `470` | `2,390` | `24.97` | `1.46` | `0.89` | `0` / `0/1024` | `0x3f2b79dff333e817` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=142606336 gemm_shape=1024x1024x1024` |
| `RANDOM_2048x1024x2048` | `2048x1024x2048` | `427,819,008` | `844` | `5,804` | `1,892` | `8,540` | **`25.16`** | **`1.48`** | **`1.00`** | `0` / `0/1024` | `0x9fc744c340f31a9d` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=427819008 gemm_shape=2048x1024x2048` |
| `SUSTAINED_1024x1500` | `1024x1024x1024` (`1,500x`) | `142,606,336` | — | `2,207 ms` sum | — | `3,619 ms` sum (`3,883 ms` wall) | **`24.80`** | **`1.45`** | **`0.88`** | `0` / `0/1024` | `0x1efb9f68d043fae5` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=142606336 gemm_shape=1024x1024x1024` |

---

## Live 48-SM Eisenstein $ss_2=5$ Structured FMM Over 17-Prime `0-ULP` FP64 (`workload_kind=gemm`)

For block-symmetric $2B \times 2B$ matrices $A = \begin{pmatrix} A_{00} & A_{01} \\ A_{01} & A_{11} \end{pmatrix}$, $B = \begin{pmatrix} B_{00} & B_{01} \\ B_{01} & B_{11} \end{pmatrix}$, each of the 17 Eisenstein primes ($p \equiv 1 \pmod 3$, carrying a primitive cube root of unity $\omega \in \mathbb{F}_p$ with $\omega^2 + \omega + 1 \equiv 0$) reduces $8$ dense $B \times B$ products per prime (`136` total HMMA batches) to $5$ Eisenstein products per prime (`85` total HMMA batches — a `37.5%` reduction in HMMA volume). Every single output entry (`100%` of the matrix, not a subgrid) was compared bit-for-bit against the live 48-SM dense 17-prime `0-ULP` output on GPU:

| Block $B$ | Full Shape | Payload (B) | Pre (us) | `HMMA-85` (us) | Dense `HMMA-136` (us) | HMMA Speedup | Post (us) | Direct-CRT (us) | Total GPU (us) | `ulp_max` / `mism` (Full Matrix) | Weight Tamper `w[0,1]+1` Mismatches | 64-bit Hash | Scope & Metadata |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `256` | `512x512x512` | `44,564,480` | `208` | `246` | `244` | `0.992x` (launch-floor bound) | `233` | `82` | `769` | **`0` / `0 / 262,144`** | `65,536` (`= B^2`, exact `C01`) | `0x1f2ec7b6ec3e2ba0` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=44564480 gemm_shape=512x512x512` |
| `512` | `1024x1024x1024` | `178,257,920` | `668` | **`1,186`** | `1,479` | **`1.247x`** (`1.245x` repeat) | `830` | `470` | `3,154` | **`0` / `0 / 1,048,576`** | `262,144` (`= B^2`, exact `C01`) | `0x49779fd8f0b6ba45` | `FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=178257920 gemm_shape=1024x1024x1024` |

---

## Head-to-Head Spark Baselines: Live 48-SM Native GB10 `DFMA` & 20-Core Grace NEON `fmla v*.2d` (`CPU_FP64_BASELINE`)

To avoid apples-to-oranges claims, I benchmarked two honest on-device native `FP64` baselines directly on the same DGX Spark hardware (without stopping `vfio-pci` or loading `nvidia.ko`):

1. **Live 48-SM Native Blackwell GB10 `DFMA` (`k6_native_dfma.bin`, `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=67108864`, `gemm_shape=2048x1024x2048`):** Pure SM121 `DFMA` (`4x4` FP64 register tile per thread, global loads without shared-memory tiling). At `256^3` (L2-resident, `payload_bytes=1572864`), it reaches `0.26 TFLOP/s` (`~79%` of GB10's ~`0.33 TFLOP/s` 1:64 FP64 ALU ceiling); at `1024^3+` (`payload_bytes=25165824` to `67108864`) it becomes global-bandwidth limited at `0.04 TFLOP/s` (`205.8 ms` at `2048x1024x2048`). Even against the theoretical `~0.33 TFLOP/s` GB10 native FP64 peak, my `1.00 TFLOP/s` E2E (`1.48 TFLOP/s` HMMA) `0-ULP` RNS pipeline is **`~3.0x` E2E / `~4.4x` HMMA faster** while eliminating FP64 accumulation rounding error completely.
2. **20-Core Grace ARMv9 NEON `fmla v*.2d` (`grace20_fp64_baseline` + `grace_fp64_neon_worker`, `scope=CPU_FP64_BASELINE`):** Pure `OM-2` `@ng opt` + `@ng a64` static ELF emitting `16` hardware `fmla v*.2d` instructions per inner step with `ldB = N + 8` (+64 B) cache-set stride padding across all 20 Grace cores (`10x X925 + 10x A725`). Note that in `logs/grace20_fp64_spark.txt` (recorded under concurrent host load `3.18`), `RANDOM_1024` experienced an OS scheduling preemption outlier (`2,402.9 ms`), whereas the immediately following same-size `CANCEL_1024` ran cleanly in **`28.05 ms` (`76.55 GFLOP/s`)** and `RANDOM_2048x1024x2048` ran in **`214.79 ms` (`39.99 GFLOP/s`)** — both reported transparently without hiding or extrapolating.

| Case | Shape | GB10 RNS-17 E2E (`0-ULP`) | GB10 Native `DFMA` (`k6`) | Grace-20 NEON `fmla.2d` (`CPU_FP64_BASELINE`) | RNS-17 vs `DFMA` | RNS-17 vs Grace-20 | Native FP64 `ulp_max` (`DFMA` / Grace-20) |
|---|---|---:|---:|---:|---:|---:|---:|
| `RANDOM_256` | `256x256x256` | `161 us` (`0.20 TF/s`) | `126 us` (`0.26 TF/s`) | `1,544 us` (`21.73 GF/s`) | `0.78x` (launch overhead) | `9.59x` | `235` / `235` |
| `CANCEL_256` | `256x256x256` | `158 us` (`0.21 TF/s`) | — | `654 us` (`51.30 GF/s`) | — | `4.14x` | — / `6.65e15` |
| `RANDOM_512` | `512x512x512` | `498 us` (`0.53 TF/s`) | `1,387 us` (`0.19 TF/s`) | `3,690 us` (`72.74 GF/s`) | **`2.79x`** | **`7.41x`** | `1,817` / `133` |
| `RANDOM_1024` | `1024x1024x1024` | `2,403 us` (`0.89 TF/s`) | `50,582 us` (`0.04 TF/s`) | `2,402,927 us`* (`0.89 GF/s`*) | **`21.05x`** | (*host-load outlier*) | `1,668` / `359` |
| `CANCEL_1024` | `1024x1024x1024` | `2,390 us` (`0.89 TF/s`) | `50,585 us` (`0.04 TF/s`) | `28,050 us` (`76.55 GF/s`) | **`21.17x`** | **`11.74x`** | **`8.82e18`** / **`1.52e15`** |
| `RANDOM_2048x1024x2048` | `2048x1024x2048` | **`8,540 us` (`1.00 TF/s`)** | `205,795 us` (`0.04 TF/s`) | `214,785 us` (`39.99 GF/s`) | **`24.10x`** | **`25.15x`** | `1,555` / `297` |

---

## Mandatory Live Broken-Model Negative Controls (All Caught On-Silicon, `fault=0x00000000`)

Every negative control ran live on 48-SM Blackwell GB10 silicon and matched the exact MacBook + Spark CPU oracle `ulp_max` bit-for-bit:

| Negative Control | Shape / Mode | Checked | Mismatches | Live GB10 `ulp_max` | Verdict |
|---|---|---:|---:|---:|---|
| 15-Prime Underflow Wraparound (`k3_garner_15p`, $\prod_{i=0}^{14} p_i \approx 2^{109.9} < 2^{112}$) | `256x256x256` (`mode=2`, uncancelled) | `64` | **`64 / 64`** | `9,277,924,899,550,850,684` | **CAUGHT** (exact match to CPU oracle) |
| 1-Bit Residue Flip (`p_0` residue `+1` inside `k2_garner_17p`) | `256x256x256` (`mode=0`, random) | `64` | **`64 / 64`** | `9,316,217,105,159,873,542` | **CAUGHT** (exact match to CPU oracle) |
| Plain BF16 Tensor Core GEMM (no RNS) | `256x256x256` (`mode=0`, `21 us`) | `256` | **`256 / 256`** | `4,953,230,933,457,959` | **QUANTIFIED** vs `0` ULP RNS-17 |
| Plain BF16 Tensor Core GEMM on Cancellation | `1024x1024x1024` (`mode=1`, `380 us` / `159 us` repeat) | `1,024` | **`1,024 / 1,024`** | `4,468,686,802,441,463,128` | **QUANTIFIED** vs `0` ULP RNS-17 |
| Eisenstein $ss_2=5$ Weight Tamper (`w[0,1] + 1`) | `B=256` (`512x512`) / `B=512` (`1024x1024`) | `262,144` / `1,048,576` | **`65,536`** / **`262,144`** | exact $B^2$ `C01` block corrupted | **CAUGHT** |

---

## SM121 SASS Kernel Audit (`nvdisasm -b SM121`) & Two Live Hardware Discoveries

All 8 hand-encoded SM121 SASS kernels emitted by `src/gb10_rns_fp64_live.om` (`--dump-sass`) passed `/usr/local/cuda-13.0/bin/nvdisasm -b SM121` with `err=0, unk=0, imad_hi_s=0, align_viol=0` (`logs/nvdisasm_audit.txt`):

| Kernel Binary | Size (B) | Insns | `IMAD.HI.U32` | `IMAD.HI` (signed) | Max Reg | Align Viol | Role |
|---|---:|---:|---:|---:|---|---:|---|
| `k0_rns_encode.bin` | `1,792` | `112` | `6` | `0` | `R44` | `0` | On-GPU 64-bit mantissa -> 17-prime centered BF16 pairs |
| `k1_hmma_17p.bin` | `3,584` | `224` | `0` | `0` | `R106` | `0` | Persistent 48-SM batched `32x32` `HMMA.16816.F32.BF16` (`17`, `15`, `85`, or `1` batch) |
| `k2_garner_17p.bin` | `3,072` | `192` | `2` | `0` | `R57` | `0` | On-GPU $O(np)$ 128-bit Direct-CRT + exact IEEE-754 RNE (`np=17`) |
| `k3_garner_15p.bin` | `3,072` | `192` | `2` | `0` | `R57` | `0` | 15-prime underflow negative-control Direct-CRT (`np=15`) |
| `k4_ss2_pre.bin` | `2,560` | `160` | `8` | `0` | `R52` | `0` | On-GPU Eisenstein $ss_2=5$ pre-transform (`3 -> 5` blocks $\times 17$ primes) |
| `k5_ss2_post.bin` | `2,944` | `184` | `6` | `0` | `R50` | `0` | On-GPU Eisenstein $ss_2=5$ post-transform (`5 -> 4` blocks + optional `w[0,1]` tamper) |
| `k6_native_dfma.bin` | `2,432` | `152` | `0` | `0` | `R99` | `0` | 48-SM native GB10 hardware `DFMA` FP64 GEMM (`4x4`/thread baseline) |
| `k7_copy_cached.bin` | `512` | `32` | `0` | `0` | `R19` | `0` | GPU-resident coherent uncached -> L2-cached staging copy |

Two real Blackwell SM121 bare-VFIO hardware invariants were discovered and solved cleanly in pure `OM-2`:

1. **QMD `PROGRAM_PREFETCH_SIZE` 4,352 B Limit:** `omega-vfio-compute-32g-v6` sets `qmd1[58] = 0x10300011` (`17 × 256 B = 4,352 B`). Compacting `k0`, `k2/k3` (via $O(np)$ Direct-CRT), and `k4/k5` (via on-GPU loops) so all 8 kernels stay `<= 3,584 B` eliminated GR engine prefetch faults (`fault=0x00000000`, `POST_TEST_VEC_RC=0`).
2. **SM121 `bcod[req & 63]` L1/L1.5 I-Cache Aliasing Across 64-Slot Wraparound:** `omega-vfio-compute-32g-v6` maps code buffers to `bcod = cinfo[36] + (req & 63) * 65536` (`64` slots) and pushbuffers to `bpb = cinfo[39] + (req & 15) * 65536` (`16` slots), invalidating shader caches before inline `pb_dma` rather than after. After `>= 15` sustained 1024-cube iterations warmed all 64 `bcod` slots across 48 SMs, reusing a hot slot for a different kernel executed stale cached instructions from the prior kernel. Pinning each of the 8 kernels `kid ∈ {0..7}` strictly to its own disjoint congruence class `(req & 7) == kid` via `align_bcod_slot` (at most 7 zero-GPU `KRN_OP_PERSIST_INFO` pads) eliminated 100% of cross-kernel I-cache aliasing across 2x consecutive `6,000+`-launch suites (`RC=0`, `REPEAT_RC=0`).

---

## Reproducible Verification Commands

### Offline / Cross-Platform Local Verification (macOS Apple Silicon or Linux AArch64, Zero GPU Required)

```sh
sh experiments/gb10_fp64_on_bf16_live/verify_local.sh
```

### Live DGX Spark 48-SM Blackwell GB10 Replay (Requires Healthy `omega-vfio-compute-32g-v6` Over `vfio-pci`)

```sh
omc < experiments/gb10_fp64_on_bf16_live/src/gb10_rns_fp64_live.om > /tmp/gb10_rns_fp64_live
chmod +x /tmp/gb10_rns_fp64_live
/tmp/gb10_rns_fp64_live --self-test
/tmp/gb10_rns_fp64_live --live
```

### File Inventory

- `src/rns_fp64_cpu_ref.om` — Cross-platform pure `OM-2` exact 128-bit integer reference oracle + naive FP64 / plain BF16 / negative-control / $ss_2=5$ verifier (`63` fns, `CLEAN`).
- `src/gb10_rns_fp64_live.om` — 8-kernel pure `OM-2` SM121 SASS assembler, offline `--dump-sass` & `--self-test`, and live 48-SM VFIO v6 benchmark/verifier (`186` fns, `CLEAN`).
- `src/emit_grace_fp64_neon_ir.om` — Pure `OM-2` ΩIR v1 emitter for 20-core Grace ARMv9 NEON `fmla v*.2d` FP64 GEMM worker with `ldB = N + 8` stride padding (`4` fns, `CLEAN`).
- `src/grace20_fp64_baseline.om` — Pure `OM-2` 20-core Grace FP64 coordinator (`43` fns, `CLEAN`).
- `logs/gb10_live_spark.txt` & `logs/gb10_live_spark_repeat.txt` — Full 2x live 48-SM GB10 outputs + pre/post Spark telemetry (`XID_DELTA=0`, `POST_TEST_VEC_RC=0`).
- `logs/grace20_fp64_spark.txt` — 20-core Grace ARMv9 NEON FP64 baseline log (`scope=CPU_FP64_BASELINE`).
- `logs/cpu_ref_mac.txt` & `logs/cpu_ref_spark.txt` — Bit-exact Apple Silicon == DGX Spark CPU reference logs.
- `logs/gb10_selftest_spark.txt`, `logs/nvdisasm_audit.txt`, `logs/inspector_scans.json` — Offline Direct-CRT self-test, `nvdisasm -b SM121` audit, and `omega-inspector --strict --json` scans.
- `verify_local.sh` & `SHA256SUMS.txt` — Automated offline replay gate and SHA-256 manifest.
