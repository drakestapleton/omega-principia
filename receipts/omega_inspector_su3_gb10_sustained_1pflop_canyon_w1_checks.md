# Audit Receipt — Live 48-SM Blackwell GB10 Sustained ~1-PFLOP Canyon Wave 1 (`su3_gb10_sustained_1pflop_canyon_w1`, Paper #488)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Silicon Scope & Fail-Closed Telemetry:** `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288` (Stage 1C) / `40501248` (Stage 1B), `gemm_shape=10x256x64x512_HMMA+8192x64B_NVFP4+4x1536x1536x112_OZAKI3`, `PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, `DMESG_BASE=1649`, `DMESG_AFTER=1649`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `fault=0x00000000`, `pre_tv=0`, `post_tv=0` (100% Pure Seeded Omega `OM-2` over Linux `vfio-pci` + ARM SMMUv3; zero `nvidia.ko`, zero CUDA, zero C/GCC, zero Python, zero Wolfram).

## 1. Live 48-SM GB10 Multi-Minute Sustained ~1-PFLOP & Stage 1B Batch 1 Telemetry
- **Sustained ~1-PFLOP Wave 1 (`gb10-1pflop-canyon-sustained-w1-v2`, `02:11:09Z -> 02:14:31Z`):**
  - Duration: `201.995 s` (`3 min 22 s`) wall / `199.022 s` GPU kernel (`98.5%` kernel duty cycle)
  - Cumulative work: `189.993 PFLOP-seconds` (`3,600` verified `OMMA.SF.SP.168128` launches × `65,536` iters × `805,306,368` FLOPs/iter = `189,995,609,279,692,800` FLOPs across `3,735` acknowledged VFIO hardware submissions `seq 3800047 -> 3803782`, `ack_post=3803782`)
  - Throughput: `954.642 TF/s` sustained kernel / `940.592 TF/s` sustained wall / `989.510 TF/s` peak across all 10 canyon β-waves (`β = 480, 93, 48, 24, 16, 12, 10, 8, 6.5, 6.0`)
  - Raw sensor telemetry (`experiments/ym_1pflop_canyon_gpu/logs/gb10_sustained_wave1_telemetry.txt`): pre-run `70 W` / `thermal_zone0 53.9°C` → steady `180 W` / `91.6°C` (`< 1.8%` droop Wave 0 `970.142 TF/s` → Wave 9 `952.924 TF/s`)
  - Exact controls: `10/10` exact `256x64x512` `HMMA.16816.F32.BF16` (`exact_diffs=0`, `186–209 us`, active `exp_mix64`); `40/40` NVFP4 3-arm sensitivity controls (`exact_sign_inv=1`, `xor 0x80000000`, `sentinel=0x04f4f403`).
- **Stage 1B Batch 1 (`gb10-1pflop-canyon-rg16-b1`, `12/12` live `16^4 -> 8^4 -> 4^4 -> 2^4` runs):**
  - `5,916,672` live Zero-CUDA `SU(3)` Ozaki-3 matmuls (`oz_flips=0`, `max_path <= 3e-7`), `ZERO_CONTACT_ASSERT max_direct_err=0.0` (`pos_ctrl=0.3506183`), `SOFTGAUSS_HK_SELF_TEST kB_sd=12.0785250` vs `12.0` (`+0.65%`), bare `k=0` SD `< 0.8%` on all 34 prepped lattices.
  - `β = 480`: 3-seed `sum6_L1 = 0.3484 / 0.2768 / 0.3026` (mean `0.3093 < 0.50`); `β = 48`: stochastic `hypHK_rec15` `beff4_L1 = +76.03` vs matched deterministic-polar `-518.2` (`> 594` positivity sign-flip).

## 2. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Zero `Classical.choice`)
- **Standalone Dual-Node Proof (`proofs/SU3GB10Sustained1PflopCanyonW1Law.lean`):**
  - SHA-256: `7c9917c44ad1ab583d3351f85af2765bc0a06c1b0ae0dd299dc4332b4c498071` (`192` lines, `11,636` bytes)
  - Verified byte-identically on BOTH DGX Spark Lean `4.36.0` (`0.59s`, `343.0 MiB` peak RSS `<= 1.5 GiB`, `0` swaps) AND MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`): `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0`
  - Byte-identical `#print axioms` output SHA-256 (Spark == MacBook): `2bd3a9c63cca659cd00ed9173c4cb672d5689a9178ca1a78fbb06b961f89d0eb`
  - `#print axioms` (`20/20` = `10` positive + `10` `neg_ctrl_01..10`): `18/20 []`, `2/20 [propext, Quot.sound]` (`axioms: [propext, Quot.sound]`, ZERO `Classical.choice`)
- broken_model_controls: 10 (`neg_ctrl_01_microkernel_512b_rejected_as_full_workload`, `neg_ctrl_02_nonzero_xid_delta_fails_telemetry_gate`, `neg_ctrl_03_swallowed_dmesg_zero_fails_base_guard`, `neg_ctrl_04_unacknowledged_vfio_seq_fails_sync_guard`, `neg_ctrl_05_short_burst_under_180s_fails_multi_minute_gate`, `neg_ctrl_06_nonzero_hmma_diff_breaks_bit_exact_gate`, `neg_ctrl_07_zero_contact_pos_ctrl_detects_leakage`, `neg_ctrl_08_beta48_polar_neg_ctrl_overshoots_negative`, `neg_ctrl_09_beta48_and_beta93_sum6_above_half_honestly_open`, `neg_ctrl_10_nonzero_sign_xor_mismatch_fails_nvfp4_control`, all refuted in Lean 4 kernel).

## 3. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-byte `OMSC01` Capsule Parity
- **All `6/6` Pure-`OM-2` Source Files Pass `omega-inspector scan --strict --json` (`rc=0 CLEAN`):**
  - `src/omsci_su3_gb10_sustained_1pflop_canyon_w1.om`: `rc=0 CLEAN` (`max_regs=10`), SHA-256 `a5c83e0e5f8ccebefd1f3f959435818b328e30a868a0f966cc8ad8281951d5c9`
  - `src/omsci_su3_gb10_sustained_1pflop_canyon_w1_publish.om`: `rc=0 CLEAN` (`max_regs=9`), SHA-256 `34d82d48125ffeb724b967aa9f1558ca1958c94dd09f125910a23b49a8d90cb8`
  - `src/su3_1pflop_canyon_sustained_gpu.om`: `rc=0 CLEAN` (`max_regs=18`), SHA-256 `d462e2c4f015...`
  - `src/su3_1pflop_canyon_nvfp4_gpu.om`: `rc=0 CLEAN` (`max_regs=18`), SHA-256 `4ff2e24de904...`
  - `src/su3_1pflop_canyon_rg16_gpu.om`: `rc=0 CLEAN` (`max_regs=24`), SHA-256 `2655e4b678fb...`
  - `src/su3_1pflop_canyon_fft_mayer.om`: `rc=0 CLEAN` (`max_regs=15`), SHA-256 `4dc420494d91...`
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_gb10_sustained_1pflop_canyon_w1.omp` (`672-byte`): SHA-256 `e133a292b7baf71ee4cde1e59b4e8ec8798d40b6e81bfa04471058e29ed8bc80`
  - `omh08_x0`: `0x7376ac6d29319bb6`, `root_digest`: `0x8fdbfa278c3ccbce`
  - Witness stdout SHA-256 (3-node identical): `71ee41f937ecd6359f40536102481e29e854485473b17a93ab0b356b7415ab0b`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit tamper (`byte 192 ^= 1`) `rc=61 FAIL`, publisher emits `0` bytes on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/su3_gb10_sustained_1pflop_canyon_w1.tex`: SHA-256 `d2479c22e411ead9a3fa508829a7385e2e9e2326d7e7efb31707b024b8f6869e`
  - `paper/su3_gb10_sustained_1pflop_canyon_w1.zenodo.json`: SHA-256 `6de8f47308a9b9e359320335997a052a54f75d42f4fea7bfd15df60e1c59600b` (`JQ_EMPTY=PASS`)
  - `paper/su3_gb10_sustained_1pflop_canyon_w1.cff`: SHA-256 `b31fe5962bde07f03129ff55fc5e43c45245a2ab18166f7e243a5f749719f336`
  - `paper/su3_gb10_sustained_1pflop_canyon_w1.pdf` (`71,966` bytes): SHA-256 `53b74e4791aa5b3ecb9b4a636b490fd7ab5221df862e6665ef55ececbf3fe428`, `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 4. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #487 (Wave 1 4D `SU(3)` Balaban UV Floor Collapse, `continues`): https://zenodo.org/records/24912270
- Paper #486 (Lemma #26 Haar-Jacobian Counterterm, 4-Link BCH Quartic & 4-Channel Cluster Bridge): https://zenodo.org/records/24910628
- Paper #484 (Wave 35 Live All-4-Level Simultaneous Nonlocal-FFT Quartic Mayer Crossing): https://zenodo.org/records/24910151
- Paper #476 (Paper K Live 48-SM GB10 `v6` Stochastic `hypHK_rec15` `18/18` Positive Flip): https://zenodo.org/records/24908286
- Paper #473 (Paper J Live 48-SM GB10 `v6` `1,644x` Hysteresis Closure): https://zenodo.org/records/24906936

## 5. Honest Scope Boundaries
- **Open Boundaries (NOT Proved):** Fixed lattice spacing `a > 0`; raw 6-link Mayer at `β = 93, 48` remains `> 0.50`, full 14-point nonlocal-FFT canyon tables are running in Stage 1B Batch 2, and closing physical `β = 6.0` and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
