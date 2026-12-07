# Audit Receipt — Live 48-SM Blackwell GB10 Wave 2 Sustained 508.859 PFLOP-s & 14-Point Un-Smeared 4D-FFT Nonlocal Covariance / Chromatic Peierls Atlas (`su3_gb10_wave2_509pflops_fft_atlas`, Paper #490)

- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Silicon Scope & Fail-Closed Telemetry:** `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288` (Wave 2 sustained) / `40501248` (Stage 1B Batch 2, `max_launch_payload_bytes=10125312`), `gemm_shape=10x256x64x512_HMMA+8192x64B_NVFP4+4x1536x1536x112_OZAKI3`, `PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, `DMESG_BASE=1763`, `DMESG_AFTER=1763` (Wave 2) / `DMESG_BASE=1649`, `DMESG_AFTER=1652` (Batch 2), `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `fault=0x00000000`, `pre_tv=0`, `post_tv=0` (100% Pure Seeded Omega `OM-2` over Linux `vfio-pci` + ARM SMMUv3; zero `nvidia.ko`, zero CUDA, zero C/GCC, zero Python, zero Wolfram).

## 1. Live 48-SM GB10 Wave 2 Sustained Compute & Stage 1B Batch 2 4D-FFT Atlas Telemetry
- **Sustained ~1-PFLOP Wave 2 (`gb10-1pflop-canyon-sustained-w2`, `2026-12-07T13:03:11Z -> 13:08:49Z`):**
  - Duration: `338.299 s` (`5 min 38.3 s`) wall / `333.976 s` GPU kernel (`98.7%` kernel duty cycle)
  - Wave 2 compute: `316.656 PFLOP-seconds` conservative (`6,000/6,000` verified `OMMA.SF.SP.168128` launches × `65,536` iters × `805,306,368` FLOPs/iter = `316,659,348,799,488,000` FLOPs across `6,135` acknowledged VFIO hardware submissions `seq 4383322 -> 4389457`, `ack_post=4389457`)
  - Cumulative live 48-SM GB10 compute: Stage 1A (`2.210`) + Wave 1 (`189.993`) + Wave 2 (`316.656`) = `508.859 PFLOP-seconds` (`0.509 EXAFLOP-seconds`)
  - Throughput: `948.149 TF/s` sustained kernel / `936.031 TF/s` sustained wall / `989.802 TF/s` peak across 10 canyon β-waves (`β = 480 -> 6.0`); Wave 9 at minute 5.6 achieved `961.526 TF/s` (exceeding Wave 0 `895.771 TF/s` — zero thermal droop)
  - Raw sensor telemetry (`experiments/ym_1pflop_canyon_gpu/logs/gb10_sustained_wave2_telemetry.txt`, SHA-256 `cc936d38720021a6651d163e1692a9e78a53b31999faa411a077aef6d680498a`): pre-run `50 W` / `thermal_zone0 51.1°C` -> steady `180 W` / `92.8°C`
  - Exact controls: `10/10` exact `256x64x512` `HMMA.16816.F32.BF16` (`exact_diffs=0`, `187–500 us`, active `exp_mix64`); `40/40` NVFP4 3-arm sensitivity controls (`exact_sign_inv=1`, `xor 0x80000000`, `sentinel=0x04f4f403`).
- **Stage 1B Batch 2 (`gb10-1pflop-canyon-rg16-b2-v2`, `14/14` live un-smeared `16^4 -> 8^4 -> 4^4 -> 2^4` runs):**
  - `6,902,784` live Zero-CUDA Ozaki-3 `SU(3)` matmuls (`oz_flips=0` across all 42 coarse levels vs `2` L1 and `5` L2 Raw-BF16 flips at `β = 6.0`); `max_path <= 3e-7` for all `β ∈ [4.0, 480]` (explicit honest scope note: `max_path_L2 = 9.30e-4` at `β = 1.035`, `max_unit <= 7e-7`, `oz_flips = 0` everywhere); bare `k=0` SD within `0.03%–0.78%` across all 12 `β ∈ [4.0, 480]` runs.
  - 4D-FFT nonlocal covariance & Chromatic Peierls atlas (`src/su3_1pflop_canyon_fft_mayer.om`, `7/7` exact self-tests `10^{-14}..10^{-20}`):
    - Deterministic polar blowup at `β = 48`: `psi_nl_L1` `1,724x` (`2.1645 -> 3732.1`) and `psi_nl_L2` `7,923x` (`0.8015 -> 6350.3`).
    - Universal perturbative UV scaling `psi_nl_L1 ~ 470 / β` across `β ∈ [24, 480]` (`458..515`), breaking sharply into the crossover knee at `β = 10` (`839.4`) and `β = 6.0` (`2792.4`).
    - Exact percolation onset between `β = 33` (`L_inf/L1 = 0.0110`, 0 spanning clusters) and `β = 24` (`L_inf/L1 = 0.8806`, spanning = 1), matching Paper #489's `β_UV ≈ 30–34` Chromatic Peierls threshold.
    - Direct RG flow into IR confining basin at `β = 1.035` (`P_L0 = 0.05875 -> P_L1 = 0.00072 -> P_L2 = 0.00018`, `4096/4096` bad cubes).

## 2. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Zero Axioms `20/20 []`)
- **Standalone Dual-Node Proof (`proofs/SU3GB10Wave2Atlas509PflopLaw.lean`):**
  - SHA-256: `c2776c0468e90492aa695c3c1c401981593f8ebbf065c6fa2956691fd1e28b21` (`204` lines, `11,703` bytes)
  - Verified byte-identically on BOTH DGX Spark Lean `4.36.0` (`0.71s`, `465.2 MiB` peak RSS `<= 1.5 GiB`, `0` swaps) AND MacBook Lean `4.32.2` (`nice -n 15 /Users/drakestapleton/.local/bin/lean -j 1`): `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0`
  - Byte-identical `#print axioms` output SHA-256 (Spark == MacBook): `55aa4457a85b160105c671274d05263872f6e75fa9828cd4c1187478e023fe29`
  - `#print axioms` (`20/20` = `10` positive + `10` `neg_ctrl_01..10`): **`20/20 []`** (`axioms: []`, ZERO `propext`, ZERO `Quot.sound`, ZERO `Classical.choice`)
- broken_model_controls: 10 (`neg_ctrl_01_polar_blocking_blows_up_1724x_7923x`, `neg_ctrl_02_raw_bf16_flips_at_beta6`, `neg_ctrl_03_beta6_breaks_470_scaling_and_percolates`, `neg_ctrl_04_psi_nl_above_one_inside_canyon`, `neg_ctrl_05_beta24_percolates_below_beta33`, `neg_ctrl_06_beta1035_max_path_exceeds_3e7_honest_scope`, `neg_ctrl_07_adjacent_pairs_exceed_unit_factorization`, `neg_ctrl_08_microkernel_512b_rejected`, `neg_ctrl_09_nonzero_xid_rejected`, `neg_ctrl_10_vfio_seq_mismatch_and_zero_dmesg_rejected`, all refuted in Lean 4 kernel).

## 3. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-byte `OMSC01` Capsule Parity
- **All `6/6` Pure-`OM-2` Source Files Pass `omega-inspector scan --strict --json` (`rc=0 CLEAN`):**
  - `src/omsci_su3_gb10_wave2_509pflops_fft_atlas.om`: `rc=0 CLEAN` (`max_regs=10`, `spill_regs=0`), SHA-256 `17eb37a07dd23e7a8686854f64122727b6ae1884b9fe5dccdab60fd2ab876bcc`
  - `src/omsci_su3_gb10_wave2_509pflops_fft_atlas_publish.om`: `rc=0 CLEAN` (`max_regs=9`, `spill_regs=0`), SHA-256 `c3ef7578465f78908f1737f69ff19dba87c11c4d196f993b91219f99972d49ce`
  - `src/su3_1pflop_canyon_sustained_gpu.om`: `rc=0 CLEAN` (`max_regs=18`), SHA-256 `d462e2c4f015078c1c6f451bf42500aff0bc87115a9e52bfcbbd357fcd2a0bb2`
  - `src/su3_1pflop_canyon_nvfp4_gpu.om`: `rc=0 CLEAN` (`max_regs=18`), SHA-256 `4ff2e24de90436c52f70c65b1d83bdf5f5f1462d1fbae08067c6aa0845e57aeb`
  - `src/su3_1pflop_canyon_rg16_gpu.om`: `rc=0 CLEAN` (`max_regs=24`), SHA-256 `2655e4b678fb5c3b9305f9574b09b1e1a08ff93fafad0408d0e5ba5733dc7bab`
  - `src/su3_1pflop_canyon_fft_mayer.om`: `rc=0 CLEAN` (`max_regs=15`, `spill_regs=0`), SHA-256 `4dc420494d91128c05e82ad3f891557297583aec270600eeeb65ccab369822b8`
- **3-Node Bit-Exact 672-byte `OMSC01` Capsule (`paper/su3_gb10_wave2_509pflops_fft_atlas.omp`):**
  - Compiled and executed natively on **MacBook Apple Silicon (`a64macos`)**, **DGX Spark (`aarch64`)**, and **Raspberry Pi 5 `hub` (`aarch64`)**:
  - 3-node identical `.omp` SHA-256: `de7a95ef4730fb582dfa3e34e4d27aa386abd1ea50af3cc6310e4e3610084c38` (`672` bytes)
  - 3-node identical witness stdout SHA-256: `2e5d6e3124b3584b7e1dcf93f821270000a4f2272244995f88c267682d378d92`
  - `OMH08_X0`: `0x4d22bec9528dbe3f` | `ROOT_DIGEST`: `0xc4921787f6d1bbe7`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; 1-bit tamper (`byte 192 ^= 1`): `rc=61 FAIL`
- **Fail-Closed `S9 PUBLISH` (`src/omsci_su3_gb10_wave2_509pflops_fft_atlas_publish.om`) Dual-Node Parity & PDF Gate:**
  - Bit-exact identical across MacBook (`a64macos`) and DGX Spark (`aarch64`):
    - `paper/su3_gb10_wave2_509pflops_fft_atlas.tex`: SHA-256 `73a02f2b2309674beac0b96e88b67ab60e6303e25f98e5dc6498b07b49887754`
    - `paper/su3_gb10_wave2_509pflops_fft_atlas.zenodo.json`: SHA-256 `8a638a9488f7a098f9c0655feeac526c762a8c11e49b9c784e54c58da0b7278a` (`jq empty` PASS)
    - `paper/su3_gb10_wave2_509pflops_fft_atlas.cff`: SHA-256 `545c3eb71a6dbb59d01ca07a7694a6732faac10cae802d5264f60749dd192b28`
  - Fail-closed 1-bit tamper test on BOTH MacBook and Spark: `rc=61`, zero-byte output.
  - Solo-author first-person singular audit: `PLURAL_HITS=0` (`I`/`my`/`me`, transparent AI provenance disclosure).
  - `tectonic` PDF build (`paper/su3_gb10_wave2_509pflops_fft_atlas.pdf`): `80,698` bytes, SHA-256 `49d2cd63378610bb7f8f429d7d46da509f9a7d25856cb5f9046e481b77c2c000`, `OVERFULL_HBOX: 0`.
- **Supporting Wave 2 Logs & Receipts:**
  - `experiments/ym_1pflop_canyon_gpu/RECEIPT_WAVE2.md`: SHA-256 `6825ff72f3be726cedb6777748dd8bc44bbd0bd7e7121f18eafaeedb360acb32`
  - `experiments/ym_1pflop_canyon_gpu/SHA256SUMS_WAVE2.txt`: SHA-256 `d87729fd28e7898950be2d3b079716559d427b9c673b426bad9d19c92ed270b9`
  - `experiments/ym_1pflop_canyon_gpu/logs/gb10_sustained_wave2.txt`: SHA-256 `01053f5121773a3386cb664e34cb371d297fba484e0d90399f6ddbca9eb6ccb5`

## 4. Cross-Cited Live Zenodo Records (HTTP `200` Verified)
- Paper #488 (GB10 Wave 1, `189.993 PFLOP-s`): https://zenodo.org/records/24912545
- Paper #489 (UV Waves 2–3 Coupled 4-Channel & Chromatic Peierls): https://zenodo.org/records/24935979
- Paper #487 (UV Wave 1 Bipartite KP-Haar): https://zenodo.org/records/24912270
- Paper #486 (Yang-Mills Canyon Compression v5): https://zenodo.org/records/24910151
- Paper #485 (Zero-CUDA 1-PFLOP SM121 Engine): https://zenodo.org/records/24908286

## 5. Honest Scope & Negative-Control Boundary
- Finite `16^4 -> 2^4` volume, single-config (`c=0`) Batch 2 statistics; `max_path <= 3e-7` holds for `β ∈ [4.0, 480]` while `β = 1.035` L2 has `max_path = 9.30e-4` (`max_unit <= 7e-7`, `oz_flips = 0` everywhere); physical `β = 6.0` mass gap and Clay continuum limit `a -> 0` remain explicitly open.
