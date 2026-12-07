# Wave 1 Live 48-SM Blackwell GB10 (SM121) 1-PFLOP 4D SU(3) Yang-Mills Canyon Receipt

- **Workspace:** `/Users/drakestapleton/.gemini/antigravity/worktrees/b9940f58-a704-442d-920b-f0b511612cdf/swarm-gb10-canyon-gpu-c2ba7e25`
- **Hardware:** NVIDIA GB10 (SM121, 48 SMs, 192 Tensor Cores, 384 warps, 12,288 threads) via persistent userspace VFIO v6 daemon (`PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, zero `nvidia.ko`, zero CUDA, zero C/GCC/Python/Wolfram).
- **Silicon Scope & Telemetry Gate:** `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288` (Stage 1C) / `40501248` (Stage 1B), `gemm_shape=10x256x64x512_HMMA+8192x64B_NVFP4+4x1536x1536x112_OZAKI3`, `DMESG_BASE=1649`, `DMESG_AFTER=1649`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `fault=0x00000000`, `pre_tv=0`, `post_tv=0`.

## 1. Pure Seeded OM-2 Engines (`omega-inspector scan --strict --json`: 4/4 CLEAN)

| File | Lines | `omega-inspector --strict` | Purpose |
|---|---:|---|---|
| `src/su3_1pflop_canyon_rg16_gpu.om` | 4,786 | `rc=0 CLEAN` | 100%-GPU `16^4->8^4->4^4->2^4` Ozaki-3 `HMMA.16816.F32.BF16` + Raw-BF16 control, stochastic `hypHK_rec15`, 8-path `balabanAvgMat`, bare `k=0` SD, 6-link LW Mayer KP, zero-contact collar invariant, 4-level un-smeared bundle export |
| `src/su3_1pflop_canyon_fft_mayer.om` | 5,004 | `rc=0 CLEAN` (`spill_regs=0`) | Exact Minimal-Landau 4D Radix-2 FFT nonlocal Balaban covariance $C_k^{-1}(p)$, quartic Mayer $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$, 4D Chromatic Chessboard Peierls & $T^4$ percolation on live GPU-blocked bundles (`7/7` exact self-tests `10^{-14}..10^{-20}`) |
| `src/su3_1pflop_canyon_nvfp4_gpu.om` | 1,977 | `rc=0 CLEAN` | 48-SM `3x(256x64x512)` exact `HMMA` + 4-family NVFP4 `OMMA.SF.SP.168128` + reusable `gemm <A> <B> <C>` service (`exp_mix64` wired) |
| `src/su3_1pflop_canyon_sustained_gpu.om` | 2,124 | `rc=0 CLEAN` | Multi-minute sustained ~1-PFLOP 10-wave canyon engine (`10` β-waves × `360` launches × `65,536` iters = `3,600` launches, `189.993 PFLOP-s`, per-wave `HMMA` + 4-family 3-arm NVFP4 sensitivity controls) |

## 2. Deterministic CPU & Anti-Artifact Guardrails (`logs/st16.txt`)

- **Zero-Contact Collar Invariant (`16^4 -> 8^4` frozen collars `t ∈ {0,1,2,14,15}` vs interior `t_c=4`):**
  `ZERO_CONTACT_ASSERT max_direct_err=0.0000000 pos_ctrl_err=0.3506183 status=PASS`
- **Soft-Gaussian Heatbath Self-Test (`kB_target=12.0`):** `kB_sd=12.0785250`, `max_unit=0.0000000`, `status=PASS`
- **120-Staple Lüscher-Weisz Gauge Covariance:** `max_cov_err=0.0000000`, `status=PASS`
- **Bare `k=0` 4-Op Wilson Zero-Bias (`β=8.0`):** `b1op=7.9739351`, `beff4=7.8329760`, `status=PASS`
- **4D-FFT Nonlocal Covariance Self-Test (`su3_1pflop_canyon_fft_mayer`):** `7/7 PASS` (`fft4d_rt_err=1.11e-15`, `thetaLG=9.69e-19`, `5loop_pars=4.40e-20`, `dist4_loc_hyp=0.0`, `chr_err=0.0`)

## 3. Stage 1C: Multi-Minute Sustained ~1-PFLOP Live 48-SM GB10 Wave 1 (`logs/gb10_sustained_wave1.txt`)

- **BOARD.md Claim/Release:** `gb10-1pflop-canyon-sustained-w1-v2` (`2026-12-07T02:11:02Z` → `02:14:31Z`)
- **Fail-Closed Telemetry Audit:** `rc=0`, `PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, `DMESG_BASE=1649`, `DMESG_AFTER=1649`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `seq_pre=3800047`, `seq_post=3803782`, `ack_post=3803782`, `fault=0x00000000`, `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=10x256x64x512_HMMA+8192x64B_NVFP4`.
- **Sustained Multi-Minute Performance:**
  - Wall-clock duration: **`201.995 s` (`3 min 22 s`)**; GPU kernel time: **`199.022 s`**
  - Cumulative live compute: **`189.993 PFLOP-seconds`** (`3,600` verified `OMMA.SF.SP.168128` launches × `65,536` iters + `10` exact `256x64x512` `HMMA` contractions with `0 diffs`, `186–209 us` + `40/40` NVFP4 3-arm `pos/neg/zero` sensitivity controls with exact `xor=0x80000000` and `sentinel=0x04f4f403`)
  - Sustained kernel throughput: **`954.642 TFLOP/s`** (`0.955 PFLOP/s`); sustained end-to-end wall throughput: **`940.592 TFLOP/s`**; peak: **`989.510 TFLOP/s`**
  - Live hardware telemetry (`logs/gb10_sustained_wave1_telemetry.txt`, `~/yardsticks/sensors/2026-12-06.csv`): wall power rose from `60 W` idle to steady **`180 W`** throughout all 10 waves; `thermal_zone0` `58.2°C -> 91.6°C` with only `1.8%` thermal droop from Wave 0 (`970.14 TF`) to Wave 9 (`952.92 TF`).

| Wave | $\beta$ | HMMA `exact_diffs` | HMMA `us` | `mix64_C` | 4-Fam Sens | Launches | Wave TFLOP | Min TF/s | Sust TF/s | Peak TF/s | Wall ms | Fault |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | 480.0 | 0 | 209 | `0x0792ea7b916b535c` | 4/4 | 360 | 18,999.360 | 938.712 | 970.142 | 989.510 | 19,885 | `0x0` |
| 1 | 93.0 | 0 | 188 | `0x251ed83f7f1decdb` | 4/4 | 360 | 18,999.360 | 891.157 | 960.580 | 982.063 | 20,077 | `0x0` |
| 2 | 48.0 | 0 | 187 | `0xe958385f4934a0e7` | 4/4 | 360 | 18,999.360 | 859.739 | 954.922 | 973.081 | 20,191 | `0x0` |
| 3 | 24.0 | 0 | 186 | `0x0792ea7b916b535c` | 4/4 | 360 | 18,999.360 | 878.416 | 952.308 | 968.207 | 20,253 | `0x0` |
| 4 | 16.0 | 0 | 188 | `0x251ed83f7f1decdb` | 4/4 | 360 | 18,999.360 | 869.272 | 950.246 | 968.306 | 20,299 | `0x0` |
| 5 | 12.0 | 0 | 187 | `0xe958385f4934a0e7` | 4/4 | 360 | 18,999.360 | 928.762 | 952.264 | 970.824 | 20,242 | `0x0` |
| 6 | 10.0 | 0 | 187 | `0x0792ea7b916b535c` | 4/4 | 360 | 18,999.360 | 827.132 | 952.056 | 968.433 | 20,245 | `0x0` |
| 7 | 8.0 | 0 | 186 | `0x251ed83f7f1decdb` | 4/4 | 360 | 18,999.360 | 846.576 | 951.258 | 969.980 | 20,269 | `0x0` |
| 8 | 6.5 | 0 | 187 | `0xe958385f4934a0e7` | 4/4 | 360 | 18,999.360 | 861.262 | 950.078 | 967.404 | 20,297 | `0x0` |
| 9 | 6.0 | 0 | 187 | `0x0792ea7b916b535c` | 4/4 | 360 | 18,999.360 | 828.775 | 952.924 | 972.217 | 20,232 | `0x0` |

## 4. Stage 1B Batch 1: Live 48-SM GB10 `16^4->8^4->4^4->2^4` 4-Level RG (`logs/batch1/`, 12/12 PASS)

- **BOARD.md Claim/Release:** `gb10-1pflop-canyon-rg16-b1` (`PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=40501248`, `max_launch_payload_bytes=10125312`, `gemm_shape=4x1536x1536x112`).
- **Volume & Parity:** `12` live runs (`β = 480, 93, 48` × 3 seeds `hypHK_rec15` + `β = 48` × 3 matched deterministic-polar negative controls) = `5,916,672` live Zero-CUDA `SU(3)` Ozaki-3 matmuls (`max_path <= 3e-7`, `max_unit <= 7e-7`, `oz_flips = 0` on all 36 levels!).
- **Bare `k=0` Schwinger-Dyson Self-Verification (`logs/batch1/` & `logs/prep/`):** All 27 Stage 1B lattices (`β = 480, 93, 48, 24, 16, 12, 10, 8, 6.0` × 3) + 7 Wave-2 lattices (`β = 58, 33, 5.5, 4.0, 3.0, 2.0, 1.035`) recover bare $\beta$ within `< 0.8%` (`b1op_k0`, `beff4_k0`).
- **Key Physics Results (Batch 1, mean over 3 seeds):**
  - `β = 480.0 (rec15)`: `beff4_L1 = +733.86`, **`sum6_L1 = 0.3093 < 0.50`** (`0.3484 / 0.2768 / 0.3026`), `P3_L3 = 0.99567`, `oz_flips = 0`.
  - `β = 93.0 (rec15)`: `beff4_L1 = +146.07`, `sum6_L1 = 1.8533` (`1.5317 / 1.8210 / 2.2074`), `beff4_L2 = +140.36`, `P3_L3 = 0.97726`.
  - `β = 48.0 (rec15)`: **`beff4_L1 = +76.03`** (`+75.42 / +76.34 / +76.34`), `sum6_L1 = 3.3095`, `P3_L3 = 0.95645` (100% positive RG flow inside the canyon!).
  - `β = 48.0 (polar neg-ctrl on exact same 3 lattices)`: **`beff4_L1 = -518.2`** (catastrophic negative overshoot, confirming stochastic `hypHK_rec15` positivity sign-flip right inside the canyon!).

## 5. Honest Scope Boundaries

- **Verified:** Live 48-SM Blackwell GB10 `OMMA.SF.SP.168128` sustained multi-minute compute (`189.993 PFLOP-s`, `202.0 s`, `954.64 TF/s` sustained, `989.51 TF/s` peak, `180 W`, `XID_DELTA=0`), exact `HMMA.16816.F32.BF16` contractions (`0 diffs`), 4-level `16^4->2^4` live GPU blocking (`max_path <= 3e-7`, `oz_flips=0`), zero-contact collar invariant (`0.0000000`), and bare `k=0` SD self-verification.
- **In Progress (Stage 1B Batch 2, running live in `task-296`):** Full 14-point un-smeared 4-level UV-to-IR GPU bundle sweep (`β = 480, 93, 58, 48, 33, 24, 16, 12, 10, 8, 6.0, 4.0, 1.035` + `48_polar`) feeding `su3_1pflop_canyon_fft_mayer` for full 4D-FFT nonlocal covariance $C_k^{-1}(p)$ quartic Mayer $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$ and 4D Chromatic Chessboard Peierls tables across the entire canyon.
- **Open (NOT Proved):** Continuum limit $a \to 0$, $k, L \to \infty$ multi-block RG closure across physical $\beta = 6.0$, and the Clay Millennium Yang-Mills Mass Gap remain explicitly open.
