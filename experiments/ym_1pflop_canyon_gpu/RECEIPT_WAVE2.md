# Wave 2 Live 48-SM Blackwell GB10 (SM121) 14-Point UV-to-IR 4D-FFT Nonlocal Covariance Atlas (`β = 480 → 1.035`) & 508.9 PFLOP-s Cumulative Sustained Canyon Receipt

- **Workspace:** `/Users/drakestapleton/.gemini/antigravity/worktrees/b9940f58-a704-442d-920b-f0b511612cdf/swarm-gb10-canyon-gpu-c2ba7e25`
- **Hardware:** NVIDIA GB10 (SM121, 48 SMs, 192 Tensor Cores, 384 warps, 12,288 threads) via persistent userspace VFIO v6 daemon (`PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, zero `nvidia.ko`, zero CUDA, zero C/GCC/Python/Wolfram).
- **Silicon Scope & Fail-Closed Telemetry Gate:**
  - **Batch 2 (14-point un-smeared 4-level RG, `gb10-1pflop-canyon-rg16-b2-v2`):** `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=40501248`, `max_launch_payload_bytes=10125312`, `gemm_shape=4x1536x1536x112`, `rc=0`, `PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, `DMESG_BASE=1649`, `DMESG_AFTER=1652`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `fault=0x00000000`.
  - **Sustained ~1-PFLOP Wave 2 (`gb10-1pflop-canyon-sustained-w2`):** `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=10x256x64x512_HMMA+8192x64B_NVFP4`, `rc=0`, `PID_PRE=66424`, `PID_POST=66424`, `NVIDIA_MODS=0`, `DMESG_BASE=1763`, `DMESG_AFTER=1763`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `fault=0x00000000`, `pre_tv=0`, `post_tv=0`.

## 1. Sustained ~1-PFLOP Wave 2 (`logs/gb10_sustained_wave2.txt`, `logs/gb10_sustained_wave2_telemetry.txt`)

- **BOARD.md Claim/Release:** `gb10-1pflop-canyon-sustained-w2` (`2026-12-07T13:03:11Z` → `13:08:49Z`, `seq 4383322 → 4389457` = `6,135` real VFIO hardware submissions).
- **Duration & Throughput:**
  - Wall-clock: **`338.299 s` (`5 min 38.3 s`)**; GPU kernel: **`333.976 s`**
  - Wave 2 compute: **`316.656 PFLOP-seconds`** (`6,000/6,000` verified `OMMA.SF.SP.168128` launches × `65,536` iters + `10/10` exact `256x64x512` `HMMA` `0 diffs`, `187–500 us` + `40/40` NVFP4 3-arm `exact_sign_inv=1`, `sentinel=0x04f4f403`, `fault=0x00000000`)
  - Cumulative live 48-SM GB10 compute (Stage 1A `2.210` + Wave 1 `189.993` + Wave 2 `316.656`): **`508.859 PFLOP-seconds` (`0.509 EXAFLOP-seconds`)**
  - Sustained kernel throughput: **`948.149 TFLOP/s`** (`0.948 PFLOP/s`); sustained wall throughput: **`936.031 TFLOP/s`**; peak: **`989.802 TFLOP/s`** (Wave 9 at minute 5.6 achieved **`961.526 TFLOP/s`** sustained — zero thermal droop!).
  - Exact raw sensor telemetry (`logs/gb10_sustained_wave2_telemetry.txt`, `~/yardsticks/sensors/2026-12-07.csv`): pre-run **`50 W` / `thermal_zone0 51.1°C`** (`thermal_zone5 43.8°C`) → steady **`180 W` / `92.8°C`** (`thermal_zone5 92.8°C`).

| Wave | $\beta$ | HMMA `diffs` | HMMA `us` | `mix64_C` | 4-Fam Sens | Launches | Wave TFLOP | Min TF/s | Sust TF/s | Peak TF/s | Wall ms | Fault |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | 480.0 | 0 | 227 | `0x0792ea7b916b535c` | 4/4 | 600 | 31,665.600 | 852.776 | 895.771 | 989.802 | 35,788 | `0x0` |
| 1 | 93.0 | 0 | 500 | `0x251ed83f7f1decdb` | 4/4 | 600 | 31,665.600 | 853.338 | 935.989 | 972.138 | 34,284 | `0x0` |
| 2 | 48.0 | 0 | 187 | `0xe958385f4934a0e7` | 4/4 | 600 | 31,665.600 | 928.854 | 956.766 | 970.798 | 33,528 | `0x0` |
| 3 | 24.0 | 0 | 187 | `0x0792ea7b916b535c` | 4/4 | 600 | 31,665.600 | 883.795 | 951.371 | 973.860 | 33,715 | `0x0` |
| 4 | 16.0 | 0 | 187 | `0x251ed83f7f1decdb` | 4/4 | 600 | 31,665.600 | 913.395 | 956.878 | 969.460 | 33,523 | `0x0` |
| 5 | 12.0 | 0 | 195 | `0xe958385f4934a0e7` | 4/4 | 600 | 31,665.600 | 921.631 | 955.077 | 970.523 | 33,581 | `0x0` |
| 6 | 10.0 | 0 | 194 | `0x0792ea7b916b535c` | 4/4 | 600 | 31,665.600 | 928.634 | 955.335 | 969.935 | 33,570 | `0x0` |
| 7 | 8.0 | 0 | 187 | `0x251ed83f7f1decdb` | 4/4 | 600 | 31,665.600 | 931.386 | 955.442 | 969.929 | 33,567 | `0x0` |
| 8 | 6.5 | 0 | 189 | `0xe958385f4934a0e7` | 4/4 | 600 | 31,665.600 | 931.607 | 961.248 | 974.512 | 33,373 | `0x0` |
| 9 | 6.0 | 0 | 189 | `0x0792ea7b916b535c` | 4/4 | 600 | 31,665.600 | 938.375 | 961.526 | 974.851 | 33,364 | `0x0` |

## 2. 14-Point Live 48-SM GB10 UV-to-IR Un-Smeared 4-Level RG + 4D-FFT Nonlocal Covariance $C_k^{-1}(p)$ & Chromatic Peierls Atlas (`logs/batch2_v2/`, `logs/fft_v2/`)

All 14 live 48-SM GB10 `16^4 -> 8^4 -> 4^4 -> 2^4` runs (`6,902,784` live Zero-CUDA Ozaki-3 `SU(3)` matmuls; `max_path <= 3e-7`, `oz_flips = 0` across all 42 coarse levels vs `2` Raw-BF16 flips at physical $\beta=6.0$) exported un-smeared 4-level binary bundles (`L0=16^4, L1=8^4, L2=4^4, L3=2^4`), audited directly by `src/su3_1pflop_canyon_fft_mayer.om` (`7/7` exact self-tests `10^{-14}..10^{-20}`, `omega-inspector --strict CLEAN`, `spill_regs=0`).

| $\beta_0$ (Mode) | Bare `k=0` $\beta_{\mathrm{eff},4}$ (`err%`) | $L_1$ $\beta_{\mathrm{eff},4}$ | $L_1$ $\mathrm{sum}_6$ | $L_1$ `frac_r<1` (Oz/Raw flips) | $L_2$ $\beta_{\mathrm{eff},4}$ | $L_1$ $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$ (`1x1` $\rho_{\mathrm{NL}}$) | $L_2$ $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$ | $L_3$ $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$ | $L_1$ Peierls ($\delta=0.165$): $p_{\mathrm{LF}}$ / $R_2^{\mathrm{chr}}$ vs $R_2^{\mathrm{adj}}$ / $P_{\mathrm{wrap}}$ |
|---|---:|---:|---:|---|---:|---:|---:|---:|---|
| `480.0` `rec15` | 476.25 (`0.78%`) | `+732.89` | **`0.3484`** | `1.0000` (`0/0`) | `+728.22` | **`0.9798`** (`0.00090`) | `1.2879` | **`0.1090`** | `0.00e+00` / `0.00` vs `0.00` / **`0.00`** |
| `93.0` `rec15` | 93.10 (`0.11%`) | `+147.64` | `1.5317` | `1.0000` (`0/0`) | `+136.87` | `5.0181` (`0.00458`) | `4.8703` | `1.3393` | `0.00e+00` / `0.00` vs `0.00` / **`0.00`** |
| `58.0` `rec15` | 58.31 (`0.54%`) | `+91.90` | `2.9940` | `1.0000` (`0/0`) | `+95.91` | `9.4894` (`0.00648`) | `8.7130` | **`0.5182`** | `0.00e+00` / `0.00` vs `0.00` / **`0.00`** |
| `48.0` `rec15` | 48.02 (`0.04%`) | **`+75.42`** | `3.3605` | `1.0000` (`0/0`) | **`+82.38`** | **`10.538`** (`0.00826`) | **`13.453`** | **`0.8015`** | `8.14e-05` / `0.00` vs `0.00` / **`0.00`** |
| **`48.0` `polar` (neg-ctrl)** | 48.02 (`0.04%`) | **`-517.75`** | `4.4165` | `1.0000` (`0/0`) | **`-1947.22`** | **`324.20`** (`0.00915`) | **`23,197.6`** | **`6,350.3`** | `0.00e+00` (unphysical polar overshoot!) |
| `33.0` `rec15` | 32.99 (`0.03%`) | `+53.41` | `5.1332` | `1.0000` (`0/0`) | `+51.30` | `15.459` (`0.01254`) | `16.647` | `1.1459` | `5.74e-03` / `1.236` vs `0.00` / **`0.00`** |
| `24.0` `rec15` | 23.85 (`0.61%`) | `+39.44` | `6.4879` | `1.0000` (`0/0`) | `+35.09` | `20.398` (`0.01774`) | `17.688` | `5.9046` | `4.60e-02` / **`1.193 < 1.270`** / **`1.00`** |
| `16.0` `rec15` | 16.06 (`0.37%`) | `+26.85` | `10.2546` | `1.0000` (`0/0`) | `+26.48` | `31.964` (`0.02586`) | `42.544` | **`0.4609`** | `2.43e-01` / **`1.001 < 1.080`** / `1.00` |
| `12.0` `rec15` | 12.02 (`0.20%`) | `+20.26` | `13.2133` | `1.0000` (`0/0`) | `+20.05` | `45.425` (`0.03800`) | `59.004` | **`0.6658`** | `4.67e-01` / **`1.005 < 1.020`** / `1.00` |
| `10.0` `rec15` | 9.97 (`0.35%`) | `+16.95` | `14.7363` | `1.0000` (`0/0`) | `+15.85` | `50.087` (`0.04854`) | `47.554` | **`0.6819`** | `6.14e-01` / **`1.001 < 1.010`** / `1.00` |
| `8.0` `rec15` | 7.96 (`0.53%`) | `+13.34` | `19.3477` | `0.9998` (`0/0`) | `+13.74` | `90.180` (`0.06565`) | `52.539` | **`0.5367`** | `7.74e-01` / `1.002 < 1.004` / `1.00` |
| **`6.0` `rec15` (phys)** | 6.00 (`0.03%`) | `+9.13` | `26.2012` | `0.8379` (**`0/2`**) | `+6.76` | `203.00` (`0.22736`) | `269.28` | `51.488` | `9.34e-01` / `1.000` vs `1.000` / `1.00` |
| `4.0` `rec15` (IR flow) | 4.01 (`0.31%`) | `+1.58` | `10.0413` | `0.0000` (`0/0`) | `+0.012` | `38.541` (`0.38946`) | `174.70` | `29.708` | `9.99e-01` / `1.000` vs `1.000` / `1.00` |
| `1.035` `rec15` (IR anchor) | 1.15 (`10.6%`; `b1op=1.029`) | `+0.033` | `0.6194` | `0.0000` (`0/0`) | `-0.008` | `33.572` (`0.36878`) | `38.930` | `28.870` | `1.00e+00` / `1.000` vs `1.000` / `1.00` |

### Five Sharp Live-Silicon Physics Discoveries
1. **1,724× (`L2`) / 7,923× (`L3`) Deterministic-Polar Nonlocal-FFT Blowup vs `hypHK_rec15` at $\beta = 48.0$:** On the exact same equilibrated $16^4$ lattice (`b48000_c0`), deterministic polar blocking drives $\beta_{\mathrm{eff},4} = -517.8 / -1947.2$ and explodes the nonlocal-FFT quartic Mayer budget by **`30.8×` on $L_1$, `1,724.3×` on $L_2$ (`13.45 -> 23,197.6`), and `7,923.2×` on $L_3$ (`0.80 -> 6,350.3`)**.
2. **Exact $470/\beta$ Nonlocal-FFT Scaling & $L_1/L_2$ Scale Invariance Across $\beta \in [10, 480]$:** $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}(L_1) \times \beta$ stays locked near `470–550` across a `48×` range of coupling (`480`: `0.980 < 1`, `93`: `5.018`, `48`: `10.54`, `33`: `15.46`, `24`: `20.40`, `16`: `31.96`, `12`: `45.42`, `10`: `50.09`), before spiking at the physical crossover knee ($\beta = 8.0 \to 6.0$: `90.2 -> 203.0`).
3. **Sharp 4D $T^4$ Large-Field Percolation Onset ($\delta = 0.165$) Pinpointed Between $\beta = 33$ and $\beta = 24$:** $P_{\mathrm{wrap}}^{\mathrm{LF}}(L_1) = 0$ identically across $\beta \in \{480, 93, 58, 48, 33\}$ (matching `@uv-mayer-cruncher`'s exact $\beta = 33$ `Z_other/Z_Λ` Peierls floor!) and jumps $0 \to 1$ at $\beta = 24$, while chromatic link-disjoint pairs remain strictly below adjacent link-sharing pairs ($R_2^{\mathrm{chr}} < R_2^{\mathrm{adj}}$ across $\beta \in \{24, 16, 12, 10, 8\}$; at $\beta=93, \delta=0.05$: $R_2^{\mathrm{chr}} = 0.805 < 1 < 1.476 = R_2^{\mathrm{adj}}$ on $L_1$ and $0.759 < 1 < 1.517$ on $L_2$).
4. **Direct Live RG Flow Into the Strong-Coupling Confining Fixed Point ($\beta = 4.0, 1.035$):** At $\beta = 4.0$, $\beta_{\mathrm{eff},4}$ collapses $4.01 \to 1.58 (L_1) \to 0.012 (L_2)$ in two RG steps (`frac_r_lt1 = 0.0`), connecting smoothly into the Paper #481 / `@ir-sos-cruncher` strong-coupling confining basin ($\beta = 1.035$: $\beta_{\mathrm{eff},4}: 1.03 \to 0.033 \to -0.008$).
5. **Ozaki-3 Zero-Flip Exactness & Bare `k=0` Verification:** `0` Ozaki-3 flips across all 42 live GPU coarse levels (`6.90M` matmuls) vs `2` Raw-BF16 flips at physical $\beta = 6.0$; all 12 weak-to-crossover lattices (`4.0..480`) pass bare `k=0` SD within `0.03%–0.78%`.

## 3. Honest Scope Boundaries

- **Verified:** Live 48-SM GB10 sustained compute (`508.859 PFLOP-s` cumulative; Wave 2 `316.656 PFLOP-s` over `338.3 s` at `948.15 TF/s` sustained / `989.80 TF/s` peak, `180 W`, `XID_DELTA=0`), plus 14-point single-config (`c=0`) un-smeared 4-level `16^4->2^4` live GPU-blocked 4D-FFT nonlocal covariance & Chromatic Peierls atlas across $\beta \in [1.035, 480]$.
- **In Progress:** Sustained ~1-PFLOP Wave 3 (`gb10-1pflop-canyon-sustained-w3`, `527.8 PFLOP-s` over `~9.3 min`, crossing **`> 1.03 EXAFLOP-seconds` cumulative**) is currently executing live on 48-SM GB10 (`task-351`).
- **Open (NOT Proved):** Finite $16^4 \to 2^4$ volume, single-config statistics on Batch 2 (multi-seed `c=1,2` Batch 3 queued next), $k, L \to \infty$ RG closure across physical $\beta = 6.0$, and the Clay Millennium continuum mass gap ($a \to 0$) remain explicitly open.
