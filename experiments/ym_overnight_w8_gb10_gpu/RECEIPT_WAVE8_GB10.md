# Wave 8 Live 48-SM Blackwell GB10 (SM121) Zero-CUDA VFIO v6 4D SU(3) Yang–Mills Dual-Cliff 1-PFLOP & Multi-Seed 16⁴→2⁴ Ozaki-3 RG + 4D-FFT Receipt

- **Branch / Share Workspace:** `gb10-ym-wave8` (atop `spark/main` `45835d5c`, including Wave 7 `15d6972a`)
- **Hardware:** NVIDIA GB10 (`SM121`, 48 SMs, 192 Tensor Cores, 384 warps, 12,288 threads) via persistent userspace Linux `vfio-pci` daemon `omega-vfio-compute-32g-v6` (`PID_PRE=120229`, `PID_POST=120229`, `NVIDIA_MODS=0`, zero `nvidia.ko`, zero CUDA, zero C/GCC/Python/Wolfram; 100% pure seeded `OM-2` static binaries).
- **2026-11-28 Silicon Scope & Fail-Closed Telemetry Gate (`gb10-vfio-guard` + `BOARD.md` + `dmesg`):**
  - **Burst 1 (`su3_dual_cliff_1pflop_gb10 50`, `2026-12-08T11:24:08Z → 11:24:36Z`):** `verdict=PASS`, `workload_scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288` (`8,192 × 64`-byte NVFP4 tiles = `512 KiB`), `gemm_shape=10x256x64x512_HMMA+8192x64B_NVFP4_OMMA_SF_SP_168128`, `RUN_RC=0`, `PRE_TEST_VEC_RC=0`, `POST_TEST_VEC_RC=0`, `PID_PRE=120229`, `PID_POST=120229`, `NVIDIA_MODS=0`, `DMESG_BASE=1573`, `DMESG_AFTER=1573`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `seq_pre=3378812 → seq_post=3379477 == ack_post=3379477`, `fault=0x00000000`.
  - **Burst 2 (`su3_dual_cliff_rg16_gpu gpu16`, 14 live runs, `2026-12-08T11:34:18Z → 12:05:27Z`):** `verdict=PASS`, `workload_scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=40501248` (`38.625 MiB`), `max_launch_payload_bytes=10125312`, `gemm_shape=4x1536x1536x112`, `RUN_RC=0`, `PRE_TEST_VEC_RC=0`, `POST_TEST_VEC_RC=0`, `PID_PRE=120229`, `PID_POST=120229`, `NVIDIA_MODS=0`, `DMESG_BASE=1573`, `DMESG_AFTER=1585`, `XID_PRE=0`, `XID_POST=0`, `XID_DELTA=0`, `fault=0x00000000` across all 14/14 runs.

## 1. Burst 1 — Live 48-SM 10-Anchor Dual-Cliff 1-PFLOP Tensor-Core Sweep (`logs/live_1pflop_10anchor.txt`)

- **Throughput & Compute:** `500/500` live `OMMA.SF.SP.168128` launches (`iters=65536 = 52.776558 TFLOP/launch`), **`26.388 PFLOP-seconds`** in `28.678 s` wall (`27.451 s` kernel), **`961.267 TFLOP/s` sustained kernel**, **`920.152 TFLOP/s` sustained wall**, **`982.256 TFLOP/s` peak** (`0.982 PFLOP/s`).
- **Bit-Exact `HMMA.16816.F32.BF16` + Live Adversarial Mutants + 4-Family `NVFP4` Controls:**
  - `10/10` dual-cliff anchors (`0.6690, 1.0560, 1.0900, 1.1205, 6.0, 16.0, 17.0, 18.0, 29.0, 30.0`): `0` exact diffs across `163,840` live FP32 `HMMA` outputs vs host reference.
  - `10/10` live 1-element `flip_b05` `HMMA` adversarial mutant negative controls: `2,176 / 2,176` exact caught diffs (`hmma_neg_diffs == hmma_exp_diffs` on every wave).
  - `40/40` live 4-family 3-arm `NVFP4 E2M1` controls (`exact_sign_inv=1`, `xor=0x80000000`, `zero=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`).

| Wave | $\beta$ (`beta_dm`) | Role | `hmma_diffs` | Mutant Caught | `sens4` | Launches | Sust TF/s | Peak TF/s | Fault |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---|
| 0 | `0.6690` (`6690`) | IR anchor (W1/W3) | 0 | `256/256` | `4/4` | 50 | `969.497` | `982.256` | `0x0` |
| 1 | `1.0560` (`10560`) | IR Schur-Transfer (W4) | 0 | `128/128` | `4/4` | 50 | `964.805` | `973.967` | `0x0` |
| 2 | `1.0900` (`10900`) | IR `r=8` (W5) | 0 | `256/256` | `4/4` | 50 | `965.416` | `974.258` | `0x0` |
| 3 | `1.1205` (`11205`) | IR sharpest `r=8` (W5) | 0 | `256/256` | `4/4` | 50 | `965.623` | `973.652` | `0x0` |
| 4 | `6.0000` (`60000`) | Physical crossover (OPEN) | 0 | `128/128` | `4/4` | 50 | `957.461` | `969.009` | `0x0` |
| 5 | `16.0000` (`160000`) | UV Sub-17 Axial `L≥16,∞` (W7) | 0 | `256/256` | `4/4` | 50 | `959.257` | `968.096` | `0x0` |
| 6 | `17.0000` (`170000`) | UV Axial `L=8` (W7) | 0 | `256/256` | `4/4` | 50 | `958.724` | `973.021` | `0x0` |
| 7 | `18.0000` (`180000`) | UV Sub-19 `L=4` (W6/W7) | 0 | `128/128` | `4/4` | 50 | `954.315` | `966.658` | `0x0` |
| 8 | `29.0000` (`290000`) | UV `D_bdry=504` ALL-M/L (W7) | 0 | `256/256` | `4/4` | 50 | `958.299` | `971.865` | `0x0` |
| 9 | `30.0000` (`300000`) | UV upper anchor | 0 | `256/256` | `4/4` | 50 | `959.486` | `970.725` | `0x0` |

## 2. Burst 2 — Live 48-SM Multi-Seed (`c=1,2`) `16⁴ → 8⁴ → 4⁴ → 2⁴` Ozaki-3 `SU(3)` RG + 4D-FFT Atlas (`logs/gpu16_*.txt`, `fft/fft_*.txt`)

All 14 live 48-SM GB10 runs (`5,870,592` live Zero-CUDA Ozaki-3 `SU(3)` matmuls across `42` coarse levels) achieved `max_path_L1 = 3.0 × 10⁻⁷` (vs Raw-BF16 `1.19 × 10⁻²`, `> 39,000×` precision gain) and **`0` Ozaki-3 flips across all 42 coarse levels** vs **`7` at `L1` (`2 + 5`) + `7` at `L2` (`3 + 4`) + `0` at `L3` = `14` total Raw-BF16 flips across `L1`–`L3`** at physical $\beta = 6.0$ (`c1`: `L1=2, L2=3, L3=0`; `c2`: `L1=5, L2=4, L3=0`).

| Anchor ($\beta$, Mode) | Seeds | Bare `k=0` `b1op` (`c1`) | `L1` `beff4_gpu` (`c1`) | `L1` `frac_r<1` (Oz/Raw flips `L1;L2` `c1,c2`) | `L1` $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$ (`nConf=2`) | `L2` $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$ | `L3` $\Psi_{\mathrm{NL}}^{(\mathrm{nw})}$ | `L1` `PwrapLF` (`d=0.165`) |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| `1.0900` `rec15` (IR) | `c1,c2` | `1.1002` | `-0.0589` | `0.0000` (`0/0;0/0, 0/0;0/0`) | `32.723` | `143.678` | `18.916` | `1.0000` |
| `1.1205` `rec15` (IR) | `c1,c2` | `1.1195` | `+0.4207` | `0.0000` (`0/0;0/0, 0/0;0/0`) | `34.293` | `117.789` | `19.161` | `1.0000` |
| `6.0000` `rec15` (OPEN) | `c1,c2` | `5.9926` | `+9.2521` | `0.8421` (**`0/2;0/3, 0/5;0/4` = `0/14` total**) | `180.174` | `280.733` | `54.255` | `1.0000` |
| `16.0000` `rec15` (UV) | `c1,c2` | `16.0281` | **`+26.9949`** | `1.0000` (`0/0;0/0, 0/0;0/0`) | **`32.804`** | **`29.838`** | **`3.211`** | `1.0000` |
| **`16.0000` `polar` (neg-ctrl)** | `c1,c2` | `16.0281` | **`-144.2768`** | `1.0000` (`0/0;0/0, 0/0;0/0`) | **`781.411` (`23.82×`)** | **`7,167.062` (`240.20×`)** | **`2,398.534` (`747.09×`)** | `0.0000` (unphysical polar overshoot!) |
| `17.0000` `rec15` (UV) | `c1,c2` | `17.0076` | `+27.9537` | `1.0000` (`0/0;0/0, 0/0;0/0`) | `30.649` | `45.266` | `1.047` | `1.0000` |
| `29.0000` `rec15` (`D504` UV) | `c1,c2` | `29.0014` | `+46.1791` | `1.0000` (`0/0;0/0, 0/0;0/0`) | `16.654` | `12.459` | `3.004` | **`0.0000`** (`SmaxLF=9.0`) |

## 3. Zero-Stub Live-Parse `OMSC01` Witness & Lean 4 Formalization

- **Zero-Stub Witness (`src/omsci_su3_gb10_dual_cliff_1pflop_gpu.om`):**
  - `omega-inspector scan --strict`: `CLEAN` (`functions=90`, `max_regs=14`, `spill_regs=0`).
  - `src/omsci_literal_audit_gate.om`: `AUDIT_PASS` (`rc=0`, `0` flags, `audited_fns=64`, `live_checked=41`, `dyn_odec_prints=28`).
  - Live FIPS 180-4 SHA-256 over `gb10_wave8_live_bundle.txt` (`134,624` bytes): `cb7cdf2248d5a12547be92156c8cfee4aac612a968be2f13ef9c89b484086108` (exact match to `shasum -a 256`).
  - Parses & validates ALL `15/15` `GB10_VFIO_GUARD: DONE` lines (`cmd_rc=0`, `pre_tv=0`, `post_tv=0`, `seq_post > seq_pre`, `seq_post == ack_post`, `fault=0x0`, `seq_delta=574,623`), BOTH raw `BOARD.md` `| CLAIM |` and `| RELEASE |` lines (`RUN_RC=0`, `PID_PRE==PID_POST`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `POST_TEST_VEC_RC=0`, `payload_bytes > 512`), ALL `10/10` 1-PFLOP waves, and ALL `42/42` `GB10_LW6_L{1,2,3}_PASS` coarse levels across all `14` multi-seed (`c=1,2`) runs (`oz_flips=0`, `raw_flips_l1=7`, `raw_flips_tot=14`).
  - **Canonical `OMSC01` 672-Byte Capsule & 3-Node Bit-Exact `.omp` Parity** (Apple Silicon MacBook + DGX Spark GB10 + Raspberry Pi 5 `hub`): SHA-256 `ffc389786a6329725d9fa3771afa990d1733caecead86e224a5885479f503daf`, `omh08_x0=0xb86d5557d27a3f7f`, `root_digest=0x17027846e2c205a4`, `omega-inspector verify-capsule` `rc=0 PASS` (and `rc=61 FAIL` on 1-bit tamper), plus `6/6` internal tamper guards (`rc=61..66`).
  - **12/12 Adversarial Mutation Tests (`mutation_tests.txt`):** Valid edit (`peak_tf=982.256 -> 982.999`) passes `rc=0` and mutates dynamic stdout + SHA-256 + `omh08_x0`; injected nonzero Xid delta (+1), nonzero `nvidia_mods` (+1), sub-threshold `payload_bytes=256`, `PID_POST` drift, `hmma_diffs=1`, positive polar `beff4`, `c=2` `oz_flips_L2=1`, `c=2` `oz_flips_L3=1`, `GB10_VFIO_GUARD cmd_rc=1`, `seq_post != ack_post`, and raw BOARD `RELEASE` Xid injection ALL trap with `rc=108`.
- **Lean 4 Proofs (`44` theorems total, `sorry_count = 0`, `native_decide_count = 0`, `0` warnings):**
  - **Mathlib Module #59 (`proofs/yang_su3_mathlib/SU3GB10DualCliffGPUAudit.lean`):** `24` theorems (`14` main + `10` broken-model negative controls `neg_ctrl_01..10` refuted, PASS), Spark `lake build` PASS (`8,715` jobs, `#print axioms` `axioms = [propext, Classical.choice, Quot.sound]`, wired into Modules #55 & #58; full dump in `mathlib59_spark.ax`).
  - **Zero-`Classical.choice` Companion (`proofs/SU3GB10DualCliffGPUCompanion.lean`):** `20` theorems (`12` main + `8` broken-model negative controls `neg_ctrl_01..08` refuted, PASS; structured `GB10AuditSpec.Valid` shared between positive `burst1Spec`/`burst2Spec` and broken-model controls), bit-exact PASS across MacBook (`lean 4.32.2`, `companion_mac.txt`) & Spark (`lean 4.36.0`, `companion_spark.txt`) with zero `Classical.choice` (`#print axioms`: `does not depend on any axioms` / `[propext]` / `[propext, Quot.sound]`).
  - **Broken-Model Negative Controls (`18/18` refuted 1-to-1, PASS):**
    - Module #59 (`neg_ctrl_01..10`): (1) `xid_post=1` fails `GB10AuditRecord.Valid`, (2) `nvidia_mods=1` fails `Valid`, (3) `payload_bytes=512` & `256` fail `Valid`, (4) `pid_post=120230` drift fails `Valid`, (5) raw 1-limb BF16 (`1/128`) fails the `10^-3` path-error gate vs 3-limb Ozaki (`6/128^3 < 3e-6`), (6) non-zero `HMMA` single-entry mutant (`A i k0 ≠ 0`, `δ ≠ 0`) cannot yield zero diff, (7) non-zero `NVFP4` contraction `c ≠ 0` is not sign-invariant (`-c ≠ c`), (8) negative polar `beff4 < 0` violates the `β ≥ 16` UV floor, (9) physical `β = 6.0` remains strictly inside `(1.1205, 16)` and outside all Wave 7 UV closures, (10) finite `16^4 -> 2^4` live GPU execution does not close `[1.1205, 16]` or Clay `a -> 0`.
    - Companion (`neg_ctrl_01..08`): (1) `xid_post=1` fails `GB10AuditSpec.Valid`, (2) `nvidia_mods=1` fails `Valid`, (3) `payload_bytes=512` & `256` fail `Valid`, (4) `pid_post=120230` drift fails `Valid`, (5) raw 1-limb BF16 (`1/128`) fails `10^-3` unitarity gate, (6) non-zero `HMMA` mutant (`a ≠ 0, d ≠ 0`) forces `a * d ≠ 0`, (7) physical `β = 6.0` lies inside `(1.1205, 16)` and fails Wave 7 Axial + `D_bdry=504` UV closures, (8) live GPU `16^4 -> 2^4` does not close `[1.1205, 16]` or Clay `a -> 0`.

## 4. Honest Scope Boundaries

- **Verified (`verdict=PASS`, `workload_scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=40501248`, `XID_DELTA=0`):** Live 48-SM Blackwell GB10 (`SM121`, `PID 120229`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `FULL_WORKLOAD_GPU_PASS`) Burst 1 (`10` dual-cliff anchors, `500` launches, `26.388 PFLOP-s`, `961.267 TF/s` sustained / `982.256 TF/s` peak, `163,840` bit-exact `HMMA` outputs, `10/10` mutant catches, `40/40` NVFP4 controls) + Burst 2 (`14` multi-seed `16⁴ → 2⁴` Ozaki-3 RG runs, `5,870,592` live `SU(3)` matmuls, `0` Ozaki-3 flips across `42` coarse levels vs `7` at `L1` + `7` at `L2` = `14` total Raw-BF16 flips at `β = 6.0`, `23.82× / 240.20× / 747.09×` polar blowup negative control), plus canonical `OMSC01` zero-stub live-parse witness (`omega-inspector verify-capsule` PASS, `12/12` mutation tests PASS, 3-node `.omp` parity) & `44` Lean 4 theorems.
- **Explicitly OPEN (NOT Proved):** Physical lattice coupling $\beta = 6.0$, the narrowed fixed-spacing crossover canyon $(1.1205, 16)$ (`14.28×`), $k, L \to \infty$ non-perturbative RG closure across the crossover, and the Clay Millennium continuum mass gap ($a \to 0$) remain explicitly OPEN.
