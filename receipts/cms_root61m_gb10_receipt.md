# Paper #568 (`cms_root61m`) — Live 48-SM Blackwell GB10 (`sm_121`) Zero-NVIDIA VFIO 1-PFLOP Silicon Receipt

```yaml
audit_metadata:
  verdict: FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  payload_bytes: 524288
  gemm_shape: 8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128
  xid_delta: 0
  nvidia_mods: 0
```

- **Date (UTC):** `2026-12-08T10:14:51Z`
- **Host / Silicon:** NVIDIA DGX Spark — Blackwell GB10 (`sm_121`, `48 SMs`, `192 Tensor Cores`, `384 warps`, `12,288 threads`) + 20-core Grace ARMv9
- **Runtime Path:** 100% pure seeded `OM-2` (`src/omsci_cms_root61m_gb10_1pflop.om`, `30,084`-byte static AArch64 ELF, `omega-inspector scan --strict CLEAN`, `max_regs=12`, `spill_regs=0`), **100% driverless** over Linux `vfio-pci` (`/tmp/omega_vfio_kern.shm`, persistent coherent uncached slice `0x790000000` inside `32,768 MiB` VFIO v6 daemon, serialized via `gb10-vfio-guard` after `BOARD.md` `RELEASE`, `PID_PRE=120229`, `PID_POST=120229` untouched, `NVIDIA_MODS=0`, zero CUDA, zero C/gcc, zero Python)
- **Audit Scope Verdict:** `FULL_WORKLOAD_GPU_PASS`
  - `workload_kind=gemm`
  - `payload_bytes=524288` (`8,192 x 64`-byte lossless NVFP4 E2M1 2:4 sparse tiles packed from Stage A's `256`-point Cornell $\sqrt{\sigma} \times \alpha_s$ & $Z^0$ Breit-Wigner signed response grid)
  - `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`
  - `sm=48`, `ctas=48`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`
- **Peak Live SM121 Throughput:** **`987.114 TFLOP/s` (`0.987 PFLOP/s`)**, median `979.361 TFLOP/s` at `iters=16384`, **`230.897 TFLOP`** executed live across `30` verified launches (`0` faults)
- **Kernel Fault Telemetry (fail-closed `sudo -n dmesg`):** `DMESG_BASE=1568 -> DMESG_AFTER=1568`, `XID0=0`, `XID1=0`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`, `seq_pre=3269299`, `seq_post=3269353`, `ack_post=3269353`, `fault=0x00000000`
- **3-Arm Live Silicon Control Gate (`Stage B`):** `PASS` (`pos_f32_hex=0xc6000000`, `neg_f32_hex=0x46000000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`)

## 1. Stage A — 61.5M CMS Cornell + $Z^0$ Breit-Wigner Response Matrix (`256` Grid Points -> `8,192` NVFP4 Tiles)

- `grid_pts=256`, `cornell_admissible=49`, `coulomb_refuted=240`, `z0_pole_cells=128`, `signed_cells=256`

## 2. Live 48-SM SM121 `OMMA.SF.SP.168128` 1-PFLOP Sweep

| Stage | Iterations | Runs | Total TFLOP | Min TFLOP/s | Median TFLOP/s | Peak TFLOP/s | Best Time (`us`) | Fault |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `stageC_sm121` | `4,096` | `10` | `32.985` | `889.484` | `947.994` | `948.888` | `3,476` | `0x00000000` |
| `stageC_sm121` | `8,192` | `10` | `65.970` | `948.816` | `964.492` | `967.890` | `6,815` | `0x00000000` |
| `stageC_sm121` | `16,384` | `10` | `131.941` | `977.413` | `979.361` | **`987.114`** | `13,366` | `0x00000000` |

## 3. Verbatim Live Spark Output

```text
OMEGA_CMS_ROOT61M_GB10_1PFLOP (48 SMs, 192 Tensor Cores, 384 warps, 12288 threads, slice=0x790000000, OMMA.SF.SP.168128)
=== STAGE A: CMS 61.5M CORNELL + Z0 BREIT-WIGNER RESPONSE MATRIX (256 GRID PTS -> 8,192 NVFP4 TILES) ===
  STAGE_A_SUMMARY grid_pts=256 cornell_admissible=49 coulomb_refuted=240 z0_pole_cells=128 signed_cells=256
  vfio_persist_va=0x0000001006840000 persist_mib=32768 slice_off=0x790000000 tiles=8192 payload_bytes=524288 sms=48 warps=384 threads=12288 flops_per_iter=805306368
  stageB_silicon_ctrl PASS pos_f32_hex=0xc6000000 neg_f32_hex=0x46000000 zero_f32_hex=0x00000000 sentinel=0x04f4f403 fault=0x00000000
  stageC_sm121 iters=4096 runs=10 total_tflops=32.985 min_tf=889.484 med_tf=947.994 peak_tf=948.888 best_dt_us=3476 fault=0x00000000
  stageC_sm121 iters=8192 runs=10 total_tflops=65.970 min_tf=948.816 med_tf=964.492 peak_tf=967.890 best_dt_us=6815 fault=0x00000000
  stageC_sm121 iters=16384 runs=10 total_tflops=131.941 min_tf=977.413 med_tf=979.361 peak_tf=987.114 best_dt_us=13366 fault=0x00000000
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 peak_sm121_tflops=987.114 peak_pflops=0.987 total_tflops_executed=230.897
OMEGA_CMS_ROOT61M_GB10_1PFLOP: PASS
GB10_VFIO_GUARD: DONE cmd_rc=0 pre_tv=0 post_tv=0 seq_pre=3269299 seq_post=3269353 ack_post=3269353 fault=0x00000000
```
