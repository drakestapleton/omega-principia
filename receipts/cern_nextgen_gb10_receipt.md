# 2031–2040 Next-Gen CERN Detector Simulator (Paper #569) — Live DGX Spark 48-SM Blackwell GB10 & 20-Core Grace Hardware Receipt

```yaml
audit_metadata:
  verdict: FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  payload_bytes: 524288
  gemm_shape: 8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128
  xid_delta: 0
  nvidia_mods: 0
```

## 1. Live 48-SM Blackwell GB10 (`sm_121`) Zero-NVIDIA VFIO 1-PFLOP Execution

- **Date (UTC):** `2026-12-08T10:14:51Z`
- **Host / Silicon:** NVIDIA DGX Spark — Blackwell GB10 (`sm_121`, `48 SMs`, `192 Tensor Cores`, `384 warps`, `12,288 threads`) + 20-core Grace ARMv9
- **Runtime Path:** 100% pure seeded `OM-2` (`src/omsci_cern_nextgen_gb10_1pflop.om`, `30,144`-byte static AArch64 ELF, `omega-inspector scan --strict CLEAN`, `max_regs=12`, `spill_regs=0`), **100% driverless** over Linux `vfio-pci` (`/tmp/omega_vfio_kern.shm`, persistent coherent uncached slice `0x790000000` inside `32,768 MiB` VFIO v6 daemon, serialized via `gb10-vfio-guard` after `BOARD.md` `RELEASE`, `PID_PRE=120229`, `PID_POST=120229` untouched, `NVIDIA_MODS=0`, zero CUDA, zero C/gcc, zero Python)
- **Audit Scope Verdict:** `FULL_WORKLOAD_GPU_PASS`
  - `workload_kind=gemm`
  - `payload_bytes=524288` (`8,192 x 64`-byte lossless NVFP4 E2M1 2:4 sparse tiles packed from the 320-point 4-detector sensitivity grid covering SHiP, FPF, ALICE 3, and LHCb Upgrade II)
  - `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`
  - `sm=48`, `ctas=48`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`
- **Peak Live SM121 Throughput:** **`985.406 TFLOP/s` (`0.985 PFLOP/s`)**, median `982.775 TFLOP/s` at `iters=8192`, **`230.897 TFLOP`** executed live across `30` verified launches (`0` faults)
- **Kernel Fault Telemetry (fail-closed `sudo -n dmesg`):** `DMESG_BASE=1568 -> DMESG_AFTER=1568`, `XID0=0`, `XID1=0`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`, `seq_pre=3269353`, `seq_post=3269425`, `ack_post=3269425`, `fault=0x00000000`
- **3-Arm Live Silicon Control Gate (`Stage B`):** `PASS` (`pos_f32_hex=0x46c00000`, `neg_f32_hex=0xc4c00000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`)

### Stage A — 2031–2040 4-Detector Sensitivity Grid (`320` Points -> `8,192` NVFP4 Tiles)

- `grid_pts=320`, `legacy_covered=95`, `nextgen_covered=312`, `newly_unlocked_2031_2040=217`, `signed_cells=256`

### Stage C — Live 48-SM SM121 `OMMA.SF.SP.168128` 1-PFLOP Sweep

| Stage | Iterations | Runs | Total TFLOP | Min TFLOP/s | Median TFLOP/s | Peak TFLOP/s | Best Time (`us`) | Fault |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `stageC_sm121` | `4,096` | `10` | `32.985` | `971.688` | `981.360` | `981.570` | `3,360` | `0x00000000` |
| `stageC_sm121` | `8,192` | `10` | `65.970` | `974.796` | `982.775` | **`985.406`** | `6,694` | `0x00000000` |
| `stageC_sm121` | `16,384` | `10` | `131.941` | `977.818` | `979.314` | `979.508` | `13,470` | `0x00000000` |

### Verbatim Live Spark GB10 Output

```text
OMEGA_CERN_NEXTGEN_GB10_1PFLOP_COLLIDER (48 SMs, 192 Tensor Cores, 384 warps, 12288 threads, slice=0x790000000, OMMA.SF.SP.168128)
=== STAGE A: 2031-2040 NEXT-GEN CERN 4-DETECTOR SENSITIVITY GRID (320 PTS -> 8,192 NVFP4 TILES) ===
  STAGE_A_SUMMARY grid_pts=320 legacy_covered=95 nextgen_covered=312 newly_unlocked_2031_2040=217 signed_cells=256
  vfio_persist_va=0x0000001006840000 persist_mib=32768 slice_off=0x790000000 tiles=8192 payload_bytes=524288 sms=48 warps=384 threads=12288 flops_per_iter=805306368
  stageB_silicon_ctrl PASS pos_f32_hex=0x46c00000 neg_f32_hex=0xc4c00000 zero_f32_hex=0x00000000 sentinel=0x04f4f403 fault=0x00000000
  stageC_sm121 iters=4096 runs=10 total_tflops=32.985 min_tf=971.688 med_tf=981.360 peak_tf=981.570 best_dt_us=3360 fault=0x00000000
  stageC_sm121 iters=8192 runs=10 total_tflops=65.970 min_tf=974.796 med_tf=982.775 peak_tf=985.406 best_dt_us=6694 fault=0x00000000
  stageC_sm121 iters=16384 runs=10 total_tflops=131.941 min_tf=977.818 med_tf=979.314 peak_tf=979.508 best_dt_us=13470 fault=0x00000000
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 peak_sm121_tflops=985.406 peak_pflops=0.985 total_tflops_executed=230.897
OMEGA_CERN_NEXTGEN_GB10_1PFLOP_COLLIDER: PASS
GB10_VFIO_GUARD: DONE cmd_rc=0 pre_tv=0 post_tv=0 seq_pre=3269353 seq_post=3269425 ack_post=3269425 fault=0x00000000
```

## 2. Dynamic Bundle Re-Seal Parameters (672-Byte Capsule Preserved Bit-Identical)

```sh
./build/omsci_cern_nextgen_detectors --bundle-gb10 985406 982775 230897 0 > build/cern_nextgen_live.omb
```

## 3. Verified Live 20-Core Grace ARMv9 `1.00B`-Event Dual-Oracle Run (`src/omsci_cern_nextgen_20core.om`)

Executed live on DGX Spark (`2026-12-08`, `nice -n 10`, zero GPU/VFIO touch):

```text
OMEGA_CERN_NEXTGEN_20CORE_GRACE_DETECTOR_SWEEP
  sweep_20core events_total=1000000000 wall_ms=10116 MEV_per_s=98 lhc_realtime_x100=244
  pass1_forward ship=3967860 fpf=3355861 alice3=4581926 lhcb_u2=2749271
  pass2_parity  ship=3967860 fpf=3355861 alice3=4581926 lhcb_u2=2749271
  dual_oracle_cp_geom_parity_ok=1
OMEGA_CERN_NEXTGEN_20CORE: PASS
```

*(Measured on shared DGX Spark at `nice -n 10` beside an active 18-core Grace campaign; dual-oracle CP/geometry parity is 100% bit-exact across all `1,000,000,000` events and all 4 detectors.)*
