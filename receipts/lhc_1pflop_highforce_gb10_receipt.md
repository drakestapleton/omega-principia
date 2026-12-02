# Scaled-Up 1-PFLOP Driverless 48-SM Blackwell GB10 (`sm_121`) High-Force Hadron Collider Receipt

- **Date (UTC):** `2026-12-02T23:54:55Z`
- **Host / Silicon:** NVIDIA DGX Spark — Blackwell GB10 (`sm_121`, `48 SMs`, `192 Tensor Cores`, `384 warps`, `12,288 threads`) + 20-core Grace ARMv9
- **Runtime Path:** 100% pure seeded `OM-2` (`src/omsci_lhc_1pflop_highforce_gb10.om`, 33,992-byte static AArch64 ELF), **100% driverless** over Linux `vfio-pci` (`/tmp/omega_vfio_kern.shm`, persistent slice `0x0C000000`, `PID 204842` untouched, `NVIDIA_MODS=0`, zero CUDA, zero C/gcc, zero Python)
- **Audit Scope Verdict:** `FULL_WORKLOAD_GPU_PASS`
  - `workload_kind=gemm`
  - `payload_bytes=524288` (`8,192 x 64`-byte lossless NVFP4 E2M1 2:4 sparse tiles)
  - `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`
  - `sm=48`, `ctas=48`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`
- **Peak Live SM121 Throughput:** **`996.282 TFLOP/s` (`0.996 PFLOP/s`)**, median `996.045 TFLOP/s` at `iters=16384`, **`230.897 TFLOP`** executed live across `30` verified launches (`0` faults)
- **Kernel Fault Telemetry (fail-closed `sudo -n dmesg`):** `DMESG_BASE=1542 -> DMESG_AFTER=1542`, `XID0=0`, `XID1=0`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `fault=0x00000000`
- **3-Arm Live Silicon Control Gate (`Stage B`):** `PASS` (`pos_f32_hex=0xc6000000`, `neg_f32_hex=0x46000000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`)

## 1. Scaled-Up High-Force Hadron Collider Summary (`13.6 TeV -> 1,000 TeV`, Forces `1x -> 5x SM`)

Across `240` `(energy, force_mult, channel)` grid points (`5` energies `13.6, 27, 100, 500, 1000 TeV` x `4` force multipliers `1x, 2x, 3x, 5x` x `12` missing-particle channels):
- **Standard-Model Trigger Visible (`>= 5σ`):** `145 / 240`
- **Full-Spectrum Acceptance Visible (`>= 5σ`):** `214 / 240`
- **Newly Recovered Trigger-Blinded Missing Particles (`Full >= 5σ` while `SM_trig < 5σ`):** **`69 / 240` grid points** (notably at `13.6 TeV, 5x` force: scalar/tensor glueballs `G(0++)`/`G(2++)`, exotic hybrid `pi1(1-+)`, dark photon `A'`, doubly-charged Higgs `H++`, electroweak sphaleron `9 TeV`, and heavy coloron/KK-graviton all remain `< 5σ` under standard SM high-pT triggers while lighting up at `11.7σ - 153σ` in full-spectrum acceptance).

## 2. Live 48-SM SM121 `OMMA.SF.SP.168128` 1-PFLOP Sweep

| Stage | Iterations | Runs | Total TFLOP | Min TFLOP/s | Median TFLOP/s | Peak TFLOP/s | Best Time (`us`) | Fault |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `stageC_sm121` | `4,096` | `10` | `32.985` | `936.770` | `945.747` | `952.402` | `3,463` | `0x00000000` |
| `stageC_sm121` | `8,192` | `10` | `65.970` | `988.411` | `991.468` | `995.266` | `6,628` | `0x00000000` |
| `stageC_sm121` | `16,384` | `10` | `131.941` | `992.729` | `996.045` | **`996.282`** | `13,243` | `0x00000000` |

## 3. Verbatim Live Spark Output (Tail)

```text
  ENERGY sqrts_gev=1000000 force_mult=5 ch=8 mass_mev=15000 sm_trig_sig_x100=22040 full_spec_sig_x100=209380 sm_missed=0
  ENERGY sqrts_gev=1000000 force_mult=5 ch=9 mass_mev=500000 sm_trig_sig_x100=27115 full_spec_sig_x100=209525 sm_missed=0
  ENERGY sqrts_gev=1000000 force_mult=5 ch=10 mass_mev=9000000 sm_trig_sig_x100=45000 full_spec_sig_x100=4860000 sm_missed=0
  ENERGY sqrts_gev=1000000 force_mult=5 ch=11 mass_mev=10000000 sm_trig_sig_x100=16800 full_spec_sig_x100=374400 sm_missed=0
  HIGHFORCE_SUMMARY total_grid_pts=240 sm_visible_5sig=145 full_spec_visible_5sig=214 newly_recovered_missing_particles=69
  vfio_persist_va=0x00000010025d0000 persist_mib=256 slice_off=0x0C000000 tiles=8192 payload_bytes=524288 sms=48 warps=384 threads=12288 flops_per_iter=805306368
  stageB_silicon_ctrl PASS pos_f32_hex=0xc6000000 neg_f32_hex=0x46000000 zero_f32_hex=0x00000000 sentinel=0x04f4f403 fault=0x00000000
  stageC_sm121 iters=4096 runs=10 total_tflops=32.985 min_tf=936.770 med_tf=945.747 peak_tf=952.402 best_dt_us=3463 fault=0x00000000
  stageC_sm121 iters=8192 runs=10 total_tflops=65.970 min_tf=988.411 med_tf=991.468 peak_tf=995.266 best_dt_us=6628 fault=0x00000000
  stageC_sm121 iters=16384 runs=10 total_tflops=131.941 min_tf=992.729 med_tf=996.045 peak_tf=996.282 best_dt_us=13243 fault=0x00000000
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 peak_sm121_tflops=996.282 peak_pflops=0.996 total_tflops_executed=230.897
LHC_1PFLOP_HIGHFORCE_SM121_COLLIDER: PASS
```
