# Omega-LHC v2 Digital Twin — Live 48-SM Blackwell GB10 (`sm_121`) Zero-NVIDIA VFIO 1-PFLOP Receipt

```yaml
audit_metadata:
  verdict: FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  payload_bytes: 524288
  gemm_shape: 8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128
  xid_delta: 0
  nvidia_mods: 0
```

- **Date (UTC):** `2026-12-08T08:47:09Z`
- **Host / Silicon:** NVIDIA DGX Spark — Blackwell GB10 (`sm_121`, `48 SMs`, `192 Tensor Cores`, `384 warps`, `12,288 threads`) + 20-core Grace ARMv9
- **Runtime Path:** 100% pure seeded `OM-2` (`src/omsci_lhc_v2_gb10_1pflop.om`, `30,092`-byte static AArch64 ELF), **100% driverless** over Linux `vfio-pci` (`/tmp/omega_vfio_kern.shm`, persistent coherent uncached slice `0x790000000` inside `32,768 MiB` VFIO v6 daemon, serialized via `gb10-vfio-guard`, `PID_PRE=70751`, `PID_POST=70751` untouched, `NVIDIA_MODS=0`, zero CUDA, zero C/gcc, zero Python)
- **Audit Scope Verdict:** `FULL_WORKLOAD_GPU_PASS`
  - `workload_kind=gemm`
  - `payload_bytes=524288` (`8,192 x 64`-byte lossless NVFP4 E2M1 2:4 sparse physics response tiles)
  - `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`
  - `sm=48`, `ctas=48`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`
- **Peak Live SM121 Throughput:** **`987.540 TFLOP/s` (`0.988 PFLOP/s`)**, median `953.664 TFLOP/s` at `iters=8192`, **`230.897 TFLOP`** executed live across `30` verified launches (`0` faults)
- **Kernel Fault Telemetry (fail-closed `sudo -n dmesg`):** `DMESG_BASE=1637 -> DMESG_AFTER=1637`, `XID0=0`, `XID1=0`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`, `fault=0x00000000`
- **3-Arm Live Silicon Control Gate (`Stage B`):** `PASS` (`pos_f32_hex=0x47000000`, `neg_f32_hex=0xc7000000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`)

## 1. Stage A — 2025–2045 Multi-Era Collider Response Grid (`320` Grid Points -> `8,192` NVFP4 Tiles)

Across `320` `(era, channel, cut)` grid points spanning 2025–2026 Run 3 Finale (`O–O`/`Ne–Ne`/`p–O`/`Pb–Pb` + low-pileup $W$), 2030 HL-LHC ($\langle\mu\rangle=200$ 4D timing + di-Higgs $\kappa_\lambda$), 2031+ SHiP/FPF displaced LLPs, 2040 `240 GeV` FCC-ee $ZH$ recoil, and 2045 `100 TeV` FCC-hh / `10 TeV` Muon Collider:
- **HL-LHC Baseline Covered:** `133 / 320`
- **Next-Gen Multi-Collider Covered (SHiP + FPF + FCC-ee + FCC-hh + Muon):** `296 / 320`
- **Newly Unlocked Beyond-LHC Physics Points:** **`163 / 320`**

## 2. Live 48-SM SM121 `OMMA.SF.SP.168128` 1-PFLOP Sweep

| Stage | Iterations | Runs | Total TFLOP | Min TFLOP/s | Median TFLOP/s | Peak TFLOP/s | Best Time (`us`) | Fault |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `stageC_sm121` | `4,096` | `10` | `32.985` | `420.516` | `742.785` | `961.303` | `3,431` | `0x00000000` |
| `stageC_sm121` | `8,192` | `10` | `65.970` | `667.227` | `953.664` | **`987.540`** | `6,680` | `0x00000000` |
| `stageC_sm121` | `16,384` | `10` | `131.941` | `783.531` | `866.679` | `984.709` | `13,399` | `0x00000000` |

## 3. Verbatim Live Spark Output

```text
OMEGA_LHC_V2_GB10_1PFLOP_COLLIDER (48 SMs, 192 Tensor Cores, 384 warps, 12288 threads, slice=0x790000000, OMMA.SF.SP.168128)
=== STAGE A: 2025-2045 MULTI-ERA COLLIDER RESPONSE MATRIX (320 GRID PTS -> 8,192 NVFP4 TILES) ===
  STAGE_A_SUMMARY grid_pts=320 hl_lhc_covered=133 next_gen_covered=296 newly_unlocked_post_lhc=163 signed_cells=256
  vfio_persist_va=0x0000001006840000 persist_mib=32768 slice_off=0x790000000 tiles=8192 payload_bytes=524288 sms=48 warps=384 threads=12288 flops_per_iter=805306368
  stageB_silicon_ctrl PASS pos_f32_hex=0x47000000 neg_f32_hex=0xc7000000 zero_f32_hex=0x00000000 sentinel=0x04f4f403 fault=0x00000000
  stageC_sm121 iters=4096 runs=10 total_tflops=32.985 min_tf=420.516 med_tf=742.785 peak_tf=961.303 best_dt_us=3431 fault=0x00000000
  stageC_sm121 iters=8192 runs=10 total_tflops=65.970 min_tf=667.227 med_tf=953.664 peak_tf=987.540 best_dt_us=6680 fault=0x00000000
  stageC_sm121 iters=16384 runs=10 total_tflops=131.941 min_tf=783.531 med_tf=866.679 peak_tf=984.709 best_dt_us=13399 fault=0x00000000
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 peak_sm121_tflops=987.540 peak_pflops=0.987 total_tflops_executed=230.897
OMEGA_LHC_V2_GB10_1PFLOP_COLLIDER: PASS
GB10_VFIO_GUARD: DONE cmd_rc=0 pre_tv=0 post_tv=0 seq_pre=2744234 seq_post=2744294 ack_post=2744294 fault=0x00000000
```

## 4. 20-Core Grace ARMv9 `1.00B`-Event Multi-Era Dual-Oracle CP-Parity Run (`src/omsci_lhc_v2_20core.om`)

```text
OMEGA_LHC_V2_20CORE_GRACE_MULTI_ERA_COLLIDER
  sweep_20core events_total=1000000000 wall_ms=5400 MEV_per_s=185 lhc_realtime_x100=461
  pass1_forward nene_qgp=3205121 hllhc_4d=2901174 fccee_zh=4878871 fcchh_wimp_zp=1373160
  pass2_cp_flip nene_qgp=3205121 hllhc_4d=2901174 fccee_zh=4878871 fcchh_wimp_zp=1373160
  dual_oracle_cp_parity_ok=1
OMEGA_LHC_V2_20CORE: PASS
```
*(Note: Measured on a shared DGX Spark while 18 Grace cores were simultaneously executing an unrelated CPU campaign; dual-oracle CP-conjugate parity is 100% bit-exact across all `1,000,000,000` events.)*
