# OMTENSOR-OS v1.2 — Live Blackwell GB10 Silicon, Native ARM64 `W^X` & UDP-to-GPU Verification Receipt

**Date:** `2026-12-03T03:05:33Z`
**Repository:** `OMTENSOR-OS` (`main`)
**License:** `Apache-2.0 WITH LLVM-exception` (`LICENSE` SHA-256 `c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2`)
**Pinned Rung-4 Basis:** `RUNG4_BASIS_HASH = 0x949e18774e11f38e` (`Slots 768..783`, `omega-helix v1.0.0` untouched)
**Immutability Check:** All 8 `v1.1` files pinned in `receipts/SHA256SUMS.txt` are unmodified and verified (`shasum -a 256 -c receipts/SHA256SUMS.txt` PASS).

---

## 1. Live GPU Scope & Telemetry Summary

- **Verdict:** `scope=FULL_WORKLOAD_GPU_PASS`
- **Workload:** `workload_kind=gemm`, `payload_bytes=524288` (`512 KiB` active `8192 x 64 B` `NVFP4 E2M1` tile bank inside a dedicated `4.00 MiB` coherent GPU VRAM slice at `slice_off=0x0d000000`, `slice_bytes=4194304`)
- **Shape & Hardware Target:** `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `NVIDIA Grace-Blackwell GB10 (SM121)`, `sms=48`, `warps=384` (`12,288` threads), Zero-CUDA pure seeded `OM-2` userspace VFIO (`/dev/vfio/20`, `IOMMU group 20`, persistent holder `omega-vfio-compute-32g-v3 8 --reflex` `PID 90857`)
- **Peak / Median Throughput:** `peak_sm121_tflops=989.175` (`peak_pflops=0.989`, `iters=8192`, `best_dt_us=6669`), `med_sm121_tflops=986.140` (`iters=16384`, `peak_tf=987.215`, `best_dt_us=13365`)
- **Bit-Exact GPU vs. CPU Parity:** `gpu_vs_cpu_parity_diffs=0` across all 48-SM `OMMA.SF.SP.168128` controls, `UE4M3 SF=2.0` exact-field controls, Stage 1 RLNC (`32/32` limbs, `224/224` bytes), Stage 2 R1CS (`8/8` valid, `8/8` forged caught), and Stage 3 Streamed Active-8 (`win_stream=[772,775,778,776]`, `win_cycles=10`)
- **Fail-Closed Hardware Telemetry:** `DMESG_BASE=1518`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `fault=0x00000000` on every launch, `efivarfs ro` untouched, `PID 90857` healthy post-run (`PERSIST_INFO va=0x00000010025d0000 cap=268435456 mib=256`)

---

## 2. Pure Seeded `OM-2` Static Binary & Syscall Hygiene

- **Compiler:** Pinned DGX Spark AArch64 `omc` (`~/canon/omega-mv/seed/out/omc`)
- **Binary:** `omtensor_gb10` (`104,324 B` static Linux AArch64 ELF)
- **Zero-C / Zero-libc / Zero-CUDA Audit:**
  - `readelf -d omtensor_gb10 | grep -c NEEDED` = `0`
  - `readelf -l omtensor_gb10 | grep -c INTERP` = `0`
  - `omega-inspector scan src/omtensor_gb10.om`: `rc=0`, `verdict="CLEAN"`, `call_cycles=0`, `zeon_retry_trap=0`
  - `strace -f -e trace=openat,execve,clone,vfork,fork ./bin/omtensor_v1_2/omtensor_gb10 --selftest`:
    - `OMTENSOR_OS_V1_2_SELFTEST: PASS slice_4mib=1 e2m1_sf2=1 omma_sass=1 wx_elf_no_rwx=1 neg_ctrls=4/4`
    - `openat=0`, `spawn=0`

---

## 3. Verbatim Live End-to-End Capture (`omega_field` UDP -> Native ARM64 `W^X` -> Live GB10 Silicon)

Captured on DGX Spark (`Linux/aarch64`, `holder PID 90857`, `DMESG_BASE=1518`, `XID_DELTA=0`, `NVIDIA_MODS=0`) via:
`./bin/omtensor_v1_1/omega_field tx-burst 18857 <valid_key>` + `<wrong_key>` + `<valid_key>` -> `sudo -n ./bin/omtensor_v1_2/omtensor_gb10 --e2e-udp 18857 <valid_key> --gb10`:

```text
OMEGA_FIELD_TX_BURST keyed_mac=1 sent_frames=4 port=18857
OMEGA_FIELD_TX_BURST keyed_mac=1 sent_frames=4 port=18857
OMEGA_FIELD_TX_BURST keyed_mac=1 sent_frames=4 port=18857
OMTENSOR_GB10_UDP_READY port=18857
  wx_native_a64_vec=9 got=0x59a507812075cccd want=0x59a507812075cccd elf_bytes=396
OMTENSOR_OS_V1_2_UDP_E2E: PASS rx_valid=4/4 drop_auth_86=1 drop_replay_87=1 seed_x0=0x9d5f21e92b568a80 wx_exec=PASS
OMTENSOR_OS_V1_2_GB10_LIVE (NVIDIA Grace-Blackwell GB10 SM121, Zero-CUDA VFIO)
  vfio_persist_va=0x00000010025d0000 cap_mib=256 slice_off=0x0d000000 slice_bytes=4194304
  stage0_arena_4mib PASS upload_chunks=8 fnv64_match=1 oob_status=22
  stage4a_sp_ctrl PASS pos_f32=0x47600000 neg_f32=0xc7600000 zero_f32=0x00000000 sentinel=0x04f4f403 fault=0x00000000
  stage4a_sm121_48sm iters=4096 runs=10 min_tf=814.704 med_tf=892.692 peak_tf=953.898 best_dt_us=3457 fault=0x00000000
  stage4a_sm121_48sm iters=8192 runs=10 min_tf=935.622 med_tf=971.858 peak_tf=989.175 best_dt_us=6669 fault=0x00000000
  stage4a_sm121_48sm iters=16384 runs=10 min_tf=931.441 med_tf=986.140 peak_tf=987.215 best_dt_us=13365 fault=0x00000000
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 sms=48 warps=384 gpu_vs_cpu_parity_diffs=0 peak_sm121_tflops=989.175 med_sm121_tflops=971.858 peak_pflops=0.989
  stageA_ue4m3_sf2_ctrl PASS c00=0x3f800000 c01=0x41800000 c02=0xc1400000 c03=0x00000000
  stage1_gb10_rlnc PASS limbs=32/32 bytes=224/224 gpu_vs_cpu_parity_diffs=0 fault=0x00000000
  stage2_gb10_r1cs PASS entropy=urandom_256b valid_cols=8/8 forged_caught=8/8 gpu_vs_cpu_parity_diffs=0 fault=0x00000000
  stage3_gb10_active8 PASS streamed_n=8/256 valid=8/8 win_stream=[772,775,778,776] win_cycles=10 gpu_vs_cpu_parity_diffs=0 fault=0x00000000
OMTENSOR_OS_V1_2_WX_EXEC
  wx_native_a64_vec=0 got=0x2ee6047cb8126d77 want=0x2ee6047cb8126d77 elf_bytes=396
  wx_native_a64_vec=1 got=0x0000000012000000 want=0x0000000012000000 elf_bytes=396
  wx_native_a64_vec=2 got=0x0000000000000000 want=0x0000000000000000 elf_bytes=396
OMTENSOR_OS_V1_2_WX_EXEC: PASS vectors=3/3 p_flags=5_PF_RX zero_rwx=1 neg_ctrl_rwx=98 parity_diffs=0
OMTENSOR_OS_V1_2_GB10: FULL_WORKLOAD_GPU_PASS
POST_E2E: rc=0 XID_DELTA=0 NVIDIA_MODS=0 DMESG_BASE=1518
```

---

## 4. Lean 4 Formal Proof Gate (`28/28` Theorems, `9/9` Broken-Model Negative Controls)

Verified on both Apple Silicon MacBook (`Lean 4.32.2`) and DGX Spark (`Lean 4.36.0`) with zero external dependencies:

- `sorry_count: 0`
- `native_decide_count: 0`
- `axioms: [propext, Classical.choice, Quot.sound]`
- `broken_model_controls: 9/9` refuted (`4/4` in `OmTensorOsProofs.lean`, `2/2` in `OmegaFieldProofs.lean`, `3/3` in `OmTensorOsSiliconProofs.lean`)

| Lean 4 File | Theorems | `sorry_count` | `native_decide_count` | Axioms | Broken-Model Negative Controls |
| --- | --- | --- | --- | --- | --- |
| `proofs/OmTensorOsProofs.lean` (`v1.1`, immutable) | `11/11` | `0` | `0` | `[propext, Classical.choice, Quot.sound]` | `4/4` refuted |
| `proofs/OmegaFieldProofs.lean` (`v1.1`, immutable) | `10/10` | `0` | `0` | `[propext, Classical.choice, Quot.sound]` | `2/2` refuted |
| `proofs/OmTensorOsSiliconProofs.lean` (`v1.2`) | `7/7` | `0` | `0` | `[propext, Classical.choice, Quot.sound]` | `3/3` refuted |
| **Total** | **`28/28`** | **`0`** | **`0`** | **Standard core only** | **`9/9` refuted** |

---

## 5. Honest Remaining Hardware Boundaries

- **Physical `5,745 MHz` 802.11a RF NIC TX/RX:** Hardware not attached (`rf_nic_5745mhz=NOT_ATTACHED`); wire-identical `156 B` `OMFD` frames with keyed `K_fleet` MAC, forged-MAC drop `86`, and anti-replay drop `87` are live-verified over `AF_INET` UDP loopback.
- **Apple Silicon macOS (`Darwin/arm64`) target:** Runs the portable `v1.1` binary (`omtensor_os`) and all `28/28` Lean 4 theorems natively; `src/omtensor_gb10.om` targets Linux AArch64 VFIO (`mapnew` + `/dev/vfio/20` + static AArch64 `W^X` ELF).
