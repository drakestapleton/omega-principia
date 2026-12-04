# Blackwell GB10 (SM121) 5-Workload Scientific 1-PFLOP Physics Engine Receipt

- **Verdict / Scope:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `sms=48`, `tensor_cores=192`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`)
- **Timestamp (UTC):** `2026-12-04T04:00:03Z` .. `2026-12-04T04:00:05Z`
- **Host / Silicon:** DGX Spark (`spark-b87b`, kernel `7.0.0-1019-nvidia`, NVIDIA GB10 / GB20B SM121)
- **Driverless Transport:** Pure Seeded `OM-2` userspace Linux `vfio-pci` (`omega-vfio-compute-32g-v5 48 --reflex`, `PID_PRE=43466`, `PID_POST=43466` untouched, `/tmp/omega_vfio_kern.shm`, persistent VRAM `32768 MiB`, `vfio_persist_va=0x0000001007790000`, coherent GPU-uncached `>= 30 GiB` slice `SLICE_OFF=0x780000000`, disjoint output arena `196608 B` = 16 B/thread × 12,288 threads)
- **Safety & Telemetry (Fail-Closed):**
  - `NVIDIA_MODS=0` (pre=`0`, post=`0`, zero `nvidia.ko`, zero CUDA, zero C/gcc, zero Python in runtime)
  - `pre_tv=0` (`test-vec-vfio`), `burn_rc=0`, `post_tv=0` (`test-vec-vfio`)
  - `DMESG_BASE=1518`, `DMESG_AFTER=1518`, `XID0=0`, `XID1=0`, **`XID_DELTA=0`**
  - `fault=0x00000000` on all 15 Stage B control runs + all 150 Stage C timed runs (`0` retries)
- **Artifact SHA-256 Manifest:**
  - `src/omsci_phys_sm121_1pflop_engine.om`: `42a0fa044b18a190d6900d77c2350ec63c8a061fe36e95d4607aabd1ea321572`
  - `~/work/phys_sm121_1pflop/phys_sm121_engine` (Spark static AArch64 ELF, zero `libc`): `5950e7e96b4f483bea8559dc0cce55e3d9216e72f5807f1ac829084077ca544a`
  - `experiments/physics_1pflop_sm121/sm121_ctrl16.bin`: `d40a2fd4e8c6e9c11f76863e84011d470e3af9cf0d2e2b408e62b698b7d07365`
  - `experiments/physics_1pflop_sm121/sm121_sweep4096.bin`: `876f2cd103edcde4e143ea02f0e333f9399575640619efd0c1949fd1dd5fa495`
  - Pre-flight audit receipt: `receipts/omega_inspector_phys_sm121_checks.md` (`omega-inspector --strict` `rc=0 CLEAN`, `sm121_sass_audit` `PASS` + `7/7` negative controls caught, `nvdisasm -b SM121` `0` errors, `--host-verify` `15/15` bit-exact CPU parity)
  - Raw live log: `experiments/physics_1pflop_sm121/live_5workload_1pflop.log`

## Live 48-SM SM121 Physics Results (`OMMA.SF.SP.168128`, 5 Real Physics Domains)

| # | Scientific Physics Workload | Stage B Live Silicon Controls (`iters=16`, exact IEEE-754 `neg = pos ^ 0x80000000`, `zero = 0`, `sentinel = 0x04f4f403`, `fault = 0`) | `iters=4096` Peak (Med) TFLOP/s | `iters=8192` Peak (Med) TFLOP/s | `iters=16384` Peak (Med) TFLOP/s | Best `16384` dt (`us`) | Total Executed (TFLOPs) |
|---:|---|---|---:|---:|---:|---:|---:|
| 0 | **4D Causal-Set Benincasa–Dowker Quantum Gravity** (`WORKLOAD_0_GRAVITY_CAUSAL_BD4`) | `pos=0x47200000` (`+40960.0`), `neg=0xc7200000` (`-40960.0`), `zero=0x00000000` | `993.093` (`985.917`) | `994.396` (`992.025`) | **`994.575`** (`990.507`) | `13,266` | `230.897` |
| 1 | **240-Root $E_8$ Lattice Gram & Chiral Anomaly** (`WORKLOAD_1_GAUGE_E8_ROOT_GRAM`) | `pos=0x46400000` (`+12288.0`), `neg=0xc6400000` (`-12288.0`), `zero=0x00000000` | `995.885` (`989.623`) | `990.529` (`987.423`) | **`996.859`** (`995.454`) | `13,235` | `230.897` |
| 2 | **3D Frustrated Spin-Glass & Sparse $q=4$ SYK** (`WORKLOAD_2_QUANTUM_YB_SYK_SG`) | `pos=0xc5000000` (`-2048.0`), `neg=0x45000000` (`+2048.0`), `zero=0x00000000` | `992.625` (`986.955`) | `992.238` (`988.522`) | **`993.658`** (`989.766`) | `13,278` | `230.897` |
| 3 | **Clean Fusion Double-Null Tokamak MHD & Boozer QS** (`WORKLOAD_3_FUSION_MHD_TOKAMAK`) | `pos=0x47000000` (`+32768.0`), `neg=0xc7000000` (`-32768.0`), `zero=0x00000000` | `987.684` (`986.559`) | `992.594` (`990.479`) | **`993.151`** (`987.003`) | `13,285` | `230.897` |
| 4 | **High-$T_c$ Yang $\eta$-Pairing & Flat-Band Cooper Pairs** (`WORKLOAD_4_SUPERCOND_ETA_FB`) | `pos=0x45c00000` (`+6144.0`), `neg=0xc5c00000` (`-6144.0`), `zero=0x00000000` | `991.488` (`985.060`) | `995.027` (`991.634`) | **`995.695`** (`995.616`) | `13,251` | `230.897` |

- **Overall Peak Throughput:** **`996.859 TFLOP/s` (`0.9969 PFLOP/s`)** (`WORKLOAD_1_GAUGE_E8_ROOT_GRAM`, `99.69%` of 1.000 PFLOP/s Blackwell GB10 sparse FP4 ceiling)
- **Total Verified Scientific Floating-Point Work Executed:** **`1,154.487 TFLOPs` (`1.154 PFLOP`)** across 5 real lossless NVFP4 physics workloads (`payload_bytes=524288` each, `15/15` host parity + `15/15` live silicon 3-arm controls + `150/150` timed runs)

## Verbatim Summary Line from Live Binary

```text
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 w0_gravity_peak_tf=994.575 w1_gauge_e8_peak_tf=996.859 w2_quantum_syk_peak_tf=993.658 w3_fusion_mhd_peak_tf=993.151 w4_supercond_peak_tf=995.695 overall_peak_sm121_tflops=996.859 peak_pflops=0.996 total_tflops_executed=1154.487
PHYS_SM121_1PFLOP_ENGINE: PASS
```
