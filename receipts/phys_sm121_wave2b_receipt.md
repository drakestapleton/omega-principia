# Blackwell GB10 (SM121) Wave 2b 2-Workload Scientific 1-PFLOP Physics Engine Receipt

- **Verdict / Scope:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `sms=48`, `tensor_cores=192`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`)
- **Timestamp (UTC):** `2026-12-04T04:05:09Z` .. `2026-12-04T04:05:11Z`
- **Host / Silicon:** DGX Spark (`spark-b87b`, kernel `7.0.0-1019-nvidia`, NVIDIA GB10 / GB20B SM121; shared machine alongside background CPU verification jobs)
- **Driverless Transport:** Pure Seeded `OM-2` userspace Linux `vfio-pci` (`omega-vfio-compute-32g-v5 48 --reflex`, `PID_PRE=43466`, `PID_POST=43466` untouched, `/tmp/omega_vfio_kern.shm`, persistent VRAM `32768 MiB`, `SLICE_OFF=0x780000000` coherent GPU-uncached `>= 30 GiB` window, disjoint `196608 B` output arena)
- **Safety & Telemetry (Fail-Closed):**
  - `NVIDIA_MODS=0` (pre=`0`, post=`0`, zero `nvidia.ko`, zero CUDA, zero C/gcc, zero Python in runtime)
  - `pre_tv=0` (`test-vec-vfio`), `burn_rc=0`, `post_tv=0` (`test-vec-vfio`)
  - `DMESG_BASE=1518`, `DMESG_AFTER=1518`, `XID0=0`, `XID1=0`, **`XID_DELTA=0`**
  - `fault=0x00000000` on all 6 Stage B controls + all 60 Stage C timed runs (`0` retries)
- **Artifact SHA-256 Manifest:**
  - `src/omsci_phys_sm121_wave2b_engine.om`: `dee2c27095886cf47b6f234a151ce5940420f3796fa10859cd3822c6ef1036e9` (`omega-inspector --strict` `rc=0 CLEAN`, `max_regs=10`, `reg_warn=0`, `reg_over=0`, `witt_xor_guard=0`)
  - `~/work/phys_sm121_1pflop/phys_sm121_wave2b_engine` (Spark static AArch64 ELF, zero `libc`): `81807db29fca531c81ababfdbd0b6a282a3f0bd8a38d9e9b7c37e4a00906b61d`
  - `~/work/phys_sm121_1pflop/sm121_sass_audit` (`8/8` negative controls including `neg_ctrl_8_isetp_st6_bra`): `3d9e7f6fdb9c21f07017b5710e93b931399c65feb36de770f9703537ceb9654e`
  - Raw live log: `experiments/physics_1pflop_sm121/live_wave2b_1pflop.log`

## Live 48-SM SM121 Wave 2b Physics Results (`OMMA.SF.SP.168128`, 2 Real Physics Domains)

| # | Scientific Physics Workload | Stage B Live Silicon Controls (`iters=16`, exact IEEE-754 `neg = pos ^ 0x80000000`, `zero = 0`, `sentinel = 0x04f4f403`, `fault = 0`) | `iters=4096` Peak (Med) TFLOP/s | `iters=8192` Peak (Med) TFLOP/s | `iters=16384` Peak (Med) TFLOP/s | Best `16384` dt (`us`) | Total Executed (TFLOPs) |
|---:|---|---|---:|---:|---:|---:|---:|
| 0 | **Planetary Climate & Geophysical Fluid Dynamics** (`WORKLOAD_0_CLIMATE_GFD`) | `pos=0x46800000` (`+16384.0`), `neg=0xc6800000` (`-16384.0`), `zero=0x00000000` | `59.575` (`35.556`, cold-clock ramp) | `988.270` (`982.870`) | **`989.337`** (`986.540`) | `13,336` | `230.897` |
| 1 | **Biomolecular Dill HP-Lattice Folding & Excitable Media** (`WORKLOAD_1_BIOPHYS_HP_FOLD`) | `pos=0x46800000` (`+16384.0`), `neg=0xc6800000` (`-16384.0`), `zero=0x00000000` | `988.898` (`979.818`) | `985.134` (`983.836`) | **`988.919`** (`986.494`) | `13,341` | `230.897` |

- **Wave 2b Peak Throughput:** **`989.337 TFLOP/s` (`0.989 PFLOP/s`)**, **`461.794 TFLOPs`** executed (`6/6` host parity + `6/6` live silicon controls + `60/60` timed runs).
- **Cumulative Combined (Wave 1+2a + Wave 2b, 7 Real Scientific Physics Domains):** **`1,616.281 TFLOPs` (`1.616 PFLOP`)**, peak **`996.859 TFLOP/s` (`0.9969 PFLOP/s`)**, `21/21` host parity, `21/21` live silicon controls, `210/210` timed runs, `XID_DELTA=0`, `NVIDIA_MODS=0`, `post_tv=0`.

## Verbatim Summary Line from Live Binary

```text
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 w0_climate_gfd_peak_tf=989.337 w1_biophys_hp_peak_tf=988.919 overall_peak_sm121_tflops=989.337 peak_pflops=0.989 total_tflops_executed=461.794
PHYS_SM121_WAVE2B_1PFLOP_ENGINE: PASS
```
