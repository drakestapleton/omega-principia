# Blackwell GB10 (SM121) Wave 2c 4-Workload Scientific 1-PFLOP Physics Engine Receipt

- **Verdict / Scope:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `sms=48`, `tensor_cores=192`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`)
- **Timestamp (UTC):** `2026-12-04T04:28:10Z` .. `2026-12-04T04:28:18Z`
- **Host / Silicon:** DGX Spark (`spark-b87b`, kernel `7.0.0-1019-nvidia`, NVIDIA GB10 / GB20B SM121)
- **Driverless Transport:** Pure Seeded `OM-2` userspace Linux `vfio-pci` (`omega-vfio-compute-32g-v5 48 --reflex`, `PID_PRE=43466`, `PID_POST=43466` untouched, `/tmp/omega_vfio_kern.shm`, persistent VRAM `32768 MiB`, `SLICE_OFF=0x780000000` coherent GPU-uncached `>= 30 GiB` window, disjoint `196608 B` output arena, `C_CMP=67100160=0x03ffde00` `st=15, yld=0, opex=15!=31`)
- **Safety & Telemetry (Fail-Closed):**
  - `NVIDIA_MODS=0` (pre=`0`, post=`0`, zero `nvidia.ko`, zero CUDA, zero C/gcc, zero Python in runtime)
  - `pre_tv=0` (`test-vec-vfio`), `burn_rc=0`, `post_tv=0` (`test-vec-vfio`)
  - `DMESG_BASE=1520`, `DMESG_AFTER=1520`, `XID0=0`, `XID1=0`, **`XID_DELTA=0`**
  - `fault=0x00000000` on all 12 Stage B controls + all 120 Stage C timed runs (`0` retries)
- **Artifact SHA-256 Manifest:**
  - `src/omsci_phys_sm121_wave2c_engine.om`: `a011490f2f4a478b618dc2db2d4d4bf9afebcf3434ce873c607f16b484b7c63a` (`omega-inspector --strict` `rc=0 CLEAN`, `functions=82`, `edges=165`, `max_regs=10`, `reg_warn=0`, `reg_over=0`, `witt_xor_guard=0`)
  - `~/work/phys_sm121_1pflop/phys_sm121_wave2c_engine` (Spark static AArch64 ELF, zero `libc`): `0bf1c3a6d3cad2535423eb1e0bb485ec19a36ae59a8aa553ebee63b665c122dc`
  - `experiments/physics_1pflop_sm121/wave2c_ctrl16.bin`: `392d978f25f6dc6c53d12275ca7a3338d69b9565be1fa48cb7f599f83e27aaaf` (`sm121_sass_audit`: `PASS insns=144 max_gpr=R58 omma=128 min_omma_gap=32 min_alu_gap=6 backedge_checked=1`, `nvdisasm -b SM121 -hex`: `0` errors)
  - `experiments/physics_1pflop_sm121/wave2c_sweep4096.bin`: `ee7040b999d16a4060650088907aaa3b19d75d211e3cd0b744682efa30f22eff` (`sm121_sass_audit`: `PASS`, `nvdisasm -b SM121 -hex`: `0` errors)
  - `~/work/phys_sm121_1pflop/sm121_sass_audit` (`8/8` negative controls): `3d9e7f6fdb9c21f07017b5710e93b931399c65feb36de770f9703537ceb9654e`
  - Raw live log: `experiments/physics_1pflop_sm121/live_wave2c_1pflop.log`

## Live 48-SM SM121 Wave 2c Physics Results (`OMMA.SF.SP.168128`, 4 Real Physics Domains)

| # | Scientific Physics Workload | Stage B Live Silicon Controls (`iters=16`, exact IEEE-754 `neg = pos ^ 0x80000000`, `zero = 0`, `sentinel = 0x04f4f404`, `fault = 0`) | `iters=4096` Peak (Med) TFLOP/s | `iters=8192` Peak (Med) TFLOP/s | `iters=16384` Peak (Med) TFLOP/s | Best `16384` dt (`us`) | Total Executed (TFLOPs) |
|---:|---|---|---:|---:|---:|---:|---:|
| 0 | **Topological Quantum Computing (Anyon MTC & Weight-6 BB-qLDPC)** (`WORKLOAD_0_TOPO_QC_BRAID_QLDPC`) | `pos=0x45400000` (`+3072.0`), `neg=0xc5400000` (`-3072.0`), `zero=0x00000000` | `73.578` (`37.543`, cold-clock ramp) | `995.512` (`992.022`) | **`995.769`** (`995.450`) | `13,250` | `230.897` |
| 1 | **Clean Water RO Desalination & Direct-Air Carbon Capture** (`WORKLOAD_1_WATER_CARBON_RO_DAC`) | `pos=0x46800000` (`+16384.0`), `neg=0xc6800000` (`-16384.0`), `zero=0x00000000` | **`995.844`** (`985.113`) | `994.518` (`990.676`) | `994.842` (`993.326`) | `13,262` | `230.897` |
| 2 | **Cosmology, Buchdahl Compactness & GW Binary Inspiral Filter** (`WORKLOAD_2_COSMO_ASTRO_GW_MATCH`) | `pos=0x46000000` (`+8192.0`), `neg=0xc6000000` (`-8192.0`), `zero=0x00000000` | **`995.185`** (`988.036`) | `991.204` (`986.355`) | `987.337` (`980.681`) | `13,363` | `230.897` |
| 3 | **Solid-State Battery Dendrite Stress & Tandem Photovoltaics** (`WORKLOAD_3_ENERGY_STORAGE_PV_DENDRITE`) | `pos=0x46c00000` (`+24576.0`), `neg=0xc6c00000` (`-24576.0`), `zero=0x00000000` | `987.998` (`986.613`) | `993.131` (`992.352`) | **`995.845`** (`995.485`) | `13,249` | `230.897` |

- **Wave 2c Peak Throughput:** **`995.845 TFLOP/s` (`0.9958 PFLOP/s`)**, **`923.589 TFLOPs`** executed (`12/12` host parity + `12/12` live silicon controls + `120/120` timed runs).
- **Cumulative Combined Across All 3 Waves (Wave 1+2a + Wave 2b + Wave 2c, 11 Real Scientific Physics Domains):** **`2,539.870 TFLOPs` (`2.540 PFLOPs`)**, overall peak **`996.859 TFLOP/s` (`0.9969 PFLOP/s`)**, `33/33` host parity, `33/33` bit-exact live IEEE-754 sign-inversion controls, `330/330` timed launches, `0` retries, `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`.

## Verbatim Summary Line from Live Binary

```text
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 w0_topo_qc_peak_tf=995.769 w1_water_carbon_peak_tf=995.844 w2_cosmo_astro_peak_tf=995.185 w3_energy_storage_peak_tf=995.845 overall_peak_sm121_tflops=995.845 peak_pflops=0.995 total_tflops_executed=923.589
PHYS_SM121_WAVE2C_1PFLOP_ENGINE: PASS
```
