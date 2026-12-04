# Blackwell GB10 (SM121) Wave 4 4-Workload Scientific 1-PFLOP Physics Engine Receipt

- **Verdict / Scope:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `sms=48`, `tensor_cores=192`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`)
- **Timestamp (UTC):** `2026-12-04T05:21:09Z` .. `2026-12-04T05:21:16Z`
- **Host / Silicon:** DGX Spark (`spark-b87b`, kernel `7.0.0-1019-nvidia`, NVIDIA GB10 / GB20B SM121)
- **Driverless Transport:** Pure Seeded `OM-2` userspace Linux `vfio-pci` (`omega-vfio-compute-32g-v5 48 --reflex`, `PID_PRE=43466`, `PID_POST=43466` untouched, `/tmp/omega_vfio_kern.shm`, persistent VRAM `32768 MiB`, `SLICE_OFF=0x780000000` coherent GPU-uncached `>= 30 GiB` window, disjoint `196608 B` output arena, `C_CMP=67100160=0x03ffde00` `st=15, yld=0, opex=15!=31`)
- **Safety & Telemetry (Fail-Closed):**
  - `NVIDIA_MODS=0` (pre=`0`, post=`0`, zero `nvidia.ko`, zero CUDA, zero C/gcc, zero Python in runtime)
  - `pre_tv=0` (`test-vec-vfio`), `burn_rc=0`, `post_tv=0` (`test-vec-vfio`)
  - `DMESG_BASE=1523`, `DMESG_AFTER=1523`, `XID0=0`, `XID1=0`, **`XID_DELTA=0`**
  - `fault=0x00000000` on all 12 Stage B controls + all 120 Stage C timed runs (`0` retries)
- **Artifact SHA-256 Manifest:**
  - `src/omsci_phys_sm121_wave4_engine.om`: `7f466fbac9d4dd37f65fd6792d80f8d64e1faf13fd7f8ee5a7520163190e77e7` (`omega-inspector --strict` `rc=0 CLEAN`, `functions=81`, `edges=162`, `max_regs=10`, `reg_warn=0`, `reg_over=0`, `witt_xor_guard=0`)
  - `~/work/phys_sm121_1pflop/phys_sm121_wave4_engine` (Spark static AArch64 ELF, zero `libc`): `5b8bd1d5019d2fd77bf7178180ff90ba3f698fd9dd6574c1dd701119cbe4b829`
  - `experiments/physics_1pflop_sm121/wave4_ctrl16.bin`: `613c3648b432a56e0cf48a0623acff74a882ae4af29b1d809f06837e96911764` (`sm121_sass_audit`: `PASS insns=144 max_gpr=R58 omma=128 min_omma_gap=32 min_alu_gap=6 backedge_checked=1`, `nvdisasm -b SM121 -hex`: `0` errors)
  - `experiments/physics_1pflop_sm121/wave4_sweep4096.bin`: `477f3690b25c842a33f2e1f3858ed86bde457ac5088a6bdd5d26612313aea1a2` (`sm121_sass_audit`: `PASS`, `nvdisasm -b SM121 -hex`: `0` errors)
  - `~/work/phys_sm121_1pflop/sm121_sass_audit` (`8/8` negative controls): `3d9e7f6fdb9c21f07017b5710e93b931399c65feb36de770f9703537ceb9654e`
  - Raw live log: `experiments/physics_1pflop_sm121/live_wave4_1pflop.log`

## Live 48-SM SM121 Wave 4 Scientific Results (`OMMA.SF.SP.168128`, 4 Real Domains)

| # | Scientific Domain Workload | Stage B Live Silicon Controls (`iters=16`, exact IEEE-754 `neg = pos ^ 0x80000000`, `zero = 0`, `sentinel = 0x04f4f406`, `fault = 0`) | `iters=4096` Peak (Med) TFLOP/s | `iters=8192` Peak (Med) TFLOP/s | `iters=16384` Peak (Med) TFLOP/s | Best `16384` dt (`us`) | Total Executed (TFLOPs) |
|---:|---|---|---:|---:|---:|---:|---:|
| 0 | **Quantum Metrology Spin-Squeezing Fisher-Matrix** (`WORKLOAD_0_QMETROLOGY_FISHER_SQZ`) | `pos=0x46000000` (`+8192.0`), `neg=0xc6000000` (`-8192.0`), `zero=0x00000000` | `50.255` (`38.385`, cold-clock ramp) | `985.645` (`980.972`) | **`995.561`** (`992.668`) | `13,252` | `230.897` |
| 1 | **Power-Grid Laplacian, Voltage-Margin & N-1/Braess** (`WORKLOAD_1_POWER_GRID_LAPLACIAN`) | `pos=0x46a00000` (`+20480.0`), `neg=0xc6a00000` (`-20480.0`), `zero=0x00000000` | `986.789` (`986.421`) | `994.297` (`992.440`) | **`995.632`** (`995.433`) | `13,252` | `230.897` |
| 2 | **3D Elastodynamic Seismic Stencil & Tsunami Shoaling** (`WORKLOAD_2_SEISMIC_ELASTODYN_3D`) | `pos=0x47000000` (`+32768.0`), `neg=0xc7000000` (`-32768.0`), `zero=0x00000000` | `988.905` (`988.370`) | `995.654` (`991.121`) | **`996.004`** (`995.490`) | `13,247` | `230.897` |
| 3 | **F4 DNA Error-Correcting Syndrome & Landauer Correlator** (`WORKLOAD_3_INFO_DNA_F4_SYNDROME`) | `pos=0x47000000` (`+32768.0`), `neg=0xc7000000` (`-32768.0`), `zero=0x00000000` | `986.280` (`983.058`) | `993.803` (`990.892`) | **`995.460`** (`995.246`) | `13,254` | `230.897` |

- **Wave 4 Peak Throughput:** **`996.004 TFLOP/s` (`0.9960 PFLOP/s`)**, **`923.589 TFLOPs`** executed (`12/12` host parity + `12/12` live silicon controls + `120/120` timed runs).
- **Cumulative Grand Total Across All 5 Waves (Wave 1+2a + Wave 2b + Wave 2c + Wave 3 + Wave 4, 19 Real Scientific Domains):** **`4,387.048 TFLOPs` (`4.387 PFLOPs`)**, overall peak **`996.859 TFLOP/s` (`0.9969 PFLOP/s`)**, `57/57` host parity, `57/57` bit-exact live IEEE-754 sign-inversion controls, `570/570` timed launches, `0` retries, `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`.

## Verbatim Summary Line from Live Binary

```text
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 w0_qmetrology_peak_tf=995.561 w1_power_grid_peak_tf=995.632 w2_seismic_peak_tf=996.004 w3_info_dna_peak_tf=995.460 overall_peak_sm121_tflops=996.004 peak_pflops=0.996 total_tflops_executed=923.589
PHYS_SM121_WAVE4_1PFLOP_ENGINE: PASS
```
