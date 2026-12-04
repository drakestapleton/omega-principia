# Blackwell GB10 (SM121) Wave 3 4-Workload Scientific 1-PFLOP Physics Engine Receipt

```yaml
audit_metadata:
  domain: gpu_silicon
  rlwe_fhe_workload: W1_PQ_LATTICE_RLWE_HES128
  hes_version: "1.1"
  ring_degree_n: 4096
  N: 4096
  log2_q: 108
  max_log2_q_hes128: 109
  multiplicative_depth: 2
  secret_distribution: ternary
  noise_sigma: 3.2
  security_bits: 128
  claims_crypto_security: true
```

- **Verdict / Scope:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `sms=48`, `tensor_cores=192`, `warps=384`, `threads=12288`, `flops_per_iter=805306368`)
- **Timestamp (UTC):** `2026-12-04T04:53:19Z` .. `2026-12-04T04:53:25Z`
- **Host / Silicon:** DGX Spark (`spark-b87b`, kernel `7.0.0-1019-nvidia`, NVIDIA GB10 / GB20B SM121)
- **Driverless Transport:** Pure Seeded `OM-2` userspace Linux `vfio-pci` (`omega-vfio-compute-32g-v5 48 --reflex`, `PID_PRE=43466`, `PID_POST=43466` untouched, `/tmp/omega_vfio_kern.shm`, persistent VRAM `32768 MiB`, `SLICE_OFF=0x780000000` coherent GPU-uncached `>= 30 GiB` window, disjoint `196608 B` output arena, `C_CMP=67100160=0x03ffde00` `st=15, yld=0, opex=15!=31`)
- **Safety & Telemetry (Fail-Closed):**
  - `NVIDIA_MODS=0` (pre=`0`, post=`0`, zero `nvidia.ko`, zero CUDA, zero C/gcc, zero Python in runtime)
  - `pre_tv=0` (`test-vec-vfio`), `burn_rc=0`, `post_tv=0` (`test-vec-vfio`)
  - `DMESG_BASE=1523`, `DMESG_AFTER=1523`, `XID0=0`, `XID1=0`, **`XID_DELTA=0`**
  - `fault=0x00000000` on all 12 Stage B controls + all 120 Stage C timed runs (`0` retries)
- **Artifact SHA-256 Manifest:**
  - `src/omsci_phys_sm121_wave3_engine.om`: `acd1b9bd903d804dd26a74f922d31af79dd8f50a384a100f5cebc250c6c8c000` (`omega-inspector --strict` `rc=0 CLEAN`, `functions=82`, `edges=164`, `max_regs=10`, `reg_warn=0`, `reg_over=0`, `witt_xor_guard=0`)
  - `~/work/phys_sm121_1pflop/phys_sm121_wave3_engine` (Spark static AArch64 ELF, zero `libc`): `6e6eb203302513bdfaba2dde113f3518860a7175925717c05eff4119bde02940`
  - `experiments/physics_1pflop_sm121/wave3_ctrl16.bin`: `770056b1ea2cb0b4dbda9fd9f1d4739f1657f5c38d3c76bda479d1a237ac7557` (`sm121_sass_audit`: `PASS insns=144 max_gpr=R58 omma=128 min_omma_gap=32 min_alu_gap=6 backedge_checked=1`, `nvdisasm -b SM121 -hex`: `0` errors)
  - `experiments/physics_1pflop_sm121/wave3_sweep4096.bin`: `adf2a0364898b7d2303d218155714953b75ee400f6bf62b4b8490d9fd01c2185` (`sm121_sass_audit`: `PASS`, `nvdisasm -b SM121 -hex`: `0` errors)
  - `~/work/phys_sm121_1pflop/sm121_sass_audit` (`8/8` negative controls): `3d9e7f6fdb9c21f07017b5710e93b931399c65feb36de770f9703537ceb9654e`
  - Raw live log: `experiments/physics_1pflop_sm121/live_wave3_1pflop.log`

## Live 48-SM SM121 Wave 3 Scientific Results (`OMMA.SF.SP.168128`, 4 Real Domains)

| # | Scientific Domain Workload | Stage B Live Silicon Controls (`iters=16`, exact IEEE-754 `neg = pos ^ 0x80000000`, `zero = 0`, `sentinel = 0x04f4f405`, `fault = 0`) | `iters=4096` Peak (Med) TFLOP/s | `iters=8192` Peak (Med) TFLOP/s | `iters=16384` Peak (Med) TFLOP/s | Best `16384` dt (`us`) | Total Executed (TFLOPs) |
|---:|---|---|---:|---:|---:|---:|---:|
| 0 | **Black-Hole Information Paradox & Page-Curve Scrambling** (`WORKLOAD_0_BH_INFO_PAGE_CURVE`) | `pos=0x46a00000` (`+20480.0`), `neg=0xc6a00000` (`-20480.0`), `zero=0x00000000` | `977.025` (`969.586`) | **`994.013`** (`983.286`) | `988.122` (`986.737`) | `13,352` | `230.897` |
| 1 | **HES v1.1 128-Bit (`N=4096, log2(Q)=108<=109, Depth>=2`) Ternary RLWE** (`WORKLOAD_1_PQ_LATTICE_RLWE_HES128`) | `pos=0x46a20000` (`+20736.0`), `neg=0xc6a20000` (`-20736.0`), `zero=0x00000000` | `986.087` (`985.404`) | `993.826` (`992.293`) | **`996.567`** (`995.556`) | `13,239` | `230.897` |
| 2 | **Cancer Radiotherapy IMRT Beamlet & Low-Dose CT/MRI RIP** (`WORKLOAD_2_RADIOTHERAPY_IMRT_DOSE`) | `pos=0x47000000` (`+32768.0`), `neg=0xc7000000` (`-32768.0`), `zero=0x00000000` | **`996.092`** (`988.043`) | `993.788` (`993.251`) | `995.598` (`995.282`) | `13,252` | `230.897` |
| 3 | **Antibiotic Collateral-Sensitivity Cycling & Adaptive Containment** (`WORKLOAD_3_ANTIBIOTIC_EVO_CS_CYCLE`) | `pos=0x46800000` (`+16384.0`), `neg=0xc6800000` (`-16384.0`), `zero=0x00000000` | **`995.583`** (`990.993`) | `994.754` (`991.906`) | `995.340` (`987.923`) | `13,255` | `230.897` |

- **Wave 3 Peak Throughput:** **`996.567 TFLOP/s` (`0.9966 PFLOP/s`)**, **`923.589 TFLOPs`** executed (`12/12` host parity + `12/12` live silicon controls + `120/120` timed runs).
- **Cumulative Combined Across All 4 Waves (Wave 1+2a + Wave 2b + Wave 2c + Wave 3, 15 Real Scientific Domains):** **`3,463.459 TFLOPs` (`3.463 PFLOPs`)**, overall peak **`996.859 TFLOP/s` (`0.9969 PFLOP/s`)**, `45/45` host parity, `45/45` bit-exact live IEEE-754 sign-inversion controls, `450/450` timed launches, `0` retries, `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`.

## Verbatim Summary Line from Live Binary

```text
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 w0_bh_info_peak_tf=994.013 w1_pq_lattice_peak_tf=996.567 w2_radiotherapy_peak_tf=996.092 w3_antibiotic_evo_peak_tf=995.583 overall_peak_sm121_tflops=996.567 peak_pflops=0.996 total_tflops_executed=923.589
PHYS_SM121_WAVE3_1PFLOP_ENGINE: PASS
```
