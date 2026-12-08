# 2031–2040 Next-Gen CERN Detector Simulator (Paper #569) — DGX Spark 48-SM Blackwell GB10 & 20-Core Grace Hardware Receipt

```yaml
audit_metadata:
  verdict: NOT_RUN
  workload_kind: gemm
  payload_bytes: 524288
  gemm_shape: 8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128
  status_reason: "GPU actively claimed by omega-8h-math-frontier on Spark VFIO PID 120229; binary compiled and queued for serialized integrator execution once BOARD.md posts RELEASE"
```

## 1. Honest Live GB10 Execution Status: `NOT_RUN` (Compiled, Verified Clean, Queued for `@integrator`)

- **Date (UTC):** `2026-12-08`
- **Target Host / Silicon:** NVIDIA DGX Spark — Blackwell GB10 (`sm_121`, `48 SMs`, `192 Tensor Cores`, `384 warps`, `12,288 threads`) + 20-core Grace ARMv9
- **Live GPU Verdict:** **`NOT_RUN`** (zero fabricated GPU throughput or fault numbers; VFIO v6 daemon `PID 120229` untouched while actively claimed by `omega-8h-math-frontier` on `~/handoffs/BOARD.md`)
- **Compiled Binary Verification (Completed on Spark `2026-12-08`):**
  - Source: `src/omsci_cern_nextgen_gb10_1pflop.om` (100% pure seeded `OM-2`, zero CUDA, zero `nvidia.ko`, zero C/gcc, zero Python)
  - Spark Compiler (`~/canon/omega-mv/seed/out/omc`, strict 16-reg zero-spill): compiled cleanly to `30,144`-byte static AArch64 ELF
  - Static Hazard Scan (`omega-inspector scan --strict --json`): `rc=0`, `verdict=CLEAN`, `functions=50`, `max_regs=12`, `spill_regs=0`, `unbounded_while=0`, `zeon_retry_trap=0`
- **Target Workload Design (Ready for Live VFIO Burst):**
  - Persistent coherent uncached slice: `0x790000000` over `/tmp/omega_vfio_kern.shm` (`gb10-vfio-guard`, `PID_PRE=PID_POST` untouched)
  - Payload: `payload_bytes=524288` (`8,192 x 64`-byte lossless NVFP4 E2M1 2:4 sparse tiles packed from the 320-point 4-detector sensitivity grid covering SHiP, FPF, ALICE 3, and LHCb Upgrade II)
  - Stage B 3-arm live silicon control gate: `pos_f32_hex=0x47000000`, `neg_f32_hex=0xc7000000`, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`
  - Stage C SM121 `OMMA.SF.SP.168128` 64x-unrolled sweep: `iters = 4096, 8192, 16384` (`10` runs each, `805,306,368 FLOPs/iter` across `384` warps, `230.897 TFLOP` total)

## 2. Exact Serialized Execution & Dynamic Bundle Update Commands for `@integrator`

Once `tail -n 30 ~/handoffs/BOARD.md` on Spark shows an explicit `RELEASE` after the latest `CLAIM`:

```sh
# 1. Post CLAIM on ~/handoffs/BOARD.md, verify DMESG_BASE via fail-closed sudo -n dmesg, and run via gb10-vfio-guard:
~/canon/omega-mv/seed/out/omc < src/omsci_cern_nextgen_gb10_1pflop.om > build/omsci_cern_nextgen_gb10_1pflop
chmod +x build/omsci_cern_nextgen_gb10_1pflop
gb10-vfio-guard build/omsci_cern_nextgen_gb10_1pflop

# 2. Record DMESG_AFTER, XID_DELTA=0, NVIDIA_MODS=0, PID_PRE==PID_POST, Stage B 4700/c700/0000, peak/med/tot TFLOP/s,
#    then immediately post RELEASE on ~/handoffs/BOARD.md.

# 3. Dynamically re-seal the 1,184-byte bundle (leaving 672-byte paper/cern_nextgen.omp 100% bit-identical!)
#    and re-emit LaTeX / Zenodo JSON / CFF / PDF with live measured GPU numbers (in milli-TFLOP/s):
./build/omsci_cern_nextgen_detectors --bundle-gb10 <PEAK_MILLI_TF> <MED_MILLI_TF> <TOT_MILLI_TF> 0 > build/cern_nextgen_live.omb
./build/omsci_cern_nextgen_publish --tex    < build/cern_nextgen_live.omb > paper/cern_nextgen.tex
./build/omsci_cern_nextgen_publish --zenodo < build/cern_nextgen_live.omb > paper/cern_nextgen.zenodo.json
./build/omsci_cern_nextgen_publish --cff    < build/cern_nextgen_live.omb > paper/cern_nextgen.cff
tectonic --outdir paper paper/cern_nextgen.tex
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
