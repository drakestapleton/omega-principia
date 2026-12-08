# Paper #568 (`cms_root61m`) — 48-SM Blackwell GB10 (`sm_121`) Zero-NVIDIA VFIO 1-PFLOP Silicon Receipt

```yaml
audit_metadata:
  verdict: NOT_RUN
  workload_kind: gemm
  payload_bytes: 524288
  gemm_shape: 8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128
  reason: "48-SM GB10 GPU actively claimed on ~/handoffs/BOARD.md by omega-8h-math-frontier (healthy VFIO v6 daemon PID 120229); pure-OM-2 kernel compiled on Spark and omega-inspector scan --strict CLEAN; staged for serialized execution by @integrator via gb10-vfio-guard once BOARD.md shows RELEASE."
```

- **Date (UTC):** `2026-12-08`
- **Status:** **`NOT_RUN`** *(honest live-GPU boundary — NEVER preempts an active `BOARD.md` GPU CLAIM and NEVER fabricates GPU throughput numbers)*
- **Target Host / Silicon:** NVIDIA DGX Spark — Blackwell GB10 (`sm_121`, `48 SMs`, `192 Tensor Cores`, `384 warps`, `12,288 threads`) over driverless Linux `vfio-pci` (`/tmp/omega_vfio_kern.shm`, persistent coherent uncached slice `0x790000000`, `NVIDIA_MODS=0`, zero CUDA, zero C/gcc, zero Python)
- **Compiled Kernel Verification (Spark AArch64):**
  - Source: `src/omsci_cms_root61m_gb10_1pflop.om`
  - Compiler: `~/canon/omega-mv/seed/out/omc` (`rc=0`, static AArch64 ELF `30 KiB`)
  - Static scan (`omega-inspector scan --strict --json`): `rc=0`, `verdict=CLEAN`, `functions=50`, `max_regs=12`, `spill_regs=0`, `unbounded_while=0`, `witt_xor_guard=0`, `zeon_retry_trap=0`, `call_cycles=0`
- **Configured Full-Workload Scale & Controls:**
  - `workload_kind=gemm`
  - `payload_bytes=524288` (`8,192 x 64`-byte lossless NVFP4 E2M1 2:4 sparse tiles packed from Stage A's `256`-point Cornell $\sqrt{\sigma} \times \alpha_s$ & $Z^0$ Breit-Wigner signed response grid)
  - `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`
  - Stage B 3-arm live silicon control: positive / sign-inverted / zero (`0x47000000` / `0xc7000000` / `0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`)
  - Stage C sustained 48-SM sweep: `iters = 4096, 8192, 16384` (`10` runs each, `805,306,368` FLOPs/iter, `230.897 TFLOP` total)

## Exact Serialized Execution Command for `@integrator` (After `BOARD.md` `RELEASE`)

```sh
# 1. Verify BOARD.md shows RELEASE after latest CLAIM and PID 120229 is healthy
# 2. Post CLAIM to ~/handoffs/BOARD.md
# 3. Compile & run via gb10-vfio-guard (with fail-closed sudo -n dmesg XID_DELTA=0 capture):
~/canon/omega-mv/seed/out/omc < src/omsci_cms_root61m_gb10_1pflop.om > /tmp/omsci_cms_root61m_gb10_1pflop
chmod +x /tmp/omsci_cms_root61m_gb10_1pflop
gb10-vfio-guard -- /tmp/omsci_cms_root61m_gb10_1pflop
# 4. Post RELEASE immediately after and populate this receipt with verbatim live output & XID_DELTA=0
```
