# omega-inspector & OMSC01 Verification Receipt — Paper #580 (`omdrv_universal_algebra`)

- **Witness:** `src/omsci_omdrv_universal_algebra.om`
- **Publisher:** `src/omsci_omdrv_universal_algebra_publish.om`
- **Lean 4 Proof:** `proofs/OmegaDrvUniversalSafety.lean` (25 decls: 14 theorems + 11 `neg_ctrl_*`, `0 sorry`, `0 native_decide`, zero `Classical.choice`, bit-exact MacBook Lean 4.32.2 == Spark Lean 4.36.0)
- **Capsule:** `paper/omdrv_universal_algebra.omp` (672 B, SHA-256 `9d3ab45afc053b4f3047781c8c1812eb95db4ee0e1f3b5b0e060b4760dd73fb3`, `omh08_x0=0x78a09e901496752d`, `root=0x90cfe8a45a89b576`)
- **PDF:** `paper/omdrv_universal_algebra.pdf` (82,014 B, `OVERFULL_HBOX: 0`)
- **Gate:** `sh gate_omdrv_universal_algebra.sh` -> `GATE_OMDRV_UNIVERSAL_ALGEBRA: PASS`

## omega-inspector scan --strict --json
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":58,"edges":97,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## omega-inspector verify-capsule --json
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x78a09e901496752d","root_digest":"0x90cfe8a45a89b576"}
```

## 4-Node Parity (ARM64 + x86_64)
```text
=== OMDRV_UNIVERSAL_ALGEBRA 4-NODE PARITY (ARM64 + X86_64) ===
NODE_1_MACBOOK_A64MACOS_SHA256=9d3ab45afc053b4f3047781c8c1812eb95db4ee0e1f3b5b0e060b4760dd73fb3
VERI_PASS x0=0x78a09e901496752d
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x78a09e901496752d","root_digest":"0x90cfe8a45a89b576"}
NODE_1_MACBOOK_TAMPER_RC=61
NODE_2_SPARK_AARCH64_SHA256=9d3ab45afc053b4f3047781c8c1812eb95db4ee0e1f3b5b0e060b4760dd73fb3
VERI_PASS x0=0x78a09e901496752d
NODE_2_SPARK_TAMPER_RC=61
NODE_4_X86LINUX_QEMU_SHA256=9d3ab45afc053b4f3047781c8c1812eb95db4ee0e1f3b5b0e060b4760dd73fb3
VERI_PASS x0=0x78a09e901496752d
NODE_4_X86LINUX_TAMPER_RC=61
NODE_3_PI5_HUB_AARCH64_SHA256=9d3ab45afc053b4f3047781c8c1812eb95db4ee0e1f3b5b0e060b4760dd73fb3
VERI_PASS x0=0x78a09e901496752d
NODE_3_PI5_HUB_TAMPER_RC=61
FOUR_NODE_PARITY_PASS=1
```

## Live Zenodo Publication (`--zenodo-only`)
- **DOI:** `10.5281/zenodo.25029583` (Concept `10.5281/zenodo.25029582`)
- **URL:** `https://zenodo.org/records/25029583` (`HTTP/2 200`)

## Lean 4 Audit Metadata
```yaml
sorry_count: 0
native_decide_count: 0
axioms: [propext, Quot.sound]
negative_control: refuted (11/11 broken-model controls)
broken_model_controls:
  - neg_ctrl_dma_uaf
  - neg_ctrl_smmu_overlap
  - neg_ctrl_cca0_wb
  - neg_ctrl_ring_overrun
  - neg_ctrl_omvol01_wrap
  - neg_ctrl_mmio_ro_write
  - neg_ctrl_cap_escalation
  - neg_ctrl_rdma_uaf
  - neg_ctrl_kms_scanout_uaf
  - neg_ctrl_pcie_d3hot_dma
  - neg_ctrl_cxl_hdm_overlap
```
