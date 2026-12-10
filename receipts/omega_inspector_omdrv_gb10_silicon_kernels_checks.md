# omega-inspector & OMSC01 Verification Receipt — Paper #581 (`omdrv_gb10_silicon_kernels`)

- **Witness:** `src/omsci_omdrv_gb10_silicon_kernels.om`
- **Publisher:** `src/omsci_omdrv_gb10_silicon_kernels_publish.om`
- **Lean 4 Proof:** `proofs/OmegaDrvSm121Silicon.lean` (19 decls: 9 theorems + 10 `neg_ctrl_*`, `0 sorry`, `0 native_decide`, standard core axioms `[propext, Classical.choice, Quot.sound]`, bit-exact MacBook Lean 4.32.2 == Spark Lean 4.36.0)
- **Capsule:** `paper/omdrv_gb10_silicon_kernels.omp` (672 B, SHA-256 `d1a3c31fa81ec3e7c21e029b2ecdafe8f18600a8e3cf6b7399fbfca4c588818a`, `omh08_x0=0x57b84166de2d7e97`, `root=0x088a731b5d4658c9`)
- **PDF:** `paper/omdrv_gb10_silicon_kernels.pdf` (91,258 B, `OVERFULL_HBOX: 0`)
- **Gate:** `sh gate_omdrv_gb10_silicon_kernels.sh` -> `GATE_OMDRV_GB10_SILICON_KERNELS: PASS`

## omega-inspector scan --strict --json
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":58,"edges":97,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## omega-inspector verify-capsule --json
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x57b84166de2d7e97","root_digest":"0x088a731b5d4658c9"}
```

## 4-Node Parity (ARM64 + x86_64)
```text
=== OMDRV_GB10_SILICON_KERNELS 4-NODE PARITY (ARM64 + X86_64) ===
NODE_1_MACBOOK_A64MACOS_SHA256=d1a3c31fa81ec3e7c21e029b2ecdafe8f18600a8e3cf6b7399fbfca4c588818a
VERI_PASS x0=0x57b84166de2d7e97
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x57b84166de2d7e97","root_digest":"0x088a731b5d4658c9"}
NODE_1_MACBOOK_TAMPER_RC=61
NODE_2_SPARK_AARCH64_SHA256=d1a3c31fa81ec3e7c21e029b2ecdafe8f18600a8e3cf6b7399fbfca4c588818a
VERI_PASS x0=0x57b84166de2d7e97
NODE_2_SPARK_TAMPER_RC=61
NODE_4_X86LINUX_QEMU_SHA256=d1a3c31fa81ec3e7c21e029b2ecdafe8f18600a8e3cf6b7399fbfca4c588818a
VERI_PASS x0=0x57b84166de2d7e97
NODE_4_X86LINUX_TAMPER_RC=61
NODE_3_PI5_HUB_AARCH64_SHA256=d1a3c31fa81ec3e7c21e029b2ecdafe8f18600a8e3cf6b7399fbfca4c588818a
VERI_PASS x0=0x57b84166de2d7e97
NODE_3_PI5_HUB_TAMPER_RC=61
FOUR_NODE_PARITY_PASS=1
```

## Live Zenodo Publication (`--zenodo-only`)
- **DOI:** `10.5281/zenodo.25029901` (Concept `10.5281/zenodo.25029900`)
- **URL:** `https://zenodo.org/records/25029901` (`HTTP/2 200`)

## Lean 4 Audit Metadata
```yaml
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
negative_control: refuted (10/10 broken-model controls)
broken_model_controls:
  - neg_ctrl_r62_overflow
  - neg_ctrl_ldg128_unaligned
  - neg_ctrl_alu_stall4
  - neg_ctrl_hmma_16cyc
  - neg_ctrl_omma_under29
  - neg_ctrl_nested_bssy
  - neg_ctrl_smem_bank_conflict
  - neg_ctrl_qmd_smem_zero_sts
  - neg_ctrl_lop3_bias_err
  - neg_ctrl_persistent_cta_livelock
```
