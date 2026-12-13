# `omega-inspector` Strict & Capsule Receipts — Paper #591 (`datacenter_gpu_h2h_moe_122b_om2`)

- `omega-inspector scan src/omsci_datacenter_gpu_h2h_moe_122b_om2.om --strict --json`:
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":32,"edges":57,"max_regs":14,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`
- `omega-inspector scan src/omsci_datacenter_gpu_h2h_moe_122b_om2_publish.om --strict --json`:
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":23,"edges":41,"max_regs":14,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`
- `omega-inspector verify-capsule paper/datacenter_gpu_h2h_moe_122b_om2.omp`:
  `{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x37f9c03afe41cba5","root_digest":"0x5525a7dfcfa0071e"}`
- 3-node bit-exact `.omp` SHA-256 (Spark `aarch64` == `qemu-x86_64` `x86linux` == Raspberry Pi 5 `hub` `aarch64`):
  `a5ba32a8e3128469d38e476f9857e435229551306501eee48216c4e76a6d4d78`
