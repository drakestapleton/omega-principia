# Omega-Inspector Static, Capsule & 3-Target Parity Receipt (Paper #589: accelerated_cure_oncology_gb10)
Timestamp UTC: 2026-12-12T23:05:00Z

## Static Scan (`omega-inspector scan --strict --json`)
- `src/omsci_accelerated_cure_oncology_gb10.om`:
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":31,"edges":56,"max_regs":15,"reg_warn":2,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
- `src/omsci_accelerated_cure_oncology_gb10_publish.om`:
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":24,"edges":44,"max_regs":14,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## Capsule Verification & 3-Target Cross-ISA Bit-Exact Parity
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xf641c349218e2840","root_digest":"0x24903a1d54e4e8df"}
```
- `3TARGET_OMP_SHA256=53c4970d0105308a8c9f7e121ab437863f1712c9497a0d802147b54ed1328de3` (DGX Spark `aarch64` == Raspberry Pi 5 `aarch64` == `qemu-x86_64` `x86linux`)
- `MUTANTS_REJECTED=5376/5376` on all 3 targets
- `OMSC01_NEG_CTRLS=6/6` (`rc=61` through `66`) on all 3 targets
- `PUB_TAMPER_1BIT_RC=61` (`0` bytes emitted)
- `X86_PUBLISHER_PARITY=PASS` (`paper/accelerated_cure_oncology_gb10.tex` bit-identical across `aarch64` and `x86linux`)
- `PAPER_LINT=PASS` (mode `0`: `0` stack litany, `0` AI dashes, sole-author singular voice `I`/`my`/`me`)
- `TECTONIC_OVERFULL_HBOX=0` (`6` pages, `138.5 KiB` PDF)
- `LEAN4_PROOF`: `proofs/AcceleratedCureOncologyGb10Law.lean` (`SHA-256 8bd9c6fafae7922beb567f50be715e6f9abd972177ef422415355d0f122161b6`, identical to `accelerated-cure/proofs/OmegaBioEscape.lean`, `17/17` declarations = `10` core laws + `7` `broken_model_controls` `neg_ctrl_01` through `neg_ctrl_07` refuted, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Quot.sound]`, `#print axioms` audited on all 17 declarations, zero `Classical.choice`, zero Mathlib, `-DwarningAsError=true`)
- `GPU_SCOPE`: `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `NVIDIA_MODS=0`, `XID_DELTA=0`
