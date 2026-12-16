# OMSC01 & Omega Inspector Verification Receipt: Paper 627 (proof_carrying_physics_tile_compiler)

- **Claim ID:** DISC-20261216-002 (Paper 627, Bare-Silicon Systems and Formal Verification)
- **Author:** M. Drake Stapleton (ORCID 0009-0002-6890-7111)
- **Capsule SHA-256:** `b8a644c2b5d53bedd1c4a363c818394892948d3b86b3caa688061927052850e6`
- **PDF SHA-256:** `a9c161c5ca2fdf56d5f934e6302fe1a990c5932d07331432fc21eb9636da6b2d`
- **Publication Gate Status:** Pre-Zenodo build, Lean 4 proof, and cross-target replay complete; live Zenodo deposit `BLOCKED` at IP WAF `HTTP 403` (`ref=377947`).
- **Hardware Scope:** `HOST_VERIFIED` (DGX Spark Cortex-X925/Grace `a64linux`, Apple Silicon `a64macos`); `EXERCISED_EMULATED` (`qemu-x86_64` `x86linux`); Raspberry Pi 5 `NOT_RUN` (`No route to host`); Physical Intel/AMD GPUs `NOT_RUN`; Physical NVIDIA GB10 `BLOCKED_HARDWARE` (`XID_DELTA=0`).

## 1. Static Safety Scan (`omega-inspector scan --strict --json`)

### Witness (`src/omsci_proof_carrying_physics_tile_compiler.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":27,"edges":59,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Stage S9 Publisher (`src/omsci_proof_carrying_physics_tile_compiler_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":22,"edges":43,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## 2. Capsule Integrity & Broken-Model Negative Controls

### Valid 672 B OMSC01 Capsule (`omega-inspector verify-capsule --strict --json`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x0a5851f746584edd","root_digest":"0x4d02f87ad75cd6b9"}
```

### Capsule 1-Bit Tamper & Broken-Model Negative Controls (`negative_controls`)
- `broken_model_controls`:
  - `tamper_cap` 1-bit flip (`verify-capsule` exit code `61`):
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x0a5851f746584edd","root_digest":"0x4d02f87ad75cd6b9"}
```
  - Stage S9 publisher 1-bit tamper negative control: exit code `61` (`ERR_TAMPER`)
  - Witness runtime negative controls: `OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)` across `a64linux`, `a64macos`, and `qemu-x86_64` (`rc=61..66`)
  - Lean 4 broken-model negative controls (8 refuted invalid models): `neg_ctrl_e2m1_corrupt_bit_fails`, `neg_ctrl_fp8_wrong_subnormal_bias_fails`, `neg_ctrl_reg_spill_refused`, `neg_ctrl_pareto_latency_regression_refused`, `neg_ctrl_pareto_bytes_regression_refused`, `neg_ctrl_causality_cheat_refused`, `neg_ctrl_unsealed_capsule_refused`, `neg_ctrl_skip_stage_refused`.

## 3. Standalone Lean 4.37.0 Verification & Verbatim `#print axioms` Output

- Command: `~/.elan/bin/lean -DwarningAsError=true proofs/ProofCarryingPhysicsTileCompilerLaw.lean`
- Exit status: `0` (25 theorems verified: 17 positive invariants + 8 `neg_ctrl_*` negative controls, `0 sorry`, `0 native_decide`, standard core axioms only: empty / `[propext, Classical.choice]` / `[propext, Classical.choice, Quot.sound]`).

```text
'ProofCarryingPhysicsTileCompilerLaw.goldilocks_prime_pos' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.goldilocks_reduction_identity' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.e2m1_lower16_zero_and_alg_parity_all16' depends on axioms: [propext,
 Classical.choice]
'ProofCarryingPhysicsTileCompilerLaw.e8m0_sentinel_nan' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.e8m0_zero_subnormal' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.e8m0_unit_one' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.mxfp4_pair_space_4096' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.mxfp4_zero_preserved_all256_scales' depends on axioms: [propext, Classical.choice]
'ProofCarryingPhysicsTileCompilerLaw.fp8_e4m3_parity_all256' depends on axioms: [propext, Classical.choice]
'ProofCarryingPhysicsTileCompilerLaw.moe_xe2_zero_spill_coloring_124avail' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.moe_sm121_zero_spill_coloring_62avail' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.xe2_b60_vs_ptl_headroom' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.shannon_moe_packed_385024_strictly_below_abi_and_legacy' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.pareto_monotone_transitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProofCarryingPhysicsTileCompilerLaw.spark_x925_passes_pareto_gate' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.capsule_size_exact' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.valid_omsc01_gate_passes' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_e2m1_corrupt_bit_fails' depends on axioms: [propext, Classical.choice]
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_fp8_wrong_subnormal_bias_fails' depends on axioms: [propext,
 Classical.choice]
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_reg_spill_refused' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_pareto_latency_regression_refused' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_pareto_bytes_regression_refused' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_causality_cheat_refused' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_unsealed_capsule_refused' does not depend on any axioms
'ProofCarryingPhysicsTileCompilerLaw.neg_ctrl_skip_stage_refused' does not depend on any axioms
```
