# omega-inspector Audit Receipt: Paper #583 (`omega_exit_2126_proc`)

- **Paper:** #583, Proof-Carrying 2126 Pure-Omega Engineering Process & Closed-Loop Telemetry Routing on `omega-exit`
- **Live Zenodo DOI:** [`10.5281/zenodo.25069959`](https://zenodo.org/records/25069959) (Concept `10.5281/zenodo.25069958`, HTTP 200)
- **Compiler Pin:** `omc` SHA-256 `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173` (`omega-mv` `dbc6fed8c`)
- **Capsule:** `paper/omega_exit_2126_proc.omp` (672 B, SHA-256 `c3a12aad8f534e729cf18a00eb5fe021729f47cfc36d52ebb43d425362ae6a88`, `omh08_x0=0x0914e690dfae57ae`, `root=0x07e94309ac1fb7c8`)
- **Multi-Target Bit-Exact Parity:** DGX Spark ARM64 (`c3a12aad...`) == Raspberry Pi 5 `hub` ARM64 (`c3a12aad...`) == Linux `x86_64` (`c3a12aad...`)

## Static Scans (`omega-inspector scan --strict --json`)
- `src/omsci_omega_exit_2126_proc.om`: `rc=0`, `verdict=CLEAN`, `functions=62`, `max_regs=15`, `reg_over=0`, `spill_regs=0`
- `src/omsci_omega_exit_2126_proc_publish.om`: `rc=0`, `verdict=CLEAN`, `functions=20`, `max_regs=11`, `reg_over=0`, `spill_regs=0`

## Capsule & Bundle Negative Controls
- `omega-inspector verify-capsule paper/omega_exit_2126_proc.omp`: `rc=0 PASS`
- 1-bit tamper (`byte 192 ^= 1`): `rc=61` (`ERR_TAMPER`), publisher emits `0` bytes
- Bundle corruption negative controls (`survived=1`, injected non-core axiom, `remaining_droplets=1`, `harness_stub_bytes=9999`): all 4 trapped (`rc=108`)

## Lean 4.36.0 Verification (`proofs/OmegaExit2126Proc.lean`)
- `lean -DwarningAsError=true proofs/OmegaExit2126Proc.lean`: `0` errors, `0` warnings, `0 sorry`, `0 native_decide`
- 12 declarations: 9 theorems directly over mechanically lifted `OSC1IR` `23f2f03afed5...` + 3 broken-model negative controls (`broken_model_controls`: `neg_ctrl_01_broken_admit_le`, `neg_ctrl_02_broken_dec_underflow`, `neg_ctrl_03_broken_cost_ignores_err`) explicitly refuted in Lean 4 to prove non-vacuity.

Verbatim Lean 4.36.0 `#print axioms` output:

```
'ExitPoolCoreLifted.omir_identity_bound' does not depend on any axioms
'ExitPoolCoreLifted.pc_cost_exact' depends on axioms: [propext]
'ExitPoolCoreLifted.pc_admit_exact_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExitPoolCoreLifted.pc_inc_active_safe_and_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExitPoolCoreLifted.pc_dec_active_saturating_no_underflow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExitPoolCoreLifted.pc_mark_down_exact_backoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExitPoolCoreLifted.pc_record_sample_ewma_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExitPoolCoreLifted.pc_pick_empty_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExitPoolCoreLifted.pc_pick_telemetry_and_failover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExitPoolCoreLifted.neg_ctrl_01_broken_admit_le' does not depend on any axioms
'ExitPoolCoreLifted.neg_ctrl_02_broken_dec_underflow' does not depend on any axioms
'ExitPoolCoreLifted.neg_ctrl_03_broken_cost_ignores_err' does not depend on any axioms
```
