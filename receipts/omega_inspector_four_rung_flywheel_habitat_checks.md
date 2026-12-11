# omega-inspector Audit Receipt: Paper #584 (`four_rung_flywheel_habitat`) — The Four-Rung Closed-Loop Machine-Native Habitat

- **Paper:** #584 (`four_rung_flywheel_habitat`)
- **Live Zenodo DOI:** [`10.5281/zenodo.25090336`](https://zenodo.org/records/25090336) (Concept `10.5281/zenodo.25090335`, HTTP/2 200)
- **Compiler Pin:** MacBook `omc` (`a64macos`) SHA-256 `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`
- **Capsule:** `paper/four_rung_flywheel_habitat.omp` (672 B, SHA-256 `934098e2523d795bd2d2bef41fe62fe5bef607d561353085f16dde001392ce30`, `omh08_x0=0xeb2c55dabf086b39`, `root=0x8fcf2eb31f00cf9d`)
- **4-Node Cross-ISA Bit-Exact Parity (`4_NODE_CROSS_ISA_BIT_EXACT_PARITY_PASS`):**
  - Apple Silicon MacBook (`a64macos`): `934098e2523d795bd2d2bef41fe62fe5bef607d561353085f16dde001392ce30`
  - DGX Spark Grace (`a64linux`): `934098e2523d795bd2d2bef41fe62fe5bef607d561353085f16dde001392ce30`
  - Raspberry Pi 5 `hub` (`a64linux`): `934098e2523d795bd2d2bef41fe62fe5bef607d561353085f16dde001392ce30`
  - GCP Cloud `x86_64` (`x86linux`): `934098e2523d795bd2d2bef41fe62fe5bef607d561353085f16dde001392ce30`
- **Lean 4 Governance Proofs (`proofs/FourRungFlywheelHabitatLaw.lean`, `Lean 4.36.0 -DwarningAsError=true` & `Lean 4.32.2`):** `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Quot.sound]` (zero `Classical.choice`), `broken_model_controls`: `neg_ctrl_01_r1_accepts_leak`, `neg_ctrl_02_r1_accepts_regression`, `neg_ctrl_03_r2_accepts_replay`, `neg_ctrl_04_r2_ignores_verifier_sha`, `neg_ctrl_05_r3_ignores_rmr_overlap`, `neg_ctrl_06_r3_ignores_cap`, `neg_ctrl_07_r4_rtl_ignores_smem0`, `neg_ctrl_08_r4_non_deterministic_seed` (`8/8` broken-model negative controls refuted alongside `11/11` core theorems = `19/19` declarations).
- **Hardware Scope:**
  - **Rung 1 Live GB10 BF16 `sft_v2` Qualification:** **`FULL_WORKLOAD_GPU_PASS`** (`workload_kind=training`, `layers=12`, `tokens=934200`, `payload_bytes=311000000`, `model=155M-OLLMCK03-NP2`; LIVE 48-SM Blackwell GB10 VFIO `vfio-pci` + ARM SMMUv3 `IOMMU group 20`, `PID 56371`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `sft_val` `1,924,935 -> 1,619,941`, `4/4` leak audits `collisions=0`, sealed `EXP-RSI-003` Lean 4.36.0 `0/12 -> 3/12`, `bench165` compile `4/165 -> 16/165`).
  - **Rung 3 Live GB10 10,000-Tick Reflex Loop:** **`MICROKERNEL_SASS_PASS`** (`payload_bytes=64`, `workload_kind=vfio_reflex_doorbell`, `p50=3,616 ns`, `p99=8,064 ns`, `0` misses `> 100 microseconds`, `XID_DELTA=0`).
  - **Honest `NOT_RUN` Hardware Boundaries:** physical console USB boot of `OMAP01.EFI`, physical Lattice `ECP5-85F` JTAG board flash, external third-party GPU `OMBN01` pulls, and `EXP-RSI-003` sealed OM-2 solve (`0/12` at `155.5M`).

## Static Scans (`omega-inspector scan --strict --json`)
- `src/omsci_four_rung_flywheel_habitat.om`: `rc=0`, `CLEAN`, `functions=62`, `edges=109`, `max_regs=15`, `reg_over=0`, `spill_regs=0`, `param_over6=0`
- `src/omsci_four_rung_flywheel_habitat_publish.om`: `rc=0`, `CLEAN`, `functions=20`, `edges=32`, `max_regs=11`, `reg_over=0`, `spill_regs=0`, `param_over6=0`

## Capsule & Bundle Negative Controls
- `omega-inspector verify-capsule paper/four_rung_flywheel_habitat.omp`: `rc=0`, `PASS`, `omh08_x0=0xeb2c55dabf086b39`, `root_digest=0x8fcf2eb31f00cf9d`
- 1-bit tamper (`byte 192 ^= 1`, pure POSIX `dd` + `od`, zero Python): `rc=61` (`ERR_TAMPER`), publisher emits `0` bytes
- 8/8 live bundle corruption negative controls (`collisions=1`, injected non-zero fault delta, `forged_credit=1`, `unsafe_mmio_writes=1`, `illegal_grants=1`, `stage1_eq_stage2=0`, `mixed_fails=1`, and injected forbidden Lean axiom token): all 8 trapped fail-closed (`rc=108`)

## Verbatim Spark Lean 4.36.0 `#print axioms` Output

```
Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
'FourRungFlywheelHabitatLaw.rung1_preserves_invariant' depends on axioms: [propext, Quot.sound]
'FourRungFlywheelHabitatLaw.rung1_monotone_best_energy' depends on axioms: [propext, Quot.sound]
'FourRungFlywheelHabitatLaw.rung1_leak_never_promotes' depends on axioms: [propext]
'FourRungFlywheelHabitatLaw.rung1_frozen_immutable' depends on axioms: [propext]
'FourRungFlywheelHabitatLaw.rung2_preserves_invariant' depends on axioms: [propext, Quot.sound]
'FourRungFlywheelHabitatLaw.rung2_forged_or_replay_zero_credit' depends on axioms: [propext]
'FourRungFlywheelHabitatLaw.rung3_doorbell_iff_all_invariants' depends on axioms: [propext]
'FourRungFlywheelHabitatLaw.rung3_trace_zero_unsafe_doorbells' depends on axioms: [propext]
'FourRungFlywheelHabitatLaw.rung4_rtl_qmd_smem0_unreachable' depends on axioms: [propext]
'FourRungFlywheelHabitatLaw.rung4_seed_fixed_point' does not depend on any axioms
'FourRungFlywheelHabitatLaw.four_rung_flywheel_closed_loop_safety' depends on axioms: [propext, Quot.sound]
'FourRungFlywheelHabitatLaw.neg_ctrl_01_r1_accepts_leak' does not depend on any axioms
'FourRungFlywheelHabitatLaw.neg_ctrl_02_r1_accepts_regression' does not depend on any axioms
'FourRungFlywheelHabitatLaw.neg_ctrl_03_r2_accepts_replay' does not depend on any axioms
'FourRungFlywheelHabitatLaw.neg_ctrl_04_r2_ignores_verifier_sha' does not depend on any axioms
'FourRungFlywheelHabitatLaw.neg_ctrl_05_r3_ignores_rmr_overlap' does not depend on any axioms
'FourRungFlywheelHabitatLaw.neg_ctrl_06_r3_ignores_cap' does not depend on any axioms
'FourRungFlywheelHabitatLaw.neg_ctrl_07_r4_rtl_ignores_smem0' does not depend on any axioms
'FourRungFlywheelHabitatLaw.neg_ctrl_08_r4_non_deterministic_seed' does not depend on any axioms
```
