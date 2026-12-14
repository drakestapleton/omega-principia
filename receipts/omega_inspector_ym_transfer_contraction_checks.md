---
audit_metadata:
  paper_stem: ym_transfer_contraction
  audit_floor: "2026-11-28"
  checked_on: "2026-12-12"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/YangContraction.lean
  lean_verified: true
  lean_declarations: 37
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_11, broken_model: "An increased four term mass threshold", refuted: true}
    - {name: neg_ctrl_12, broken_model: "A missing periodic prefactor", refuted: true}
    - {name: neg_ctrl_13, broken_model: "Replacing a trace by one mode", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 85a7b8172e1a7ea99fd2a878af42b64d50e11f5c7f770a4d8318187b3db93361
  packet_sha256: 26fcb193f6a94a6a164b39aa153587d11fe082a74ba542cd1d1deccf88e88020
  omh08_x0: "0xaad4e92a03eb6023"
  root_digest: "0x8b89c41fd33e1bed"
---

# Verification for Uniform contraction of the periodic SU(3) Wilson transfer operator through beta = 1.1502143

**Wilson series 1 of 7.** I checked the formal statements, numerical replay and document generation separately. The complete theorem statements and their axiom reports are in `YangContraction.txt`. The file `verify.txt` records the replay of the common data and calculation files. The capsule ties the supplied reports to one release. A successful capsule check alone establishes no mathematical result.

## Typesetting revision 1.0.1

I regenerated the manuscript using the two-column SU(3) layout. I reran the Lean index and obtained the same transcript as in version 1.0.0. The proof sources, packet and 672-byte capsule are unchanged. The updated publisher emitted identical TeX, metadata and citation files on Apple Silicon, DGX Spark, Raspberry Pi 5 and an emulated x86_64 target. The first three runs used physical machines.

Two clean builds with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1797076800` produced the same 6-page PDF with no overfull boxes or unresolved references.

```text
dc9d5b381fce9921d9b6d093360e849e52208b3c0e3096aa1815c2a9e5291d95  00-ym_transfer_contraction.pdf
7f9ef0aee19917afe22084f0491ecf1ea21de9aa05a272f8a52ccf900df700cc  01-ym_transfer_contraction.tex
c0e6623d5beb3d13d2b949dc793b28643b2d9b0fb2b7b262eb6af16098807e46  omsci_ym_transfer_contraction_publish.om
```

## Formal checks

I used Lean 4.32.0 with the supplied lake manifest and ran the paper file with warnings as errors. Each declaration below has its own axiom report. The negative controls also passed under Lean 4.36.0. The three broken models below were refuted. The program models `admit_iff` and `neg_ctrl_missing` test the counter conditions on the witness. They do not formalize the compiler or its byte parser.

- `YangSeries.neg_ctrl_11` rules out an increased four term mass threshold.
- `YangSeries.neg_ctrl_12` rules out a missing periodic prefactor.
- `YangSeries.neg_ctrl_13` rules out replacing a trace by one mode.

```text
'YangMills.UnitRange.rate115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.UnitRange.mass115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.UnitRange.mass_log115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.UnitRange.reject115' depends on axioms: [propext]
'YangMills.UnitRange.band_tests115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.UnitRange.word_escape115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.UnitRange.rateClock' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.UnitRange.mass_logClock' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Orbit.ring115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Orbit.decay115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Orbit.ring110' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Row115.corr115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.LinkRate.norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.LinkRate.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'SU3SlabGrid.Symmetric.conditional_ring' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.UnitRange.mass_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.TemporalProfile.norm_from_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.TemporalProfile.four_length_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Probe.nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Orbit.approved115' depends on axioms: [propext]
'YangMills.Orbit.inputs115' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.change_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.data' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.exactCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.right_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.staircase' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.through11501000' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.through11502140' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.through11502143' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.FaceShift.rounded_down' depends on axioms: [propext]
'YangMills.FaceShift.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Capsule and compiler checks

The following line is the output of `SHOW` on the release packet.

```text
YANG01 paper=1 bytes=10534 indexed=37 counterexamples=18 sha256=26fcb193f6a94a6a164b39aa153587d11fe082a74ba542cd1d1deccf88e88020 x0=0xaad4e92a03eb6023 root=0x8b89c41fd33e1bed guards=6
```

I rebuilt the reader and the publisher on Apple Silicon, DGX Spark and Raspberry Pi 5. All three produced the same 672 bytes and agreed on the TeX, upload metadata input and citation file. I also checked the Linux x86_64 build under QEMU. That run used emulation on Spark. It adds a target architecture to the three physical machines. The x86_64 comparison covers the capsule and the three publisher outputs.

| Target or input | SHA-256 |
| --- | --- |
| Omega Harness Linux compiler at `6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8` | `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` |
| Linux AArch64 reader | `6719ce5501382507439d7f3d633d99d6dd252dede768778e2564762d849289ab` |
| Linux AArch64 paper publisher | `6c27e854e3ff3daadcfbeec2822c6f6d33b567d2bf33ea4d92464728bc1c99d7` |
| Mac compiler | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` |
| Mac reader after local signing | `83b7b4f8cd44cc98c7cfe2f4dda6e0a7167ef32a1f1793dff88184980fd709eb` |
| Mac publisher after local signing | `a18c801445109894f1bf3f8a4a4c8b379c52df73984d3c9d3319919920b68834` |
| Linux x86_64 reader | `c55291606cfd7f0609433beaf20851ade8dfdb060b30aa3ba929c27fda117e6b` |
| Linux x86_64 paper publisher | `eec777f51ba1bf38406c4f56fcf3e36cb34a966e0ca9817be176429c26ecf01e` |
| Release capsule | `85a7b8172e1a7ea99fd2a878af42b64d50e11f5c7f770a4d8318187b3db93361` |

### External negative tests

An unrecognized series number, swapped names, a disallowed axiom, removed entries, a missing control, a changed control, an altered required result, malformed hex, a false pass, an extra byte and a truncated packet each returned 108 with empty output in the shared reader test. The reader also tests six capsule faults internally. They cover a flipped bit, stage order, omitted negative controls, an admitted proof, a broken chain and a missing publication seal. The expected return codes are 61, 62, 63, 64, 65 and 66 respectively.

On the Mac I sent a flipped bit, a 671 byte input, a 673 byte input and a different paper's capsule to each of the three publisher modes. All twelve requests and one invalid mode returned 61 with no output. The publisher matches every byte of this paper's capsule. The packet SHA-256 check in the replay instructions is independent of the reader.

## Omega Inspector output

The commands were `scan FILE --strict --json` and `verify-capsule FILE --json`. The reader scan reports one register warning. Its strict verdict was clean. The last two reports show the valid capsule and the one bit change.

```text
omsci_yang_series.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":60,"edges":101,"max_regs":16,"reg_warn":1,"reg_over":0,"spill_regs":1,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_ym_transfer_contraction_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
ym_transfer_contraction.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xaad4e92a03eb6023","root_digest":"0x8b89c41fd33e1bed"}
ym_transfer_contraction.omp with the first byte changed from 0x4f to 0x4e
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xaad4e92a03eb6023","root_digest":"0x8b89c41fd33e1bed"}
```

### Replay dependencies

The six child processes ran in order on the Mac. Each compared its result with the supplied bytes or a saved inspector result. The bounds are in milliseconds. I subtracted the request finish and start times respectively from a host clock sample taken inside each process. The intervals constrain clock offset. Elapsed time includes the host call.

```jsonl
{"req_id":1,"t_lo":-15,"t_hi":37,"elapsed_ms":52,"step":"witness","rc":0}
{"req_id":2,"parent":1,"t_lo":-9,"t_hi":39,"elapsed_ms":48,"step":"seal","rc":0}
{"req_id":3,"parent":2,"t_lo":-8,"t_hi":26,"elapsed_ms":34,"step":"audit","rc":0}
{"req_id":4,"parent":3,"t_lo":-7,"t_hi":26,"elapsed_ms":33,"step":"tex","rc":0}
{"req_id":5,"parent":4,"t_lo":-8,"t_hi":27,"elapsed_ms":35,"step":"metadata","rc":0}
{"req_id":6,"parent":5,"t_lo":-8,"t_hi":26,"elapsed_ms":34,"step":"citation","rc":0}
```

Running `omega-inspector inspect TRACE.jsonl --json` on those lines gave

```json
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":6,"edges":5,"skew_lo":-7,"skew_hi":26,"cycle_found":false,"skew_conflict":false}
```

### Additional source scans

```text
omsci_open_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":25,"edges":53,"max_regs":14,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_yang_mills_su3.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":33,"edges":53,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_channel_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":13,"edges":16,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_folded_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":12,"edges":15,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_ir_gap_wave10_irrep15.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":228,"edges":811,"max_regs":16,"reg_warn":12,"reg_over":0,"spill_regs":1,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_moving_window_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":4,"edges":4,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_orbit_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":34,"edges":59,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_pair_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":12,"edges":19,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_partition_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":14,"edges":26,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_six_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":37,"edges":67,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_temporal_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":4,"edges":3,"max_regs":8,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_thermal_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":16,"edges":28,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_trace_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":11,"edges":15,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_uv_floor_wave4_joint_closure.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":57,"edges":180,"max_regs":14,"reg_warn":6,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_window_archive.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":19,"edges":28,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Coupling comparison

I checked the 2,144 entries of `shift.txt` by compiling the supplied `YangContraction.lean` under the manifest and running `YangRates.lean`. Lean and `su3_shift_collider.om` emitted identical files. I independently took the ceiling of the smaller quadratic root in Wolfram Language for all 2,144 entries. All agreed. The integer sum was 1,973,344,890 and the position-weighted sum was 2,151,895,371,690. The Lean proof of `FaceShift.optimal` concerns the least passing millionth. The connection to the transfer operator is `FaceShift.staircase`.

On Apple Silicon, both Linux ARM64 machines and emulated x86_64, inputs `L`, `X`, `XX` and `q` gave 62, 63, 61 and 61 with empty output. The first lowers the last rate, the second requests a step outside the bound, the last two are malformed. The reader also rejected a substitution of the endpoint theorem name in the packet with status 108. The exact values of the shifted coefficients in the proof are rational numbers.

| Artifact | SHA-256 |
| --- | --- |
| Omega source | `84b171ab413c16c12435199ef51a8ecc9ef50aecef372b366bf43f3e92b0d85b` |
| Rate file | `09e3dcf82fcadf27df4bbce3c6f2268142a2b2bda17a81a8e8cdd24e24954250` |
| Linux ARM64 | `61a04f6f3d648d4797353c35dfe76ed95685887b353144fa4195e2dc57568a07` |
| Signed macOS ARM64 | `58a487ae0bfadfb67a512664ccc6ffb8fa2fc637660c1d9722b6a2ca68d87579` |
| Linux x86_64 | `a4e121f5d1a80d0470ee337251945432b0b7a1b5e1079f1b5db735ea689eb78d` |

```text
su3_shift_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":4,"edges":4,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
