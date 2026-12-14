---
audit_metadata:
  paper_stem: ym_sparse_gap
  audit_floor: "2026-11-28"
  checked_on: "2026-12-12"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/YangSparseGap.lean
  lean_verified: true
  lean_declarations: 18
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_41, broken_model: "Recovery of an additive constant from differences", refuted: true}
    - {name: neg_ctrl_42, broken_model: "An early ratio used as an upper bound on later ratios", refuted: true}
    - {name: neg_ctrl_43, broken_model: "A spectral endpoint inferred from a vanishing measurement", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: f663166b9dfe43ab780c0d0446c3a70b1884dd9bf40331aed414fd1ebf41b6d3
  packet_sha256: 4d9beee31ffa9e199f048af12306b8d80099792abadca065f2ceb705f8b3e84a
  omh08_x0: "0x34da150839a8a200"
  root_digest: "0x519a504aa3dee02a"
---

# Verification for Testing a proposed spectral gap with sparse Euclidean differences and long ratios

**Wilson series 4 of 7.** I checked the formal statements, numerical replay and document generation separately. The complete theorem statements and their axiom reports are in `YangSparseGap.txt`. The file `verify.txt` records the replay of the common data and calculation files. The capsule ties the supplied reports to one release. A successful capsule check alone establishes no mathematical result.

## Typesetting revision 1.0.1

I regenerated the manuscript using the two-column SU(3) layout. I reran the Lean index and obtained the same transcript as in version 1.0.0. The proof sources, packet and 672-byte capsule are unchanged. The updated publisher emitted identical TeX, metadata and citation files on Apple Silicon, DGX Spark, Raspberry Pi 5 and an emulated x86_64 target. The first three runs used physical machines.

Two clean builds with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1797076800` produced the same 4-page PDF with no overfull boxes or unresolved references.

```text
755ce2f503af37741bb3e3bea85eb8991133d86747511138d9aca150971ea963  00-ym_sparse_gap.pdf
e08ae17df4d8a300596f35c76f7eeba775d5677a8a7a9841340147e890553311  01-ym_sparse_gap.tex
3b9ea5dc28b6ef5edba157d59c544c4265d508c0902c99ab8701d26bbd609d2d  omsci_ym_sparse_gap_publish.om
```

## Formal checks

I used Lean 4.32.0 with the supplied lake manifest and ran the paper file with warnings as errors. Each declaration below has its own axiom report. The negative controls also passed under Lean 4.36.0. The three broken models below were refuted. The program models `admit_iff` and `neg_ctrl_missing` test the counter conditions on the witness. They do not formalize the compiler or its byte parser.

- `YangSeries.neg_ctrl_41` rules out recovery of an additive constant from differences.
- `YangSeries.neg_ctrl_42` rules out an early ratio used as an upper bound on later ratios.
- `YangSeries.neg_ctrl_43` rules out a spectral endpoint inferred from a vanishing measurement.

```text
'YangMills.Detection.gap_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Detection.failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Detection.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Detection.forced_scaling' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Detection.pair_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Detection.periodic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Chord.criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Chord.one_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.gap_of_seen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.window_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.VacuumSlope.partition_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Detection.word_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Capsule and compiler checks

The following line is the output of `SHOW` on the release packet.

```text
YANG01 paper=4 bytes=8884 indexed=18 counterexamples=18 sha256=4d9beee31ffa9e199f048af12306b8d80099792abadca065f2ceb705f8b3e84a x0=0x34da150839a8a200 root=0x519a504aa3dee02a guards=6
```

I rebuilt the reader and the publisher on Apple Silicon, DGX Spark and Raspberry Pi 5. All three produced the same 672 bytes and agreed on the TeX, upload metadata input and citation file. I also checked the Linux x86_64 build under QEMU. That run used emulation on Spark. It adds a target architecture to the three physical machines. The x86_64 comparison covers the capsule and the three publisher outputs.

| Target or input | SHA-256 |
| --- | --- |
| Omega Harness Linux compiler at `6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8` | `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` |
| Linux AArch64 reader | `6719ce5501382507439d7f3d633d99d6dd252dede768778e2564762d849289ab` |
| Linux AArch64 paper publisher | `3edecfa0ec3bcfdc9bcfdfc061c4e038f02f63c9785b388c7676d0ff9ef0d39f` |
| Mac compiler | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` |
| Mac reader after local signing | `83b7b4f8cd44cc98c7cfe2f4dda6e0a7167ef32a1f1793dff88184980fd709eb` |
| Mac publisher after local signing | `45fa19ed1b30c675dd9aa8cfed2cfec10e330b76f5fd2101396f70a2e603077b` |
| Linux x86_64 reader | `c55291606cfd7f0609433beaf20851ade8dfdb060b30aa3ba929c27fda117e6b` |
| Linux x86_64 paper publisher | `5019d2a28f942433c8a893b352884ea68a5692e68bbb712fed137fc2ef3e81e9` |
| Release capsule | `f663166b9dfe43ab780c0d0446c3a70b1884dd9bf40331aed414fd1ebf41b6d3` |

### External negative tests

An unrecognized series number, swapped names, a disallowed axiom, removed entries, a missing control, a changed control, an altered required result, malformed hex, a false pass, an extra byte and a truncated packet each returned 108 with empty output in the shared reader test. The reader also tests six capsule faults internally. They cover a flipped bit, stage order, omitted negative controls, an admitted proof, a broken chain and a missing publication seal. The expected return codes are 61, 62, 63, 64, 65 and 66 respectively.

On the Mac I sent a flipped bit, a 671 byte input, a 673 byte input and a different paper's capsule to each of the three publisher modes. All twelve requests and one invalid mode returned 61 with no output. The publisher matches every byte of this paper's capsule. The packet SHA-256 check in the replay instructions is independent of the reader.

## Omega Inspector output

The commands were `scan FILE --strict --json` and `verify-capsule FILE --json`. The reader scan reports one register warning. Its strict verdict was clean. The last two reports show the valid capsule and the one bit change.

```text
omsci_yang_series.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":60,"edges":101,"max_regs":16,"reg_warn":1,"reg_over":0,"spill_regs":1,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_ym_sparse_gap_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
ym_sparse_gap.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x34da150839a8a200","root_digest":"0x519a504aa3dee02a"}
ym_sparse_gap.omp with the first byte changed from 0x4f to 0x4e
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x34da150839a8a200","root_digest":"0x519a504aa3dee02a"}
```

### Replay dependencies

The six child processes ran in order on the Mac. Each compared its result with the supplied bytes or a saved inspector result. The bounds are in milliseconds. I subtracted the request finish and start times respectively from a host clock sample taken inside each process. The intervals constrain clock offset. Elapsed time includes the host call.

```jsonl
{"req_id":1,"t_lo":-8,"t_hi":26,"elapsed_ms":34,"step":"witness","rc":0}
{"req_id":2,"parent":1,"t_lo":-7,"t_hi":26,"elapsed_ms":33,"step":"seal","rc":0}
{"req_id":3,"parent":2,"t_lo":-20,"t_hi":26,"elapsed_ms":46,"step":"audit","rc":0}
{"req_id":4,"parent":3,"t_lo":-7,"t_hi":27,"elapsed_ms":34,"step":"tex","rc":0}
{"req_id":5,"parent":4,"t_lo":-8,"t_hi":26,"elapsed_ms":34,"step":"metadata","rc":0}
{"req_id":6,"parent":5,"t_lo":-8,"t_hi":32,"elapsed_ms":40,"step":"citation","rc":0}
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
