---
audit_metadata:
  paper_stem: sorting_interval_counts
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/IntervalCounts.lean
  lean_verified: true
  lean_public_theorems: 117
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_four, broken_model: "Skip every active prefix of length four", refuted: true}
    - {name: neg_ctrl_order, broken_model: "Accept a permutation without testing order", refuted: true}
    - {name: neg_ctrl_count, broken_model: "Use order alone to certify multiplicities", refuted: true}
    - {name: neg_ctrl_length, broken_model: "Drop the common length hypothesis", refuted: true}
    - {name: neg_ctrl_suffix, broken_model: "Ignore changes to the suffix", refuted: true}
    - {name: neg_ctrl_reverse_arc, broken_model: "Treat a one-way empty-bin arc as a two-way equality", refuted: true}
    - {name: neg_ctrl_redundant, broken_model: "Expect three observations of 0 to protect the single observation of 2", refuted: true}
    - {name: neg_ctrl_erased, broken_model: "Drop one singleton from the two occupied bins in a three-bin alphabet", refuted: true}
    - {name: neg_ctrl_touch, broken_model: "Assume that covering every value suffices to identify the prefix", refuted: true}
    - {name: neg_ctrl_late_bin, broken_model: "Replace a late singleton with further tests of an earlier one", refuted: true}
    - {name: neg_ctrl_distinct, broken_model: "Deduplicate a multiset of queries before counting answer discrepancies", refuted: true}
    - {name: neg_ctrl_size_only, broken_model: "Predict the price of an erasure from the number of occupied bins alone", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 1236203c32bb8e2602ea7a4c2e540d28a5dde2deb830288614d196f0cdb00b6b
  omh08_x0: "0xd00e795512a5fa75"
  root_digest: "0x80be6fe8c9dd343f"
---

# How many interval counts certify a sorted output?

Run `sh verify_node.sh --sort-intervals` in the repository root. The [replay guide](../replication/sorting_interval_counts/REPRODUCE.md) includes the test inputs and proof commands.

The check covered seventeen sources, ten linked frames, a matching capsule and two kinds of damage. Inspector checked the planner, the translator, the public generator and fourteen sorting programs. The generator needs its own pinned compiler. The generated programs and the planner run under the Omega Harness pin. The x86 execution used QEMU. The other replays ran on Apple Silicon, Spark and a Pi 5.

The observed minima came from exhaustive cuts of the small instances. Direct histogram enumeration agreed on all 363 small inputs. The unrestricted proof is in `proofs/IntervalCounts.lean`. Evidentia checked fourteen integer steps with zero axioms and two versioned Lean imports with their stated dependencies. The guide records which combinations the kernels accept.

A change at zero-based offset 64 from 0xe8 to 0xe9 broke the capsule. Inspector refused it with code 61 and Zinga returned 74. The S9 translator also rejected an intact capsule for Paper 599. Every refused projection returned 61 with empty output.

## Inspector output

```text
Darwin arm64
188abfdce2e64b7c212a537958f4a45214a58b75477ee73b7a80e6258b44523a  src/omsci_sorting_interval_counts.om
359f500db2bf096946f0042884c2848917ea1ca58c00555f7c82367ef4c40a70  src/omsci_sorting_interval_counts_publish.om
5e2057c710fd6b9ec100ba10cd4a280e0017b94986ab7484b0c97f155968448a  build/sq/witness
a9e52a1e99cad264e83c0a8fa3bcfb8b15152e15b06e7049b2d9e5d15f4f8568  build/sq/pub-mac
c46ce895b5755fb9ae54dd5a39562662e82ee91ad7968b77b630c6544a0901d5  build/zinga-b826fc7/bin/zinga
1dd1860b10783b03982ba1646d7dac0262a5f040b0046555a6a265ae521667ac  replication/sorting_interval_counts/chain.jsonl
1236203c32bb8e2602ea7a4c2e540d28a5dde2deb830288614d196f0cdb00b6b  paper/sorting_interval_counts.omp
c613f9e6149d53b05efd248848c31766e1564ebd92d49e115c0357f66b703f9a  paper/sorting_interval_counts.pdf
af619c8084394704004620edc12112532520556a506f8566627d17d1af7ec6ae  replication/sorting_interval_counts/INPUTS.sha256
d0a1b1a8d9f24ae9bf91f008ca04dd0a2c2b2340883fe535c76f77524b4cfb09  verify_node.sh
99aa5dcf7d556a7981087385f8693ee34b6e7b7c863b2f4b1c82c9950b31bb44  run_collider.sh
src/omsci_sorting_interval_counts.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":64,"edges":153,"max_regs":14,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
src/omsci_sorting_interval_counts_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":33,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/correct32.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/correct32extra.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/correct8.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/correct8extra.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/loss32.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/loss8.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/missing32.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/missing32extra.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/missing8.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/missing8extra.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/order32.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/order8.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/suffix32.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/suffix8.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":15,"edges":24,"max_regs":15,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/sorting_interval_counts/harness/original/om/p1_sort_synth.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":91,"edges":195,"max_regs":34,"reg_warn":16,"reg_over":0,"spill_regs":13,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":24,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xd00e795512a5fa75","root_digest":"0x80be6fe8c9dd343f"}
ZINGA_CAPSULE_OK x0=0xd00e795512a5fa75 omp_sha256=1236203c32bb8e2602ea7a4c2e540d28a5dde2deb830288614d196f0cdb00b6b bytes=672
 65 350 351
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xd00e795512a5fa75","root_digest":"0x80be6fe8c9dd343f"}
one_bit_inspector rc=61
REFUSED: OMSC01 capsule invalid, truncated, or tampered
one_bit_zinga rc=74
OMSC01_VERIFY: FAIL rc=61
witness build/sq/one.omp rc=61
TEX1 build/sq/one.omp rc=61 bytes=0
CFF1 build/sq/one.omp rc=61 bytes=0
ZEN1 build/sq/one.omp rc=61 bytes=0
witness paper/om4d02_obstructions.omp rc=61
TEX1 paper/om4d02_obstructions.omp rc=61 bytes=0
CFF1 paper/om4d02_obstructions.omp rc=61 bytes=0
ZEN1 paper/om4d02_obstructions.omp rc=61 bytes=0
INTERVAL_AUDIT_PASS
```
