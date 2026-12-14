---
audit_metadata:
  paper_stem: replay_requests
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ReplayRequests.lean
  lean_verified: true
  lean_public_theorems: 118
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_order, broken_model: "Three requests in the given order reach the fourth rank", refuted: true}
    - {name: neg_ctrl_free_one, broken_model: "One request suffices in free order", refuted: true}
    - {name: neg_ctrl_set, broken_model: "The word (2,1) can introduce both ranks in order", refuted: true}
    - {name: neg_ctrl_gap, broken_model: "A missing rank leaves threshold zero for (1,3)", refuted: true}
    - {name: neg_ctrl_duplicate, broken_model: "A repeated rank requires no distinctness condition", refuted: true}
    - {name: neg_ctrl_too_early, broken_model: "A request starting at two can advance a prefix of one", refuted: true}
    - {name: neg_ctrl_optional, broken_model: "Keep 195 without 194", refuted: true}
    - {name: neg_ctrl_independent, broken_model: "All eight flags can be chosen independently", refuted: true}
    - {name: neg_ctrl_transitive, broken_model: "Keep 740 and 742 without 739", refuted: true}
    - {name: neg_ctrl_intersection, broken_model: "Intersection always preserves a good prefix", refuted: true}
    - {name: neg_ctrl_insert, broken_model: "An arbitrary insertion always preserves a good prefix", refuted: true}
    - {name: neg_ctrl_delete, broken_model: "An arbitrary deletion always preserves a good prefix", refuted: true}
    - {name: neg_ctrl_shorter, broken_model: "At most 404 requests regenerate the complete ordered trace", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 31255bd84d40d4ee00b23dcc61911d35f21c7d9220195bb73a3fbcc1780fc163
  omh08_x0: "0x97e56e98ee0ef5f7"
  root_digest: "0x8d036980ba750d84"
---

# Which requests reproduce a proof export?

Run `sh verify_node.sh --replay-requests` at the root. Follow the [guide](../replication/replay_requests/REPRODUCE.md) for the two minima, a new trace and the proof checks. The replication ZIP puts that guide at its root.

Inspector checked the solver, the rank projection, the publication translator and the ten-frame trace. It verified the 672-byte capsule. Native runs on Apple Silicon, Spark and Pi 5 and the emulated Linux x86-64 check under QEMU reproduced the expected output. See [the Lean source](../proofs/ReplayRequests.lean) for the formal model and [the raw export procedure](../replication/replay_requests/EXPORTS.md) for the comparison to the exporter. The reference uses 29 public modules. This is an experiment on proof export, with no result on the mass gap.

The model needs 284 requests for the declaration set. It needs 405 for the order. Both orders passed type checking with their own roots. The actual 405 and 822 exports had the same SHA-256 values. All 822 omissions and both sets of 256 variants agreed with the projected orders and the decisions about the files.

The integer kernel accepted 13 local implications. With no imports or axioms, the [native proof](../replication/replay_requests/native/ReplayMasks.evp) verifies the counting rule given the five dependencies. The imported Lean proofs use the three standard axioms. Revision 61ed15d6 accepted the 4.33.1 export and rejected the 4.36.0 export at `Nat.div`. The earlier kernel accepted both.

The octal comparison below shows the single changed bit at offset 64. Inspector returned 61 and Zinga returned 74 for that change. Zinga returned 76 with the OM4D02 identifier on the intact capsule. The translator refused both intact capsules of papers 599 and 604 and the damaged capsule without emitting document bytes.

## Inspector output

```text
Darwin arm64
640a43eca50b7078849c18f0f60d79ec43d3c4eb927e9be8ab4ccd88ea6b1df7  src/omsci_replay_requests.om
0f5bfdd880a20c16d0d1fc8776a7490b9ff06cdf49a25a9c8ce9499422ca789c  src/omsci_replay_requests_publish.om
ab26a56492749e0f70ba7a74a89b85a59bd20461f7e0c5531904649a9d47f07a  build/rq/ready/build/witness
dd1f296c1aa66e88fdc23928f525f9a2101eac4d639ef14e4f03cdd9b9b7a7e9  build/rq/ready/build/pub-mac
c46ce895b5755fb9ae54dd5a39562662e82ee91ad7968b77b630c6544a0901d5  build/zinga-b826fc7/bin/zinga
db191bf6d059c0ff211704e508596a61dbc6c3249c58e45ae51ecb04607d6718  replication/replay_requests/chain.jsonl
31255bd84d40d4ee00b23dcc61911d35f21c7d9220195bb73a3fbcc1780fc163  paper/replay_requests.omp
e0fa8b0ae79f9e23f900f8aa0736887a97c2c090e5146a66f1329008b8a931e0  paper/replay_requests.pdf
a396c0a6a21e037edcb705ac68563089afe040aaf7c40921ac9eef3f3fc3767d  replication/replay_requests/INPUTS.sha256
e7760fc45c9b98bc1b312f51b47223343a51dfa50dfccc04b26cb338c117dd44  verify_node.sh
1a7faeff83cf096ed9d9b243f755d1c01742dd6e3bac1b85896ae622ff84a31a  run_collider.sh
src/omsci_replay_requests.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":92,"edges":248,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
src/omsci_replay_requests_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":33,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/replay_requests/software/project.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":16,"edges":21,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":9,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x97e56e98ee0ef5f7","root_digest":"0x8d036980ba750d84"}
ZINGA_CAPSULE_OK x0=0x97e56e98ee0ef5f7 omp_sha256=31255bd84d40d4ee00b23dcc61911d35f21c7d9220195bb73a3fbcc1780fc163 bytes=672
 65 346 347
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x97e56e98ee0ef5f7","root_digest":"0x8d036980ba750d84"}
one_bit_inspector rc=61
REFUSED: OMSC01 capsule invalid, truncated, or tampered
one_bit_zinga rc=74
REFUSED: OMSC01 capsule x0 mismatch or malformed expected_x0_hex
wrong_identifier rc=76
OMSC01_VERIFY: FAIL rc=61
witness build/rq/one.omp rc=61
TEX1 build/rq/one.omp rc=61 bytes=0
CFF1 build/rq/one.omp rc=61 bytes=0
ZEN1 build/rq/one.omp rc=61 bytes=0
witness paper/om4d02_obstructions.omp rc=61
TEX1 paper/om4d02_obstructions.omp rc=61 bytes=0
CFF1 paper/om4d02_obstructions.omp rc=61 bytes=0
ZEN1 paper/om4d02_obstructions.omp rc=61 bytes=0
witness paper/weighted_batch_schedules.omp rc=61
TEX1 paper/weighted_batch_schedules.omp rc=61 bytes=0
CFF1 paper/weighted_batch_schedules.omp rc=61 bytes=0
ZEN1 paper/weighted_batch_schedules.omp rc=61 bytes=0
REQUEST_AUDIT_PASS
```
