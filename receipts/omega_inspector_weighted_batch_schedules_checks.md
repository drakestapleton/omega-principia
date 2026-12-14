---
audit_metadata:
  paper_stem: weighted_batch_schedules
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/BatchSchedules.lean
  lean_verified: true
  lean_public_theorems: 84
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_three, broken_model: "Keep only three partial schedules on every interval", refuted: true}
    - {name: neg_ctrl_return, broken_model: "Begin and end a nonsingleton with the same specialist", refuted: true}
    - {name: neg_ctrl_single, broken_model: "Forbid an equal positive start and end even on a singleton", refuted: true}
    - {name: neg_ctrl_load_count, broken_model: "Minimizing the number of loads always minimizes cost", refuted: true}
    - {name: neg_ctrl_pairwise, broken_model: "Treat consecutive nonempty intersections as jointly feasible", refuted: true}
    - {name: neg_ctrl_highest, broken_model: "Keep only a highest scoring row and a fresh start", refuted: true}
    - {name: neg_ctrl_reset, broken_model: "Require a carry at every boundary with a common specialist", refuted: true}
    - {name: neg_ctrl_reprice, broken_model: "Keep the saving fixed when the price of a load changes", refuted: true}
    - {name: neg_ctrl_short, broken_model: "Serve three batches of seventeen with 48 positions", refuted: true}
    - {name: neg_ctrl_length, broken_model: "Accept any word of the correct length", refuted: true}
    - {name: neg_ctrl_no_overlap, broken_model: "Charge seventeen loads three times as a lower bound", refuted: true}
    - {name: neg_ctrl_constant_stride, broken_model: "Start consecutive windows a full batch width apart", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: bda587578259018e3d0e1046e378553726db7509a38f8ea557893f481278b2c4
  omh08_x0: "0x0db7ce2ae81626bc"
  root_digest: "0x95e41aaa1b69d468"
---

# Four schedules suffice for a weighted batch interval

Run `sh verify_node.sh --batch-schedules` at the repository root. The [guide](../replication/weighted_batch_schedules/REPRODUCE.md) supplies the plan format, examples and proof checks.

Inspector checked the new witness, the translator and the upstream planner. It verified ten frames and the 672-byte capsule. The two new programs run under the harness compiler. The complete upstream file needs its project's compiler. The witness incorporates the two original batch functions. The [upstream notes](../replication/weighted_batch_schedules/original/README.md) identify the functions and preserve the original diagnostic.

The Mac, Spark and Pi 5 used native AArch64. QEMU ran the x86-64 binaries. On the finite inputs the four retained entries gave the optimum for all 775,257 queries. Each of 67,380 updates agreed with a rebuild. See [the proof](../proofs/BatchSchedules.lean) for arbitrary finite intervals. Evidentia verified eleven integer steps without axioms. The proof exports require the three standard Lean axioms. The guide records the kernel versions and their differing results for `Nat.div`.

Changing one bit at zero-based offset 64 from 0xa3 to 0xa2 failed the Inspector and Zinga checks. A valid capsule with the OM4D02 identifier failed the Zinga check with exit 76. The translator rejected the damaged input and the intact capsules of papers 599 and 603. Each refusal returned 61 with no output. The [earlier run](../replication/weighted_batch_schedules/two-byte.log) changed **two bytes** because of shell escape handling. Its labels say one bit in error. The octal comparison here shows the corrected single change.

## Inspector output

```text
Darwin arm64
047fb0994d10012c560bc6b81b45b64a2e1767a4bc72b6d10d8be06e238fbc65  src/omsci_weighted_batch_schedules.om
c0099d6b33e324e22deff09af2dc0bf8d601aa352f34473416a2efe9e6abafb0  src/omsci_weighted_batch_schedules_publish.om
cad4dc985d7e4dc624da1876112619c2c2370ff2254eb382905f48ca0c463a8d  build/bs/ready/build/witness
fbacf0e26df56cd2bb43749ce42f3b60ae9e3a32ac7619fda361ffd1f30ef131  build/bs/ready/build/pub-mac
c46ce895b5755fb9ae54dd5a39562662e82ee91ad7968b77b630c6544a0901d5  build/zinga-b826fc7/bin/zinga
8f2bc14579ff72f17ae2be6cf7512378e3ca5d90b5a4adbad6047c180ade2597  replication/weighted_batch_schedules/chain.jsonl
bda587578259018e3d0e1046e378553726db7509a38f8ea557893f481278b2c4  paper/weighted_batch_schedules.omp
ba78a8eae2dd5b13549e5432bd707f4b3a75d1005eeedf880336da7e39583979  paper/weighted_batch_schedules.pdf
91456eec0b30a5d62464deed13f62f4270a1abb5477d528cc69d46a7bfeafadc  replication/weighted_batch_schedules/INPUTS.sha256
bf0600284ad6293103a48b833d6efd591cc9e2bfc5db54f85491632c21c94ba5  verify_node.sh
6fdaa7163f848f2831bfee6053e95c79e82a0e00da2951a84189bc514aa93aaa  run_collider.sh
src/omsci_weighted_batch_schedules.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":88,"edges":212,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":7,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
src/omsci_weighted_batch_schedules_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":33,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/weighted_batch_schedules/original/om/tensor_geom.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":67,"edges":125,"max_regs":12,"reg_warn":2,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x0db7ce2ae81626bc","root_digest":"0x95e41aaa1b69d468"}
ZINGA_CAPSULE_OK x0=0x0db7ce2ae81626bc omp_sha256=bda587578259018e3d0e1046e378553726db7509a38f8ea557893f481278b2c4 bytes=672
 65 243 242
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x0db7ce2ae81626bc","root_digest":"0x95e41aaa1b69d468"}
one_bit_inspector rc=61
REFUSED: OMSC01 capsule invalid, truncated, or tampered
one_bit_zinga rc=74
REFUSED: OMSC01 capsule x0 mismatch or malformed expected_x0_hex
wrong_identifier rc=76
OMSC01_VERIFY: FAIL rc=61
witness build/bs/one.omp rc=61
TEX1 build/bs/one.omp rc=61 bytes=0
CFF1 build/bs/one.omp rc=61 bytes=0
ZEN1 build/bs/one.omp rc=61 bytes=0
witness paper/om4d02_obstructions.omp rc=61
TEX1 paper/om4d02_obstructions.omp rc=61 bytes=0
CFF1 paper/om4d02_obstructions.omp rc=61 bytes=0
ZEN1 paper/om4d02_obstructions.omp rc=61 bytes=0
witness paper/sorting_interval_counts.omp rc=61
TEX1 paper/sorting_interval_counts.omp rc=61 bytes=0
CFF1 paper/sorting_interval_counts.omp rc=61 bytes=0
ZEN1 paper/sorting_interval_counts.omp rc=61 bytes=0
BATCH_AUDIT_PASS
```
