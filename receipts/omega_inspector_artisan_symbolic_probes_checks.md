---
audit_metadata:
  paper_stem: artisan_symbolic_probes
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ArtisanProbes.lean
  lean_verified: true
  lean_public_theorems: 150
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_small_x, broken_model: "The point (1,2) identifies the winner", refuted: true}
    - {name: neg_ctrl_rounding, broken_model: "The point (1,3) identifies the winner", refuted: true}
    - {name: neg_ctrl_shadow, broken_model: "The point (3,2) activates the second primitive after the first", refuted: true}
    - {name: neg_ctrl_order, broken_model: "Reverse the ordered pair", refuted: true}
    - {name: neg_ctrl_parallel, broken_model: "Add residuals in place of ordered execution", refuted: true}
    - {name: neg_ctrl_too_few, broken_model: "Use row 09 alone for every tree through cost ten", refuted: true}
    - {name: neg_ctrl_idempotent_par, broken_model: "Treat parallel duplication of A as idempotent", refuted: true}
    - {name: neg_ctrl_round_to_zero, broken_model: "Round a negative half toward zero in a primitive", refuted: true}
    - {name: neg_ctrl_two_steps, broken_model: "Accept the reverse program from its cost and nine correct rows", refuted: true}
    - {name: neg_ctrl_cost_is_not_identity, broken_model: "Use minimum cost alone to identify a function", refuted: true}
    - {name: neg_ctrl_three_costs, broken_model: "Use (1,1) to distinguish programs through cost three", refuted: true}
    - {name: neg_ctrl_missing_zeros, broken_model: "Spend only four zeros to support distinct thresholds two and three", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 3582fe39131df1b723e7eea4d081c4d57f1a0e0496d82a5884159551704e5902
  omh08_x0: "0xa2a70b23b7b79453"
  root_digest: "0x43ca4e2e91992d75"
---

# One test for an Artisan composition and two for minimum cost

Run `sh verify_node.sh --artisan-probes` from the root. The [replication guide](../replication/artisan_symbolic_probes/REPRODUCE.md) maps the results to the source and the [proof](../proofs/ArtisanProbes.lean). A Mac, Spark and a Raspberry Pi 5 produced identical capsules, traces, comparisons and grid outputs. The x86-64 check used QEMU on Spark.

The independent integer certificate covers twelve linear implications without axioms. Lean checks the full induction and classification. Its 150 theorem reports use subsets of the three standard axioms above. Both exports passed the earlier Evidentia kernel. Revision `61ed15d6` accepted the Lean 4.33.1 export and rejected the 4.36.0 export at its primitive definition check for `Nat.div`. Requiring zero axioms also rejects the 4.33.1 import. The logs retain both failures.

The witness reproduced every public score and compared the original winner on 16,641 inputs. The comparator refused seven malformed requests and a tree over the 127-token limit. It returned a separating input for each disagreeing pair. Its integer model covers finite symbolic trees, with the machine tests restricted to the range stated in the paper.

All three projections rejected a single changed bit at zero-based offset 64 (0xdc to 0xdd) and a valid capsule for the OM4D02 paper. Each wrote zero bytes. The node verifier also requires rejection after losing or gaining a byte.

## Inspector output

```text
Darwin arm64
ac031668c7a8116f81ec27c1cfed44993c54675504382a1dad942d8526bfe0a9  src/omsci_artisan_symbolic_probes.om
5f1a1466bea92ed7475cab05bae0d98bc22029eec09aa13975e02c3c66df64af  src/omsci_artisan_symbolic_probes_publish.om
4a459e689bec118f87593ebec3bd466a3062650db491de53b985ec9f479802cb  build/art/witness
70d6815da515b84bcd074fc34639ac408b097229bf3ad0e639d7a51b8d896504  build/art/pub-mac
c46ce895b5755fb9ae54dd5a39562662e82ee91ad7968b77b630c6544a0901d5  build/zinga-b826fc7/bin/zinga
aef4fbbb596c77633e695f9924955790a993f174f01bc480bbfbfca20de26d34  replication/artisan_symbolic_probes/chain.jsonl
3582fe39131df1b723e7eea4d081c4d57f1a0e0496d82a5884159551704e5902  paper/artisan_symbolic_probes.omp
b6cf30d7a82acca43ad689c132e3447cd722f5f34f09e1f6bd48b6d4b9dff57c  paper/artisan_symbolic_probes.pdf
39103726a3a39ac7da7ac8ed833c6e32c6716f4a1f66a2cbbf07ac265d2ccc0d  replication/artisan_symbolic_probes/INPUTS.sha256
beefa2cc305e8790e9259970e45c3eb041f7f610aa04ed4793dd0498c91b4d1a  verify_node.sh
cc32b66b7416c6f1740a1d85aae325318077db1e4e246f19c071fa097145f5b3  run_collider.sh
src/omsci_artisan_symbolic_probes.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":64,"edges":166,"max_regs":13,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
src/omsci_artisan_symbolic_probes_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":33,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/artisan_symbolic_probes/upstream/discovered_symbolic.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":13,"edges":14,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
replication/artisan_symbolic_probes/upstream/artisan_discover.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":79,"edges":124,"max_regs":15,"reg_warn":6,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xa2a70b23b7b79453","root_digest":"0x43ca4e2e91992d75"}
ZINGA_CAPSULE_OK x0=0xa2a70b23b7b79453 omp_sha256=3582fe39131df1b723e7eea4d081c4d57f1a0e0496d82a5884159551704e5902 bytes=672
 65 334 335
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xa2a70b23b7b79453","root_digest":"0x43ca4e2e91992d75"}
one_bit_inspector rc=61
REFUSED: OMSC01 capsule invalid, truncated, or tampered
one_bit_zinga rc=74
OMSC01_VERIFY: FAIL rc=61
witness build/art/one.omp rc=61
TEX1 build/art/one.omp rc=61 bytes=0
CFF1 build/art/one.omp rc=61 bytes=0
ZEN1 build/art/one.omp rc=61 bytes=0
witness paper/om4d02_obstructions.omp rc=61
TEX1 paper/om4d02_obstructions.omp rc=61 bytes=0
CFF1 paper/om4d02_obstructions.omp rc=61 bytes=0
ZEN1 paper/om4d02_obstructions.omp rc=61 bytes=0
ARTISAN_AUDIT_PASS
```
