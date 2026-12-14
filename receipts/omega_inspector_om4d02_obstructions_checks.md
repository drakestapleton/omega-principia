---
audit_metadata:
  paper_stem: om4d02_obstructions
  audit_floor: "2026-11-28"
  checked_on: "2026-12-13"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/Om4d02Obstructions.lean
  lean_verified: true
  lean_public_theorems: 23
  companion_file: proofs/Om4d01Mind4dLaw.lean
  companion_public_theorems: 86
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_pair_determination, broken_model: "Determine triple sign from pairs", refuted: true}
    - {name: neg_ctrl_overgeneralize, broken_model: "Apply the four-row support result to eight rows", refuted: true}
    - {name: neg_ctrl_short_scan, broken_model: "Length four suffices", refuted: true}
    - {name: neg_ctrl_any_edge, broken_model: "Every ring omission works", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 7504594b541c78f16803bd379d08301cc93a851e59e34ee21d76f08d1d47fa6d
  omh08_x0: "0xf653d8a80c2712a5"
  root_digest: "0x3f7d4a72ff9c5dcc"
---

# Shortest nonzero walks and single-edge omissions in OM4D02

Run `sh verify_node.sh --om4d02` from the project root. The test reads the public ring from a file and a pipe. It checks all entries in `INPUTS.sha256`, compares the enumeration, witness, trace and three publication projections byte for byte, and requires tamper rejection. The trace records the ten capsule stages. Inspector checks their dependency order. The native reader checks the graph and the separate parity example.

The proof covers the cut criterion, length bound, synthetic ring and sign tables. OM4D02 has 23 audited public theorems, including four controls. The companion OM4D01 file has 86 audited public theorems, including seven controls. Its seven private helper theorems are outside the count. The capsule records theorem counts as metadata. File identity is checked separately with SHA-256. The native Evidentia kernel verifies the nine linear obligations only. The live graph, graph search implementation, enumeration code and parser are outside both proof models. An omission describes a consistent subsystem. It gives no authority to change a record.

Inspector ran on the three engine units, the assembled source, the witness and the publisher. The rejection tests change byte 64 of the capsule from 0x24 to 0x25, change the stage index at offset 160 from 2 to 3, and add a backward dependency to the trace. A cycle is required in the last test. The publisher and independent verifier are tested against tampering. The logs in [the replication directory](../replication/om4d02_obstructions/) distinguish three physical hosts from emulated Linux x86-64 on Spark. The additional pin run uses the same physical Spark.

## Inspector output

```text
478a6f96b2b32e666da9ff29c898bae33004b94ab36f4350d06e4c0a47452947  src/omsci_om4d02_defs.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":0,"edges":0,"max_regs":0,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
7e4d6ed0360a80be0b93e822ab33b2652a1099633803d8fa04f77606ed0a0fb6  src/omsci_om4d02_reader.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":51,"edges":89,"max_regs":14,"reg_warn":4,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":6,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
65dc21e087d914ef6f596110c2182c66b7994703ba978c74c3db6babec7090cc  src/omsci_om4d02_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":55,"edges":69,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":21,"unbounded_while":0,"witt_xor_guard":3,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
69d2bfa9c443803936206e7799765f5cc33b4ee3aaa6ce07d4a9836823753274  build/dc.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":106,"edges":205,"max_regs":14,"reg_warn":5,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":27,"unbounded_while":0,"witt_xor_guard":5,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
ccb2bfc3d6c1d4d36b9189eeccb9fd164f67ebbe047bd2c6bdc83ac7257a9094  src/omsci_om4d02_obstructions.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":30,"edges":68,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
59305045101f7fcc2b9b6db72266988e77ea867417df73731c8ecd550a60974a  src/omsci_om4d02_obstructions_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":33,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
7504594b541c78f16803bd379d08301cc93a851e59e34ee21d76f08d1d47fa6d  paper/om4d02_obstructions.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xf653d8a80c2712a5","root_digest":"0x3f7d4a72ff9c5dcc"}
7c093c26c3c15e09fd6a98abaa34936f74f63882c6dfe77348c50336eee7edf9  replication/om4d02_obstructions/chain.jsonl
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
691ebd19c4462c7f8c103f0e26dc1129354bed786f583ba617130bc2e6060d2d  build/bit-data.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xf653d8a80c2712a5","root_digest":"0x3f7d4a72ff9c5dcc"}
078661059d8066e3db87d1d7d5860971c3bbf6f0bf247e823bf157e7e498ce52  build/bit.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":62,"verdict":"FAIL","omh08_x0":"0xf653d8a80c2712a5","root_digest":"0x3f7d4a72ff9c5dcc"}
cdfec9528ee850b55cc61d8138163189eb7a387679db6f733d1644cadcfeea7b  build/invalid.jsonl
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":4,"verdict":"DEADLOCK_CYCLE","nodes":10,"edges":10,"skew_lo":0,"skew_hi":0,"cycle_found":true,"skew_conflict":false}
```
