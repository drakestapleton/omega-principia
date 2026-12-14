---
audit_metadata:
  paper_stem: omega_conductor_zero_baseline_rank1
  audit_floor: "2026-11-28"
  checked_on: "2026-12-13"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/OmegaConductorZeroBaselineRank1Law.lean
  lean_verified: true
  lean_declarations: 21
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_nonzero_WO_breaks_identity, broken_model: "Nonzero output projection", refuted: true}
    - {name: neg_ctrl_nonzero_WD_breaks_identity, broken_model: "Nonzero down projection", refuted: true}
    - {name: neg_ctrl_different_gamma_breaks_identity, broken_model: "Changed rescaling", refuted: true}
    - {name: neg_ctrl_ieee754_neg_zero_breaks_bit_identity, broken_model: "Negative zero", refuted: true}
    - {name: neg_ctrl_ieee754_inf_activation_breaks_identity, broken_model: "Positive infinity", refuted: true}
    - {name: neg_ctrl_ieee754_neg_inf_activation_breaks_identity, broken_model: "Negative infinity", refuted: true}
    - {name: neg_ctrl_ieee754_nan_activation_breaks_identity, broken_model: "NaN activation", refuted: true}
    - {name: neg_ctrl_nonzero_bias_breaks_identity, broken_model: "Nonzero bias", refuted: true}
    - {name: neg_ctrl_nonzero_side_path_breaks_identity, broken_model: "Nonzero side path", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 8c05bcec815f0800e8a5b4d61436359af60e1ca43ad823aac554cc930a0f008a
  omh08_x0: "0xb8ad901a221cf874"
  root_digest: "0x8e216ccf479c92bf"
---

# Conductor zero baseline

The files for DISC-20261213-007 come from the original publication directory. The [Zenodo files](https://zenodo.org/records/25143022) match its seven SHA-256 entries, including the article, capsule, proof and both Omega sources. The catalog uses the original DOI. The [Lean 4.36.0 replay](../replication/omega_conductor_zero_baseline_rank1/lean-replay.log) covers all 21 declarations. Nine are counterexamples. The zero contribution argument has explicit algebraic and finite input hypotheses. These theorems do not certify throughput or experiments. The original reproduction log records a build. The fresh Spark [pinned run](../replication/omega_conductor_zero_baseline_rank1/pin-replay.log) rebuilt the witness and all three projections and rejected a corrupted capsule. The control below toggles byte 64 from 0x9f to 0x9e.

## Inspector output

```text
b820f4675fbb8a0aa20b5b2315834cae466b43d3746bf71954185d25ff677b33  src/omsci_omega_conductor_zero_baseline_rank1.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":26,"edges":56,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
ee340598dfa103702bdefafcabb856277a8cef807db1a4dd59ddd96a34487713  src/omsci_omega_conductor_zero_baseline_rank1_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":21,"edges":42,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
8c05bcec815f0800e8a5b4d61436359af60e1ca43ad823aac554cc930a0f008a  paper/omega_conductor_zero_baseline_rank1.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xb8ad901a221cf874","root_digest":"0x8e216ccf479c92bf"}

10f064bd4d17c4b9351f4bd4a0e2a4226e01123fcc0b68a1b419eb90bd3a8b02  build/c-neg.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xb8ad901a221cf874","root_digest":"0x8e216ccf479c92bf"}
```
