---
audit_metadata:
  paper_stem: ym_support
  audit_floor: "2026-11-28"
  checked_on: "2026-12-12"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/YangSupport.lean
  lean_verified: true
  lean_declarations: 84
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_indefinite, broken_model: "Accepting the indefinite two-rate trial", refuted: true}
    - {name: neg_ctrl_singular, broken_model: "Calling a zero pivot strictly positive or negative", refuted: true}
    - {name: neg_ctrl_ceiling, broken_model: "Rounding the one-percent budget down by a billionth", refuted: true}
    - {name: neg_ctrl_next, broken_model: "Raising the one-percent rate by a millionth", refuted: true}
    - {name: neg_ctrl_excess, broken_model: "Raising the excess test rate by a millionth", refuted: true}
    - {name: neg_ctrl_symmetry, broken_model: "Accepting an asymmetric pivot test", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 5aa0993d9ebf66afcecf2b41405c1fdefcfdb65f1dc26f74532535f4287f4b8b
  packet_sha256: c3a11ed77b3b0cf8b57d80d4f78844adbb0a02b626160c0ef6db212ba1c5f0d9
  omh08_x0: "0x08f0bc4d7b376ceb"
  root_digest: "0xb12925d674c3ab88"
---

# Verification for Four periodic SU(3) correlators and the limits of spectral inference

## Mathematical scope

I tested the fixed prediction and all common refits at radius 369913/100000. For the refit, an upper witness is feasible at 0.226122979854252. Every feasible endpoint must exceed 0.226122. The adjacent lower tick 0.226122979854251 is excluded for that particular witness only.

The proof of nonidentifiability uses finite reversible chains, a true periodic trace and adjustable bounded probes. It does not give a Wilson realization. The Wilson result instead assumes that the true differences meet six constraints and the third observable satisfies the stated norm bound. Each rate conclusion in the table also assumes the indicated upper bound on the partition excess. It supplies an upper bound on the fixed-spacing mass. The continuum construction and a strictly positive gap in physical units remain open.

## Lean checks and controls

The Yang source revision is `15458f542ae5b95fe53b4d5f95e29dfdd11253b4`. I compiled the 22 new proof modules and the import index with the pinned Lean 4.32.0 project on ARM64 Linux. The 84 indexed axiom reports follow. The complete statement types and dependency reports are in `YangSupport.txt`. A separate test file checks two pivot examples, a singular matrix, symmetry, the rational grid and the packet counts. Its ten reports were reproduced with Lean 4.36.0 on Apple Silicon and Linux. It uses only the standard library. Neither file introduces a trusted oracle.

```text
'YangMills.Support.passes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.fails_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.off_diagonal_control' depends on axioms: [propext]
'YangMills.Support.dual_pos' depends on axioms: [propext]
'YangMills.Support.caps_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.bad_pivot' depends on axioms: [propext]
'YangMills.Support.applies' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.swapped_control' does not depend on any axioms
'YangMills.Support.basePublished' depends on axioms: [propext, Quot.sound]
'YangMills.Support.baseCandidate' depends on axioms: [propext, Quot.sound]
'YangMills.Support.positivePublished' depends on axioms: [propext, Quot.sound]
'YangMills.Support.fixed' depends on axioms: [propext, Quot.sound]
'YangMills.Support.alternative_pos' depends on axioms: [propext, Quot.sound]
'YangMills.Support.alternative_upper' depends on axioms: [propext, Quot.sound]
'YangMills.Support.scalar0' depends on axioms: [propext, Quot.sound]
'YangMills.Support.scalar1' depends on axioms: [propext, Quot.sound]
'YangMills.Support.scalar2' depends on axioms: [propext, Quot.sound]
'YangMills.Support.rounding_control' depends on axioms: [propext, Quot.sound]
'YangMills.Support.trace_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.support_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.poly_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.unfolded' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.four_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.atomic' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.characterize' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.published_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.frozen_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.all_fits_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.alternative_admits' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.robust' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.sites_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.solvable' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.tune_response' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.corrected_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.prior_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.corrected_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.corrected_response' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.amplitudes' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.powers' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.definite' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.centered_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.block_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.trace_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.tall' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.slow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.visible_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.norm_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.active' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.exact_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.every_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.same_space' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Chain.rate_is_visible' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.one_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.joint_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.candidate_ticks' depends on axioms: [propext, Quot.sound]
'YangMills.Support.robust_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Contrast.check0' depends on axioms: [propext, Quot.sound]
'YangMills.Support.Contrast.check1' depends on axioms: [propext, Quot.sound]
'YangMills.Support.Contrast.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Contrast.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Contrast.excess_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Contrast.next_excess_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Contrast.cost_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Contrast.rate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Support.Contrast.one_percent' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaSupportAudit.positive' depends on axioms: [propext]
'OmegaSupportAudit.grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaSupportAudit.neg_ctrl_indefinite' depends on axioms: [propext]
'OmegaSupportAudit.neg_ctrl_singular' depends on axioms: [propext]
'OmegaSupportAudit.neg_ctrl_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaSupportAudit.neg_ctrl_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaSupportAudit.neg_ctrl_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaSupportAudit.neg_ctrl_symmetry' depends on axioms: [propext]
'OmegaSupportAudit.admit_iff' depends on axioms: [propext]
'OmegaSupportAudit.missing' does not depend on any axioms
```

Lean checks the analytic construction as well as the signs of the selected integer tests. The proof of the refit uses integer chain weights and the Cauchy inequality. Omega uses positive pivots of the scatter matrix after removing the outer product of the residual. `scripts/ReplaySupport.lean` generates the two short input tables and both result streams, 7,507 bytes in total. The SHA-256 of this concatenation is `731d21e8817084148b9c5231eabadc41be2fefeaccd6fd27e881c9267cb23dd2`. The application of these statements to the raw files is checked by the archive reader and the replay. The compiler and parser are outside the Lean model.

## Calculation and source integrity

Apple Silicon and ARM64 Linux returned the same full archive verification log. I checked all six entries of each matrix at four lags in 68 chains. The two support calculations output 86 and 85 integers. The required mutation tests change lines 27, 26, 98, 224 and 182 of the assembled refit input to zero. Their respective status codes are 73, 74, 75, 78 and 79, each with no output. A changed proof dependency or lowered endpoint in the evidence packet returned status 108. Changing the host label alone returned 61. These tests exercise the ordered checks and the digest.

I ran the independent Wolfram Language computation with the integer input streams supplied inline. It expanded the dual identity with 24 free variables. It also compared a direct trace computation on six states with the complete formula, and rejected the formula with the vacuum contribution to the odd term dropped. The expression returned the following values.

```text
Out[1]= {{True, True, True, True, True, True, True, True, True, True}, -353829509841014379926225630277758090089, 670445697426488912883688043524, 141937682704690785630384403440, 3.69912737828081314947260303507045632642`16.}
```

## Capsule and cross-target checks

```text
YANG01 paper=8 bytes=16845 indexed=84 counterexamples=6 sha256=c3a11ed77b3b0cf8b57d80d4f78844adbb0a02b626160c0ef6db212ba1c5f0d9 x0=0x08f0bc4d7b376ceb root=0xb12925d674c3ab88 guards=6
YANG_SERIES_PASS Darwin arm64 ym_support 5aa0993d9ebf66afcecf2b41405c1fdefcfdb65f1dc26f74532535f4287f4b8b
YANG_SERIES_PASS Linux aarch64 ym_support 5aa0993d9ebf66afcecf2b41405c1fdefcfdb65f1dc26f74532535f4287f4b8b
YANG_SERIES_PASS Linux aarch64 ym_support 5aa0993d9ebf66afcecf2b41405c1fdefcfdb65f1dc26f74532535f4287f4b8b
```

The last three lines are the Mac, DGX Spark and Raspberry Pi 5 respectively. Each replayed the eight-paper verification suite. The Linux x86_64 binaries ran under QEMU on the Spark. No physical x86 host is claimed. On all four runs I checked the calculator, the 672-byte witness and the three emitted documents. The strict one-bit publication rejection returns 61 with no output. On the Mac I tested all three projections against flips at offsets 0, 335 and 671. I also tried a short input, a long input, another valid paper's capsule and an unknown projection.

| Executable | SHA-256 |
|---|---|
| Linux ARM64 compiler | `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` |
| macOS compiler | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` |
| macOS calculation | `43e7cb5d10148cc386e1ddf0a300e7a1429fbaa5a9cba81c12bf8c11f15700a3` |
| macOS reader | `0167c862d7fa7ae65c053f2af67fc9b283a7b5c950f5b1fbe056a067d6fcf757` |
| macOS publisher | `5f1788f9c187f2313bdda5fb7d16689d95a5f7c2bdb198afe9425f18e0b2270f` |

The ARM64 and x86_64 Linux builds gave the following hashes and results.

```text
9efd58f36f649f75991e4bcc29bbf11435aaba1dcde2ca6fb38f9686df6202eb  checks/omsci_ym_support.arm
3969daf0b21d3f6d250d1c70c05eb25b749d0801f71a256f35fb55398e390e87  checks/omsci_ym_support_publish.arm
bef507a40300e7c88f4afc98f396a9bafefd9e8d3ca26cd91ffc3b4d8cbdb703  checks/su3_support_collider.arm
arm 171 integers, five invalid inputs, witness, capsule, 3 projections and 3 tamper cases OK
1c6db4b12ad0814d3653cd7e266402db653804ec66c30e2e1f6e0c0f12feb7cf  checks/omsci_ym_support.x86
e0378a199c8692741bcf4b38491bcac2455b5b6ca231f7485bd655d57fff964d  checks/omsci_ym_support_publish.x86
dc3499c4b70320018c53b00202937516089fc0d29d1bda4b3db7b03ddfd86386  checks/su3_support_collider.x86
x86 171 integers, five invalid inputs, witness, capsule, 3 projections and 3 tamper cases OK
```

The proof and chain archives, publication sources and final typesetting are covered by the deposit checksums. Clean builds with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1797076800` gave the same six-page PDF with no overfull boxes, missing citations or unresolved references.

```text
dbd41124ccee2013aeab142169d14a60df81f9a600aa4d166d1e2c408ec7d9ec  00-ym_support.pdf
3c588c02d71f763da257e7e4decb28c6f1da59dc4b6ed93201e5c8e772af111d  01-ym_support.tex
2566d1e5b9aac68f7d6bbc90cde3808af4e8d82b569ea37398f905eed40d1f1c  ym-proofs.tar.gz
a94730c4410a432ec5d020ea7cc4b6df59f791ea725f4dcc4141a047d8d62814  ym-data.tar.gz
```

## Omega Inspector

The strict scans cover all 16 units in the Yang proof archive, the two diagnostic colliders, the witness reader and the publisher. I compared the separately supplied support collider with the archive copy. The following JSON includes the reported register and eager-evaluation warnings. All verdicts were CLEAN.

```text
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
su3_score_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":5,"edges":5,"max_regs":7,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_shift_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":4,"edges":4,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_six_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":37,"edges":67,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
su3_support_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":44,"edges":102,"max_regs":12,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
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
omsci_open_collider.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":25,"edges":53,"max_regs":14,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_yang_mills_su3.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":33,"edges":53,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_ym_support.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":54,"edges":89,"max_regs":16,"reg_warn":1,"reg_over":0,"spill_regs":1,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_ym_support_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

The inspector checked the capsule and a corrupted first byte independently.

```jsonl
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x08f0bc4d7b376ceb","root_digest":"0xb12925d674c3ab88"}
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x08f0bc4d7b376ceb","root_digest":"0xb12925d674c3ab88"}
```

### Causal trace

The eight processes ran in order on Apple Silicon. The time offsets in milliseconds are the child clock sample minus the end and start of the host request. The durations include host overhead. Every output was compared with its reference before starting the next stage.

```jsonl
{"req_id":1,"t_lo":-33,"t_hi":1,"elapsed_ms":34,"step":"fixed","rc":0}
{"req_id":2,"parent":1,"t_lo":-12,"t_hi":1,"elapsed_ms":13,"step":"refit","rc":0}
{"req_id":3,"parent":2,"t_lo":-3,"t_hi":0,"elapsed_ms":3,"step":"witness","rc":0}
{"req_id":4,"parent":3,"t_lo":-4,"t_hi":1,"elapsed_ms":5,"step":"seal","rc":0}
{"req_id":5,"parent":4,"t_lo":-3,"t_hi":1,"elapsed_ms":4,"step":"audit","rc":0}
{"req_id":6,"parent":5,"t_lo":-3,"t_hi":1,"elapsed_ms":4,"step":"tex","rc":0}
{"req_id":7,"parent":6,"t_lo":-2,"t_hi":1,"elapsed_ms":3,"step":"zenodo.json","rc":0}
{"req_id":8,"parent":7,"t_lo":-3,"t_hi":0,"elapsed_ms":3,"step":"cff","rc":0}
```

The inspector returned

```json
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":8,"edges":7,"skew_lo":-2,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
```

M. Drake Stapleton directed the research. OpenAI Codex developed the mathematical construction, argument, proofs, programs, tests, figure and manuscript draft.
