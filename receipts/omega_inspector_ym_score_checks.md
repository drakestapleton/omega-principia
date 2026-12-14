---
audit_metadata:
  paper_stem: ym_score
  audit_floor: "2026-11-28"
  checked_on: "2026-12-12"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/YangScore.lean
  lean_verified: true
  lean_declarations: 81
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: bad_center, broken_model: "One center at all staples", refuted: true}
    - {name: past_range, broken_model: "Admitting the next step", refuted: true}
    - {name: equality, broken_model: "Treating the open endpoint as strict", refuted: true}
    - {name: early_rounding, broken_model: "Reducing the rate at j = 2143", refuted: true}
    - {name: middle_rounding, broken_model: "Reducing the rate at j = 5000", refuted: true}
    - {name: late_rounding, broken_model: "Reducing the rate at j = 5452", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 680f84fde17b0585d5b75728c29c964d89f3c236bbb6a41b7fae7b4f7fe11adb
  packet_sha256: 1f488d1c5ddd36c3d48f09dd5533f28cf1bdc547330b8e416ab7bacb8e7c1a29
  omh08_x0: "0x55e087b03acebb89"
  root_digest: "0x80311665708d84aa"
---

# Verification for Conditional score bounds for the periodic SU(3) Wilson transfer operator

## Typesetting revision 1.0.1

I regenerated the manuscript using the two-column SU(3) layout. I reran the Lean index and obtained the same transcript as in version 1.0.0. The proof sources, packet and 672-byte capsule are unchanged. The updated publisher emitted identical TeX, metadata and citation files on Apple Silicon, DGX Spark, Raspberry Pi 5 and an emulated x86_64 target. The first three runs used physical machines.

Two clean builds with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1797076800` produced the same 4-page PDF with no overfull boxes or unresolved references.

```text
9435cb1f844d4674960b26d90ed452651e4434515a3b4dc335788be19e6257e4  00-ym_score.pdf
fc3352890fada066f4c5c16da280f2fbe385c6ddd72c0a33745c561e24d2a747  01-ym_score.tex
111fa7edeb95d47da9fdcfdb974d601b2a7dccea3425d9550c97ded613c83f09  omsci_ym_score_publish.om
```

## Scope and formal checks

For fixed lattice spacing the proofs give strict contraction on the full vacuum complement for every positive coupling below 9923453/8625000, uniformly in the periodic spatial side at least three at each fixed coupling. The numerical cut is a sufficient condition in the comparison. It carries no claim about a critical value or the continuum limit.

I checked the 16 new modules with warnings as errors under Lean 4.32.0. The default Lake build completed with 9,966 jobs. Its axiom reports for the 81 named declarations match the individual modules and the transcript obtained from `YangScore.lean` under the archived manifest. All 1,271 archived proof modules matched their counterparts in the build tree byte for byte. I used the existing dependency and build cache when rerunning the extracted project. The archive replay log agrees with the Mac verification log. The two versions of the Lean controls, 4.32.0 and 4.36.0, agree. The standalone score search passed the Lean MCP check, which also rejected the false nonnegative margin claim at step 5453.

The controls below concern arithmetic and the expected counts of the submission. The mathematical model `Score.accepts` represents the range guards and cleared inequality. `Score.optimal` proves the least passing rate and `Score.staircase` transfers that result to the norm. The executable was compared independently with `YangScoreRates.lean`. The formalization does not verify the compiler or packet parser.

```text
'YangMills.Score.derive' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.change' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.upper_den' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.lower_den' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.upper_w' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.lower_w' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.Panel.clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.Panel.majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.lowU' depends on axioms: [propext]
'YangMills.Score.lowL' depends on axioms: [propext]
'YangMills.Score.midU' depends on axioms: [propext]
'YangMills.Score.midL' depends on axioms: [propext]
'YangMills.Score.highU' depends on axioms: [propext]
'YangMills.Score.highL' depends on axioms: [propext]
'YangMills.Score.low_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.mid_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.high_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.trace_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.fourteenth' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.low_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.mid_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.high_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.wrong_center' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.reference' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.exp_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.window' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.total' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.incident' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.match_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.density_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.trial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.cost_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.best' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.Trial.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.Trial.project' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.one' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.budget_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.budget_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.grow' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.weaker' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.data' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.positive_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.root' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.open_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.border' does not depend on any axioms
'YangMills.Score.parts' depends on axioms: [propext]
'YangMills.Score.word_bounds' depends on axioms: [propext, Quot.sound]
'YangMills.Score.easier' depends on axioms: [propext, Quot.sound]
'YangMills.Score.bracket' depends on axioms: [propext, Quot.sound]
'YangMills.Score.optimal' depends on axioms: [propext, Quot.sound]
'YangMills.Score.no_free_rounding' does not depend on any axioms
'YangMills.Score.negative_margin' does not depend on any axioms
'YangMills.Score.right_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.staircase' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.mass_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.through11500000' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.through11502143' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.through11505000' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.through11505452' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMills.Score.next_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
CONTROLS
'ScoreChecks.bad_center' does not depend on any axioms
'ScoreChecks.past_range' does not depend on any axioms
'ScoreChecks.equality' does not depend on any axioms
'ScoreChecks.early_rounding' does not depend on any axioms
'ScoreChecks.middle_rounding' does not depend on any axioms
'ScoreChecks.late_rounding' does not depend on any axioms
'ScoreChecks.admit_iff' depends on axioms: [propext]
'ScoreChecks.missing' does not depend on any axioms
```

## Omega Collider and the arithmetic oracle

The 38,202 bytes of `score.txt` agree on Apple Silicon, DGX Spark, Raspberry Pi 5 and x86_64 under QEMU. The input at EOF yields 5,453 rates. Input `S` selects four of them and includes both sums. Inputs `L`, `X`, `XX`, `SS` and `q` returned 62, 63, 61, 61 and 61 respectively without output. The full table and the Lean replay have SHA-256 `3001a7a81e8235a5015af6dddbb7c6ad3088309c6982d84713297a3f8f60e10c`.

The attached Wolfram Language expression evaluated to `True`. It checks the polynomial cells, six payment endpoints, exact signs on both sides of each proposed rounding and the full byte digest. The candidate calculation used 50 digits. The integer slacks at each candidate and at one less have minimum 807635072 and maximum −1002749000 respectively. At step 5453 the margin coefficient is −34. The independent open collider and SU(3) diagnostics in `colliders.txt` are ancillary to the new score calculation.

## Capsule and cross-target checks

```text
YANG01 paper=7 bytes=14018 indexed=81 counterexamples=6 sha256=1f488d1c5ddd36c3d48f09dd5533f28cf1bdc547330b8e416ab7bacb8e7c1a29 x0=0x55e087b03acebb89 root=0x80311665708d84aa guards=6
```

The Mac, DGX Spark and Raspberry Pi 5 produced the same capsule and the same manuscript, citation and metadata sources. I separately ran the Linux x86_64 binaries under QEMU on Spark. This covers three physical ARM64 machines and an emulated x86_64 target. Physical x86_64 CI was not run. The pinned compiler used for Linux ARM64 is the Omega Harness build of `6c562dd1f7ab01fd9a2638e74a7330ec4c941ad8`. On Mac I used the a64macos target and ad hoc signatures.

| Input or binary | SHA-256 |
|---|---|
| Linux compiler | `34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3` |
| Mac compiler | `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72` |
| Score generator, Linux ARM64 | `663bce6e36da93c1941057e5d729d70c6e680bcef22897e8e36c542bd7d756ee` |
| Score generator, macOS | `a1c3a82837acd0ff6eaf4ee6119c029f0be116bc6414ca2f4512d5d5a20c9b36` |
| Score generator, Linux x86_64 | `4e03539806c4a778df5d054c18798c4c41f14dcd414bab3d376c827b07263d8b` |
| Reader, Linux ARM64 | `0e27e5eaab03c19158f292df666927524717a387fc526e44ed3c0a930221006a` |
| Reader, macOS | `d4ce68be1a854d36ccf68048bb85405938bd4c95889e8ad5cd590139e0205d5a` |
| Reader, Linux x86_64 | `7a292a9dfcf00bd100891331583b7cc216b9a760f2f49e3cc144a9f7eb2d6151` |
| Publisher, Linux ARM64 | `7f17fd538900c23ccb7872661e396e90704886625161122adb91ef280e39addd` |
| Publisher, macOS | `05efc0a16b42095aa197383032559baed0143381590e88d95c18abe1a6cd7112` |
| Publisher, Linux x86_64 | `4ce9f10a0974fbc557f6e7be928ec21953ac6eea7f0a3a27d48d67dac34952d2` |

The 12 reader mutations changed the paper number, theorem name, allowed axiom list, theorem count, control name, Haar replay result, first and last compact rates, sum, hex digit and packet length in either direction. Each returned 108 with empty output on Mac. The internal capsule mutations give codes 61 through 66 for tampering, stage order, dropped negative controls, Lean hygiene, chain failure and a missing publication seal. For each of the three publisher modes I tried the wrong paper, a flipped bit, a missing byte and an extra byte. All 12 mutations and the invalid mode returned 61 with empty output. The original produced the supplied files.

## Omega Inspector

The strict scans below cover all 15 archived units and the four additional Omega sources. The archived score generator is identical to the separate attachment. Inspector reported one register warning on the evidence reader, which passed strict mode. The last two reports compare the capsule with a one-bit mutation.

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
omsci_ym_score.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":54,"edges":89,"max_regs":16,"reg_warn":1,"reg_over":0,"spill_regs":1,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
omsci_ym_score_publish.om
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
ym_score.omp
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x55e087b03acebb89","root_digest":"0x80311665708d84aa"}
ym_score.omp with first bit flipped
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x55e087b03acebb89","root_digest":"0x80311665708d84aa"}
```

### Causal trace

The six processes ran in order on Apple Silicon. Each result was compared with the saved evidence. Times are in milliseconds. The offset bounds subtract the end and start of each host request from a clock sample in the child. Elapsed time includes host overhead.

```jsonl
{"req_id":1,"t_lo":-7,"t_hi":28,"elapsed_ms":35,"step":"witness","rc":0}
{"req_id":2,"parent":1,"t_lo":-7,"t_hi":26,"elapsed_ms":33,"step":"seal","rc":0}
{"req_id":3,"parent":2,"t_lo":-7,"t_hi":28,"elapsed_ms":35,"step":"audit","rc":0}
{"req_id":4,"parent":3,"t_lo":-7,"t_hi":26,"elapsed_ms":33,"step":"tex","rc":0}
{"req_id":5,"parent":4,"t_lo":-25,"t_hi":30,"elapsed_ms":55,"step":"metadata","rc":0}
{"req_id":6,"parent":5,"t_lo":-11,"t_hi":29,"elapsed_ms":40,"step":"citation","rc":0}
```

The result from `omega-inspector inspect TRACE.jsonl --json` was

```json
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":6,"edges":5,"skew_lo":-7,"skew_hi":26,"cycle_found":false,"skew_conflict":false}
```

M. Drake Stapleton directed the project. OpenAI Codex assisted with the argument, formalization, software, verification and drafting.
