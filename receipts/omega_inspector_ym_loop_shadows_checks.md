---
audit_metadata:
  paper_stem: ym_loop_shadows
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/LoopShadows.lean
  lean_verified: true
  lean_public_theorems: 23
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_107, broken_model: "The neighboring fraction exclusion still holds at denominator 107", refuted: true}
    - {name: neg_ctrl_equal, broken_model: "Equal weights have the same strict sign at both endpoints", refuted: true}
    - {name: neg_ctrl_curve, broken_model: "A nonzero curve with positive endpoint projections cannot have an interior zero", refuted: true}
    - {name: neg_ctrl_alias, broken_model: "Different nonzero vectors always have independent directions", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
  omh08_x0: "0x798f7b91291c376f"
  root_digest: "0xfe067ae07dc4d983"
---

# Signed projections of paired winding responses

This receipt covers the submitted proof and publication artifacts for Paper 608, DISC-20261214-005. Run `sh verify_node.sh --ym-windings` in the extracted archive or the repository. See the [reproduction guide](../replication/ym_loop_shadows/REPRODUCE.md). The [core proof](../proofs/LoopShadows.lean) contains 23 named theorems including four controls. The [companion](../replication/ym_loop_shadows/formal/LoopShadowsReal.lean) adds 5 real statements under Mathlib. The counts below keep the native study, core and companion separate.

The 19 signed Bernstein controls have 171 strictly oriented pairs. Weights 28 and 17 give negative projections on all controls. Equal weights give opposite endpoint signs. Extension to the exact curve requires the derivative and remainder estimates in the article. No continuum mass gap is established.

## Official collider

I used the supplied claim-specific witness, translator and Lean source. The transcript records a dry run of the publication action. A public record is checked separately. The article uses the PDF from gate 7. Setting SOURCE_DATE_EPOCH to 1797244742 recovers its creation time. Its SHA-256 is `70a5f002cefcf9bfd25e0277d7acf7bb4c09c7ae67483f3e7dd43770e8c1f13c`. The gate files reside in [discovery](../replication/ym_loop_shadows/discovery/). The successful gate 5 produces an empty log. The inspector trace represents the ten predecessor links of the capsule. The 9 collider gates, 7 witness checks and 10 capsule frames count different things.

```text
status	GATE_PASS
gate	none
rc	0
gates_passed	9
x0	0x798f7b91291c376f
root	0xfe067ae07dc4d983
omp_sha256	89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
pdf_bytes	127075
hold	DRY_RUN
doi	none
url	none
```

## Inspector and independent reader

Omega Inspector scanned the publication units, inspected the ten frames and verified the sealed capsule. Zinga at b826fc7bf69a12c3e53ff504594ee650a3872a51 checked the bytes against the expected x0. The octal comparison uses one-based position 65. One bit changes at offset 64. The wrong identifier control uses zero. User paths in checksums are shortened to basenames.

```text
31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72  omc
a2bc244449fd22d66e9d87d41766e32a3c5f154a2ae1143ecd14350b12c9b53d  omega-inspector
c46ce895b5755fb9ae54dd5a39562662e82ee91ad7968b77b630c6544a0901d5  build/ym/zinga-b826fc7/zinga
8ad821b5d85c5d7996557c74d49e9ff689b0adbb4a0bd9c58e423fd69c0b4756  src/omsci_ym_loop_shadows.om
100c3f13f053a5a2b2a7fbfe05cb79e285d3d2e5f660a461ee2d48d5ef599bc2  src/omsci_ym_loop_shadows_publish.om
7e6c5d16f36a495ec0af0e14234ec38c22e2ff1c0ed8ddcc77426f3f8fc6a46c  build/ym/omsci_ym_loop_shadows
c31813b0963ef0a13a54a614ed074dffd887e3fe716168fda05dcb18a262b694  build/ym/omsci_ym_loop_shadows_publish
89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792  paper/ym_loop_shadows.omp
2f532ff41589a32d7db983c94ac7af06c46677ade68251d058376231831f704e  replication/ym_loop_shadows/chain.jsonl
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":41,"edges":89,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x798f7b91291c376f","root_digest":"0xfe067ae07dc4d983"}
ZINGA_CAPSULE_OK x0=0x798f7b91291c376f omp_sha256=89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792 bytes=672
 65 357 356
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x798f7b91291c376f","root_digest":"0xfe067ae07dc4d983"}
one_bit_inspector rc=61
REFUSED: OMSC01 capsule invalid, truncated, or tampered
one_bit_zinga rc=74
REFUSED: OMSC01 capsule x0 mismatch or malformed expected_x0_hex
wrong_identifier rc=76
```

## Cross-target verification

The [machine logs](../replication/ym_loop_shadows/machines/) record the actual compiler and executable hashes. The Mac, Spark and Raspberry Pi 5 runs were native. Spark also used the study compiler in a second ARM64 pass. QEMU 8.2.2 on Spark ran the Linux x86-64 binaries. I checked the computation, both rejecting controls, the frame trace, capsule regeneration and reading, and all three translations on each target. A one-bit change, a short capsule and trailing input each stopped publication. The S9 translator checks all 672 bytes before emitting any output. Signed Mach-O names can change the executable hash. The comparison across targets uses the identical capsule bytes.

### Apple Silicon

```text
ym_loop_shadows host=Darwin/arm64 omc_sha256=31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72 witness_sha256=a2282e7cf34813ca07e2a42de55c9f3141eedaabdb127cf7d93334085c27e690 publisher_sha256=a0dfd3821682402b433aa33edc2fac0124c865c753bb810b4ad8d8ce1a8b5edc
OMSC01_DISCOVERY_WITNESS
YANG_WINDINGS controls=19 oriented pairs=171 minimum of -(28 x + 17 y)=2705335981
accepted integer pairs 1<=p,q<=100, multiplicity included=2419
endpoint test for 1<=p,q<=1000000 uses 179423/806943 <= p/q <= 481277/685264
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED CAPX 17/28 < 65/107 < 48/79
YANG_REFUTED EQUA equal weights give endpoint signs minus and plus
OMSC01_VERIFY: PASS omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDINGS_PASS calculation controls trace translator omp_sha256=89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
YANG_SERIES_PASS Darwin arm64 ym_loop_shadows 89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
```

### DGX Spark

```text
ym_loop_shadows host=Linux/aarch64 omc_sha256=28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072 witness_sha256=7a17d3d4ce70ee922ac14577e87bde9464a06f0dcb7b5dcd134ead85287627cb publisher_sha256=614f13b7bc82bcc41b4c071be1c302a15672e8fd44594b1a378feec953b3056a
OMSC01_DISCOVERY_WITNESS
YANG_WINDINGS controls=19 oriented pairs=171 minimum of -(28 x + 17 y)=2705335981
accepted integer pairs 1<=p,q<=100, multiplicity included=2419
endpoint test for 1<=p,q<=1000000 uses 179423/806943 <= p/q <= 481277/685264
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED CAPX 17/28 < 65/107 < 48/79
YANG_REFUTED EQUA equal weights give endpoint signs minus and plus
OMSC01_VERIFY: PASS omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDINGS_PASS calculation controls trace translator omp_sha256=89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
YANG_SERIES_PASS Linux aarch64 ym_loop_shadows 89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
```

### Raspberry Pi 5

```text
ym_loop_shadows host=Linux/aarch64 omc_sha256=28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072 witness_sha256=7a17d3d4ce70ee922ac14577e87bde9464a06f0dcb7b5dcd134ead85287627cb publisher_sha256=614f13b7bc82bcc41b4c071be1c302a15672e8fd44594b1a378feec953b3056a
OMSC01_DISCOVERY_WITNESS
YANG_WINDINGS controls=19 oriented pairs=171 minimum of -(28 x + 17 y)=2705335981
accepted integer pairs 1<=p,q<=100, multiplicity included=2419
endpoint test for 1<=p,q<=1000000 uses 179423/806943 <= p/q <= 481277/685264
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED CAPX 17/28 < 65/107 < 48/79
YANG_REFUTED EQUA equal weights give endpoint signs minus and plus
OMSC01_VERIFY: PASS omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDINGS_PASS calculation controls trace translator omp_sha256=89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
YANG_SERIES_PASS Linux aarch64 ym_loop_shadows 89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
```

### Spark with the study compiler

```text
ym_loop_shadows host=Linux/aarch64 omc_sha256=34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3 witness_sha256=7a17d3d4ce70ee922ac14577e87bde9464a06f0dcb7b5dcd134ead85287627cb publisher_sha256=614f13b7bc82bcc41b4c071be1c302a15672e8fd44594b1a378feec953b3056a
OMSC01_DISCOVERY_WITNESS
YANG_WINDINGS controls=19 oriented pairs=171 minimum of -(28 x + 17 y)=2705335981
accepted integer pairs 1<=p,q<=100, multiplicity included=2419
endpoint test for 1<=p,q<=1000000 uses 179423/806943 <= p/q <= 481277/685264
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED CAPX 17/28 < 65/107 < 48/79
YANG_REFUTED EQUA equal weights give endpoint signs minus and plus
OMSC01_VERIFY: PASS omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDINGS_PASS calculation controls trace translator omp_sha256=89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
YANG_SERIES_PASS Linux aarch64 ym_loop_shadows 89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
```

### Emulated Linux x86-64

```text
Linux aarch64
qemu-x86_64 version 8.2.2 (Debian 1:8.2.2+ds-0ubuntu1.18)
34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3  omc
build/ym/x86/ym_loop_shadows/read: ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, no section header
build/ym/x86/ym_loop_shadows/pub:  ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, no section header
fd8febc53fbd1a1955dcd465ecc21d075c7aeb1411dee773c8838ff10da70537  build/ym/x86/ym_loop_shadows/read
078fb0211b96dbb325e9e2637d3b2c07b003ccca3a5af93e93947855fdee6b7a  build/ym/x86/ym_loop_shadows/pub
OMSC01_DISCOVERY_WITNESS
YANG_WINDINGS controls=19 oriented pairs=171 minimum of -(28 x + 17 y)=2705335981
accepted integer pairs 1<=p,q<=100, multiplicity included=2419
endpoint test for 1<=p,q<=1000000 uses 179423/806943 <= p/q <= 481277/685264
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED CAPX 17/28 < 65/107 < 48/79
YANG_REFUTED EQUA equal weights give endpoint signs minus and plus
89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792  build/ym/x86/ym_loop_shadows/actual
OMSC01_VERIFY: PASS omh08_x0=0x798f7b91291c376f root_digest=0xfe067ae07dc4d983
 65 357 356
a5338f45e8a1e5ed10d463f2e4dd13004ae5cf864dad8cb06c8fceafeb5b8518  paper/ym_loop_shadows.tex
TEX1 short rc=61
TEX1 long rc=61
TEX1 bad rc=61
7a8379927d9dfc0fd64f412bc9bcb598bd1b7071c2d225637e514143821bb02d  paper/ym_loop_shadows.zenodo.json
ZEN1 short rc=61
ZEN1 long rc=61
ZEN1 bad rc=61
cf7ee45a87bb17d8562448d02b16f97661e72aacfca3929f40f369b9c5cb8dcc  paper/ym_loop_shadows.cff
CFF1 short rc=61
CFF1 long rc=61
CFF1 bad rc=61
VERI short rc=61
VERI long rc=61
VERI bad rc=61
YANG_WINDINGS_PASS emulated x86_64
```

## Proof dependencies

These are the exact printed dependencies. The outer list in the metadata is their union. The core commands ran with Lean 4.36.0 and were repeated under the Yang toolchain. The real companion used Lean 4.32.0 and the Yang Mathlib revision. The [three false propositions](../replication/ym_loop_shadows/controls/Rejected.lean.in) were submitted separately and rejected. The successful controls in the core are proofs refuting the stated broken models.

```text
'LoopShadows.winding' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.shared_change' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.center_change' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.signed_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.error_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.common_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.cancel_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.unique_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.projective_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.determinant_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.orientation_table' depends on axioms: [propext]
'LoopShadows.signs_28' depends on axioms: [propext]
'LoopShadows.no_between' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.left_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.right_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.bracket_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.near_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.small_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadows.neg_ctrl_107' does not depend on any axioms
'LoopShadows.neg_ctrl_equal' depends on axioms: [propext]
'LoopShadows.neg_ctrl_curve' depends on axioms: [propext]
'LoopShadows.neg_ctrl_alias' depends on axioms: [propext]
'LoopShadowsReal.strict_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadowsReal.at_most_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadowsReal.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadowsReal.margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LoopShadowsReal.strict_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
```
