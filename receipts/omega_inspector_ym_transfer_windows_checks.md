---
audit_metadata:
  paper_stem: ym_transfer_windows
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/TransferWindows.lean
  lean_verified: true
  lean_public_theorems: 18
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_eighth, broken_model: "The eighth reading preserves the moment equality", refuted: true}
    - {name: neg_ctrl_drop_tail, broken_model: "The seven atoms of the second table already have the full mass", refuted: true}
    - {name: neg_ctrl_equal_atoms, broken_model: "The atomic parts agree at the first power before the tail correction", refuted: true}
    - {name: neg_ctrl_extend, broken_model: "Equality persists through degree seven", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
  omh08_x0: "0xce3f80d2eeb001e3"
  root_digest: "0x543e54faa659460a"
---

# Moment matching in finite observation windows

This receipt covers the submitted proof and publication artifacts for Paper 607, DISC-20261214-004. Run `sh verify_node.sh --ym-windows` in the extracted archive or the repository. See the [reproduction guide](../replication/ym_transfer_windows/REPRODUCE.md). The [core proof](../proofs/TransferWindows.lean) contains 18 named theorems including four controls. The [companion](../replication/ym_transfer_windows/formal/TransferWindowsReal.lean) adds 4 real statements under Mathlib. The counts below keep the native study, core and companion separate.

The two corrected moment lists agree from degree zero through six and differ at seven. There are 16,384 visible words and 64 change masks. The short witness checks the class sizes. The separate native study compares the probability of each word class, and the operator interpretation is derived in the article. No continuum mass gap is established.

## Official collider

I used the supplied claim-specific witness, translator and Lean source. The transcript records a dry run of the publication action. A public record is checked separately. The article uses the PDF from gate 7. Setting SOURCE_DATE_EPOCH to 1797244900 recovers its creation time. Its SHA-256 is `67c0b6b7709ddacc4a0cf02081d975f73ffba39ad7db20c7fc49bd4a40af61be`. The gate files reside in [discovery](../replication/ym_transfer_windows/discovery/). The successful gate 5 produces an empty log. The inspector trace represents the ten predecessor links of the capsule. The 9 collider gates, 7 witness checks and 10 capsule frames count different things.

```text
status	GATE_PASS
gate	none
rc	0
gates_passed	9
x0	0xce3f80d2eeb001e3
root	0x543e54faa659460a
omp_sha256	7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
pdf_bytes	117558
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
239a5e2efb93fa68210d71a8909b2e95dff54040a4088ff5a669d9c68c835dd6  src/omsci_ym_transfer_windows.om
0c488e670c3d616da3574012ba284271b8b89410db0ac8b518672882dbda411d  src/omsci_ym_transfer_windows_publish.om
9d1026d462853f5483f8eefbaf32ee3d26c6b842d287e3bb7bd6cc32d53eda71  build/ym/omsci_ym_transfer_windows
3d97fb1a8300cb55fa0a5eb590476e084526d029521044cde9acd75f5f49bc2e  build/ym/omsci_ym_transfer_windows_publish
7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d  paper/ym_transfer_windows.omp
728642fa969c529eb37aef0d9e7b33c2a01da1b2b015a1d8040fd5c970c56af9  replication/ym_transfer_windows/chain.jsonl
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":37,"edges":86,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xce3f80d2eeb001e3","root_digest":"0x543e54faa659460a"}
ZINGA_CAPSULE_OK x0=0xce3f80d2eeb001e3 omp_sha256=7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d bytes=672
 65 122 123
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xce3f80d2eeb001e3","root_digest":"0x543e54faa659460a"}
one_bit_inspector rc=61
REFUSED: OMSC01 capsule invalid, truncated, or tampered
one_bit_zinga rc=74
REFUSED: OMSC01 capsule x0 mismatch or malformed expected_x0_hex
wrong_identifier rc=76
```

## Cross-target verification

The [machine logs](../replication/ym_transfer_windows/machines/) record the actual compiler and executable hashes. The Mac, Spark and Raspberry Pi 5 runs were native. Spark also used the study compiler in a second ARM64 pass. QEMU 8.2.2 on Spark ran the Linux x86-64 binaries. I checked the computation, both rejecting controls, the frame trace, capsule regeneration and reading, and all three translations on each target. A one-bit change, a short capsule and trailing input each stopped publication. The S9 translator checks all 672 bytes before emitting any output. Signed Mach-O names can change the executable hash. The comparison across targets uses the identical capsule bytes.

### Apple Silicon

```text
ym_transfer_windows host=Darwin/arm64 omc_sha256=31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72 witness_sha256=5f473f879123533e4b740c74610a5361d76403f5ae2b2669cee076fe84a6a37d publisher_sha256=5255a3eeef7ed70c80350c4d763a95105a1f7dd01a5c4023c75c629f57ad3413
OMSC01_DISCOVERY_WITNESS
YANG_WINDOWS W=148371450176 S=5059832400
511 times left minus right inclusive of tail, X powers 0..7: 0 0 0 0 0 0 0 3870125524500480
words=16384 change classes=64
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED DROP missing mass numerator=5059832400
YANG_REFUTED NEXT positive scaled seventh moment difference in lambda=3870125524500480
OMSC01_VERIFY: PASS omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDOWS_PASS calculation controls trace translator omp_sha256=7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
YANG_SERIES_PASS Darwin arm64 ym_transfer_windows 7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
```

### DGX Spark

```text
ym_transfer_windows host=Linux/aarch64 omc_sha256=28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072 witness_sha256=21a54aaea02873a20d013075dc7250c63e05508829f2a48786e077dd4016c9c2 publisher_sha256=9b508ecbf3ecf2ad85fa5e1117eaa048756a0dcf185ff73ecc10bca95be87499
OMSC01_DISCOVERY_WITNESS
YANG_WINDOWS W=148371450176 S=5059832400
511 times left minus right inclusive of tail, X powers 0..7: 0 0 0 0 0 0 0 3870125524500480
words=16384 change classes=64
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED DROP missing mass numerator=5059832400
YANG_REFUTED NEXT positive scaled seventh moment difference in lambda=3870125524500480
OMSC01_VERIFY: PASS omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDOWS_PASS calculation controls trace translator omp_sha256=7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
YANG_SERIES_PASS Linux aarch64 ym_transfer_windows 7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
```

### Raspberry Pi 5

```text
ym_transfer_windows host=Linux/aarch64 omc_sha256=28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072 witness_sha256=21a54aaea02873a20d013075dc7250c63e05508829f2a48786e077dd4016c9c2 publisher_sha256=9b508ecbf3ecf2ad85fa5e1117eaa048756a0dcf185ff73ecc10bca95be87499
OMSC01_DISCOVERY_WITNESS
YANG_WINDOWS W=148371450176 S=5059832400
511 times left minus right inclusive of tail, X powers 0..7: 0 0 0 0 0 0 0 3870125524500480
words=16384 change classes=64
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED DROP missing mass numerator=5059832400
YANG_REFUTED NEXT positive scaled seventh moment difference in lambda=3870125524500480
OMSC01_VERIFY: PASS omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDOWS_PASS calculation controls trace translator omp_sha256=7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
YANG_SERIES_PASS Linux aarch64 ym_transfer_windows 7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
```

### Spark with the study compiler

```text
ym_transfer_windows host=Linux/aarch64 omc_sha256=34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3 witness_sha256=21a54aaea02873a20d013075dc7250c63e05508829f2a48786e077dd4016c9c2 publisher_sha256=9b508ecbf3ecf2ad85fa5e1117eaa048756a0dcf185ff73ecc10bca95be87499
OMSC01_DISCOVERY_WITNESS
YANG_WINDOWS W=148371450176 S=5059832400
511 times left minus right inclusive of tail, X powers 0..7: 0 0 0 0 0 0 0 3870125524500480
words=16384 change classes=64
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED DROP missing mass numerator=5059832400
YANG_REFUTED NEXT positive scaled seventh moment difference in lambda=3870125524500480
OMSC01_VERIFY: PASS omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_WINDOWS_PASS calculation controls trace translator omp_sha256=7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
YANG_SERIES_PASS Linux aarch64 ym_transfer_windows 7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
```

### Emulated Linux x86-64

```text
Linux aarch64
qemu-x86_64 version 8.2.2 (Debian 1:8.2.2+ds-0ubuntu1.18)
34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3  omc
build/ym/x86/ym_transfer_windows/read: ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, no section header
build/ym/x86/ym_transfer_windows/pub:  ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, no section header
64cc22d05f91ab69352a13b557cfb7e50da6b49fdd2630f32886cfd8880b679b  build/ym/x86/ym_transfer_windows/read
1f5fe95f9ce164165d4c5e6ace9c0075ed49c50e7d6a24e902e4b730b669833b  build/ym/x86/ym_transfer_windows/pub
OMSC01_DISCOVERY_WITNESS
YANG_WINDOWS W=148371450176 S=5059832400
511 times left minus right inclusive of tail, X powers 0..7: 0 0 0 0 0 0 0 3870125524500480
words=16384 change classes=64
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED DROP missing mass numerator=5059832400
YANG_REFUTED NEXT positive scaled seventh moment difference in lambda=3870125524500480
7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d  build/ym/x86/ym_transfer_windows/actual
OMSC01_VERIFY: PASS omh08_x0=0xce3f80d2eeb001e3 root_digest=0x543e54faa659460a
 65 122 123
87b062bb5ccd86e5de63df719432a6bed8e014aadf32078a2ea7be206d066088  paper/ym_transfer_windows.tex
TEX1 short rc=61
TEX1 long rc=61
TEX1 bad rc=61
5124545fd7373979e9ca3dbf5ead7e1512df032f5058226fdb46071f6e458452  paper/ym_transfer_windows.zenodo.json
ZEN1 short rc=61
ZEN1 long rc=61
ZEN1 bad rc=61
e53cc0c8312fe4b0868c00bdcaa5936b974a492d02212c268c559072378c3236  paper/ym_transfer_windows.cff
CFF1 short rc=61
CFF1 long rc=61
CFF1 bad rc=61
VERI short rc=61
VERI long rc=61
VERI bad rc=61
YANG_WINDOWS_PASS emulated x86_64
```

## Proof dependencies

These are the exact printed dependencies. The outer list in the metadata is their union. The core commands ran with Lean 4.36.0 and were repeated under the Yang toolchain. The real companion used Lean 4.32.0 and the Yang Mathlib revision. The [three false propositions](../replication/ym_transfer_windows/controls/Rejected.lean.in) were submitted separately and rejected. The successful controls in the core are proofs refuting the stated broken models.

```text
'TransferWindows.valid_tail' does not depend on any axioms
'TransferWindows.total' does not depend on any axioms
'TransferWindows.x_moments' does not depend on any axioms
'TransferWindows.first_split' does not depend on any axioms
'TransferWindows.affine_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindows.lift_agree' depends on axioms: [propext, Quot.sound]
'TransferWindows.lift_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindows.agreement' depends on axioms: [propext, Quot.sound]
'TransferWindows.gap_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindows.triangular' depends on axioms: [propext, Quot.sound]
'TransferWindows.same_word' depends on axioms: [propext, Quot.sound]
'TransferWindows.seven_readings' depends on axioms: [propext, Quot.sound]
'TransferWindows.same_response' does not depend on any axioms
'TransferWindows.indistinguishable' depends on axioms: [propext]
'TransferWindows.neg_ctrl_eighth' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindows.neg_ctrl_drop_tail' does not depend on any axioms
'TransferWindows.neg_ctrl_equal_atoms' does not depend on any axioms
'TransferWindows.neg_ctrl_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindowsReal.tail_series' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindowsReal.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindowsReal.first_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'TransferWindowsReal.strictly_larger' depends on axioms: [propext, Classical.choice, Quot.sound]
```
