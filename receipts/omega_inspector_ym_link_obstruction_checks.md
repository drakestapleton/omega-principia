---
audit_metadata:
  paper_stem: ym_link_obstruction
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/PlaquetteUpdates.lean
  lean_verified: true
  lean_public_theorems: 21
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_full, broken_model: "A full update leaves at least one side", refuted: true}
    - {name: neg_ctrl_single, broken_model: "The sign mask 1 closes the plaquette", refuted: true}
    - {name: neg_ctrl_equal, broken_model: "With four equal angles a single retained sign identifies the entire closing pattern", refuted: true}
    - {name: neg_ctrl_unrestricted, broken_model: "The difference condition yields the ratio bound without an upper bound on variance", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
  omh08_x0: "0x33dcf998e24fbe6f"
  root_digest: "0x5897e8853f0ea5e9"
---

# Sign constraints for partial updates of a plaquette

This receipt covers the submitted proof and publication artifacts for Paper 606, DISC-20261214-003. Run `sh verify_node.sh --ym-link` in the extracted archive or the repository. See the [reproduction guide](../replication/ym_link_obstruction/REPRODUCE.md). The [core proof](../proofs/PlaquetteUpdates.lean) contains 21 named theorems including four controls. The [companion](../replication/ym_link_obstruction/formal/PlaquetteUpdatesReal.lean) adds 5 real statements under Mathlib. The counts below keep the native study, core and companion separate.

The sign masks 3 and 12 close. They disagree outside each nonempty proper block in at least one surviving coordinate. A full replacement leaves no survivor. With four equal angles the same first sign can belong to distinct closing masks. The upper and lower estimates for the heat bath still require their stated analytic inputs. No continuum mass gap is established.

## Official collider

I used the supplied claim-specific witness, translator and Lean source. The transcript records a dry run of the publication action. A public record is checked separately. The article uses the PDF from gate 7. Setting SOURCE_DATE_EPOCH to 1797244870 recovers its creation time. Its SHA-256 is `bd2e121674edd3c67a1c462c6afe1824912282c47f692cadab5d8ded79df9534`. The gate files reside in [discovery](../replication/ym_link_obstruction/discovery/). The successful gate 5 produces an empty log. The inspector trace represents the ten predecessor links of the capsule. The 9 collider gates, 7 witness checks and 10 capsule frames count different things.

```text
status	GATE_PASS
gate	none
rc	0
gates_passed	9
x0	0x33dcf998e24fbe6f
root	0x5897e8853f0ea5e9
omp_sha256	62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
pdf_bytes	119347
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
3ec23305008683884976c7e996a78f0e4adb8932ecc1a740d2001d6318b05132  src/omsci_ym_link_obstruction.om
690c575b3bf77bd9a814658da117ebe07af35d0508ce65565212eeb465bc2c6c  src/omsci_ym_link_obstruction_publish.om
3c6744676da1f939c1c93e15e3ef3bdf47123a818d84d224e91035a03185b8a9  build/ym/omsci_ym_link_obstruction
2f4e0e3b8aac54b3107fc609741ac2cd120044acf967455577705c96b89f2442  build/ym/omsci_ym_link_obstruction_publish
62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b  paper/ym_link_obstruction.omp
95697db04e25e5ebc3f57c70fa442aca5767d56e1352855143054edcd53ad958  replication/ym_link_obstruction/chain.jsonl
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":36,"edges":87,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":29,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x33dcf998e24fbe6f","root_digest":"0x5897e8853f0ea5e9"}
ZINGA_CAPSULE_OK x0=0x33dcf998e24fbe6f omp_sha256=62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b bytes=672
 65  31  30
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x33dcf998e24fbe6f","root_digest":"0x5897e8853f0ea5e9"}
one_bit_inspector rc=61
REFUSED: OMSC01 capsule invalid, truncated, or tampered
one_bit_zinga rc=74
REFUSED: OMSC01 capsule x0 mismatch or malformed expected_x0_hex
wrong_identifier rc=76
```

## Cross-target verification

The [machine logs](../replication/ym_link_obstruction/machines/) record the actual compiler and executable hashes. The Mac, Spark and Raspberry Pi 5 runs were native. Spark also used the study compiler in a second ARM64 pass. QEMU 8.2.2 on Spark ran the Linux x86-64 binaries. I checked the computation, both rejecting controls, the frame trace, capsule regeneration and reading, and all three translations on each target. A one-bit change, a short capsule and trailing input each stopped publication. The S9 translator checks all 672 bytes before emitting any output. Signed Mach-O names can change the executable hash. The comparison across targets uses the identical capsule bytes.

### Apple Silicon

```text
ym_link_obstruction host=Darwin/arm64 omc_sha256=31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72 witness_sha256=d186170380665a04eb93a61b4c8da76cab7c8fdbcd18ee8feafc2d797b1d6d89 publisher_sha256=c6affb1cd973fd4a4c0c15706076d3a14a40b2de2565e63c9fdf5b0ead1bffbc
OMSC01_DISCOVERY_WITNESS
YANG_PLAQUETTE 7 10 8 9 in pi/12
ground bitset (2^3+2^12)=4104 minimum off-ground distance=2 proper nonempty blocks=14
profiles in {7,8,9,10}^4 with 0 2 4 6 minima: 168 48 36 4
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED FULL both ground masks agree on the empty complement
YANG_REFUTED FLAT 8 8 8 8 masks 3 and 5 agree at side 0, ground count=6
OMSC01_VERIFY: PASS omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_PLAQUETTE_PASS calculation controls trace translator omp_sha256=62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
YANG_SERIES_PASS Darwin arm64 ym_link_obstruction 62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
```

### DGX Spark

```text
ym_link_obstruction host=Linux/aarch64 omc_sha256=28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072 witness_sha256=1bbe86caf4b1c8fcc917a0faadfec4866c2788446d387989930613223a1e829c publisher_sha256=9001fe26a4fa1497983278d8eb643799094624b5fd4e8f9d219a6ca21ccb22b0
OMSC01_DISCOVERY_WITNESS
YANG_PLAQUETTE 7 10 8 9 in pi/12
ground bitset (2^3+2^12)=4104 minimum off-ground distance=2 proper nonempty blocks=14
profiles in {7,8,9,10}^4 with 0 2 4 6 minima: 168 48 36 4
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED FULL both ground masks agree on the empty complement
YANG_REFUTED FLAT 8 8 8 8 masks 3 and 5 agree at side 0, ground count=6
OMSC01_VERIFY: PASS omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_PLAQUETTE_PASS calculation controls trace translator omp_sha256=62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
YANG_SERIES_PASS Linux aarch64 ym_link_obstruction 62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
```

### Raspberry Pi 5

```text
ym_link_obstruction host=Linux/aarch64 omc_sha256=28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072 witness_sha256=1bbe86caf4b1c8fcc917a0faadfec4866c2788446d387989930613223a1e829c publisher_sha256=9001fe26a4fa1497983278d8eb643799094624b5fd4e8f9d219a6ca21ccb22b0
OMSC01_DISCOVERY_WITNESS
YANG_PLAQUETTE 7 10 8 9 in pi/12
ground bitset (2^3+2^12)=4104 minimum off-ground distance=2 proper nonempty blocks=14
profiles in {7,8,9,10}^4 with 0 2 4 6 minima: 168 48 36 4
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED FULL both ground masks agree on the empty complement
YANG_REFUTED FLAT 8 8 8 8 masks 3 and 5 agree at side 0, ground count=6
OMSC01_VERIFY: PASS omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_PLAQUETTE_PASS calculation controls trace translator omp_sha256=62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
YANG_SERIES_PASS Linux aarch64 ym_link_obstruction 62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
```

### Spark with the study compiler

```text
ym_link_obstruction host=Linux/aarch64 omc_sha256=34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3 witness_sha256=1bbe86caf4b1c8fcc917a0faadfec4866c2788446d387989930613223a1e829c publisher_sha256=9001fe26a4fa1497983278d8eb643799094624b5fd4e8f9d219a6ca21ccb22b0
OMSC01_DISCOVERY_WITNESS
YANG_PLAQUETTE 7 10 8 9 in pi/12
ground bitset (2^3+2^12)=4104 minimum off-ground distance=2 proper nonempty blocks=14
profiles in {7,8,9,10}^4 with 0 2 4 6 minima: 168 48 36 4
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED FULL both ground masks agree on the empty complement
YANG_REFUTED FLAT 8 8 8 8 masks 3 and 5 agree at side 0, ground count=6
OMSC01_VERIFY: PASS omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
TEX1_bad rc=61
TEX1_short rc=61
TEX1_long rc=61
ZEN1_bad rc=61
ZEN1_short rc=61
ZEN1_long rc=61
CFF1_bad rc=61
CFF1_short rc=61
CFF1_long rc=61
YANG_PLAQUETTE_PASS calculation controls trace translator omp_sha256=62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
YANG_SERIES_PASS Linux aarch64 ym_link_obstruction 62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
```

### Emulated Linux x86-64

```text
Linux aarch64
qemu-x86_64 version 8.2.2 (Debian 1:8.2.2+ds-0ubuntu1.18)
34d611ca0415eab1728d3234911d90e74af17ba9ab0c581d559f48274d7ca6d3  omc
build/ym/x86/ym_link_obstruction/read: ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, no section header
build/ym/x86/ym_link_obstruction/pub:  ELF 64-bit LSB executable, x86-64, version 1 (SYSV), statically linked, no section header
7001ab2e27e73a38817b21769c6bf3d64a84134acdbf263c8d16369503823670  build/ym/x86/ym_link_obstruction/read
d1e9bcf9b6b08776331674cf8820e9de7c92168137ef0b37e8c68255250f6381  build/ym/x86/ym_link_obstruction/pub
OMSC01_DISCOVERY_WITNESS
YANG_PLAQUETTE 7 10 8 9 in pi/12
ground bitset (2^3+2^12)=4104 minimum off-ground distance=2 proper nonempty blocks=14
profiles in {7,8,9,10}^4 with 0 2 4 6 minima: 168 48 36 4
  gate1_10stage_capsule PASS stages=10 bytes=672 omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
  gate2_neg_ctrl_1bit_tamper PASS rc=61
  gate3_neg_ctrl_skip_stage PASS rc=62
  gate4_neg_ctrl_zero_redteam PASS rc=63
  gate5_neg_ctrl_lean_sorry PASS rc=64
  gate6_neg_ctrl_forged_parent PASS rc=65
  gate7_neg_ctrl_unsealed_pub PASS rc=66
OMSC01_WITNESS_GATE: PASS (7/7 gates, 6/6 negative controls)
YANG_REFUTED FULL both ground masks agree on the empty complement
YANG_REFUTED FLAT 8 8 8 8 masks 3 and 5 agree at side 0, ground count=6
62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b  build/ym/x86/ym_link_obstruction/actual
OMSC01_VERIFY: PASS omh08_x0=0x33dcf998e24fbe6f root_digest=0x5897e8853f0ea5e9
 65  31  30
692d0fdb797d17f39b373d9efc397af4fc7d99172184e654b93222be7a149bc3  paper/ym_link_obstruction.tex
TEX1 short rc=61
TEX1 long rc=61
TEX1 bad rc=61
6d06dcb9908c1f3c9cc653656f8dcb139f8cc0a97093784e8be6c1a0c49511ef  paper/ym_link_obstruction.zenodo.json
ZEN1 short rc=61
ZEN1 long rc=61
ZEN1 bad rc=61
081a41a1b18d4edd23f2ea823a4b5c4877bea10725b99fa32f511f41d655619d  paper/ym_link_obstruction.cff
CFF1 short rc=61
CFF1 long rc=61
CFF1 bad rc=61
VERI short rc=61
VERI long rc=61
VERI bad rc=61
YANG_PLAQUETTE_PASS emulated x86_64
```

## Proof dependencies

These are the exact printed dependencies. The outer list in the metadata is their union. The core commands ran with Lean 4.36.0 and were repeated under the Yang toolchain. The real companion used Lean 4.32.0 and the Yang Mathlib revision. The [three false propositions](../replication/ym_link_obstruction/controls/Rejected.lean.in) were submitted separately and rejected. The successful controls in the core are proofs refuting the stated broken models.

```text
'PlaquetteUpdates.classify' depends on axioms: [propext]
'PlaquetteUpdates.separation' depends on axioms: [propext]
'PlaquetteUpdates.alignment' depends on axioms: [propext]
'PlaquetteUpdates.readable' depends on axioms: [propext, Quot.sound]
'PlaquetteUpdates.no_switch' depends on axioms: [propext, Quot.sound]
'PlaquetteUpdates.determines' depends on axioms: [propext]
'PlaquetteUpdates.proper_move' depends on axioms: [propext, Quot.sound]
'PlaquetteUpdates.neg_ctrl_full' depends on axioms: [propext, Quot.sound]
'PlaquetteUpdates.neg_ctrl_single' depends on axioms: [propext]
'PlaquetteUpdates.neg_ctrl_equal' depends on axioms: [propext]
'PlaquetteUpdates.loss_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.predictor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.twist_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.transport_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.neg_ctrl_unrestricted' does not depend on any axioms
'PlaquetteUpdates.product_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.predictor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.escape_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.rate_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.switching_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdates.vanishing_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdatesReal.twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdatesReal.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdatesReal.localized' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdatesReal.fixed_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'PlaquetteUpdatesReal.no_constant_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
```
