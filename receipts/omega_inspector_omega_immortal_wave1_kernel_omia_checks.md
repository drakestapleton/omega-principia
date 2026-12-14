---
audit_metadata:
  paper_stem: omega_immortal_wave1_kernel_omia
  audit_floor: "2026-11-28"
  checked_on: "2026-12-14"
  status: VERIFIED
  hardware_scope: CPU_ONLY
  lean_file: proofs/ReflectionSupport.lean
  lean_verified: true
  lean_public_theorems: 58
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - {name: neg_ctrl_unreachable_label, broken_model: "Use any verified record even if its label has no preimage", refuted: true}
    - {name: neg_ctrl_unverified, broken_model: "Use a record whose verification bit is false", refuted: true}
    - {name: neg_ctrl_kind, broken_model: "Accept a refusal as a certificate", refuted: true}
    - {name: neg_ctrl_nonconstant, broken_model: "Restrict a free evaluator at an active index to the predicate x = 0", refuted: true}
    - {name: neg_ctrl_fixed_interpretation, broken_model: "An active index suffices under a fixed evaluator", refuted: true}
    - {name: neg_ctrl_drop_direction, broken_model: "Combine two split witnesses without directedness", refuted: true}
    - {name: neg_ctrl_infinite_extension, broken_model: "Pass every numeral and then infer the variable instance", refuted: true}
    - {name: neg_ctrl_open_sum, broken_model: "Adding an unrestricted variable preserves a finite bound", refuted: true}
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: ebda5b2e38fe9aeda571982dfb7563b881746546574196ec6670505fe169e4fd
  omh08_x0: "0x9f6fa14a51f7c1d8"
  root_digest: "0xc8f86ad5dc7a06c5"
---

# When one program suffices for a reflected proof

Run `sh verify_node.sh --reflection` at the root. The [replay notes](../replication/omega_immortal_wave1_kernel_omia/REPRODUCE.md) identify every theorem, compiler family, input and control. A physical Mac, Spark and Pi 5 regenerated the same capsule. The other Linux checks on Spark used the harness compiler pin and QEMU user mode for x86-64. A repeated run on one host counts once.

Lean verifies the calculus, finite support, transport, uniformization under directedness and the prefix and split examples. Of the 58 public results, four come from Wave 1 and 54 are additions, including the eight controls. The original private helper, eight independent linear bounds and seven deliberately rejected examples are outside the count. The bounded Omega tests enumerate registry and evaluator tables and check prefix lengths. They do not enumerate proofs. The trace describes the ten witness stages. It establishes their dependency order only.

The two versions of the Lean export have separate roots. See the raw kernel logs for a primitive digest mismatch under one pairing. Only the eight linear bounds passed with no axioms. The Lean imports need the standard axioms. The native zero-axiom policy rejects them.

The witness and all three publication projections refused a one-bit change at offset 64 (0x35 to 0x34) and a valid capsule for a different paper. Each projection wrote zero bytes. The standalone replay also tests truncation and extension. The executable hashes below refer to the named inspection builds. The host logs identify the separately compiled replay builds.

## Inspector output

```text
Darwin arm64
7a2758a85fbc3a17cf3639c84a6aab851bc16c146dbcc0fe7eef26fdd3a7a857  src/omsci_omega_immortal_wave1_kernel_omia.om
4117c72fbe0f783a60e4702fe9c89b3714d9858b4ed8af49f2afa558fc7ac4e2  src/omsci_omega_immortal_wave1_kernel_omia_publish.om
27980c22b71b3841cc38579cc0ec35046dad1905d75690bccce62ef20f448694  build/refl/reflect
e90abb4754f7c52baf25beb25dbba40cdbf54af53a849d1bcba6789fe2aa7f81  build/refl/pub-mac
c46ce895b5755fb9ae54dd5a39562662e82ee91ad7968b77b630c6544a0901d5  build/zinga-b826fc7/bin/zinga
0adf8589ff53a0048d0f806daa67678e14873e7a1e88c19f7e915d35b6d00a26  replication/omega_immortal_wave1_kernel_omia/chain.jsonl
ebda5b2e38fe9aeda571982dfb7563b881746546574196ec6670505fe169e4fd  paper/omega_immortal_wave1_kernel_omia.omp
1d0cf84d416f9d52c01c2409709f5c9f11e2b941a01cf368e60f3cd185b0c14b  paper/omega_immortal_wave1_kernel_omia.pdf
de48dd05684702922774bcbd9371f10eda271edba9213845583c0b9baa3979a2  replication/omega_immortal_wave1_kernel_omia/INPUTS.sha256
ea3b6ca6aa2f6bd400cd2236329df53fba04b804a20aa78b1935242b3929231d  verify_node.sh
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":42,"edges":100,"max_regs":13,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":6,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":33,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":1,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"inspect","format":"jsonl","engine":"clockfree","rc":0,"verdict":"PASS","nodes":10,"edges":9,"skew_lo":0,"skew_hi":0,"cycle_found":false,"skew_conflict":false}
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x9f6fa14a51f7c1d8","root_digest":"0xc8f86ad5dc7a06c5"}
ZINGA_CAPSULE_OK x0=0x9f6fa14a51f7c1d8 omp_sha256=ebda5b2e38fe9aeda571982dfb7563b881746546574196ec6670505fe169e4fd bytes=672
 65  65  64
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x9f6fa14a51f7c1d8","root_digest":"0xc8f86ad5dc7a06c5"}
one_bit_inspector rc=61
OMSC01_VERIFY: FAIL rc=61
witness build/refl/one.omp rc=61
TEX1 build/refl/one.omp rc=61 bytes=0
CFF1 build/refl/one.omp rc=61 bytes=0
ZEN1 build/refl/one.omp rc=61 bytes=0
witness paper/om4d02_obstructions.omp rc=61
TEX1 paper/om4d02_obstructions.omp rc=61 bytes=0
CFF1 paper/om4d02_obstructions.omp rc=61 bytes=0
ZEN1 paper/om4d02_obstructions.omp rc=61 bytes=0
REFLECTION_AUDIT_PASS
```
