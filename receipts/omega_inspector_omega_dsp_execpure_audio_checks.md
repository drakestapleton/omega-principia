---
audit_metadata:
  paper_id: paper506_omega_dsp_execpure_audio
  stem: omega_dsp_execpure_audio
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaDspExecpureLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 49
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_unsandboxed_evil_fs_leaks
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_execpure_refuses_evil_net
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_oob_write_4096_violates_512
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_loop_exceeds_bound_traps
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_cpu_hang_exceeds_deadline
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_unclamped_q24_overflows_pcm16
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_cfs_shared_mask_collides_cpu9
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_cfs_p99_9667_violates_deadline
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_corrupt_omdp_magic_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_one_bit_pcm_flip_breaks_parity
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #506 — `omega_dsp_execpure_audio`

- **Title:** Zero-XRun Real-Time Audio DSP & 2,464-Byte Kernel-Sandboxed `execpure` Plugins in Pure Seeded Omega (`OM-2`): Grace X925 Core Isolation, Q24 Denormal-Free Saturation, and 7-Way Bit-Exact Bounce
- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`, AIEN)
- **Hardware Scope:** `CPU_HOST_VERIFIED` (`MEASURED_DGX_SPARK_GRACE_A64` + `MEASURED_MACBOOK_M2_ARM64` from `omega-dsp/docs/evidence/RECEIPT.md` and `results.json`; zero GPU claims, zero C/GCC/libc in first-party engine, zero Wolfram).

## 1. Lean 4 Verification (`proofs/OmegaDspExecpureLaw.lean`)

- Command: `lean -DwarningAsError=true proofs/OmegaDspExecpureLaw.lean` (`rc=0`, Lean `4.32.2`, standalone zero-Mathlib).
- Theorem count: `49/49` verified, `10/10` `neg_ctrl_*` broken-model negative controls refuted, `sorry_count: 0`, `native_decide_count: 0`.
- Verbatim `#print axioms` output (`axioms: [propext, Classical.choice, Quot.sound]`):
```text
'OmegaDspExecpureLaw.softclip_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaDspExecpureLaw.pcm16_softclip_chain_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaDspExecpureLaw.is_xrun_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'OmegaDspExecpureLaw.grace_x925_isolation_masks_disjoint' depends on axioms: [propext]
'OmegaDspExecpureLaw.execpure_daw_host_always_survives' does not depend on any axioms
'OmegaDspExecpureLaw.deterministic_bounce_parity' does not depend on any axioms
'OmegaDspExecpureLaw.stream_equals_batch_fold' depends on axioms: [propext, Quot.sound]
'OmegaDspExecpureLaw.neg_ctrl_one_bit_pcm_flip_breaks_parity' depends on axioms: [propext, Quot.sound]
```

## 2. Verbatim `omega-inspector` Static & Capsule Checks

### `omega-inspector scan --strict --json src/omsci_omega_dsp_execpure_audio.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":44,"edges":75,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### `omega-inspector scan --strict --json src/omsci_omega_dsp_execpure_audio_publish.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### `omega-inspector verify-capsule --json paper/omega_dsp_execpure_audio.omp`
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x85a30fd8fff3358f","root_digest":"0x4381e5c5a7bc0fca"}
```

### 1-Bit Tamper Refusal Control (`byte[64] ^= 1`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x85a30fd8fff3358f","root_digest":"0x4381e5c5a7bc0fca"}
```
- `verify-capsule` tamper exit code: `rc=61`
- Witness `VERI` tamper exit code: `rc=61` (`VERI_FAIL rc=61`)
- Publisher `TEX1` tamper exit code: `rc=61` (`0` bytes emitted)

## 3. Verbatim Witness Engine Output & Capsule Manifest

```text
OMSC01_OMEGA_DSP_EXECPURE_AUDIO_WITNESS
  pillar1_q24_saturation_zero_denormal PASS q24_bounds=65/65 tube_bounds=17/17 omdp_hdr=1
  pillar2_grace_x925_rt_isolation PASS xruns_cfs=2825 xruns_iso=2 reduction_pct=99.93 p99_us=14_vs_9667
  pillar3_execpure_plugin_security PASS gate=10/10 plug_bytes=2464 ipc_p50_us=4 ipc_p99_us=5 rt_mult=93.3x
  pillar4_7way_parity_and_lean4 PASS parity=7/7 lean4=49/49(10_NC) nc_runtime=16/16 capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x85a30fd8fff3358f root_digest=0x4381e5c5a7bc0fca
OMSC01_OMEGA_DSP_EXECPURE_AUDIO_WITNESS: PASS
```

- **Capsule (`paper/omega_dsp_execpure_audio.omp`, `672 B`):**
  - `omh08_x0`: `0x85a30fd8fff3358f`
  - `root_digest`: `0x4381e5c5a7bc0fca`
  - `SHA-256`: `6e6a311d77d1b0f1a9f092c7987ae435128e6b5c0076aed705e204ce6a93fdca`
  - `CAPS` stdin protocol bit-exact parity: `PASS`
  - `VERI` stdin protocol verification: `VERI_PASS omh08_x0=0x85a30fd8fff3358f`
  - Runtime negative controls: `16/16` PASS; Capsule guards: `6/6` PASS (`ERR_TAMPER=61`, `ERR_STAGE_ORDER=62`, `ERR_NO_NEG_CTRL=63`, `ERR_LEAN_HYGIENE=64`, `ERR_CHAIN_BREAK=65`, `ERR_UNSEALED_PUB=66`).

## 4. Typesetting, Metadata & Voice Checks

- `tectonic -X compile paper/omega_dsp_execpure_audio.tex`: `rc=0`, `OVERFULL_HBOX=0`, emitted `paper/omega_dsp_execpure_audio.pdf` (`101,774 B`).
- `jq . paper/omega_dsp_execpure_audio.zenodo.json`: `JQ_VALID=PASS`.
- Solo-author first-person singular audit across `.tex`, `.zenodo.json`, `.cff`: `PLURAL_PRONOUN_COUNT=0` (`0` matches in all 3 files).
- Source evidence verified in `/Users/drakestapleton/workspace/omega-dsp`:
  - `README.md`
  - `docs/evidence/RECEIPT.md`
  - `docs/evidence/results.json`
  - `om/dsp_core.om`
  - `om/dsp_gate.om`
  - `om/plugins/plug_tube_crush.om`
  - `om/plugins/plug_evil_fs.om`
  - `om/plugins/plug_evil_oob.om`
