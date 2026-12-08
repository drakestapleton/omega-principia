---
audit_metadata:
  paper_id: paper502_omega_resir_universal_silicon
  stem: omega_resir_universal_silicon
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaResirSiliconLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 49
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_noninvertible_and_round
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wrong_reverse_order
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_pe_mutant_weight_breaks_parity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_unclamped_cbf_violates_ceiling
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_cwe190_zero_or_overflow_budget_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_oressd01_exceeds_4kb_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_underreported_smem_lie_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_resident_loop_dram_swap_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_aegis_overlapping_regions_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_omcaps_1byte_tamper_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_omcaps_section_tamper_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_omcaps_duplicate_tag_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_offline_gpu_not_physical_silicon
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #502 — `omega_resir_universal_silicon`

- **Title:** Omega Resir & Omega-Turbo: Universal Silicon Compilation, <4 KB Compile-on-Arrival Seeds, Zero-Weight-RAM JIT, and 64-Bit Integer Watt-CBF Governors in Pure Seeded Omega
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author, `PLURAL_PRONOUNS=0`)
- **Date:** `2026-12-07` (`7 December 2026`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` (physical CPU execution verified on DGX Spark Grace Cortex-X925, Apple Silicon MacBook Air M2, and Raspberry Pi 5 Broadcom Cortex-A76; `x86_64` and `RV64GC` are `EMULATED`; all 4-vendor GPU payloads `SM121`, `AMDGPU_HSACO`, `KFD_AQL_PACKET`, `XE3_BATCH`, `SPIRV_VK` are strictly `EMITTED_AND_VALIDATED_OFFLINE` with `gpu_silicon=NOT_RUN`; zero C, zero `gcc`, zero `libc`, zero Python, zero CUDA/ROCm/oneAPI, zero Wolfram).

## 1. Lean 4.32.2 Verification (`proofs/OmegaResirSiliconLaw.lean`)

Command: `lean -DwarningAsError=true proofs/OmegaResirSiliconLaw.lean` -> **exit `0`**

```text
'OmegaResirSilicon.feistel_n_steps_exact_conservation' depends on axioms: [propext, Quot.sound]
'OmegaResirSilicon.pe_baked_dot_exact' depends on axioms: [propext, Quot.sound]
'OmegaResirSilicon.memo_lookup_exact' depends on axioms: [propext]
'OmegaResirSilicon.watt_cbf_zero_violations_all_ticks' depends on axioms: [propext, Quot.sound]
'OmegaResirSilicon.oressd_valid_strictly_under_4kb' does not depend on any axioms
'OmegaResirSilicon.aegis_disjoint_no_shared_addr' depends on axioms: [propext, Quot.sound]
'OmegaResirSilicon.verifyOmcapsV2_binds_all_sections' depends on axioms: [propext]
'OmegaResirSilicon.omsp01_alarm_forces_rollback' does not depend on any axioms
'OmegaResirSilicon.honest_scope_separates_physical_from_offline' depends on axioms: [propext]
```

- **Theorems:** `49/49` verified
- **Broken-model negative controls (`broken_model_controls`):** `13/13` broken-model `neg_ctrl_*` refuted (`REFUTED_AS_EXPECTED`)
- **`sorry` count:** `sorry_count: 0`
- **`native_decide` count:** `native_decide_count: 0`
- **`#print axioms`:** `[propext, Quot.sound]` (standard core axioms only)

## 2. `omega-inspector scan --strict --json` (Verbatim)

### Witness (`src/omsci_omega_resir_universal_silicon.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":50,"edges":82,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Publisher (`src/omsci_omega_resir_universal_silicon_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":21,"edges":33,"max_regs":7,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## 3. Witness Execution, Capsule Verification & Tamper Refusal (Verbatim)

### Witness Run (`build/omsci_omega_resir_universal_silicon < /dev/null`)
```text
OMSC01_OMEGA_RESIR_UNIVERSAL_SILICON_WITNESS
  pillar1_feistel_and_pe_jit PASS rev_10000_err_bits=0 pe_zero_ram_exact=1 mutant_quarantined=1 ores02_hash=11707745888376377915
  pillar2_watt_cbf_governor PASS budget_mw=65000 ticks=10000 viols=0 min_cap=19500 clamps=6338 work=5653530 fault_viols>0
  pillar3_oressd01_aegis_omcaps PASS seed_headroom=1782_1923B omcaps_v2_hdr=88B toc_end=592B zero_swap_aegis_guards=4/4
  pillar4_honest_scope_lean4 PASS lean4=49/49(13_NC) nc_runtime=16/16 gpu_silicon=NOT_RUN capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0xa4ebc0ee17f99cab root_digest=0x3deee72090ca7fbd
OMSC01_OMEGA_RESIR_UNIVERSAL_SILICON_WITNESS: PASS
```

### `omega-inspector verify-capsule --json` (Clean vs 1-Bit Tamper at Byte 64)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xa4ebc0ee17f99cab","root_digest":"0x3deee72090ca7fbd"}
```
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xa4ebc0ee17f99cab","root_digest":"0x3deee72090ca7fbd"}
```

### Witness `VERI` & Publisher `TEX1` Tamper Refusal
- Clean `VERI`: `VERI_PASS omh08_x0=0xa4ebc0ee17f99cab` (`rc=0`)
- 1-bit tamper `VERI`: `VERI_FAIL rc=61` (`rc=61`)
- 1-bit tamper publisher `TEX1`: `PUB_RC=61`, `BYTES=0` (fail-closed zero output)

## 4. Typesetting, Metadata & Artifact SHA-256 Checksums

- `tectonic paper/omega_resir_universal_silicon.tex`: `OVERFULL_HBOX=0`, emitted `paper/omega_resir_universal_silicon.pdf` (`102.47 KiB`)
- `jq . paper/omega_resir_universal_silicon.zenodo.json`: `PASS`
- Solo-author plural-pronoun check (`we`/`our`/`us`/`ourselves`): `0` matches across `.tex`, `.zenodo.json`, `.cff`

```text
cd68ee9df7dcf12f93cf0e041b16328521cb519acdf9e2040daf2553d28a3898  paper/omega_resir_universal_silicon.omp
badcfbc260bd1acf4a4d13b788f92204a70c9c5b554953f327afe7737da8bbd1  paper/omega_resir_universal_silicon.tex
851848143ff2bc2beb5172de355f6c9a86838ed94a8100203167d2742ca6cbf5  paper/omega_resir_universal_silicon.pdf
836fceec1d30336c027cd08bb1d6cd719eabbeab0304c4a02b5c62cfb8aaa7d3  paper/omega_resir_universal_silicon.zenodo.json
6072762647c102548c9e3e526489bab87aef6f144e8e580923a9ac783fc9b049  paper/omega_resir_universal_silicon.cff
d815ed3bcd07e2653cb965319eff394b8b64307c3c84bb14aaf99ffda0e774b6  proofs/OmegaResirSiliconLaw.lean
a94f276c109d2481cb7f20ef53ea51c3321da21d23841a93bb89a1b504be76da  src/omsci_omega_resir_universal_silicon.om
34fd066d4cb3777824e57c7d55606aaa985b72a0e58e44cf5351236811d72afb  src/omsci_omega_resir_universal_silicon_publish.om
```
