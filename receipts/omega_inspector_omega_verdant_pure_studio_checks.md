---
audit_metadata:
  paper_id: paper507_omega_verdant_pure_studio
  stem: omega_verdant_pure_studio
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  claims_gpu: true
  workload_scope: FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  gemm_shape: 512x512x512+1024x1024x128
  payload_bytes: 7635968
  XID_DELTA: 0
  lean_file: proofs/OmegaVerdantStudioLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 55
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_unaligned_tile_dims_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_vram_tampered_page_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_aqm_broken_norm_drift_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_vtk_q4k_oob_lane_256
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wasm_truncated_404b_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wattcbf_80w_boundary_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_server_wildcard_bind_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_rwx_0700_admission_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_ulp_injection_breaks_parity
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #507 — `omega_verdant_pure_studio`

- **Title:** Omega Verdant Pure-Omega Studio: Zero-C Seeded OM-2 16x16 Tile PBR, vTensor Quantized Math, Lossless vRAM & Exact AQM, Cross-Target WASM v128 / GB10 SM121 Parity, and Lean 4 Proofs
- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`, AIEN)
- **Date:** 2026-12-07 (`7 December 2026`)
- **Hardware & Audit Scope:**
  - `verdict=FULL_WORKLOAD_GPU_PASS`
  - `workload_scope=FULL_WORKLOAD_GPU_PASS`
  - `workload_kind=gemm`
  - `gemm_shape=512x512x512+1024x1024x128`
  - `payload_bytes=7635968`
  - `XID_DELTA=0`
  - Source receipts archived in `/Users/drakestapleton/workspace/omega-verdant/docs/evidence/` (`M1-MACOS-SPARK-RECEIPT.txt`, `GB10-RECEIPT.txt`, `NG-SIMD-RECEIPT.txt`, `VERIFIER-AUDIT.md`).
  - Zero C, zero GCC, zero Rust runtime dependencies, zero CUDA, zero Python, zero `node_modules`, zero Wolfram.

## 1. Lean 4.32.2 Formal Verification (`proofs/OmegaVerdantStudioLaw.lean`)

Command:
```sh
lean -DwarningAsError=true proofs/OmegaVerdantStudioLaw.lean
```
Result: `exit 0`, `55` public theorems, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: 9/9 refuted` (`neg_ctrl_unaligned_tile_dims_rejected`, `neg_ctrl_vram_tampered_page_rejected`, `neg_ctrl_aqm_broken_norm_drift_rejected`, `neg_ctrl_vtk_q4k_oob_lane_256`, `neg_ctrl_wasm_truncated_404b_rejected`, `neg_ctrl_wattcbf_80w_boundary_rejected`, `neg_ctrl_server_wildcard_bind_rejected`, `neg_ctrl_rwx_0700_admission_rejected`, `neg_ctrl_ulp_injection_breaks_parity`).

## 2. `omega-inspector` Verbatim Static Scan & Capsule Verification

### Witness Engine (`src/omsci_omega_verdant_pure_studio.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":50,"edges":85,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Publisher Engine (`src/omsci_omega_verdant_pure_studio_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":21,"edges":33,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Capsule Verification (`paper/omega_verdant_pure_studio.omp`, 672 bytes)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xeeb124e6ef6c6996","root_digest":"0x5f961f3e2489946d"}
```

### 1-Bit Tamper Negative Control (`byte[64] ^= 1`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xeeb124e6ef6c6996","root_digest":"0x5f961f3e2489946d"}
```
- `omega-inspector verify-capsule`: `rc=61`
- Witness `VERI` protocol: `VERI_FAIL rc=61` (`rc=61`)
- Fail-closed publisher `TEX1`: `rc=61`, `0` bytes emitted

## 3. Witness Run Output (`./build/omsci_omega_verdant_pure_studio < /dev/null`)

```text
OMSC01_OMEGA_VERDANT_PURE_STUDIO_WITNESS
  pillar1_tile_pbr_grace_neon PASS tile=16x16(2048B) studio64=16t/16384B grace20_neon=27.28x_dot/7.31x_pbr
  pillar2_vram_aqm_exact PASS vram_4KiB_modes=0..4_exact aqm_stab_inv=4/4 aqm_cyc8_norm_2x=1
  pillar3_vtk_gb10_sm121 PASS vtk_bounds=5/5 gb10_coded=133.29x gb10_q8_0=176.80x payload=7635968B xid=0
  pillar4_wasm_si2_lean4 PASS wasm_v128=416B_parity studio=127.0.0.1:18770 lean4=55/55(9_NC) nc=16/16
  sealed_capsule PASS bytes=672 omh08_x0=0xeeb124e6ef6c6996 root_digest=0x5f961f3e2489946d
OMSC01_OMEGA_VERDANT_PURE_STUDIO_WITNESS: PASS
```

## 4. Typesetting, JSON, Voice & SHA-256 Digest Ledger

- `tectonic paper/omega_verdant_pure_studio.tex`: PASS, `OVERFULL_HBOX=0` (`paper/omega_verdant_pure_studio.pdf`, 103 KiB).
- `jq . paper/omega_verdant_pure_studio.zenodo.json`: PASS (`JQ_VALID=OK`).
- Solo-author pronoun audit (`we`/`our`/`us`/`ourselves`): `PLURAL_TEX=0`, `PLURAL_ZEN=0`.
- Trademark hygiene (`Omega Verdant` strictly descriptive, zero `™`): `TM_CHECK=0`.

```text
a698b5bf9881c614d66027779f5cb05d965c749aac106fc739c6fbd4055cc835  src/omsci_omega_verdant_pure_studio.om
c94bb5728bcaca913cb3f9c8065890229ec3f1b43af96277177579b7884d5478  src/omsci_omega_verdant_pure_studio_publish.om
124011c618b06db0a7262e0e25705c6fd6dc6b6256407e45e365aeb68f5aa4be  proofs/OmegaVerdantStudioLaw.lean
3795ddfc55b2123e38c816862df82a59ae5a4e0e1ca5b5afb8e173f3bc99cdc6  paper/omega_verdant_pure_studio.omp
802a1cdf53e3d91afe49e616b15c5873ca4ee64efff9e5b4c9edda423ba4864d  paper/omega_verdant_pure_studio.tex
b6089e8577945be3bca600ebaaa9a94e65ddb6a3df2b54a81ba888d43d886bb3  paper/omega_verdant_pure_studio.pdf
aacd7b290cbe726e84018cd85c3f7dde223911924c28b3e5d88011c70e183eff  paper/omega_verdant_pure_studio.zenodo.json
1d1b79f4c765118d2374f69837a0d5c5fcdbb09edcdd4aedfcb0fb0ca2e92110  paper/omega_verdant_pure_studio.cff
```
