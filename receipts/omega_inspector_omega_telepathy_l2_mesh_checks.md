---
audit_metadata:
  paper_id: paper500_omega_telepathy_l2_mesh
  stem: omega_telepathy_l2_mesh
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaTelepathyMeshLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 50
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_overprivileged_mask_breaks_isolation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_forged_cap_tag_rejected_by_dispatch
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_buggy_dispatch_without_mac_admits_forgery
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_buggy_cas_regresses_cost
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_buggy_cas_admits_unverified
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_uninverted_vmask_prefers_weaker_verifier
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_overlapping_raddr_shift_collides
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_ask_offer_key_distinct_from_basis_key
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_truncated_frame_below_110_cannot_fit_eth_and_payload
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_out_of_range_slot_aliases_slot_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #500 — `omega_telepathy_l2_mesh`

- **Title:** Omega Telepathy: A 96-Byte Zero-Header Layer-2 (`0x88B5`) Shared-Memory Fabric with 128-Bit Goldilocks Poseidon2 Capability MACs, Monotonic Lattice CAS, and Lean 4 Isolation Proofs
- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_TEX=0`, `PLURAL_ZEN=0`, `PLURAL_CFF=0`)
- **Date:** `2026-12-07`
- **Hardware Scope:** `CPU_HOST_VERIFIED` (physical 3-node Ethernet fabric across NVIDIA DGX Spark Grace Cortex-X925 `enP7s7`, Raspberry Pi 5 Cortex-A76 `eth0`, and Apple Silicon MacBook `en6` `AX88179B` GbE; zero GPU claims, zero C/GCC/`libc`, zero Linux RDMA, zero TCP/JSON, zero Python, zero Wolfram).
- **Honest `NOT_RUN` Boundary:** Bare-metal Aienux `SPARK.EFI` Realtek 8127 MMIO ring soak, hardware ConnectX-7 RoCEv2 NIC-bypass soak, 2017 Retina iMac `BCM43602` (`BOOTX64.EFI`) `5,745 MHz` air run, and over-the-air `K=8, R=4` RF RLNC completion remain `NOT_RUN`.

## 1. Verbatim `omega-inspector scan --strict --json` Outputs

### `src/omsci_omega_telepathy_l2_mesh.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":63,"edges":127,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### `src/omsci_omega_telepathy_l2_mesh_publish.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":22,"edges":34,"max_regs":7,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

## 2. Verbatim Witness Execution & `omega-inspector verify-capsule` Outputs

### Witness Self-Test (`a64macos`, compiled via `omc` stdin->stdout)
```text
OMSC01_OMEGA_TELEPATHY_L2_MESH_WITNESS
  pillar1_raddr_and_poseidon2_mac PASS raddr=0x000000100096c800 cap_tag0=0xa7b70302509be275 frame=110B(14+96)
  pillar2_rkey_lattice_cas_nvfp4 PASS rkey_iso=1 cas_monotone=1 atomg_semilattice=1 nvfp4_graft=1
  pillar3_three_node_wire_soak PASS ops=108000 frames=216000 neg_ctrls=72000/72000 rtt_us=436..528 drops=0
  pillar4_lean4_and_controls PASS lean4=50/50(10_NC) nc_runtime=16/16 capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x1d3225225097b34c root_digest=0xce3fd4970cb37c04
OMSC01_OMEGA_TELEPATHY_L2_MESH_WITNESS: PASS
VERI_PASS omh08_x0=0x1d3225225097b34c
```

### `omega-inspector verify-capsule --json paper/omega_telepathy_l2_mesh.omp` (`rc=0`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x1d3225225097b34c","root_digest":"0xce3fd4970cb37c04"}
```

### 1-Bit Tamper Control (Byte 64 `^= 1`)
- `omega-inspector verify-capsule --json`:
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x1d3225225097b34c","root_digest":"0xce3fd4970cb37c04"}
```
- Fail-closed publisher (`build/omsci_omega_telepathy_l2_mesh_publish` with `TEX1` + tampered capsule): `PUB_TAMPER_RC=61`, `PUB_TAMPER_BYTES=0`.

## 3. Standalone Zero-Mathlib Lean 4 Verification (`proofs/OmegaTelepathyMeshLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/OmegaTelepathyMeshLaw.lean` (`Lean 4.32.2`, `exit 0`)
- **Counts:** `50/50` theorems proved, `10/10` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`
- **Axioms:** `#print axioms: [propext, Classical.choice, Quot.sound]` (all 50 theorems audited via `#print axioms`)

## 4. Typesetting, JSON & Artifact SHA-256 Digests

- `tectonic paper/omega_telepathy_l2_mesh.tex`: `exit 0`, `OVERFULL_HBOX=0`
- `jq . paper/omega_telepathy_l2_mesh.zenodo.json`: `exit 0` (`JQ_VALID=PASS`)
- Solo-author pronoun audit: `PLURAL_TEX=0`, `PLURAL_ZEN=0`, `PLURAL_CFF=0`
- Artifact SHA-256 digests:
  - `paper/omega_telepathy_l2_mesh.omp`: `409a4d888951b27142f8bea54a02d3d023e8a56ded1b4c4a308b1e290b8a56b7` (`672` bytes)
  - `paper/omega_telepathy_l2_mesh.tex`: `b9327142d38b4550185bbe83696da73eb89e7d009d1a02a617ebd35dcf69f44c`
  - `paper/omega_telepathy_l2_mesh.pdf`: `0d51f23361e2d3d84f94b40be2f6f4910c037242430acecfec50a8f204255f03`
  - `paper/omega_telepathy_l2_mesh.zenodo.json`: `8aace7c80e26f337b55cf3e6b8ccdc07817e1b45231d19f22289b857f77a913a`
  - `paper/omega_telepathy_l2_mesh.cff`: `53e4db8009d9be3bf12aa44351280d733c29b21599dcb0b21961ac84056b9a08`
  - `proofs/OmegaTelepathyMeshLaw.lean`: `542f44bf7aeebca549225190352a56f01ad6372c24acc4ff28089696bf232581`
  - `src/omsci_omega_telepathy_l2_mesh.om`: `92441f78910e0c5beb017b70caebafeb0e3bd42d23df6957f7e2158bbcf7658f`
  - `src/omsci_omega_telepathy_l2_mesh_publish.om`: `38210e501124cd37f1ed631e164afbb277b268dcea5a28ec0565a757d8b5d598`
