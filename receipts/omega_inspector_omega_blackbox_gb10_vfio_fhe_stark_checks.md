---
audit_metadata:
  paper_id: paper513_omega_blackbox_gb10_vfio_fhe_stark
  stem: omega_blackbox_gb10_vfio_fhe_stark
  zenodo_doi: "10.5281/zenodo.24963118"
  zenodo_url: "https://zenodo.org/records/24963118"
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  workload_kind: full_workload
  payload_bytes: 2949120
  xid_delta: 0
  nvidia_mods: 0
  lean_file: proofs/OmegaBlackboxGB10VfioLaw.lean
  lean_version: "4.36.0"
  lean_theorems: 23
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_1_n2048_depth2_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2_log2q_110_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_3_base_field_stark_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_4_johnson_below_100_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_5_bfv_noise_overflow_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_6_goldilocks_alias_bug_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_7_microkernel_512b_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_8_xid_nonzero_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & `OMSC01` Audit Receipt — Paper #513 (`omega_blackbox_gb10_vfio_fhe_stark`)

- **Date (UTC):** `2026-12-08`
- **Live Zenodo Record:** `https://zenodo.org/records/24963118` (`10.5281/zenodo.24963118`, Concept `10.5281/zenodo.24963117`)
- **Oracle:** Pure Seeded `OM-2` `omega-inspector` + Lean 4.36.0 (`-DwarningAsError=true`) + `nvdisasm -b SM121` (zero Wolfram)
- **Live GPU Scope:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=full_workload`, `payload_bytes=2949120`, `XID_DELTA=0`, `fault_st=0x00000000`, `NVIDIA_MODS=0`, `PID_PRE=PID_POST=218256`, `POST_TEST_VEC_RC=0`
- **Live `q36-serve` Proxy Scope:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=inference`, `payload_bytes=4096`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=PID_POST=70751`, `POST_TEST_VEC_RC=0`

## 1. Static `.om` Hazard Scan (`omega-inspector scan --strict --json`)

- `src/omsci_omega_blackbox_gb10_vfio_fhe_stark.om`:
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":47,"edges":90,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":8,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`
- `src/omsci_omega_blackbox_gb10_vfio_fhe_stark_publish.om`:
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":21,"edges":33,"max_regs":7,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":7,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`
- Companion GPU engine `omega-blackbox/om/omega_blackbox_gb10.om`:
  `{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":205,"edges":534,"max_regs":15,"reg_warn":8,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":13,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}`

## 2. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Verification

- **Apple Silicon MacBook (`a64macos`):** `87a4ed1a2659a0c15b75ea73f1406e414411023bb635fe0085fbdb38343d0cfe` (`verify-capsule`: `rc=0 PASS`, `omh08_x0=0x13263e830eba4bb8`, `root_digest=0x8a4d9ce5a1cb375b`)
- **DGX Spark Grace (`aarch64`):** `87a4ed1a2659a0c15b75ea73f1406e414411023bb635fe0085fbdb38343d0cfe` (`verify-capsule`: `rc=0 PASS`)
- **Raspberry Pi 5 `hub` (`aarch64`):** `87a4ed1a2659a0c15b75ea73f1406e414411023bb635fe0085fbdb38343d0cfe` (`verify-capsule`: `rc=0 PASS`)
- **1-Bit Tamper Negative Control:** `verify-capsule` returns `rc=61 FAIL`; fail-closed publisher refuses with `rc=62` and `0` bytes emitted.

## 3. Formal Lean 4.36.0 Verification (`proofs/OmegaBlackboxGB10VfioLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/OmegaBlackboxGB10VfioLaw.lean` (`rc=0`, `0` warnings)
- **Summary:** `23/23` theorems, `8/8` broken-model negative controls `neg_ctrl_*` refuted (`broken_model_controls: 8/8`, `REFUTED_AS_EXPECTED`), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.
