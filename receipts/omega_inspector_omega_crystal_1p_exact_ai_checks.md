---
audit_metadata:
  paper_id: paper498_omega_crystal_1p_exact_ai
  stem: omega_crystal_1p_exact_ai
  hardware_scope: FULL_WORKLOAD_GPU_PASS (workload_kind=gemm, gemm_shape=4096x128x128, payload_bytes=2097152)
  claims_gpu: true
  gpu_scope_labels:
    - MICROKERNEL_SASS_PASS
    - FULL_WORKLOAD_GPU_PASS (workload_kind=gemm, gemm_shape=4096x128x128, payload_bytes=2097152)
  xid_delta: 0
  dmesg_faults: 0
  lean_file: proofs/OmegaCrystal1PLaw.lean
  lean_version: "4.32.2 (local macOS); 4.36.0 (Spark queued)"
  lean_theorems: 44
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_abelian_rotor_fails_swap
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_om4_neg_zero_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_dense_quad_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_same_phase_blind_spot
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_tiny_model_memory_bound
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_k64_misaligned
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_lossy_feistel_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_mdl_bloat_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_unconditional_accept_regresses
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_acausal_lag_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_uncertified_flip_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_trace_tamper_breaks_chain
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #498 — `omega_crystal_1p_exact_ai`

- **Title:** Omega Crystal 1P: Driverless 1-PFLOP 2:4-Sparse Blackwell GB10 Exact-Integer AI, `OM4` Orthogonal Dyck-4 Rotors, Dual-Phase Bundled MR-MoE, and Lean 4 Proofs
- **Hardware Scope & Telemetry:**
  - `MICROKERNEL_SASS_PASS`: Live GB10 VFIO `omega_crystal_1p_gb10` (`64` BAR0 ticks `4.463 us` min / `5.247 us` p50 / `8.158 us` p99, `fault_st=0x0`) and `ollm-gb10 nvfp4sp 6144x4096x16384` (`794.76 TFLOPS`, `bad=0/1,552`).
  - `FULL_WORKLOAD_GPU_PASS (workload_kind=gemm, gemm_shape=4096x128x128, payload_bytes=2097152)`: Live GB10 VFIO (`0` `nvidia*` modules, `/dev/vfio/20`, `XID_DELTA=0`, `DMESG_FAULTS=0`): DRAM-backed `LDG.E.128`-in-K-loop `gtrain4sp_live` (`886.51 TFLOPS` warm, `bad=0/1,552`), `gtrain4sp_train` (`10,515` launches, `355,951` ctx/s, unseen `.om` `1.938`), `gtrain35b_mrmoe` (`16,109` launches, `32/32` experts), `gtrain_bundle_moe` G12 (`12/12` gens, `384` Dual-Phase experts, `332,323` launches in `164.673 s` at `69.64 W` mean / `80 W` peak, unseen `.om` `1.094` / `66.62%`, unseen Waldo `1.342` / `58.07%`), and `ollm-gb10-vfio` (`1.32M` `10k` steps `2.537 nats`, `15.83M` `1k` steps `1.911 nats`).
  - `PROJECTED (unexecuted)`: `35.17B` (`1.10B` active, `9.89 GiB` 2:4-sparse NVFP4) 32-expert MR-MoE scaling target (explicitly labeled analytical projection, not executed on silicon).
- **Lean 4 Verification (`proofs/OmegaCrystal1PLaw.lean`, `-DwarningAsError=true`):**
  - Local macOS Lean `4.32.2`: `44/44` theorems verified, `12/12` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (17/44 `[]`, zero axioms). Spark Lean `4.36.0` batch verification queued for coordinator.
- **Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram):**
  - `omega-inspector scan src/omsci_omega_crystal_1p_exact_ai.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":41,"edges":78,"max_regs":25,"reg_warn":4,"reg_over":0,"spill_regs":2,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":6,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector scan src/omsci_omega_crystal_1p_exact_ai_publish.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector verify-capsule --json paper/omega_crystal_1p_exact_ai.omp`:
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x1aa3210d9e25f45c","root_digest":"0x59d016be40372cc1"}
    ```
  - 1-bit tamper check (`byte[64] ^= 1`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x1aa3210d9e25f45c","root_digest":"0x59d016be40372cc1"}
    ```
    - Publisher tamper refusal: `PUB_TAMPER_RC=61`, `0` bytes emitted.
- **672-Byte `OMSC01` Capsule (`paper/omega_crystal_1p_exact_ai.omp`):**
  - `omh08_x0`: `0x1aa3210d9e25f45c`
  - `root_digest`: `0x59d016be40372cc1`
  - Apple Silicon MacBook (`a64macos`) SHA-256: `881b8787cb0b46a1d020a4bab82eb7527b1dd7a3c5c420b94e80647ca7779f6a`
  - Runtime checks: `16/16` runtime negative controls PASS, `6/6` capsule guards PASS (`ERR_TAMPER=61`, `ERR_STAGE_ORDER=62`, `ERR_NO_NEG_CTRL=63`, `ERR_LEAN_HYGIENE=64`, `ERR_CHAIN_BREAK=65`, `ERR_UNSEALED_PUB=66`).
  - Spark + Pi 5 3-node `.omp` parity: queued for coordinator batch.
- **Typesetting, Metadata & Voice:**
  - `tectonic paper/omega_crystal_1p_exact_ai.tex`: `OVERFULL_HBOX=0`, PDF `97,423 B`.
  - `ZENODO_JSON_VALID=1`, `PLURAL_TEX=0`, `PLURAL_ZEN=0`.
