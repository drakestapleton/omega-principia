---
audit_metadata:
  paper_id: paper512_omega_crystal_1p_v2_35b_live
  stem: omega_crystal_1p_v2_35b_live
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  claims_gpu: true
  gpu_scope_labels:
    - FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  payload_bytes: 1728
  layers: 32
  model: "Omega Crystal 1P v2 35.17B-scale 32L x Top-2 MR-MoE"
  xid_delta: 0
  dmesg_faults: 0
  lean_file: proofs/OmegaCrystal35BL2LiveLaw.lean
  lean_version: "4.32.2 (local macOS); Spark batch queued"
  lean_theorems: 36
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_zero_overhead_no_ramp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_sub14x_speedup_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_ktiles16_below_100tflops
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_below_paper498_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_csz100_misaligned_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_top1_under_coverage
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_missing_sentinels_under_audits
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_sub11x_forward_step_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_zero_a_nonzero_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_nonlinear_2x_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_legacy_st71_fault_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_bad_lane_nonzero_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #512 — `omega_crystal_1p_v2_35b_live`

- **Title:** Omega Crystal 1P v2: Live 48-SM Blackwell GB10 L2-Resident Persistent K-Loop Roofline (898.29 TFLOPS, 14.92x Ramp) and 35.17B-Scale Active-Expert MR-MoE Execution (746.27 TFLOPS, Zero-CUDA VFIO)
- **Continues:** Paper #498 (`10.5281/zenodo.24962054`) — closes `PROJECTED (unexecuted)` 35.17B MR-MoE and small-model L2-roofline caveats on live 48-SM Blackwell GB10 silicon.
- **Hardware Scope & Telemetry (`FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`):**
  - Clean VFIO v6 Session: `PID_PRE=218256 == PID_POST=218256`, `PRE_TEST_VEC_RC=0`, `POST_TEST_VEC_RC=0`, `NVIDIA_MODS=0` (`/dev/vfio/20`, `vfio-pci`, zero `nvidia.ko`), `XID_DELTA=0`, `DMESG_FAULTS=0`.
  - SASS Kernel: `1,728 B` (`108` SM121 insns, `LDG.E.128`-in-K-loop `OMMA.SF.SP.168128` 2:4-sparse NVFP4).
  - 3/3 Hardware Negative Controls PASS: `csz=100` refused `rc=22`, `A=0` exact `0.0` (`bad=0/1,552`), `1x/2x` linearity `128.0`/`256.0` (`bad=0/1,552`).
  - L2-Resident Persistent K-Loop Roofline Ramp (`14.92x` speedup, `bad=0` across all 6 points): `ktiles=16` `60.20 TFLOPS` (`535 us`), `ktiles=64` `209.85 TFLOPS` (`614 us`), `ktiles=256` `505.29 TFLOPS` (`510 us`), `ktiles=1024` `762.98 TFLOPS` (`1,351 us`), `ktiles=4096` `876.15 TFLOPS` (`4,706 us`), `ktiles=8192` **`898.29 TFLOPS`** (`4,590 us`, `89.83%` of 1-PFLOP peak, `+11.78 TFLOPS` above Paper #498's `886.51 TFLOPS`).
  - Live 35.17B-Scale Looped `32L x Top-2` Active-Expert MR-MoE Execution: `64` live 48-SM passes (`ktiles=1024`/pass), `3,298,534,883,328` FLOPs (`3.2985 TFLOPs`, `11.72x` single `1.10B`-active `B=128` forward step's `281.32 GFLOPs`) in `4,420 us` -> **`746.27 TFLOPS` sustained**, `99,328 / 99,328` audited lanes exact (`bad=0`) across alternating `B=1.0` (`65536.0`) and `B=2.0` (`131072.0`) tiles.
  - Same-Day Live Synapse Elastic-16 Megakernel Modes: `solo16` (`708,326 ns`), `split12_4` (`233,058 ns`), `snapback16` (`158,641 ns`), all `fault=0x00000000` (legacy `k_mega16_t175` step 4 `st=71` excluded from clean v6 run).
  - **Honest Scope:** Verifies live synthetic-weight active-expert compute execution of the full `32`-layer x Top-2 `35.17B`-scale topology; end-to-end multi-trillion-token semantic pretraining of `35.17B` weights remains `NOT_RUN` due to training-time horizon.
- **Lean 4 Verification (`proofs/OmegaCrystal35BL2LiveLaw.lean`, `-DwarningAsError=true`):**
  - Local macOS Lean `4.32.2`: `36/36` theorems verified, `12/12` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (`30/36` zero axioms).
- **Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram):**
  - `omega-inspector scan src/omsci_omega_crystal_1p_v2_35b_live.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":47,"edges":89,"max_regs":9,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":8,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector scan src/omsci_omega_crystal_1p_v2_35b_live_publish.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":21,"edges":33,"max_regs":7,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":7,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector verify-capsule --json paper/omega_crystal_1p_v2_35b_live.omp`:
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xcb79105e48813f20","root_digest":"0x4719dc6a07a9de5c"}
    ```
  - 1-bit tamper check (`byte[64] ^= 1`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xcb79105e48813f20","root_digest":"0x4719dc6a07a9de5c"}
    ```
    - Witness `VERI` tamper refusal: `VERI_TAMPER_RC=61`.
    - Publisher tamper refusal: `PUB_TAMPER_RC=61`, `0` bytes emitted.
- **672-Byte `OMSC01` Capsule (`paper/omega_crystal_1p_v2_35b_live.omp`):**
  - `omh08_x0`: `0xcb79105e48813f20`
  - `root_digest`: `0x4719dc6a07a9de5c`
  - Apple Silicon MacBook (`a64macos`) SHA-256: `a03c520eabaacc7f99c5d626b5bd23595bc573abb0a93490287dc94c9a82588d` (`CAPS` == CLI arg bit-exact)
  - Runtime checks: `16/16` runtime negative controls PASS, `6/6` capsule guards PASS (`ERR_TAMPER=61`, `ERR_STAGE_ORDER=62`, `ERR_NO_NEG_CTRL=63`, `ERR_LEAN_HYGIENE=64`, `ERR_CHAIN_BREAK=65`, `ERR_UNSEALED_PUB=66`).
- **Typesetting, Metadata & Voice:**
  - `tectonic paper/omega_crystal_1p_v2_35b_live.tex`: `OVERFULL_HBOX=0`, PDF `99,614 B`.
  - `ZENODO_JSON_VALID=1` (`related_identifiers`: `10.5281/zenodo.24962054` `continues`), `PLURAL_TEX=0`, `PLURAL_ZEN=0`.
