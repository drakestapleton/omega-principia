---
audit_metadata:
  paper_id: paper497_omega_synapse_1pflop_sm121
  stem: omega_synapse_1pflop_sm121
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  claims_gpu: true
  gpu_scope_labels:
    - FULL_WORKLOAD_GPU_PASS
    - MICROKERNEL_SASS_PASS
  gpu_workload_kind: gemm
  gpu_gemm_shape: 4096x4096x4096
  gpu_payload_bytes: 262144
  gpu_xid_delta: 0
  gpu_nvidia_mods: 0
  xid_delta: 0
  dmesg_faults: 0
  lean_file: proofs/OmegaSynapseSM121Law.lean
  lean_version: "4.36.0"
  lean_theorems: 33
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_17_rows_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_zero_user_rows_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_cross_slot_leak_broken_model
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_acausal_self_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_r126_reserved_reg_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_rd17_unaligned_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_l2_overflow_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_k64_misaligned_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_insn_field_overlap_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_mtp4_missing_rollback_drifts
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #497 — `omega_synapse_1pflop_sm121`

- **Title:** Zero-CUDA, Zero-Assembly 1-PFLOP SM121 GPU Compiler & 35B Sovereign AI Engine: Omega Synapse, Omega Helix, and Qwen 3.6 35B-A3B on NVIDIA DGX Spark GB10
- **Hardware Scope & Telemetry:**
  - `FULL_WORKLOAD_GPU_PASS` (Pure-`OM-2` VFIO, `NVIDIA_MODS=0`, `XID_DELTA=0`, `DMESG_FAULTS=0`, `32 GiB` persistent VFIO arena `omega-vfio-elastic-32g`):
    - Synapse peak `OMMA.SF.SP.168128` (`workload_kind=gemm`, `gemm_shape=4096x4096x4096`, `payload_bytes=262144`): **`1,000.32 TFLOP/s` (`1.0003 PFLOP/s`)**; zero-assembly `synapse_live` (`zero_asm=1`, `nvdisasm -b SM121 bad=0`): `gemm_1p_burst` `931.15 TFLOP/s`, `gemm_1p_unroll4` `922.82 TFLOP/s`, `gemm_1p_dram` `883.28 TFLOP/s` (`checked=1,552`, `bad=0`, `XID_DELTA=0`).
    - `synapse_mega_live` Elastic 16-Row Megakernel (`77` SM121 insns, `320`-byte 5-cache-line mailbox, `fault=0x00000000`, `XID_DELTA=0`): `solo16=168.9 µs`, `split12_4=163.4 µs`, `snapback16=160.7 µs`, M3 `+1000.0` droid KV poison `0/96` diff on interactive rows `0..11`; `1.75 bpw` Ternary -> `OMMA.SF.16864` (`19.2 µs`, `fault=0x00000000`).
    - `OMZ-VQ05-S64` (`0.625 bpw` physical in DRAM, `25.6x` vs BF16, `workload_kind=gemm`, `gemm_shape=16x17408x5120`, `payload_bytes=6963200`, `XID_DELTA=0`, `fault=0x00000000`): `2,171 GB/s` BF16-eq (`34.73 TFLOP/s`, `82.13 µs`, `7.95x` LPDDR5X bus) and `2,079 GB/s` BF16-eq on `16x5120x5120` (`25.22 µs`); real `Ternary-Bonsai-2.5-27B` `512x5120` slice (`206,848`-byte compressed payload, `0.631 bpw`, `cos_sim=0.654`) `8,192/8,192` bit-exact (`bad=0`).
  - `MICROKERNEL_SASS_PASS` (Pure-`OM-2` VFIO, `NVIDIA_MODS=0`, `XID_DELTA=0`):
    - Unmodified `nvcc 13.0 -cubin -arch=sm_121` (`affine_transform_sm121`) via pure-`OM-2` `libcuda.so.1` (`143` symbols) + `synapse_cudahost` (`workload_kind=unmodified_cuda_driver_cubin`, `elements=65536`, `payload_bytes=524288`, `XID_DELTA=0`): `65,536/65,536` bit-exact FP32 (`bad=0`, `rc=0`) + `3/3` negative controls refuted (`bad_cubin=209`, `bad_func=500`, `--mock` `bad=65,536`). Honest boundary: CUDA Runtime Zstd fatbin loading, `cublasSgemm`, and static `__shared__` multi-kernel `.cubin` launches remain pending QMD/fatbin wiring.
    - Omega Helix `v1.1.0` sparse NVFP4 in-register microkernel SASS (`6144x4096x16384`, 50 iters, `XID_DELTA=0`, `DMESG_FAULTS=0`): **`941.17 TFLOP/s`** (`94.12%` of 1.0 PFLOP peak) and `784.54 TFLOP/s` (`4096x4096x8192`, `bad=0/1,552`).
  - `FULL_WORKLOAD_GPU_PASS` (Zero-CUDA userspace static ELFs over raw `/dev/nvidia*` `ioctl` + open `nvidia`/`nvidia-uvm` `580.173.02` kernel modules + signed GSP firmware; `XID_DELTA=0`, `nvrm_errors_delta=0`):
    - Omega Helix `v0.2.0`: `15.83M` BF16 training at **`260,243.3 tok/s`** (`62.96 ms/step`, `99.19%` of `torch.compile`, `1.923x` PyTorch Eager, `1,581,312`-byte static ELF vs `5,325,112,578`-byte PyTorch) + `459.09 TFLOP/s` dense NVFP4 (`4096x4096x8192`).
    - Qwen 3.6 35B-A3B (`q36-serve`, `938 KiB` static ELF, `128K` context, Full-W4 + Live Arboris + native `MTP4` GDN rollback): **`67.47 tok/s`** HTTP prose (`75.99 tok/s` `MTP4`, `147.14 tok/s` batch-4, `241.47 tok/s` batch-8), Cold Ready `57.32 s` (`6.43x` vLLM / `5.55x` SGLang), Warm Ready `22.04 s` (`16.68x` vLLM / `13.91x` SGLang), 5.4K Cold TTFT `3.55 s` (`5.06x` vLLM / `5.51x` SGLang), `0` NVRM errors; Full-Chip APU `apu-fullchip` (`488 KiB` ELF, `20` CPU + `48` SM121): `4.478 T ops/s` (`BIT_EXACT=PASS`).
- **Lean 4.36.0 Verification (`proofs/OmegaSynapseSM121Law.lean`, Spark `-DwarningAsError=true`):**
  - `33/33` theorems verified, `10/10` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` only (zero Mathlib, zero Wolfram).
- **Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram):**
  - `omega-inspector scan src/omsci_omega_synapse_1pflop_sm121.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":44,"edges":71,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector scan src/omsci_omega_synapse_1pflop_sm121_publish.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector verify-capsule --json paper/omega_synapse_1pflop_sm121.omp`:
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x38a7c1154f27f99f","root_digest":"0x163c5b03a4561333"}
    ```
  - 1-bit tamper check (`byte[64] ^= 1`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x38a7c1154f27f99f","root_digest":"0x163c5b03a4561333"}
    ```
    - Publisher 1-bit tamper refusal: `PUB_TAMPER_RC=61`, `0` bytes emitted.
- **3-Node Bit-Exact 672-Byte `.omp` Parity (`paper/omega_synapse_1pflop_sm121.omp`):**
  - `omh08_x0`: `0x38a7c1154f27f99f`
  - `root_digest`: `0x163c5b03a4561333`
  - Apple Silicon MacBook (`a64macos`): `0fc5a9c030dcc94484839834a8041fefe31f19d55d03a42340393bd32b08af0b`
  - DGX Spark (`Linux aarch64`): `0fc5a9c030dcc94484839834a8041fefe31f19d55d03a42340393bd32b08af0b`
  - Raspberry Pi 5 `hub` (`Linux aarch64`): `0fc5a9c030dcc94484839834a8041fefe31f19d55d03a42340393bd32b08af0b`
  - Runtime checks: `16/16` runtime negative controls PASS, `6/6` capsule guards PASS (`ERR_TAMPER=61`, `ERR_STAGE_ORDER=62`, `ERR_NO_NEG_CTRL=63`, `ERR_LEAN_HYGIENE=64`, `ERR_CHAIN_BREAK=65`, `ERR_UNSEALED_PUB=66`).
- **Typesetting, Metadata & Voice:**
  - `tectonic paper/omega_synapse_1pflop_sm121.tex`: `OVERFULL_HBOX=0`, PDF `104,117` bytes.
  - `ZENODO_JSON_VALID=1`, `PLURAL_TEX=0`, `PLURAL_ZEN=0`, `PLURAL_CFF=0`.
