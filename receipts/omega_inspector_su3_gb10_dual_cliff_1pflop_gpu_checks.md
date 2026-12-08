---
audit_metadata:
  paper_stem: su3_gb10_dual_cliff_1pflop_gpu
  audit_floor: "2026-11-28"
  scope: FULL_WORKLOAD_GPU_PASS
  workload_scope: FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  payload_bytes: 40501248
  verdict: PASS
  gpu_verdict: PASS
  claims_gpu: true
  xid_delta: 0
  nvidia_mods: 0
  pid_pre: 120229
  pid_post: 120229
  lean_verified: true
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_01_xid_nonzero_fails_audit_gate
    - neg_ctrl_02_nvidia_mods_nonzero_fails_zero_cuda_gate
    - neg_ctrl_03_microkernel_512B_fails_full_workload_gate
    - neg_ctrl_04_pid_drift_fails_persistent_vfio_gate
    - neg_ctrl_05_raw_bf16_single_limb_fails_ozaki3_precision
    - neg_ctrl_06_hmma_mutant_zero_diffs_impossible
    - neg_ctrl_07_nvfp4_nonzero_not_sign_invariant
    - neg_ctrl_08_polar_negative_beff4_violates_uv_floor
    - neg_ctrl_09_physical_beta6_remains_explicitly_open
    - neg_ctrl_10_canyon_and_clay_continuum_remain_open
    - neg_ctrl_01_xid_delta_nonzero_rejected (Companion)
    - neg_ctrl_02_nvidia_mods_nonzero_rejected (Companion)
    - neg_ctrl_03_microkernel_payload_fails_full_workload (Companion)
    - neg_ctrl_04_vfio_pid_drift_rejected (Companion)
    - neg_ctrl_05_raw_bf16_fails_unitarity_gate (Companion)
    - neg_ctrl_06_hmma_mutant_nonzero_diff_forced (Companion)
    - neg_ctrl_07_physical_beta6_strictly_open (Companion)
    - neg_ctrl_08_canyon_and_clay_continuum_remain_open (Companion)
---

# Omega Inspector, Live GB10 Silicon & Lean 4 Audit Receipt: `su3_gb10_dual_cliff_1pflop_gpu` (Mathlib Module #59)

- **Date:** 2026-12-08
- **Live Zenodo DOI:** `10.5281/zenodo.24974107` (Concept `10.5281/zenodo.24974106`, https://zenodo.org/records/24974107, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (6/6 Verified HTTP `200 OK`):**
  - Wave 7 Sub-17 Axial (`16`) & L-Star `D_bdry=504` (`29`) UV (Module #58): `10.5281/zenodo.24971375` (https://zenodo.org/records/24971375)
  - Wave 5 IR (`1.0900` op-norm / `1.1205` plaq4, Module #57): `10.5281/zenodo.24968912` (https://zenodo.org/records/24968912)
  - Wave 6 UV (`17` axial / `30` D504, Module #56): `10.5281/zenodo.24968327` (https://zenodo.org/records/24968327)
  - Wave 4 Continuum OS Bridge (Module #55): `10.5281/zenodo.24964840` (https://zenodo.org/records/24964840)
  - Wave 2 UV FP (Module #54): `10.5281/zenodo.24964423` (https://zenodo.org/records/24964423)
  - Wave 1 IR Knabe (Module #53): `10.5281/zenodo.24963868` (https://zenodo.org/records/24963868)

## 1. Live 48-SM Blackwell GB10 (`SM121`) Zero-CUDA VFIO v6 Silicon Telemetry

- **Hardware Scope & Gate:** `verdict=PASS`, `workload_scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `PID_PRE=120229`, `PID_POST=120229`, `NVIDIA_MODS=0`, zero `nvidia.ko`, zero CUDA, zero C/GCC, zero Python, zero Wolfram; 100% pure seeded `OM-2` static AArch64 ELFs executed over Linux `vfio-pci` + ARM SMMUv3 via persistent daemon `omega-vfio-compute-32g-v6`.
- **Burst 1 (`src/su3_dual_cliff_1pflop_gb10.om`, `2026-12-08T11:24:08Z -> 11:24:36Z`):** `verdict=PASS`, `workload_scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=524288` (`512 KiB`, `8,192 x 64`-byte NVFP4 tiles), `gemm_shape=10x256x64x512_HMMA+8192x64B_NVFP4_OMMA_SF_SP_168128`, `RUN_RC=0`, `PRE_TEST_VEC_RC=0`, `POST_TEST_VEC_RC=0`, `PID_PRE=120229`, `PID_POST=120229`, `NVIDIA_MODS=0`, `DMESG_BASE=1573`, `DMESG_AFTER=1573`, `XID_DELTA=0`, `fault=0x00000000`, `seq 3378812 -> 3379477 == ack_post`. Achieved `500/500` launches, `26.388 PFLOP-s`, **`961.267 TFLOP/s` sustained kernel**, **`920.152 TFLOP/s` sustained wall**, **`982.256 TFLOP/s` peak**, `0/163,840` `HMMA.16816.F32.BF16` diffs, `2,176/2,176` (`10/10` waves) live `flip_b05` mutant catches, and `40/40` 4-family 3-arm `NVFP4` controls.
- **Burst 2 (`src/su3_dual_cliff_rg16_gpu.om` + `src/su3_dual_cliff_fft_mayer.om`, `2026-12-08T11:34:18Z -> 12:05:27Z`):** `verdict=PASS`, `workload_scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=40501248` (`38.625 MiB`, `max_launch_payload_bytes=10125312`), `gemm_shape=4x1536x1536x112`, `RUN_RC=0`, `PRE_TEST_VEC_RC=0`, `POST_TEST_VEC_RC=0`, `PID_PRE=120229`, `PID_POST=120229`, `NVIDIA_MODS=0`, `DMESG_BASE=1573`, `DMESG_AFTER=1585` (`12` benign Ubuntu `apparmor` cron entries), `XID_DELTA=0`, `fault=0x00000000`, `14 x 40,997` contiguous VFIO launches (`seq 3388925 -> 3962883`, combined `seq_delta=574,623`). Executed `14/14` multi-seed (`c=1,2`) `16^4 -> 8^4 -> 4^4 -> 2^4` Ozaki-3 `SU(3)` RG runs (`5,870,592` live GPU `SU(3)` matmuls), `max_path_L1 = 3.0e-7` on all `14` runs (`> 39,000x` sharper than raw BF16 `1.19e-2`), **`0` Ozaki-3 flips across all `42` coarse levels** vs **`7` at `L1` (`2+5`) + `7` at `L2` (`3+4`) = `14` total Raw-BF16 flips** at physical $\beta=6.0$, IR collapse at `1.0900`/`1.1205`, UV preservation at `16.0`/`17.0`/`29.0` (`PwrapLF=0` at `29.0`), and live `16.0 polar` negative control blowup (`beff4=-144.2768`, nonlocal FFT `23.82x` `L1`, `240.20x` `L2`, `747.09x` `L3`).
- **Open Mathematical Boundaries (No Overclaiming):** Physical lattice coupling $\beta = 6.0$, the narrowed fixed-spacing crossover canyon $(1.1205, 16)$ (`14.28x` unfixed plaquette / `14.68x` operator-norm), $k, L \to \infty$ non-perturbative RG closure across the crossover, and the Clay Millennium continuum mass gap ($a \to 0$) remain **explicitly OPEN**.

## 2. Static, Literal-Audit, 3-Node Capsule & Publisher Verification (`omega-inspector` + `omsci_literal_audit_gate`)

- `src/su3_dual_cliff_1pflop_gb10.om` (SHA-256 `79e7a63c9db4cfaa69bdc68970f0ff28f728ad0f735bdeb3a10e4b4cbe143dea`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, static AArch64 ELF verified on DGX Spark.
- `src/su3_dual_cliff_rg16_gpu.om` (SHA-256 `489d34c6bc0d5629ab9fe2f5b6ecf7b82154c42d57930144764ebfcb1be682f5`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, static AArch64 ELF + `self-test` / `st16` PASS on DGX Spark.
- `src/su3_dual_cliff_fft_mayer.om` (SHA-256 `ecd0a2713c0c7baf92c1ffd5f32c1743f76b2c185da7aebaf6035f1dbdd94cb3`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN` (`spill_regs=0`), `7/7` exact self-tests PASS on MacBook and Spark.
- `src/omsci_su3_gb10_dual_cliff_1pflop_gpu.om` (SHA-256 `30e4654f5a6b5119b43a58d8b2169118c94b4a33375efed7ccfbaeeff8a7ee3f`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN` (`functions=90`, `max_regs=14`, `spill_regs=0`, `reg_over=0`, `param_over6=0`); `src/omsci_literal_audit_gate.om` $\rightarrow$ `AUDIT_PASS` (`rc=0`, `0` flags, `audited_fns=64`, `live_checked=41`, `dyn_odec_prints=28`); live FIPS 180-4 SHA-256 over verbatim raw bundle `experiments/ym_overnight_w8_gb10_gpu/gb10_wave8_live_bundle.txt` (`134,624` bytes, SHA-256 `cb7cdf2248d5a12547be92156c8cfee4aac612a968be2f13ef9c89b484086108`); `12/12` local + `26/26` independent adversarial mutation tests PASS (`rc=108` on all fault injections).
- `src/omsci_su3_gb10_dual_cliff_1pflop_gpu_publish.om` (SHA-256 `f8b3f28fe85cc95e7ddd3358c1a70f94292e9241fe78ec2bad504a0d6ec7a134`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN` (`functions=20`, `max_regs=11`, `spill_regs=0`, `reg_warn=0`, `reg_over=0`); 3-target compile (`a64macos`, `aarch64`, `x86linux`) PASS; MacBook == Spark bit-exact `TEX1`/`ZEN1`/`CFF1` emission (`paper/su3_gb10_dual_cliff_1pflop_gpu.tex` SHA-256 `50d38bfca5457e08aeb5075929556d2f2ffe72d0e82574ac98c8ba3f36accf26`, `.zenodo.json` SHA-256 `69032b794ac2998bc2ac75ff79440553bc3462cf559f4970b4c01a6c4de29761`, `.cff` SHA-256 `e71303ea8060e285c358aae65d57992b2151516f2913ed017f7eab28f5c34141`); 1-bit tamper control fails closed (`rc=61`, `0` bytes emitted); `tectonic` PDF build (`paper/su3_gb10_dual_cliff_1pflop_gpu.pdf`, `116,439` bytes, SHA-256 `458fc1d63feb0ff0e5c71918a2d4a8414f68cf39a1f22df6cf434e6fa275af01`) yields `OVERFULL_HBOX=0`, `MISSING_CHAR=0`, `UNDEF_REF=0`; solo-author pronoun check `NONE`.
- `paper/su3_gb10_dual_cliff_1pflop_gpu.omp` (`672` bytes): 3-node bit-exact parity (`MacBook == Spark == Pi 5 hub`) SHA-256 `ffc389786a6329725d9fa3771afa990d1733caecead86e224a5885479f503daf`, `omh08_x0=0xb86d5557d27a3f7f`, `root_digest=0x17027846e2c205a4`, `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS` on all 3 nodes (`rc=61`/`62` FAIL on 1-bit tamper).

## 3. Dual Lean 4 Verification (`sorry_count = 0`, `native_decide_count = 0`, Standard Axioms Only)

- **Mathlib Module #59** (`proofs/yang_su3_mathlib/SU3GB10DualCliffGPUAudit.lean`, SHA-256 `d97b623fdab31631d232a4b41882d04b368f6ef3a0799d3a1f33bf1bd64e0281`):
  - Verified on DGX Spark via `lake build SU3GB10DualCliffGPUAudit` (`8,715` jobs) and `lake env lean SU3GB10DualCliffGPUAudit.lean` (`0` errors, `0` warnings).
  - `24/24` audited theorems (`14` core theorems + `10` `neg_ctrl_*` broken-model negative controls refuted, PASS): `sorry_count = 0`, `native_decide_count = 0`.
  - `#print axioms` `axioms = [propext, Classical.choice, Quot.sound]` across all 24 theorems (standard core axioms only).
- **Zero-`Classical.choice` Standalone Companion** (`proofs/SU3GB10DualCliffGPUCompanion.lean`, SHA-256 `a6f185d00c5d9edbf1d0ba4860a8aab50bc00e99923af0590f0b4ea6458d61ca`):
  - Verified bit-identically on Apple Silicon MacBook (`lean 4.32.2`) and DGX Spark (`lean 4.36.0`).
  - `20/20` audited theorems (`12` core theorems + `8` `neg_ctrl_*` broken-model negative controls refuted, PASS): `sorry_count = 0`, `native_decide_count = 0`, zero `Classical.choice` (`16/20` depend on `[]`, `2` on `[propext]`, `2` on `[propext, Quot.sound]`).
- **Combined Totals:** `44/44` audited Lean 4 theorems, `18/18` formal broken-model negative controls refuted (PASS), `10/10` live GPU `flip_b05` mutant negative controls (`PASS`), `40/40` live `NVFP4` 3-arm controls (`PASS`), `2` live `16.0 polar` negative-control runs (`PASS`), `26/26` adversarial witness mutation tests (`PASS`), `sorry_count = 0`, `native_decide_count = 0`.

## 4. Broken-Model Negative Controls (`18` Lean + Live Silicon + Witness Adversarial Controls)

| Control ID | Broken-Model / Adversarial Claim Refuted | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_xid_nonzero_fails_audit_gate` | Nonzero `xid_post` (1) claimed valid under `GB10AuditRecord.Valid` / `GB10AuditSpec.Valid` | Module `#59` + Companion | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_02_nvidia_mods_nonzero_fails_zero_cuda_gate` | Loaded `nvidia_mods = 1` claimed valid under Zero-CUDA VFIO gate | Module `#59` + Companion | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_03_microkernel_512B_fails_full_workload_gate` | Sub-threshold `payload_bytes = 512` and `256` claimed valid under full-workload gate | Module `#59` + Companion | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_04_pid_drift_fails_persistent_vfio_gate` | Persistent VFIO daemon PID drift (`120230 != 120229`) claimed valid | Module `#59` + Companion | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_05_raw_bf16_single_limb_fails_ozaki3_precision` | Raw 1-limb BF16 (`1/128`) claimed to clear the `10^-3` path-error gate | Module `#59` + Companion | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_06_hmma_mutant_zero_diffs_impossible` | Non-zero `HMMA` single-entry mutant claimed to produce zero output diff | Module `#59` + Companion | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_07_nvfp4_nonzero_not_sign_invariant` | Non-zero `NVFP4` contraction claimed invariant under sign inversion (`-c = c`) | Module `#59` | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_08_polar_negative_beff4_violates_uv_floor` | Negative live polar `beff4 < 0` claimed to satisfy UV positivity floor `beta >= 16` | Module `#59` | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_09_physical_beta6_remains_explicitly_open` | Physical coupling `beta = 6.0` claimed closed by Wave 7 UV floors | Module `#59` + Companion (`#07`) | `REFUTED` (broken model rejected, PASS) |
| `neg_ctrl_10_canyon_and_clay_continuum_remain_open` | Finite `16^4 -> 2^4` GPU execution claimed to close `(1.1205, 16)` canyon or Clay `a -> 0` | Module `#59` + Companion (`#08`) | `REFUTED` (broken model rejected, PASS) |
