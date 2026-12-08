---
audit_metadata:
  paper_id: paper496_gb10_execpure_hmma_cwc32
  stem: gb10_execpure_hmma_cwc32
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  claims_gpu: true
  gpu_workload_kind: gemm
  gpu_gemm_shape: 2048x704x32
  gpu_payload_bytes: 176128
  gpu_xid_delta: 0
  gpu_nvidia_mods: 0
  lean_file: proofs/Gb10ExecpureHmmaCwc32Law.lean
  lean_version: "4.36.0"
  lean_theorems: 40
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_wrong_shift_up_misses_ov15
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wrong_shift_down_misses_ov10
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_lim_e_too_large_false_pos_ov16
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_c_overflow_corrupts_packed_e
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_missing_self_sub_false_conflict
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_coupled_missing_pair_check_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_sm121_reg62_violates_ceiling
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_weight13_candidate_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #496 — `gb10_execpure_hmma_cwc32`

- **Title:** Live 48-SM Blackwell GB10 SM121 `HMMA.16816` Bit-Space Dual-`(C,E)` Packing, Full-APU `W^X` `execpure` Fusion, and Zero-Conflict $S_{32}$-Equivariant $k$-Cavity MIS for $A(32,12,15)$
- **Hardware Scope:** `FULL_WORKLOAD_GPU_PASS` on live 48-SM NVIDIA DGX Spark Blackwell GB10 via Pure-`OM-2` userspace VFIO (`IOMMU group 20`, `omega-vfio-compute-32g-v6`, `PID_PRE=PID_POST=306143`, `POST_TEST_VEC_RC=0`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`, `workload_kind=gemm`, `gemm_shape=2048x704x32`, `payload_bytes=176128`; zero `nvidia.ko`, zero CUDA, zero C/GCC/libc/Python/Wolfram).
- **Lean 4.36.0 Verification (`proofs/Gb10ExecpureHmmaCwc32Law.lean`):**
  - `40/40` theorems verified, `8/8` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (`sass_conflict_bijection_all_w15` and `neg_ctrl_c_overflow_corrupts_packed_e` depend on zero axioms).
- **`omega-inspector` Static & Capsule Audit (Zero Wolfram):**
  - `experiments/cwc_z31_independent/cwc32_gb10_execpure_fusion.om`: `rc=0, verdict=CLEAN, functions=132, max_regs=15, reg_over=0, spill_regs=0`
  - `experiments/cwc_z31_independent/cwc32_gb10_hmma_fast.om`: `rc=0, verdict=CLEAN, functions=68, max_regs=13, reg_over=0, spill_regs=0`
  - `experiments/cwc_z31_independent/cwc32_gb10_cavity_mis.om`: `rc=0, verdict=CLEAN, functions=137, max_regs=17, reg_over=0`
  - `src/omsci_gb10_execpure_hmma_cwc32.om`: `rc=0, verdict=CLEAN, functions=38, max_regs=16, reg_over=0`
  - `src/omsci_gb10_execpure_hmma_cwc32_publish.om`: `rc=0, verdict=CLEAN, functions=20, max_regs=12, reg_over=0, spill_regs=0`
  - `omega-inspector verify-capsule --json paper/gb10_execpure_hmma_cwc32.omp`: `rc=0, verdict=PASS, omh08_x0=0x874ac5ccbf5dc283, root_digest=0xad6f2496b4683ee7`
  - 1-bit tamper check: `verify-capsule` `rc=61`, publisher `rc=61` (`0` bytes emitted).
- **SM121 SASS Verification (`/usr/local/cuda/bin/nvdisasm -b SM121`):**
  - `3,456 B` (`<= 3,584 B < 4,352 B` QMD prefetch cap), `218` decoded instructions, `NVDISASM_ZERO_ERRORS`, max live GPR **`R61 <= 61`** under `nRegs=64` (zero `R62/R63`).
- **3-Node Bit-Exact 672-Byte `.omp` Parity (`paper/gb10_execpure_hmma_cwc32.omp`):**
  - Apple Silicon MacBook (`a64macos`): `c808d7257609b3568ad42bf7ef276f8eabba0f167b7bac1779f181ec539b263e`
  - DGX Spark (`Linux aarch64`): `c808d7257609b3568ad42bf7ef276f8eabba0f167b7bac1779f181ec539b263e`
  - Raspberry Pi 5 `hub` (`Linux aarch64`): `c808d7257609b3568ad42bf7ef276f8eabba0f167b7bac1779f181ec539b263e`
- **Live 48-SM GB10 Empirical Receipts (`experiments/cwc_z31_independent/PATTERN_SEP_RECEIPT.md`):**
  - `163,000+` cumulative live 48-SM GB10 launches (`60–130 µs` GPU kernel, `c_diffs=0, e_diffs=0`, `XID_DELTA=0`).
  - `M = 700` `1k`-launch 3-seed mean: `mode 1` `491.3` (`E = 521.3`, best `479`/`509`) vs `mode 0` `513.3` (`E = 543.3`); `3k`-launch deep (`seed 303`): `mode 1` `E = 478` (`460` conf, `1,200` live `omc` compiles, `14.4 s`, `ov12 = 0`) vs `mode 0` `E = 479` (`452` conf, `9.1 s`, `ov12 = 0`); `M = 647`: `E = 22` vs `24`.
  - `Welch 643` `cavity` balanced melt (`19,480` launches): `min_b: 80 -> 82`, `max_b: 316 -> 315`, `Φ: 52,233,952 -> 51,283,680` (`-950,272` at `E = 0`, `INDEPENDENT_VERIFY_PASS`, witness `witnesses/a32_12_15_gb10_melted_643.txt` SHA-256 `44a10ca1e123bcdc0d172958eff6688bab98a069993d477f0988b7a790ea6915`); `e1coupled` (`18,130` launches) confirms local jamming at `M = 643` (`e1_pool = 0` at `ov = 10`, `slides = 0`).
  - `cwc32_gb10_hmma_fast.om` (`R0..R61` fix): `3,280` live launches, `diffs = 0`, `best_M = 643` (closes prior `NOT_RUN`).
  - Honest frontier: zero-conflict $A(32,12,15)$ remains at `M = 643` (no `0`-conflict bound above `643` claimed).
- **Typesetting & Voice:** `tectonic` `OVERFULL_HBOX=0`, `PLURAL_PRONOUN_COUNT=0`.
- **Live Zenodo Publication & Owl Library:**
  - **DOI:** `10.5281/zenodo.24961909` (https://zenodo.org/records/24961909, Concept `10.5281/zenodo.24961908`, HTTP `200`, `8` uploaded files including per-record `SHA256SUMS.txt`).
  - **Owl Library of Liberty:** `OWL_LIBRARY_SYNC: PASS` & `OWL_CHAMBER_CARD_ASSERT: PASS` (`490/490` capsules, `74,804` Lean 4 theorems, `4,254` broken-model negative controls).
