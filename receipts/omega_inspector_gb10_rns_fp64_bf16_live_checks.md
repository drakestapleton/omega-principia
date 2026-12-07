# Omega Inspector & Audit Receipt: Live 48-SM Blackwell GB10 Zero-CUDA 0-ULP IEEE-754 FP64-on-BF16 ($1.00\,\mathrm{TF/s}$ E2E), Eisenstein $ss_2=5$ FMM, & 72-Theorem Lean 4 Proofs (`gb10_rns_fp64_bf16_live` v1.0.0)

- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`AIEN`, ORCID `0009-0002-6890-7111`) — solo human author (`I`/`my`/`me`; AI tooling disclosed in manuscript provenance)
- **Live Zenodo Record (Paper #494):** [doi:10.5281/zenodo.24950450](https://zenodo.org/records/24950450) (Concept `10.5281/zenodo.24950449`, verified HTTP `200`, `23` uploaded files incl. per-record `SHA256SUMS.txt`)
- **Prior Reference Papers Closed:** Paper #295 ([doi:10.5281/zenodo.24805125](https://zenodo.org/records/24805125)) and Paper #300 ([doi:10.5281/zenodo.24807457](https://zenodo.org/records/24807457)) — replacing prior `ch 0xcec0` `NOT_RUN` / `BLOCKED_HARDWARE` status with live 48-SM Blackwell GB10 silicon execution.
- **Scope Status:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=427819008`, `gemm_shape=2048x1024x2048`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`, `POST_TEST_VEC_RC=0`, `PID_PRE=194864==PID_POST`, `DMESG_BASE=1520==DMESG_AFTER`)
- **Capsule:** `paper/gb10_rns_fp64_bf16_live.omp` (`672 B`)
  - `omh08_x0`: `0xc30bc17e56ba34f5`
  - `root_digest`: `0x6a110644c5d8b760`
  - `live_rns_digest`: `0x488c92b174b5c78e`
  - **3-Node Bit-Exact SHA-256 (`MacBook a64macos == Spark aarch64 == Pi 5 hub aarch64`):** `4d5fb723c587bacda98a428f378092ab2c445a4af8a7de1df240356d9736444a`
  - **3-Node Bit-Exact Witness Stdout SHA-256:** `4e7b8793a18b5e6821341307330cca2172a7d0c12ed4639109cd595bfcae9445`
  - `omega-inspector verify-capsule`: `rc=0`, `verdict=PASS`
  - 1-bit tamper test: `omega-inspector verify-capsule` rejected byte-40 flip (`rc=65`, `verdict=FAIL`); fail-closed publisher `PUB_TAMPER_RC=61` (`0` bytes emitted on payload byte 120)
  - PDF compile (`tectonic`): `3` pages, `100 KiB` (`cb84201ccd1647c5...`), `OVERFULL_HBOX: 0`, solo-author voice `0` plural-first-person hits, `0` private host paths/IPs

## 1. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)

| Source File | SHA-256 (prefix) | Functions | Max Regs | `reg_over` | `spill_regs` | Verdict |
|---|---|---:|---:|---:|---:|---|
| `experiments/gb10_fp64_on_bf16_live/src/rns_fp64_cpu_ref.om` | `15667ca7...` | 63 | 12 | 0 | 0 | `CLEAN` (`rc=0`) |
| `experiments/gb10_fp64_on_bf16_live/src/gb10_rns_fp64_live.om` | `76427e93...` | 186 | 14 | 0 | 0 | `CLEAN` (`rc=0`) |
| `experiments/gb10_fp64_on_bf16_live/src/emit_grace_fp64_neon_ir.om` | `c3b581d5...` | 4 | 8 | 0 | 0 | `CLEAN` (`rc=0`) |
| `experiments/gb10_fp64_on_bf16_live/src/grace20_fp64_baseline.om` | `d89791bd...` | 43 | 12 | 0 | 0 | `CLEAN` (`rc=0`) |
| `src/omsci_gb10_rns_fp64_bf16_live.om` | `c1e2c077...` | 36 | 13 | 0 | 0 | `CLEAN` (`rc=0`) |
| `src/omsci_gb10_rns_fp64_bf16_live_publish.om` | `8c619ac4...` | 16 | 14 | 0 | 0 | `CLEAN` (`rc=0`) |

## 2. Independent Cross-Architecture Bit-Exact Parity

- **3-Node Capsule & Witness Parity (`MacBook a64macos == DGX Spark Grace aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/gb10_rns_fp64_bf16_live.omp` (`672 B`): `4d5fb723c587bacda98a428f378092ab2c445a4af8a7de1df240356d9736444a` (bit-exact across all 3 nodes).
  - Live OM-2 17-prime Eisenstein + 136-pair coprimality + exact 128-bit `M_15`/`M_16`/`M_17` ($\log_2 M_{17} = 122.54$, $\log_2 M_{15} = 110.05$) + 128-bit Garner CRT round-trip + 15-prime wraparound & 1-bit flip negative controls + `6/6` capsule tamper guards (`rc=61..66`): stdout SHA-256 `4e7b8793a18b5e6821341307330cca2172a7d0c12ed4639109cd595bfcae9445` (bit-exact across all 3 nodes).
- **2-Node Fail-Closed Publisher Parity (`MacBook a64macos == DGX Spark Grace aarch64`):**
  - `paper/gb10_rns_fp64_bf16_live.tex`: `a100388539d2a6df3388840bbb798136b2849aa0d3503b93960a97c35490d3fe`
  - `paper/gb10_rns_fp64_bf16_live.zenodo.json`: `529f51bf367ef390f0e82280a95c57e59a3ae3cca60f5813c17cfef5c7de272e`
  - `paper/gb10_rns_fp64_bf16_live.cff`: `7bb0770b09dfe8a76783c6092adb7edd74f9eb74c3bfc83964dcf7ed2027fcd1`
- **2-Node Exact CPU Oracle & Deterministic Static ELF (`experiments/gb10_fp64_on_bf16_live/`, commit `d1eaa254`):**
  - `rns_fp64_cpu_ref.om` stdout SHA-256 `d799f2fa730b0878abbf021e3af900f980f6ee3a0c832096aca2f5240ef33996` (`master_hash=0x5e1046a279362e99`) bit-exact across MacBook and Spark.
  - `gb10_rns_fp64_live` 3x deterministic static Spark ELF SHA-256 `40b9461a117e2a0281c12a0adc64950aead23c1dd2e551be58149a7738bc95b4` (`readelf -d`: zero dynamic section), `--self-test` `HOST_DIRECT_CRT_SELFTEST: PASS`, all 8 SM121 SASS binaries `512-3,584 B` (`<= 4,352 B` QMD prefetch cap) passed `nvdisasm -b SM121` with `err=0, unk=0, imad_hi_s=0, align_viol=0`.

## 3. Formal Verification Floor (Standalone Zero-Mathlib Lean 4)

- **File:** `proofs/OMRnsFp64LiveGB10Law.lean` (`1,475` lines, SHA-256 `04eb7e84b31e96450e81a23e14b27cc025ba2360f1c9c2ed4c46da7d078bd089`)
- **Theorems & Hygiene:** `72` public theorems (`10` broken-model negative controls `neg_ctrl_1..neg_ctrl_9`, incl. `3a` & `3b`), `0 sorry`, `0 native_decide`, `0` warnings across all three toolchains:
  - MacBook Lean `4.32.2`: `rc=0`, `35` explicit `#print axioms` (`5 [] / 1 [propext] / 15 [propext, Quot.sound] / 14 [propext, Classical.choice, Quot.sound]`)
  - MacBook Lean `4.36.0` & DGX Spark Lean `4.36.0`: `rc=0`, identical `35` explicit `#print axioms` (`5 [] / 1 [propext] / 11 [propext, Quot.sound] / 18 [propext, Classical.choice, Quot.sound]`)
  - Exhaustive `#print axioms` across all `72/72` declarations audited independently (`bad_axioms=0`).
- `#print axioms`: `[propext, Classical.choice, Quot.sound]`
- `broken_model_controls`: `15/15` combined refuted/caught (`10/10` Lean 4 `REFUTED_AS_EXPECTED`: `neg_ctrl_1_15p_wraparound_witness`, `neg_ctrl_2_duplicate_prime_breaks_coprimality`, `neg_ctrl_3a_universal_single_residue_corruption`, `neg_ctrl_3b_17p_1bit_residue_corruption`, `neg_ctrl_4_bf16_257_loses_lsb`, `neg_ctrl_5_fp32_2pow24_plus1_loses_lsb`, `neg_ctrl_6_fp64_2pow53_plus1_unrepresentable`, `neg_ctrl_7_hmma_k1166_accumulator_drift`, `neg_ctrl_8_16p_overflows_k1024_while_17p_succeeds`, `neg_ctrl_9_naive_fp64_cancellation_vs_rns_exact`; `5/5` Live 48-SM GB10 `CAUGHT`: 15-prime underflow `64/64` `9.28e18` ULP, 1-bit `p_0` residue flip `64/64` `9.32e18` ULP, plain BF16 `256^3` `256/256` `4.95e15` ULP, plain BF16 `CANCEL_1024` `1,024/1,024` `4.47e18` ULP, $ss_2=5$ `w[0,1]+1` tamper exact $B^2 = 65,536 / 262,144$ `C01` mismatches).

## 4. Live 48-SM Blackwell GB10 GPU Verification (`FULL_WORKLOAD_GPU_PASS`)

- **Engine:** `experiments/gb10_fp64_on_bf16_live/src/gb10_rns_fp64_live.om` (`76427e93...`)
- **Logs:** `logs/gb10_live_spark.txt` (`41fa2fcb...`) and `logs/gb10_live_spark_repeat.txt` (`c61b1966...`) — 2x consecutive full suite runs (`RC=0`, `REPEAT_RC=0`, bit-exact hashes across both runs)
- **Scope:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=427819008`, `gemm_shape=2048x1024x2048`)
- **Dense 17-Prime `0-ULP` Results:** All 8 cases `ulp_max=0, mism=0`, matching embedded 128-bit exact integer oracle & independent exact verification (7 square cases `256..1024` matching cross-arch `rns_fp64_cpu_ref.om` `MacBook == Spark`). Peak at `2048x1024x2048`: `25.16 TF/s` raw BF16, `1.48 TF/s` HMMA effective 0-ULP FP64, `1.00 TF/s` E2E 0-ULP FP64 (`8,540 us`: `enc=844`, `hmma=5,804`, `crt=1,892`), `~3.0x` E2E / `~4.4x` HMMA above GB10's `~0.33 TF/s` 1:64 native FP64 ALU ceiling, `24.10x` faster than unshared-SMEM native `DFMA` (`205.8 ms`), `25.15x` faster than 20-core Grace NEON `fmla.2d` (`214.8 ms`). Sustained `1,500 x 1024^3` (`3.221 TFLOP` exact FP64 in `3,883 ms` wall / `3,619 ms` E2E): `24.80 TF/s` BF16 / `1.45 TF/s` HMMA / `0.88 TF/s` E2E at `ulp_max=0`.
- **Live Eisenstein $ss_2=5$ FMM:** `B=256` (`512x512`, `0/262,144` `0-ULP`, `0x1f2ec7b6ec3e2ba0`) and `B=512` (`1024x1024`, `hmma85=1,186 us` vs `dense=1,479 us` -> `1.247x` faster HMMA, `0/1,048,576` `0-ULP` across 100% of matrix, `0x49779fd8f0b6ba45`).
- **Hardware & Safety Telemetry:** `PID_PRE=194864 == PID_POST=194864`, `NVIDIA_MODS=0`, `DMESG_BASE=1520 == DMESG_AFTER=1520`, `XID_DELTA=0`, `fault=0x00000000`, `POST_TEST_VEC_RC=0`, thermals `41.8-46.6 C -> 46.8-54.1 C`, `TS_PRE=2026-12-07T19:13:24Z`, `TS_POST=2026-12-07T19:13:42Z`.

## 5. Honest Scope & Non-Claims

- Zero `nvidia.ko`, CUDA, `cuBLAS`, C, GCC, or Python host libraries were used in runtime (`NVIDIA_MODS=0`); NVIDIA's signed hardware GSP firmware executes inside the GB10 GSP over Linux `vfio-pci` + ARM SMMUv3.
- Native `k6_native_dfma` baseline uses global loads without shared-memory tiling (`0.26 TF/s` at `256^3` = `79%` of GB10's `~0.33 TF/s` peak; `0.04 TF/s` at `1024^3+`); Grace-20 `RANDOM_1024` host-load (`3.18`) preemption outlier is reported transparently alongside clean `CANCEL_1024` (`76.55 GF/s`, `11.74x` slower than RNS-17).
- Dense GPU checks verify `256`/`1,024` deterministic subgrid entries while Eisenstein $ss_2=5$ FMM verifies `100%` of all `262,144` (`B=256`) and `1,048,576` (`B=512`) output entries against live dense GPU 17-prime output.

```yaml
audit_metadata:
  stem: gb10_rns_fp64_bf16_live
  lean4:
    file: proofs/OMRnsFp64LiveGB10Law.lean
    version: "4.36.0"
    theorems: 72
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - neg_ctrl_1_15p_wraparound_witness
      - neg_ctrl_2_duplicate_prime_breaks_coprimality
      - neg_ctrl_3a_universal_single_residue_corruption
      - neg_ctrl_3b_17p_1bit_residue_corruption
      - neg_ctrl_4_bf16_257_loses_lsb
      - neg_ctrl_5_fp32_2pow24_plus1_loses_lsb
      - neg_ctrl_6_fp64_2pow53_plus1_unrepresentable
      - neg_ctrl_7_hmma_k1166_accumulator_drift
      - neg_ctrl_8_16p_overflows_k1024_while_17p_succeeds
      - neg_ctrl_9_naive_fp64_cancellation_vs_rns_exact
  gpu_silicon:
    verdict: PASS
    scope: FULL_WORKLOAD_GPU_PASS
    workload_kind: gemm
    payload_bytes: 427819008
    gemm_shape: "2048x1024x2048"
    xid_delta: 0
    nvidia_mods: 0
    peak_e2e_fp64_tflops: 1.00
    peak_hmma_fp64_tflops: 1.48
    peak_bf16_tflops: 25.16
```
