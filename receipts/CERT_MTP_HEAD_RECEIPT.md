# Verification & Publication Receipt: `oz_cert_mtp_head`

- **Title:** Sub-Gigabyte Certified Vocabulary Heads and Asymmetric 4-Bit Multi-Token Drafting: Phase Transition, Lean 4 Soundness, and 27B FP8 Oracle Verification
- **Sole Human Author:** M. Drake Stapleton (AIEN, ORCID `0009-0002-6890-7111`)
- **Date:** 2026-11-29
- **OMSC01 Capsule:** `paper/oz_cert_mtp_head.omp` (`672` bytes, `omh08_x0=0xa23cd41a0d965eb7`, `root_digest=0x9050c4aaa24c6cbb`)
- **Cross-Platform Bit-Exact `.omp` SHA-256 (macOS ARM64 == DGX Spark Linux AArch64):**
  `4f23b6c6d1a98cff7857d8ead200d94c6a2ca05aea333fc589f53bffc528f602`

## 1. Lean 4 Formal Verification Gate (`proofs/CertifiedMtpHead.lean`)

- **Toolchain:** Lean 4 (`leanprover/lean4:v4.35.0`, Spark `~/workspace/lean-verify/LeanVerify/CertifiedMtpHead.lean`)
- **Verdict:** `PASS`
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Quot.sound]
- broken_model_controls: 4/4 REFUTED_AS_EXPECTED (neg_ctrl_heuristic_top1_misses_exact_argmax, neg_ctrl_omitting_higham_gamma_unsound, neg_ctrl_uncertified_verify_corrupts_output, neg_ctrl_swapped_concat_mismatch)
  1. `neg_ctrl_heuristic_top1_misses_exact_argmax` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): uncertified top-1 misses exact argmax on `z=[100,101], a=[102,99], e=[3,3]`.
  2. `neg_ctrl_omitting_higham_gamma_unsound` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): dropping Higham $\gamma_n$ rounding excludes true winner `z1=103 > z0=100`.
  3. `neg_ctrl_uncertified_verify_corrupts_output` (`[propext, Quot.sound]`, `refuted: true`, `REFUTED_AS_EXPECTED`): uncertified verify head breaks `List.IsPrefix` exact target preservation.
  4. `neg_ctrl_swapped_concat_mismatch` (`[]`, `refuted: true`, `REFUTED_AS_EXPECTED`): swapping `[e, h] -> [h, e]` breaks MTP projection equivalence.

## 2. Empirical Spark CPU Oracle & Pure-OM-2 Real-Weight Verification (`MEASURED`)

- **Host:** DGX Spark (`spark-b87b`, 20-core Grace CPU, Linux AArch64; zero `gcc`, zero C, zero GPU kernel modifications; no GPU workload claimed).
- **Checkpoint:** `/home/aienalpha/models/qwen3.8-27b-fp8-017b9c7a` (`Qwen3.8-27B-FP8` rev `017b9c7af6b5689d5dd426a76e0bc077eb5ca20a`).
- **64-Layer Teacher-Forced CPU Oracle:** `113.5 s` (`501.6 s` total), peak RSS `25.93 GB`. GDN chunked-64 vs `f64` token-recurrent `max_abs=0.000e+00` at layers 0 (`max_core=4.631`) and 32 (`max_core=0.027`).
- **Greedy Validation:** `lighthouse256` `254/256` (same two near-tie flips: `margin=0.0143` and `0.1342`, both `ref_rank=2`); `coding24` `24/24` + `24/24` GOLD top-5 order (`max_abs_diff=1.183e-4`, median `2.146e-5`).
- **6-Bit Certification Phase Transition (`280` real generated positions):**
  - `int8-row` (`1.2734 GB`): `|C|` med `2.0`, p95 `6.0`, max `8`, mean `2.22`, `280/280` exact.
  - `int8-g128` (`1.2933 GB`): `|C|` med `1.0`, p95 `4.0`, max `7`, mean `1.76`, `280/280` exact.
  - `int7-g128` (`1.1343 GB`): `|C|` med `2.0`, p95 `8.0`, max `13`, mean `3.01`, `280/280` exact.
  - `int6-g128` (`0.9754 GB`, sub-1 GB): `|C|` med `5.5`, p95 `48.0`, max `137`, mean `12.20`, `280/280` exact.
  - `int5-g128` (`0.8165 GB`): `|C|` med `172.0`, p95 `4204.3`, max `40725`, mean `1006.60`, `280/280` exact.
  - `int4-g128` (`0.6576 GB`): `|C|` med `248095`, p95 `248320`, max `248320`, mean `219873.35`, `280/280` exact (uncertifiable).
- **Chained `k=1..4` MTP Drafting:**
  - Exact BF16: `205/278` (`73.74%`), `lighthouse256` `1.711/2.161/2.257/2.406` tok/pass.
  - `int8-row`: `205/278` (`73.74%`), `lighthouse256` `1.711/2.161/2.257/2.406` tok/pass (bit-identical).
  - `int4-g128`: `204/278` (`73.38%`), `lighthouse256` `1.689/2.143/2.237/2.361` tok/pass (`98.15%` at `k=4`).
  - Negative controls: swapped `[h, e]` `0/278`, `x_{t+1}` `0/278`, `x_{t+3}` `2/276`, n-gram lookup `1.000..1.034`.
- **Pure Seeded `OM-2` Real-Weight Streaming Verifier (`src/omsci_cert_mtp_spark_real.om` on Spark Grace CPU):**
  `OM2_REAL_27B_CERT_HEAD PASS steps=24/24 gold_i8=24/24 gold_i6=24/24 c8_max=2 c8_sum=26 c6_max=5 c6_sum=35 wall_ms=62907`
- **Honest `NOT_RUN` Scope:** `quality-coding`, `quality-prose`, `reset19`, `reset16` were not present on Spark (`NOT_RUN`). All bandwidth `tok/s` projections (`13.9433 GB/tok`, `2.155x`) are strictly `DERIVED` (`WolframLanguageEvaluator`, see `receipts/wolfram_cert_mtp_head.md`).

## 3. Live Publication Links (HTTP 200 Verified)
- **Zenodo Live Permanent DOI:** `10.5281/zenodo.24661944` — https://zenodo.org/records/24661944 (`paper/oz_cert_mtp_head.publication.json`, status `published`, 6 artifacts uploaded)
- **alphaXiv Live Publication:** https://www.alphaxiv.org/abs/2611.sub-gb-certified-vocab-heads-asymmetric-mtp (`paper/oz_cert_mtp_head.alphaxiv.json`, status `published`, pure-`OM-2` `omsci_alphaxiv` gated with `ai_disclosure`)

```yaml
audit_metadata:
  lean_files_passed: 1
  lean_files_total: 1
  theorems_passed: 9
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Quot.sound]
  negative_control: refuted (7 pure-OM-2 runtime negative controls + 1-bit tamper rc=61 + cross-paper mismatch rc=61 + unconfirmed LIVE0/PUBX0 rc=67 + 4 Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_heuristic_top1_misses_exact_argmax", refuted: true }
    - { name: "neg_ctrl_omitting_higham_gamma_unsound", refuted: true }
    - { name: "neg_ctrl_uncertified_verify_corrupts_output", refuted: true }
    - { name: "neg_ctrl_swapped_concat_mismatch", refuted: true }
```
