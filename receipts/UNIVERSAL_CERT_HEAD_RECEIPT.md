# Verification & Publication Receipt: `oz_universal_cert_head` (17-Model Universal Study)

- **Title:** Universal Sub-Gigabyte Certified Vocabulary Heads Across 17 Open-Weight and Sovereign Models: Scaling Law, 256-Expert MoE-MTP, and Pure-Omega Verification
- **Sole Human Author:** M. Drake Stapleton (AIEN, ORCID `0009-0002-6890-7111`)
- **Date:** 2026-11-29
- **OMSC01 Capsule:** `paper/oz_universal_cert_head.omp` (`672` bytes, `omh08_x0=0xa83906abaac49928`, `root_digest=0x5ad72301a61d3a2d`)
- **Cross-Platform Bit-Exact `.omp` SHA-256 (macOS ARM64 == DGX Spark Linux AArch64):**
  `7f812651b1f458e928ba064373c5e06daa772c4fb8988f5fe0805583f227d41e`

## 1. Lean 4 Formal Verification (`proofs/UniversalCertHeadZoo.lean`)
- Toolchain: Lean 4 (`leanprover/lean4:v4.35.0`, Spark `~/workspace/lean-verify/LeanVerify/UniversalCertHeadZoo.lean`)
- Verdict: `PASS` (`11/11` theorems, `lean_verify` `trust: "standard"`, `non_standard_axioms: []`, `warnings: []`)
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Quot.sound]

## 2. Empirical 17-Model Sweep & Universal Pure-OM-2 Engine (`MEASURED`, Grace CPU)
- **Total Models Verified:** `17` real checkpoints across `12` model families (`2,322 / 2,322` certified exact greedy argmax parity across all bit-widths `b = 8, 7, 6, 5, 4`; zero net Spark disk growth, `786G` free before and after).
- **Sub-Gaussian Scaling Law (`WolframLanguageEvaluator`):** Pearson `r = 0.97738` (`R^2 = 0.95527`, mean ratio `1.092`) across $V \in [4{,}096, 248{,}320]$ and $D \in [384, 5{,}120]$ (`receipts/wolfram_universal_cert_head.md`).
- **40L 256-Expert MoE + MoE-MTP (`Qwen3.6-35B-A3B-FP8`):** `int6-g128` (`0.3914 GB`, `-61.52%`) mean `|C| = 3.89` (max `21`), `122/122` exact; MoE-MTP `int8` `120/120`, `int6` `118/120`, `int4-g128` `115/120` (`87/120 = 72.50%` accept vs `85/120 = 70.83%` BF16; swapped `[h, e]` control `0/120`).
- **Universal Pure Seeded `OM-2` Engine (`src/omsci_universal_cert_head.om` -> `~/.local/bin/omega-cert-head`, `15 KB` static AArch64 ELF, zero C/Python):** `7/7` Tier-1 architectures passed (`56/56` exact in `int8` and `int6`).
- **Scope Note:** All measurements ran on DGX Spark 20-core Grace CPU (zero GPU workload claimed).

## 3. Live Publication Links
- Zenodo DOI: `10.5281/zenodo.24662643` (https://zenodo.org/records/24662643)
- alphaXiv URL: https://www.alphaxiv.org/abs/2611.universal-6bit-certified-vocab-heads-17-models

```yaml
audit_metadata:
  lean_files_passed: 1
  lean_files_total: 1
  theorems_passed: 11
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Quot.sound]
  negative_control: refuted (7 pure-OM-2 runtime negative controls + 1-bit tamper rc=61 + cross-paper mismatch rc=61 + unconfirmed LIVE0/PUBX0 rc=67 + 4 Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_fixed_top128_overflow_unsound", refuted: true }
    - { name: "neg_ctrl_wrong_dim_gamma_underestimates", refuted: true }
    - { name: "neg_ctrl_uncertified_int4_verify_mismatch", refuted: true }
    - { name: "neg_ctrl_moe_mtp_swapped_concat", refuted: true }
```
