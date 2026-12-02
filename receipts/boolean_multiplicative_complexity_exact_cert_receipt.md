---
paper_stem: boolean_multiplicative_complexity_exact_cert
date: 2026-12-01
author: "Stapleton, M. Drake"
orcid: "0009-0002-6890-7111"
compute_scope: "CPU_ONLY_GRACE_AND_APPLE_SILICON"
lean_file: proofs/BooleanMultiplicativeComplexityLaw.lean
lean_versions: ["4.32.2", "4.36.0"]
lean_theorems: 40
sorry_count: 0
native_decide_count: 0
axioms: [propext, Quot.sound]
broken_model_controls: ["neg_ctrl_1_and4_no_2and_tree", "neg_ctrl_2_maj4_no_2and_tree", "neg_ctrl_3_mod3_4_no_2and_tree", "neg_ctrl_4_maj5_no_2and_tree", "neg_ctrl_5_mod3_5_no_3and_tree", "neg_ctrl_6_and6_no_4and_tree", "neg_ctrl_7_det2_1and_refuted", "neg_ctrl_8_corrupted_maj5_rejected", "neg_ctrl_9_corrupted_sigma3_4_rejected", "neg_ctrl_10_degree_bound_not_tight_for_det2"]
capsule_path: paper/boolean_multiplicative_complexity_exact_cert.omp
capsule_bytes: 672
capsule_sha256: "37ce75c878284c07c561603eeaeac07e60867eb3815a81619d4de66a0bbb5f77"
omh08_x0: "0xb20cf3d68d364d8a"
root_digest: "0x42c77a6041512357"
overfull_hbox: 0
sole_author_plural_hits: 0
wolfram_used: false
---

# Audit Receipt: `boolean_multiplicative_complexity_exact_cert`

## 1. Lean 4 Dual-Version Formal Verification (`proofs/BooleanMultiplicativeComplexityLaw.lean`)
- **MacBook Lean `4.32.2`:** EXIT 0, 0 warnings, 0 `sorry`, 0 `native_decide`, strictly standard core axioms (`[propext, Quot.sound]`).
- **DGX Spark Lean `4.36.0`:** EXIT 0, 0 warnings, 0 `sorry`, 0 `native_decide`, strictly standard core axioms (`[propext, Quot.sound]`).
- **Theorem & Negative-Control Census:** `40` public theorems, `10` broken-model negative controls (`neg_ctrl_1`..`neg_ctrl_10`), all refuted as expected (impossible sub-degree gate trees for `AND_4, MAJ_4, MOD_3^4, MAJ_5, MOD_3^5, AND_6` refuted, 1-AND circuit for `DET_2` exhaustively refuted, corrupted `MAJ_5` and `Sigma_3^4` circuits rejected, and strict non-tightness of degree bound on `DET_2` proved).
- **Evidence Log:** `experiments/boolean_multiplicative_complexity_exact_cert/lean_dual_version_receipt.txt`.

## 2. Live DGX Spark Grace Pure-`OM-2` Exact `n = 4` Frontier Collider (`src/omsci_bmc_frontier_collider.om`)
- **Hardware Scope:** Honest CPU-only DGX Spark ARM64 Grace (`5 ms` wall time, zero GPU, zero decoupled GEMM).
- **Exhaustive `n = 4` Classification (`65,536` truth tables):** `C0=32`, `C1=1120`, `C2=31616`, `C3=32768`, `total=65536`.
- **Evidence Log:** `experiments/boolean_multiplicative_complexity_exact_cert/spark_n4_exact_frontier.txt`.

## 3. Pure-`OM-2` Static Scan, 3-Node Bit-Exact `.omp` Parity & Fail-Closed Publisher
- **`omega-inspector scan --strict --json`:**
  - `src/omsci_bmc_frontier_collider.om`: `rc=0, CLEAN, max_regs=9, reg_over=0`
  - `src/omsci_bmc_exact_cert.om`: `rc=0, CLEAN, max_regs=12, reg_over=0`
  - `src/omsci_bmc_exact_cert_publish.om`: `rc=0, CLEAN, max_regs=9, reg_over=0, decl_after_fn=0`
- **`omega-inspector verify-capsule --json`:** `rc=0, verdict=PASS, omh08_x0=0xb20cf3d68d364d8a, root_digest=0x42c77a6041512357`.
- **3-Node Bit-Exact `.omp` SHA-256 (`37ce75c878284c07c561603eeaeac07e60867eb3815a81619d4de66a0bbb5f77`):** Identical across MacBook (`a64macos`), DGX Spark (`aarch64`), and Raspberry Pi 5 `hub` (`aarch64`). See `experiments/boolean_multiplicative_complexity_exact_cert/three_node_om2_parity.txt`.
- **Fail-Closed Publisher Controls:** Tampered `.omp` rejected with `rc=61`; `.zenodo.json` wrapped in canonical `{"metadata": {...}}` (`affiliation=AIEN`, `prereserve_doi=true`, `version=1.0.0`); `tectonic` PDF compiled cleanly (`OVERFULL_HBOX: 0`); sole-author first-person singular (`SOLE_AUTHOR_PLURAL_HITS=0`).
