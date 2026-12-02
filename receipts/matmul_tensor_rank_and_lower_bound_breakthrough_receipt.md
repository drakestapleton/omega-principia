---
paper_stem: matmul_tensor_rank_and_lower_bound_breakthrough
date: 2026-12-01
author: "Stapleton, M. Drake"
orcid: "0009-0002-6890-7111"
compute_scope: "CPU_ONLY_20CORE_GRACE"
lean_file: proofs/MatmulTensorRankBreakthroughLaw.lean
lean_versions: ["4.32.2", "4.36.0"]
lean_theorems: 44
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_1_strassen_refutes_lb8", "neg_ctrl_2_hopcroft_kerr_223_refutes_lb12", "neg_ctrl_3_laderman_333_refutes_lb24", "neg_ctrl_4_corrupted_f2_witness_rejected", "neg_ctrl_5_truncated_rank6_rejected", "neg_ctrl_6_illegal_flip_without_shared_w_breaks_identity", "neg_ctrl_7_corrupted_int_strassen_rejected", "neg_ctrl_8_blaser_does_not_beat_paper68_at_n4", "neg_ctrl_9_laderman_does_not_beat_strassen", "neg_ctrl_10_empty_rank0_rejected"]
capsule_path: paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp
capsule_bytes: 672
capsule_sha256: "0ddc5f8d6cd6f38301cb4283fe4f23e8c9466c8b2805a34f4f036c9621071241"
omh08_x0: "0x348bbc46ea3faf96"
root_digest: "0xac8aa4ad88fdf868"
overfull_hbox: 0
sole_author_plural_hits: 0
wolfram_used: false
---

# Audit Receipt: `matmul_tensor_rank_and_lower_bound_breakthrough`

## 1. Lean 4 Dual-Version Formal Verification (`proofs/MatmulTensorRankBreakthroughLaw.lean`)
- **MacBook Lean `4.32.2`:** EXIT 0, 0 warnings, 0 `sorry`, 0 `native_decide`, strictly standard core axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **DGX Spark Lean `4.36.0`:** EXIT 0, 0 warnings, 0 `sorry`, 0 `native_decide`, strictly standard core axioms.
- **Theorem & Negative-Control Census:** `44` public theorems, `10` broken-model negative controls (`neg_ctrl_1`..`neg_ctrl_10`), all refuted as expected (corrupted 1-bit $\mathbb{F}_2$ and sign-flipped $\mathbb{Z}$ Strassen witnesses rejected, truncated rank-6 and empty rank-0 rejected, illegal flip without shared factor counterexample proved, naive lower-bound overclaims and asymptotic reversals refuted as expected).
- **Evidence Log:** `experiments/matmul_tensor_rank_and_lower_bound_breakthrough/lean_dual_version_receipt.txt`.

## 2. Live 20-Core Grace Pure-`OM-2` Flip-Graph Collider (`src/omsci_matmul_flip_collider.om`)
- **Hardware Scope:** Honest CPU-only 20-core ARM64 Grace on DGX Spark (`9,104 ms` wall time across 20 parallel seeds, `>25M` exact $\mathbb{F}_2$ flip-graph and plus-transition moves, zero GPU, zero decoupled GEMM).
- **Discoveries (`brent_f2_ok=1`):** `⟨2,2,2⟩` rank `7` (exact), `⟨2,2,3⟩` rank `11` (exact), `⟨2,3,3⟩` rank `15` (Hopcroft–Kerr match), `⟨3,3,3⟩` rank `23` (Laderman match), `⟨3,3,4⟩` rank `30` (within 1 of Smirnov 29), `⟨4,4,4⟩` rank `49` (Strassen$^2$ baseline).
- **Evidence Logs:** `experiments/matmul_tensor_rank_and_lower_bound_breakthrough/grace_20core_flip_sweep.txt`, `experiments/matmul_tensor_rank_and_lower_bound_breakthrough/grace_seed16_witnesses.txt`.

## 3. Pure-`OM-2` Static Scan, 3-Node Bit-Exact `.omp` Parity & Fail-Closed Publisher
- **`omega-inspector scan --strict --json`:**
  - `src/omsci_matmul_flip_collider.om`: `rc=0, CLEAN, max_regs=11, reg_over=0`
  - `src/omsci_matmul_tensor_rank_lb.om`: `rc=0, CLEAN, max_regs=11, reg_over=0`
  - `src/omsci_matmul_tensor_rank_lb_publish.om`: `rc=0, CLEAN, max_regs=9, reg_over=0, decl_after_fn=0`
- **`omega-inspector verify-capsule --json`:** `rc=0, verdict=PASS, omh08_x0=0x348bbc46ea3faf96, root_digest=0xac8aa4ad88fdf868`.
- **3-Node Bit-Exact `.omp` SHA-256 (`0ddc5f8d6cd6f38301cb4283fe4f23e8c9466c8b2805a34f4f036c9621071241`):** Identical across MacBook (`a64macos`), DGX Spark (`aarch64`), and Raspberry Pi 5 `hub` (`aarch64`). See `experiments/matmul_tensor_rank_and_lower_bound_breakthrough/three_node_om2_parity.txt`.
- **Fail-Closed Publisher Controls:** Tampered `.omp` rejected with `rc=61`; `tectonic` PDF compiled cleanly (`OVERFULL_HBOX: 0`); sole-author first-person singular (`SOLE_AUTHOR_PLURAL_HITS=0`).
