---
title: "Zero-Wolfram omega-inspector, Lean 4.36.0 & 3-Node Verification Receipt — brouwer_cwc_d12_wave2_world_records (v1.0.0)"
paper_stem: "brouwer_cwc_d12_wave2_world_records"
version: "1.0.0"
oracle_policy: "zero_wolfram_open_oracles_only"
lean_version: "4.36.0 (Spark aarch64), standalone zero-Mathlib"
lean_file: "proofs/BrouwerCwcD12Wave2WorldRecords.lean"
lean_sha256: "f459d6f5809d0c84a6a796e8ea4c79e25a88dceb88276b58eb8d028dfafa5f82"
theorem_count: 100
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_duplicate_word", "neg_ctrl_wrong_weight", "neg_ctrl_distance_violation", "neg_ctrl_out_of_range_bit", "neg_ctrl_corrupted_champion_word"]
claims_crypto_security: false
---

# Zero-Wolfram Verification Receipt: `brouwer_cwc_d12_wave2_world_records` (Version 1.0.0)

- **World Records Established (vs. Live Dec 5, 2026 Brouwer `Andw.html` `#d12` + Dot `633`):**
  1. $A(32, 12, 15) \ge 638$ (`+8` vs. live Brouwer `630`, UB `2511`, `203,203` pairs, `min_d=12`, `max_ov=9`, `aff_dim=20`, hex `a32.12.15.638H`).
  2. $A(32, 12, 13) \ge 439$ (`+4` vs. live Brouwer `435`, UB `1497`, `96,141` pairs, `min_d=12`, `max_ov=7`, `aff_dim=20`, hex `a32.12.13.439H`).
- **Static Purity (`omega-inspector scan --strict --json`):** `6/6` `.om` files passed (`rc=0`, `verdict=CLEAN`, `reg_over=0`, `call_cycles=0`).
- **Three-Node Bit-Exact `OMSC01` Capsule Parity (`paper/brouwer_cwc_d12_wave2_world_records.omp`, 672-byte capsule):**
  - `SHA-256`: `fe516c82154c98a0c3f07813fe62657e4017dc9e8a7263455d60b5dc95487315`
  - `x0 = 0x2fed4899612e5d69`, `root = 0x8d4157ec4608d9bc`
  - Apple Silicon MacBook (`a64macos`), NVIDIA DGX Spark (`a64linux`), Raspberry Pi 5 `hub` (`a64linux`): bit-exact parity, `omega-inspector verify-capsule` `rc=0` (`PASS`), 1-bit tamper `rc=61` (`REJECT`), S9 publisher tamper/swap `rc=61` (`0` bytes emitted).
- **Lean 4.36.0 (`proofs/BrouwerCwcD12Wave2WorldRecords.lean`, zero Mathlib):** `EXIT_CODE=0`, `100` verified theorems, `0 sorry`, `0 native_decide`; `#print axioms` strictly subsets of `[propext, Classical.choice, Quot.sound]`; `5/5` broken-model negative controls refuted.
