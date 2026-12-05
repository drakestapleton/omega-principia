---
title: "Zero-Wolfram omega-inspector, Lean 4.36.0 & 3-Node Verification Receipt — brouwer_cwc_d12_wave2_world_records (v1.0.1)"
paper_stem: "brouwer_cwc_d12_wave2_world_records"
version: "1.0.1"
oracle_policy: "zero_wolfram_open_oracles_only"
lean_version: "4.36.0 (Spark aarch64), standalone zero-Mathlib"
lean_file: "proofs/BrouwerCwcD12Wave2WorldRecords.lean"
lean_sha256: "25e848312938b16b3a2ca5405891101ba0c7d02d454b3454aec00c52853ba2b6"
theorem_count: 259
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_duplicate_word", "neg_ctrl_wrong_weight", "neg_ctrl_distance_violation", "neg_ctrl_out_of_range_bit", "neg_ctrl_corrupted_champion_word"]
gpu_scope: "FULL_WORKLOAD_GPU_PASS"
workload_kind: "gemm"
payload_bytes: 1638400
gemm_shape: "640x640x32"
gpu_hardware: "NVIDIA Blackwell GB10 (SM121, 48 SMs, 384 warps, driverless ARM SMMUv3/VFIO PID 135635)"
nvidia_mods: 0
xid_delta: 0
dmesg_base: 1518
claims_crypto_security: false
---

# Zero-Wolfram Verification Receipt: `brouwer_cwc_d12_wave2_world_records` (Version 1.0.1)

- **World Records Established (vs. Live Dec 5, 2026 Brouwer `Andw.html` `#d12` + Dot `633`):**
  1. $A(32, 12, 15) \ge 638$ (`+8` vs. live Brouwer `630`, UB `2511`, `203,203` pairs, `min_d=12`, `max_ov=9`, `aff_dim=20`, hex `a32.12.15.638H`).
  2. $A(32, 12, 13) \ge 439$ (`+4` vs. live Brouwer `435`, UB `1497`, `96,141` pairs, `min_d=12`, `max_ov=7`, `aff_dim=20`, hex `a32.12.13.439H`).
  3. $A(30, 12, 15) \ge 309$ (`+5` vs. live Brouwer `304`, UB `894`, `47,586` pairs, `min_d=12`, `max_ov=9`, `aff_dim=10`, hex `a30.12.15.309H`).
  4. $A(29, 12, 12) \ge 129$ (`+8` vs. live Brouwer `121`, UB `298`, `8,256` pairs, `min_d=12`, `max_ov=6`, `aff_dim=20`, hex `a29.12.12.129H`).
  5. $A(28, 12, 11) \ge 71$ (`+6` vs. live Brouwer `65`, UB `147`, `2,485` pairs, `min_d=12`, `max_ov=5`, `aff_dim=20`, hex `a28.12.11.71H`).
  6. $A(27, 12, 11) \ge 58$ (`+4` vs. live Brouwer `54`, UB `90`, `1,653` pairs, `min_d=12`, `max_ov=5`, `aff_dim=11`, hex `a27.12.11.58H`).
- **Static Purity (`omega-inspector scan --strict --json`):** `7/7` `.om` files passed (`rc=0`, `reg_over=0`, `call_cycles=0`).
- **Three-Node Bit-Exact `OMSC01` Capsule Parity (`paper/brouwer_cwc_d12_wave2_world_records.omp`, 672-byte capsule):**
  - `SHA-256`: `3c447b1c8ec09e6dbcd617faf5f999e5cb7e17d4888f5c738a44d37e5791c0ef`
  - `x0 = 0x3c97f56dc0e26c0d`, `root = 0x3270df142beca316`
  - Apple Silicon MacBook (`a64macos`), NVIDIA DGX Spark (`a64linux`), Raspberry Pi 5 `hub` (`a64linux`): bit-exact parity, `omega-inspector verify-capsule` `rc=0` (`PASS`), 1-bit tamper `rc=61` (`REJECT`), S9 publisher tamper/swap `rc=61` (`0` bytes emitted).
- **Lean 4.36.0 (`proofs/BrouwerCwcD12Wave2WorldRecords.lean`, zero Mathlib):** `EXIT_CODE=0`, `259` verified theorems, `0 sorry`, `0 native_decide`; `#print axioms` strictly subsets of `[propext, Classical.choice, Quot.sound]`; `5/5` broken-model negative controls refuted.
- **Live 48-SM Blackwell GB10 Silicon (`experiments/brouwer_cwc_records/records/gb10_wave2_consolidated.log`):** Exact `HMMA.16816.F32.BF16` Gram-matrix verification across all 6 world-record codes (`GB10_GRAM_VERIFY_PASS diffs=0`, `fault=0x00000000`, `workload_kind=gemm`, `payload_bytes=1638400`, `gemm_shape=640x640x32`, `nvidia_mods=0`, `XID_DELTA=0`, `scope=FULL_WORKLOAD_GPU_PASS`).
