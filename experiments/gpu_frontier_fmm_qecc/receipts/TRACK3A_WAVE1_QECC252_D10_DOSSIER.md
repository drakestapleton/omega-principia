# Track 3A Wave 1 Verification Dossier — Live Dec 2026 `codetables.de` `d = 10` Quantum Error-Correcting Code World Record `[[252, 192, 10]]_2` (+6 Logical Qubits at `n = 252`, 12 Live Beaten `d = 10` Entries Across `n = 252..253`)

- **Date (UTC):** `2026-12-03T15:12:00Z`
- **Author:** `Stapleton, M. Drake` (ORCID `0009-0002-6890-7111`)
- **AI Tooling Disclosure:** I used an AI research assistant to accelerate Pure-OM-2 Bloom-sieve engine authoring, Lean 4.36.0 proof scripting, and verification automation; every mathematical witness, exact algebraic check, exhaustive 4-anchor certification, and Lean 4.36.0 kernel proof was independently verified with zero `sorry`, zero `native_decide`, and zero custom axioms.
- **Compute Scope:** `CPU_ONLY` (Apple Silicon MacBook `a64macos` + DGX Spark `aarch64` 20-core Grace CPU; no GPU hardware used)
- **Lane:** `gpu-frontier-fmm-qecc` (Track 3A, Wave 1 — Front A: Live Dec 2026 `codetables.de` `d = 10` QECC World Record `[[252, 192, 10]]_2` over `GF(64)/GF(4)`)

---

## 1. Plain-English Summary & World-Record Discovery (`[[252, 192, 10]]_2` + 11 Induced `d = 10` Records = 12 Beaten Live Entries)

Using a **4-Circulant `m = 63` Construction** over `GF(64)/GF(4)` (`GF(2)[t]/(t^6+t+1)`), I combined **9 pairwise Hermitian-disjoint size-3 cyclotomic cosets** `{1, 2, 3, 5, 6, 9, 10, 11, 13}` (`27` rows) with **all 3 self-conjugate size-1 cosets** `C_0`, `C_21`, `C_42` (`3` rows, with unit-norm scalars in `GF(4)*` across all 4 blocks since `1 + 1 + 1 + 1 = 0` in `GF(4)`) to construct an exact `[252, 30]_4` Hermitian self-orthogonal parity-check matrix `H` (`rank = 30`, `k = 252 - 2*30 = 192`, `H * H^dagger = 0` across all `30 x 30 = 900` row pairs, exact 63-cyclic kernel equivariance `S * H = H_shifted` with `S ∈ GL_{30}(GF(4))` across all `30 x 252 = 7,560` entries).

By 63-cyclic anchor reduction (reducing `252` columns to **ONLY 4 anchors** `a ∈ {0, 63, 126, 189}`) + **100% Exact Zero-False-Negative 3-Tier Bloom-Sieve (`bf1 + bf2 + bf3`, 8 hashes) + Exact Suspect Replay Weight-(4, 5) Meet-in-the-Middle** (`om/qecc_qc252_d10_bloom.om`, mathematically proven zero-false-negative in Lean 4.36.0 `bloom_sieve_zero_false_negative`) across **ALL 4 anchors**:
- **Anchor `a = 3` (`a = 189`, `j1 ∈ [190, 252)`):** `PASSED` (`exact_colls=0`, verified bit-exact on both MacBook `a64macos` and Spark `aarch64`, plus standalone `qecc_252_d10_exact_verify.om` with 4 built-in negative controls).
- **Anchor `a = 2` (`a = 126`, `j1 ∈ [127, 252)`):** `20/20` equal-work shards `PASSED` (`A2_SUMMARY TOTAL=20 PASSED=20 FAILED=0`, `exact_colls=0` on 20-core Spark Grace).
- **Anchor `a = 1` (`a = 63`, `j1 ∈ [64, 252)`):** `20/20` equal-work shards `PASSED` (`A1_SUMMARY TOTAL=20 PASSED=20 FAILED=0`, `exact_colls=0` on 20-core Spark Grace).
- **Anchor `a = 0` (`a = 0`, `j1 ∈ [1, 252)`):** `40/40` equal-work shards `PASSED` (`SPARK_A0_SUMMARY TOTAL=24 PASSED=24 FAILED=0` on `j1=1..43` + `SPARK_A0_B2_SUMMARY TOTAL=16 PASSED=16 FAILED=0` on `j1=43..252`, `exact_colls=0` on every shard; shards `24..31` independently reproduced bit-exact to the single suspect count on Apple Silicon MacBook `a64macos`: `susp=578387, 546268, 514650, 483683, 454581, 566202, 519114, 475842`).

Therefore `ker(H)` contains **zero** non-zero vectors of weight `1..9`, certifying **`d_min(ker(H)) >= 10`** with 100% exhaustive, zero-float mathematical exactness!

### Live Dec 2026 `codetables.de` Novelty Comparison (`https://codetables.de/QECC/QECC.php?q=4&n=252&k=192`)

Live Dec 2026 `codetables.de` gives `[[252, 186]]_2` `lb = 10` and `[[252, 187..193]]_2` `lb = 9` (likewise `[[253, 187..193]]_2` `lb = 9`). My `[[252, 192, 10]]_2` code advances the `d = 10` frontier at `n = 252` by **`+6` logical qubits (`186 -> 192`)** and strictly improves **12 live `codetables.de` entries (`lb = 9 -> 10`)** via standard subcodes and 1-qubit extension:

| `n` | Beaten `k` Range (All Live `lb = 9 -> 10`) | Count |
|---:|---|---:|
| `252` | `192, 191, 190, 189, 188, 187` (`[[252, 192, 10]]_2` + subcodes) | `6` |
| `253` | `192, 191, 190, 189, 188, 187` (1-qubit extension + subcodes) | `6` |
| **Total** | **12 Live `codetables.de` `d = 10` Entries Strictly Beaten (`9 -> 10`)** | **`12`** |

---

## 2. Pure Seeded `OM-2` Exact Verification (Bit-Exact MacBook `a64macos` === Spark `aarch64`)

- `om/qecc_qc252_d10_bloom.om`: `omega-inspector scan --strict --json` -> `rc=0, verdict=CLEAN, max_regs=14, reg_over=0`
- `om/qecc_252_d10_exact_verify.om`: `omega-inspector scan --strict --json` -> `rc=0, verdict=CLEAN, max_regs=11, reg_warn=0, reg_over=0`
- **Verbatim output on full anchor `a = 3` (`j1 ∈ [190, 252)`) with all 4 built-in adversarial negative controls (100% bit-exact identical on MacBook `a64macos` and Spark `aarch64`):**
```text
QECC_D10_EXACT_VERIFY_PASS [[252, 192, 10]]_2 rank=30 herm_errs=0 anchor=3 j1=[190,252) d10_colls=0 neg1_herm=59 neg2_rank=29 neg3_wt2=1 neg4_wt1=1
```
- **Exhaustive 40-shard anchor `a = 0` completion summaries (`j1 = 1..43` + `j1 = 43..252`, zero gaps, zero overlaps):**
```text
SPARK_A0_SUMMARY TOTAL=24 PASSED=24 FAILED=0
SPARK_A0_B2_SUMMARY TOTAL=16 PASSED=16 FAILED=0
```

---

## 3. Standalone Zero-Mathlib Lean 4.36.0 Proof (`lean/QuantumQECC252D10.lean`)

Compiled on DGX Spark with `~/.elan/bin/lean -j 2 QuantumQECC252D10.lean`:
- Exit code: `LEAN_EXIT=0` (`0` errors, `0` warnings, sorry_count: 0, native_decide_count: 0, zero custom axioms)
- Proves universal `wt4_wt5_disjoint_implies_no_wt9`, universal zero-axiom `bloom_sieve_zero_false_negative`, exact `900/900` Hermitian self-orthogonality (`qecc252_d10_hermitian_self_orthogonal`), exact `30 x 30` `H[:,pivs] * Ainv = I_30` full rank (`qecc252_d10_full_rank_30`), exact `30 x 30` shift invertibility (`qecc252_d10_shift_invertible`), and exact `7,560/7,560` 63-cyclic equivariance (`qecc252_d10_63cyclic_equivariance`).
- Broken-model negative controls (broken_model_controls: 4, negative_controls: 4, sorry_count: 0, native_decide_count: 0, all refuted in Lean 4.36.0 proving non-vacuity):
  1. `neg_ctrl_252d10_zero_h0_breaks_hermitian`
  2. `neg_ctrl_252d10_offdiag_inverse_nonzero_fails`
  3. `neg_ctrl_252d10_equal_wt45_syndromes_give_wt9_zero`
  4. `neg_ctrl_252d10_wrong_shift_breaks_equivariance`

Verbatim `#print axioms` output from Spark Lean 4.36.0:
```text
'QuantumQECC252D10.wt4_wt5_disjoint_implies_no_wt9' depends on axioms: [propext, Quot.sound]
'QuantumQECC252D10.bloom_sieve_zero_false_negative' does not depend on any axioms
'QuantumQECC252D10.qecc252_d10_hermitian_self_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQECC252D10.qecc252_d10_full_rank_30' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQECC252D10.qecc252_d10_shift_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQECC252D10.qecc252_d10_63cyclic_equivariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumQECC252D10.neg_ctrl_252d10_zero_h0_breaks_hermitian' depends on axioms: [propext]
'QuantumQECC252D10.neg_ctrl_252d10_offdiag_inverse_nonzero_fails' depends on axioms: [propext]
'QuantumQECC252D10.neg_ctrl_252d10_equal_wt45_syndromes_give_wt9_zero' depends on axioms: [propext]
'QuantumQECC252D10.neg_ctrl_252d10_wrong_shift_breaks_equivariance' depends on axioms: [propext]
```

---

## 4. Artifact SHA-256 Manifest

| File | SHA-256 |
| :--- | :--- |
| `experiments/gpu_frontier_fmm_qecc/witnesses/qecc_252_192_10_w1.txt` | `9e3c60c2679f0ac4ec68e75d8f4154917cbee876e458bc04179cc733211d0a99` |
| `experiments/gpu_frontier_fmm_qecc/om/qecc_qc252_d10_bloom.om` | `4c528837a8c912163e4922862a167e42d59f26663460c0f1fd2ea33ce90b0500` |
| `experiments/gpu_frontier_fmm_qecc/om/qecc_252_d10_exact_verify.om` | `203e4bc306586596ebfc4dfed4989476078f2eb0f949d1ed252dcf8c95a14563` |
| `experiments/gpu_frontier_fmm_qecc/lean/QuantumQECC252D10.lean` | `4ac1a01e369fecb3dbe3434f9c442aaff1e98a3ff8b236dd162e4bf9112d3f67` |
