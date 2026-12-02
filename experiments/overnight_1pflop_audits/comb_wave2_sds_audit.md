# Independent Adversarial 6-Gate Audit Dossier: `comb_wave2_sds`

- **Audited by:** `verifier` (independent adversarial auditor; read-only on hunter workspace)
- **Audit UTC:** `2026-12-02T05:17Z`
- **Overall Verdict:** **PASS (`6/6` GATES PASSED ON FIRST AUDIT)**
- **Submission Lane:** `comb-hunter` Wave 2 — **8 brand-new, 100% disjoint Live-2026 Open Exponent-8 and Exponent-16 Order-64 Signed Difference Set World Records `SDS(64, k, λ, G)`** (bringing the verified SDS campaign total to **29 live Dec 2, 2026 open records**, completing **all 9/9 Kraemer-bound `exp(G) <= 16` abelian groups of order 64** for both `(64,22,6)` and `(64,18,2)`, plus **8/9** for `(64,46,30)`).
- **Oracles Used (Zero Wolfram):**
  1. Live Dan Gordon LJCR `dmgordo/signed-difference-sets/sds.json` (`70,543` entries, `HTTP 200`) + disjointness check against Wave 1 (`21` records)
  2. Independent from-scratch stdlib Python 3 signed-pair difference & group autocorrelation verifier (`8/8 PASS`, `40/40` adversarial negative controls rejected, bit-exact parity with `CombWorldRecordsW2.lean`)
  3. Spark Lean 4.36.0 (`flock /tmp/overnight_1pflop_lean.lock nice -n 19 ~/.elan/bin/lean -j 1`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, zero Mathlib)
  4. `~/.local/bin/omega-inspector scan --strict --json` (`10/10` `.om` files CLEAN, `reg_over=0, witt_xor_guard=0`)
  5. Read-only Spark `~/handoffs/BOARD.md` + `PID 105072` check + `omega-receipt-lint` (`receipt-lint-cli.js check`)

---

## Summary of All 8 Verified Wave 2 Live Dec 2, 2026 Open SDS World Records

Witness file: `experiments/overnight_1pflop_comb/records/sds_live2026_records_w2.json` (`sha256=6cfb12d0ecd59803671bedfbc87d82c3d1d16af27adf7f2d86848010f382be4a`)

| # | LJCR Key | Family $(v, k, \lambda)$ | $(\|P\|, \|N\|)$ | Exponent | Live Dec 2, 2026 LJCR Status | Disjoint from W1 | Independent Brute-Force & Neg-Ctrl | Lean 4.36.0 Theorem |
|---:|---|---|---|---:|---|---|---|---|
| W2-1 | `SDS(64,22,6,[8,8])` | `(64, 22, 6)` | `(21, 1)` | `8` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_01_SDS_64_22_6_G_8_8` |
| W2-2 | `SDS(64,22,6,[4,16])` | `(64, 22, 6)` | `(21, 1)` | `16` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_02_SDS_64_22_6_G_4_16` |
| W2-3 | `SDS(64,22,6,[2,2,16])` | `(64, 22, 6)` | `(21, 1)` | `16` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_03_SDS_64_22_6_G_2_2_16` |
| W2-4 | `SDS(64,18,2,[8,8])` | `(64, 18, 2)` | `(15, 3)` | `8` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_04_SDS_64_18_2_G_8_8` |
| W2-5 | `SDS(64,18,2,[4,16])` | `(64, 18, 2)` | `(15, 3)` | `16` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_05_SDS_64_18_2_G_4_16` |
| W2-6 | `SDS(64,18,2,[2,2,16])` | `(64, 18, 2)` | `(15, 3)` | `16` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_06_SDS_64_18_2_G_2_2_16` |
| W2-7 | `SDS(64,46,30,[8,8])` | `(64, 46, 30)` | `(45, 1)` | `8` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_07_SDS_64_46_30_G_8_8` |
| W2-8 | `SDS(64,46,30,[4,16])` | `(64, 46, 30)` | `(45, 1)` | `16` | **`Open`** | Yes | `PASS (0 bad, 5/5 neg)` | `wr_w2_08_SDS_64_46_30_G_4_16` |

---

## Gate-by-Gate Evidence

- **Gate 1 (Live Scoreboard):** All `8/8` keys confirmed `"status": "Open"` in live Dan Gordon LJCR `sds.json`, `0` overlap with Wave 1 (`21` records), `0` overlap with He–Wu Aug 2026 (`arXiv:2608.22936`).
- **Gate 2 (Independent Brute-Force + Negative Controls):** Verified all `8/8` via BOTH exact signed-pair differences AND exact abelian autocorrelation over $\prod \mathbb{Z}_{m_i}$ (`0` bad diffs), exact `P_indices`/`N_indices` $\leftrightarrow$ `P_coords`/`N_coords` bijection, bit-exact match with `CombWorldRecordsW2.lean` `vec_w2_01..08`, and `40/40` adversarial negative controls (`5` per record) rejected.
- **Gate 3 (Spark Lean 4.36.0):** `experiments/overnight_1pflop_comb/CombWorldRecordsW2.lean` (`321` lines, `sha256=c3c949a709adf6c7a0f3900b6bb3c42597de413ce4919fecc9f482bd7b1e3ba1`): `0` forbidden tokens, `0` Mathlib, `EXIT_CODE=0` on Spark (`lean -j 1` under `flock`), `34/34` `#print axioms` lines strictly subsets of `{propext, Classical.choice, Quot.sound}`; identical semantic core (`IsSignedDifferenceSet` + `checkSDSTree_sound`) verified via `diff` against `CombWorldRecords.lean`; all `8/8` `wr_w2_01..08` theorems inhabit literal `IsSignedDifferenceSet` + `5/5` literal `¬ IsSignedDifferenceSet` negative controls on exponent-16 `SDS(64,22,6,[4,16])`.
- **Gate 4 (`omega-inspector`):** All `10/10` `.om` files in `experiments/overnight_1pflop_comb/` (including new `comb_gb10_sds_collider_v2.om` and `comb_gb10_sds_sym.om`) pass `--strict --json` (`rc=0, verdict=CLEAN, reg_over=0, call_cycles=0, witt_xor_guard=0`), zero C/C++/CUDA files.
- **Gate 5 (Live GB10 Silicon Telemetry):** Verbatim receipt `experiments/overnight_1pflop_comb/receipts/gb10_wave2_receipt.log` matches Spark byte-for-byte (`sha256=670997ee212105a392d23290c0f9e8f6733dfa8a4df8ed58674562d279eace2c`), paired `CLAIM`/`RELEASE` in Spark `~/handoffs/BOARD.md` lines `289-309` (`2026-12-02T05:14:29Z`–`05:14:32Z`), `PID 105072` untouched (`ELAPSED 13:47:58`), `dmesg_lines_before=2973`, `dmesg_lines_after=2973`, **`XID_DELTA=0`**, **`fault=0x00000000`**; live `HMMA.16816` replays on `[8,8]`/`[4,16]` (`diffs=0`, `106,496 B`, `SELF_VERIFY=PASS`, `FULL_WORKLOAD_GPU_PASS`) + wall-clock-guarded `max(lres[0], host_ns)` 48-SM `OMMA.SF.SP.168128` Stage B/C sweep (`524,288 B`, peak **`873.969 TFLOP/s` = `0.873 PFLOP/s`**, `138.538 TFLOP`, `FULL_WORKLOAD_GPU_PASS`). `omega-receipt-lint` exits `0` (`errorCount: 0, warnCount: 0`).

---

## Pinned SHA-256 Manifest (Wave 2 Additions for `@publisher`)

```text
6cfb12d0ecd59803671bedfbc87d82c3d1d16af27adf7f2d86848010f382be4a  experiments/overnight_1pflop_comb/records/sds_live2026_records_w2.json
c3c949a709adf6c7a0f3900b6bb3c42597de413ce4919fecc9f482bd7b1e3ba1  experiments/overnight_1pflop_comb/CombWorldRecordsW2.lean
670997ee212105a392d23290c0f9e8f6733dfa8a4df8ed58674562d279eace2c  experiments/overnight_1pflop_comb/receipts/gb10_wave2_receipt.log
40fc042a71efd474f282e27329f67b8ae68eab5372f8389b3842e06238cdf5f7  experiments/overnight_1pflop_comb/receipts/lean_wave2_receipt.log
93856e83995c818809862b01ad2535685dac3fdd0fc29e5d70aa97a17b5479e9  experiments/overnight_1pflop_comb/receipts/static_and_py_wave2_receipt.log
9f2e46d778ab766f85d97f1198b7825c0c9d33aba7a4c7363d800292ac9591d2  experiments/overnight_1pflop_comb/comb_gb10_sds_collider_v2.om
11abf64eea231aeedf67e1e608e59d8c870a9be21eb54c8c8ad8aaba5b509bf7  experiments/overnight_1pflop_comb/comb_gb10_sds_sym.om
3ae9101be089393715806ec48a6f1429aa1b4f255420c8a6fd2e7c3f3a6eabe6  experiments/overnight_1pflop_comb/comb_gb10_1pflop_omma.om
```
