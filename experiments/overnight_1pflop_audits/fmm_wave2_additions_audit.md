# Independent Adversarial 6-Gate Audit Dossier: `fmm_wave2_additions`

- **Audited by:** `verifier` (independent adversarial auditor; read-only on hunter workspace)
- **Audit UTC:** `2026-12-02T05:22Z`
- **Overall Verdict:** **PASS (`6/6` GATES PASSED ON FIRST AUDIT)**
- **Submission Lane:** `fmm-hunter` Wave 2 — **2 Strictly Deeper Ternary ($\mathbb{Z}_T = \{-1,0,+1\}$) FMM Additive-Complexity World Records** (100% non-colliding paths; Wave 1 Paper #110 pinned files verified untouched!)
- **Oracles Used (Zero Wolfram):**
  1. Live Dec 2, 2026 `dronperminov/FastMatrixMultiplication` `docs/additions.md` (`sha256=fc180081...`) + exact upstream `Scheme.from_reduced()` / `validate()` Brent convention
  2. Independent from-scratch stdlib Python 3 straight-line DAG + exact integer Brent tensor verifier (`10,000` + `16,384` tensor entries, `50` random integer matmuls per scheme, `4/4` sign-flip negative controls per scheme, bit-exact JSON $\leftrightarrow$ `_UVW.txt` $\leftrightarrow$ `FmmWorldRecordsWave2.lean` parity)
  3. Spark Lean 4.36.0 (`flock /tmp/overnight_1pflop_lean.lock nice -n 19 ~/.elan/bin/lean -j 1`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, zero Mathlib)
  4. `~/.local/bin/omega-inspector scan --strict --json` (`13/13` `.om` files CLEAN, `reg_over=0, call_cycles=0`) + audit of `polish_6way.py` (pure-`.om` orchestrator only)
  5. Read-only Spark `~/handoffs/BOARD.md` + `PID 105072` check + `omega-receipt-lint` (`receipt-lint-cli.js check`)

---

## Summary of Verified Wave 2 Live Dec 2, 2026 World Records

| Format | Rank $R$ | Ring | Live Dec 2, 2026 Record (`docs/additions.md`) | Wave 1 Paper #110 (`10.5281/zenodo.24738562`) | Verified Wave 2 World Record | Delta vs Live / vs Wave 1 | U / V / W Split | Witness File |
|---|---:|---|---:|---:|---:|---|---|---|
| `4x5x5` | `76` | $\mathbb{Z}_T$ | **`268`** (`67/78/123`, `naive=727`) | `264` (`naive=620`) | **`258`** (`naive=618`) | **`-10` reduced (`-109` naive) / `-6` vs W1** | `66 / 70 / 122` | `experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x5x5_m76_cr258_ZT.json` |
| `4x4x8` | `96` | $\mathbb{Z}_T$ | **`330`** (`74/98/158`, `naive=906`) | `326` (`naive=777`) | **`323`** (`naive=815`) | **`-7` reduced (`-91` naive) / `-3` vs W1** | `74 / 93 / 156` | `experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x4x8_m96_cr323_ZT.json` |

---

## Gate-by-Gate Evidence

- **Wave 1 Immutability:** Confirmed byte-for-byte SHA-256 unchanged on `WR_4x5x5_m76_cr264_w6_ZT.json`, `WR_4x4x8_m96_cr326_w6_ZT.json`, and `FmmWorldRecords.lean`.
- **Gate 1 & 2 (Live Scoreboard + Independent Brute-Force + Negative Controls):**
  - `WR_wave2_4x5x5_m76_cr258_ZT.json`: acyclic DAG, entries strictly `{-1, 0, +1}`, exact recomputed `reduced=258 (66/70/122)` < live `268`, `naive=618`, exact Brent equations **`0` mismatches across all `10,000` tensor entries** (`100` ones, `9,900` zeros), `50/50` random integer matmuls exact, `4/4` sign-flip negative controls caught, bit-exact match against `_UVW.txt` and `FmmWorldRecordsWave2.lean`.
  - `WR_wave2_4x4x8_m96_cr323_ZT.json`: acyclic DAG, entries strictly `{-1, 0, +1}`, exact recomputed `reduced=323 (74/93/156)` < live `330`, `naive=815`, exact Brent equations **`0` mismatches across all `16,384` tensor entries** (`128` ones, `16,256` zeros), `50/50` random integer matmuls exact, `4/4` sign-flip negative controls caught, bit-exact match against `_UVW.txt` and `FmmWorldRecordsWave2.lean`.
- **Gate 3 (Zero-Mathlib Semantic Lean 4.36.0 on Spark):**
  - `experiments/overnight_1pflop_fmm/FmmWorldRecordsWave2.lean` (`1,085` lines, `sha256=2718edf148f2a7eb55d30d8e0b86f1b96414a4a10ee9e78c1fced3f181da88c2`): `0` forbidden tokens, `0` Mathlib, semantic core lines `6..588` verified character-identical to Wave 1 `FmmWorldRecords.lean` (`namespace FmmWorldRecordsWave2`).
  - Compiled cleanly on Spark (`flock /tmp/overnight_1pflop_lean.lock nice -n 19 ~/.elan/bin/lean -j 1`): `EXIT_CODE=0`, `27` theorems, all `#print axioms` strictly subsets of `{propext, Classical.choice, Quot.sound}` (`wr_w2_4x5x5_cr258_beats_live_2026_record` & `wr_w2_4x4x8_cr323_beats_live_2026_record` depend on **zero axioms**!).
  - Concrete universal semantic theorems verified via `#check`: `wr_w2_4x5x5_cr258_semantic_matmul`, `wr_w2_4x4x8_cr323_semantic_matmul` (`∀ A B a c, evalDagMatmul ... A B a c = exactMatmulEntry ... A B`) + `5/5` broken-model `neg_ctrl_1..5` refuted.
- **Gate 4 (`omega-inspector` + Purity):** All `13/13` `.om` files in `experiments/overnight_1pflop_fmm/src/` pass `--strict --json` (`rc=0, verdict=CLEAN, reg_over=0, call_cycles=0`), zero C/C++/CUDA files; inspected `polish_6way.py` on Spark confirming it is strictly a `nice -n 19` orchestrator invoking pure-`.om` binaries + Tellegen transpose verifier (zero Python search/discovery).
- **Gate 5 (Live GB10 Silicon Telemetry):** Verbatim receipt `experiments/overnight_1pflop_fmm/receipts/gb10_wave2_receipt.log` matches Spark byte-for-byte (`sha256=d1ceacf7effdfb7075fa5cf08f54f72eda211a57b57f4e4da23272aeb8901257`), paired `CLAIM`/`RELEASE` in `~/handoffs/BOARD.md` lines `310-311` (`2026-12-02T05:19:52Z`–`05:19:53Z`), `PID 105072` untouched (`ELAPSED 13:53:38`), `DMESG_BEFORE=2973`, `DMESG_AFTER=2973`, **`XID_DELTA=0`**, **`fault=0x0`**, exact `HMMA.16816` (`4x5x5` `diffs=0, 152576 B, neg_ctrl=1`; `4x4x8` `diffs=0, 169984 B, neg_ctrl=8`) + 48-SM `OMMA.SF.SP.168128` Stage B/C sweep on real Wave 2 `4x5x5 WR258` (`ternary_nnz=790, payload_bytes=524288`, peak **`977.167 TFLOP/s` = `0.977 PFLOP/s`**, median `974.170 TFLOP/s`, `230.897 TFLOP` executed, `FULL_WORKLOAD_GPU_PASS`). `omega-receipt-lint` exits `0` (`errorCount: 0, warnCount: 0`).

---

## Pinned SHA-256 Manifest (Wave 2 Additions for `@publisher`)

```text
7f26b9ecb6e70d955f834ff82697acf2dfb8f2040c631003fa21cf7d3bd42375  experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x5x5_m76_cr258_ZT.json
780c9fed200f22a3c16d7ef5304bf40cda3c4ce16234192172a535746dd24286  experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x5x5_m76_cr258_ZT_UVW.txt
faa814eb531919765c5f4b3d5412f015cc1e31be5a060dc244e2b8f55bfd28bf  experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x5x5_m76_cr258.fmm
fd3fc1fb1fb83f1e5f5e459016eb95e56fc70eca99ea01dcfd81bd355820fe27  experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x4x8_m96_cr323_ZT.json
20712855a74287b1db57bade33c1e69895d516e39312b07aee5c330b40fc51ca  experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x4x8_m96_cr323_ZT_UVW.txt
56407168515064144977cfe1334864f5cd1d8afcf05a8469f8b22075bb61973b  experiments/overnight_1pflop_fmm/schemes/WR_wave2_4x4x8_m96_cr323.fmm
2718edf148f2a7eb55d30d8e0b86f1b96414a4a10ee9e78c1fced3f181da88c2  experiments/overnight_1pflop_fmm/FmmWorldRecordsWave2.lean
d1ceacf7effdfb7075fa5cf08f54f72eda211a57b57f4e4da23272aeb8901257  experiments/overnight_1pflop_fmm/receipts/gb10_wave2_receipt.log
cce271eb0c01b7c5fb6d2fe89a988ba77096a2b1f0ef9102e498047bd7681c14  experiments/overnight_1pflop_fmm/receipts/lean_wave2_receipt.log
4a81b226903915a0d6b735e6299278a2e6787cc8230d503d4354813169351892  experiments/overnight_1pflop_fmm/receipts/static_and_py_wave2_receipt.log
406907fa4eb1d7ba4ed63b9f056e66184a892da800945db5821f1fd55c07ef64  experiments/overnight_1pflop_fmm/src/fmm_bp_orbit_v2.om
fdc33a6e3eb062221bd768d071493caab04c7d10ad152f5b103ef31bc72ab186  experiments/overnight_1pflop_fmm/src/fmm_bp_orbit_v3.om
dfab3de82acb17fe6d5a92c361f9ab481a9c4b055ddc89435189a9c868647d89  experiments/overnight_1pflop_fmm/src/fmm_bp_pentary_collider.om
03526d72286dcd99539b12afa9b302b1ec7b64adbf094cd116542ccdfce2c385  experiments/overnight_1pflop_fmm/src/fmm_rank_collider.om
```
