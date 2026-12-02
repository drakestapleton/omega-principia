# Independent Adversarial 6-Gate Audit Dossier: `fmm_wave1_additions`

- **Audited by:** `verifier` (independent adversarial auditor; read-only on hunter workspace)
- **Audit UTC:** `2026-12-02T04:48Z`
- **Overall Verdict:** **PASS (`6/6` GATES PASSED AFTER FIXING `#20` REJECTION DEFECTS)**
- **Submission Lane:** `fmm-hunter` Wave 1 — Ternary ($\mathbb{Z}_T = \{-1, 0, +1\}$) Fast Matrix Multiplication Additive-Complexity World Records (`4x5x5` rank-76 and `4x4x8` rank-96)
- **Oracles Used (Zero Wolfram):**
  1. Live HTTPS fetch of `dronperminov/FastMatrixMultiplication` (`docs/additions.md`, `src/schemes/scheme.py`, upstream baseline reduced JSONs) + `fmm.univ-lille.fr` + web search
  2. Fresh zero-dependency Python 3 straight-line DAG + exact integer Brent tensor verifier written independently by `verifier`
  3. Spark Lean 4.36.0 (`~/.elan/bin/lean -j 1`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, zero Mathlib)
  4. `~/.local/bin/omega-inspector scan --strict --json` (`sha256=c376206245655c556531853253f256a289307c9553013314684ac2482a4d98cb`)
  5. Read-only Spark `~/handoffs/BOARD.md` + `PID 105072` check + `omega-receipt-lint` (`receipt-lint-cli.js check`)

---

## Summary of Verified Live Dec 2, 2026 World Records

| Format | Rank $R$ | Ring | Live Dec 2, 2026 Record (`dronperminov/FastMatrixMultiplication` `docs/additions.md`) | Verified New World Record | Delta (Reduced / Naive) | U / V / W Split | Witness File |
|---|---:|---|---:|---:|---:|---|---|
| `4x5x5` | `76` | $\mathbb{Z}_T = \{-1,0,+1\}$ | **`268`** (`67 / 78 / 123`, `naive=727`) | **`264`** (`naive=620`) | **`-4` reduced / `-107` naive** | `65 / 77 / 122` | `experiments/overnight_1pflop_fmm/schemes/WR_4x5x5_m76_cr264_w6_ZT.json` |
| `4x4x8` | `96` | $\mathbb{Z}_T = \{-1,0,+1\}$ | **`330`** (`74 / 98 / 158`, `naive=906`) | **`326`** (`naive=777`) | **`-4` reduced / `-129` naive** | `73 / 96 / 157` | `experiments/overnight_1pflop_fmm/schemes/WR_4x4x8_m96_cr326_w6_ZT.json` |

---

## Gate-by-Gate Independent Evidence

### Gate 1 — Live External Scoreboard Verification: **PASS**
- Re-fetched `https://raw.githubusercontent.com/dronperminov/FastMatrixMultiplication/master/docs/additions.md` (`HTTP 200`, `22,520 B`, `sha256=fc18008135632449f618668e3578fcd15ecf77d3ed3a4e7cead7e0b496a60f1d`):
  - Line 93 (`4x5x5`): `R=76`, `ZT`, `reduced=268`, `naive=727`, `U/V/W = 67 / 78 / 123` (`4x5x5_m76_cr268_cn727_ZT_reduced.json`).
  - Line 91 (`4x4x8`): `R=96`, `ZT`, `reduced=330`, `naive=906`, `U/V/W = 74 / 98 / 158` (`4x4x8_m96_cr330_cn906_ZT_reduced.json`).
- Fetched both upstream baseline reduced JSON files AND `src/schemes/scheme.py` (`Scheme.from_reduced()` + `validate()` + `complexity()`) to verify exact apples-to-apples counting convention (`reduced = sum(len(expr) - 1)` across `u_fresh, u, v_fresh, v, w_fresh, w`, unary sign absorption permitted identically to upstream `4x4x8` baseline, `W` stored in $C^T$ order `c*m + a`).
- Web searches for `"4x5x5" "76" "268"/"264"` and `"4x4x8" "96" "330"/"326"` confirmed no external published scheme beats `268` or `330` over $\mathbb{Z}_T$.

### Gate 2 — Independent From-Scratch Brute-Force Verification + Negative Controls: **PASS**
- Independently evaluated BOTH JSON DAGs from scratch using exact Python `int` arithmetic (zero floats, zero trust in hunter code):
  - Strictly verified DAG acyclicity (`0 <= idx < cur_idx` for every fresh gate), distinct operands per gate, legal ternary step signs `{-1, +1}`, and all expanded `(U, V, W)` matrix entries strictly in `{-1, 0, +1}` (`bad_zt_count=0`).
  - **Exact Brent Tensor Equations (100% exhaustive, exact upstream `Scheme.validate()` convention):**
    - `4x5x5` (`WR_4x5x5_m76_cr264_w6_ZT.json`): **`0` mismatches across all `10,000` tensor entries** (`100` ones, `9,900` zeros); recomputed `reduced=264 (65/77/122)`, `naive=620 (187/194/239)`.
    - `4x4x8` (`WR_4x4x8_m96_cr326_w6_ZT.json`): **`0` mismatches across all `16,384` tensor entries** (`128` ones, `16,256` zeros); recomputed `reduced=326 (73/96/157)`, `naive=777 (200/245/332)`.
  - **Direct end-to-end runtime DAG execution on 50 random integer matrices (`[-500, 500]`):** `0` diffs on both `4x5x5` and `4x4x8`.
  - **Independent Negative Controls (`4/4` per scheme):** flipping 1 sign in `u_fresh[0][0]`, `v_fresh[0][0]`, `w_fresh[0][0]`, or `w[0][0]` immediately failed matrix multiplication on both schemes (`8/8` detected).
  - **Cross-File Bit-Exact Parity:**
    - `WR_4x5x5_m76_cr264_w6_ZT_UVW.txt` and `WR_4x4x8_m96_cr326_w6_ZT_UVW.txt` verified bit-exact against expanded JSON DAGs (`U` exact, `V` exact, `W` exact in row-major `C` order).
    - `FmmWorldRecords.lean` embedded DAGs verified bit-exact against `WR_4x5x5_m76_cr264_w6_ZT.json` and `WR_4x4x8_m96_cr326_w6_ZT.json` (`uf/uo/vf/vo/wf` identical; `wo[a*p + c] == JSON.w[c*m + a]`).

### Gate 3 — Zero-Mathlib Semantic Lean 4.36.0 Audit (Spark): **PASS**
- File: `experiments/overnight_1pflop_fmm/FmmWorldRecords.lean` (`1,085` lines, `sha256=52cbd6a5263df406a2bc33b1100156f34d4c5c2449848e931837b58a1c6e4aad`)
- **Forbidden-token scan (`\bsorry\b|\badmit\b|native_decide|\baxiom\b|\bunsafe\b|implemented_by|@\[extern`):** **`0` hits** (re-checked after `#20` rejection fix!).
- **Zero-Mathlib check:** **`0` Mathlib imports**.
- **Spark Lean 4.36.0 compilation (`flock /tmp/overnight_1pflop_lean.lock nice -n 19 ~/.elan/bin/lean -j 1`):** `EXIT_CODE=0` on both pristine file AND full `#check` + `#print axioms` wrapper (`27/27` declarations checked).
- **Axiom whitelist (`27/27` declarations):** every theorem depends strictly on subsets of `{propext, Classical.choice, Quot.sound}` (with `wr_4x5x5_cr264_beats_live_2026_record` and `wr_4x4x8_cr326_beats_live_2026_record` depending on **zero axioms**).
- **Anti-Toy / Semantic Soundness Manual Inspection:**
  - `evalDagMatmul` executes the straight-line addition DAGs directly on arbitrary integer matrices `A, B : Nat → Int` (`evalDagRuntime` for `U`, `V`, scalar products `uVals[r] * vVals[r]`, `evalDagRuntime` for `W`).
  - `exactMatmulEntry n p a c A B` is literal schoolbook matrix multiplication $\sum_{b=0}^{n-1} A_{a,b} B_{b,c}$.
  - Universal semantic bridge `fullSchemeValid_semantic_matmul` connects `fullSchemeValid ... = true` to `∀ (A B : Nat → Int) (a c : Nat), a < m → c < p → evalDagMatmul ... A B a c = exactMatmulEntry n p a c A B` via proved lemmas `evalDagRuntime_eq_sparseDot`, `contractOutputK_sound`, and `sparseDot_expectedOutputK`.
  - Instantiated concrete semantic main theorems verified via `#check`:
    - `FmmWorldRecords.wr_4x5x5_cr264_semantic_matmul` (`∀ A B a c, a < 4 → c < 5 → evalDagMatmul 4 5 5 ... A B a c = exactMatmulEntry 5 5 a c A B`)
    - `FmmWorldRecords.wr_4x4x8_cr326_semantic_matmul` (`∀ A B a c, a < 4 → c < 8 → evalDagMatmul 4 4 8 ... A B a c = exactMatmulEntry 4 8 a c A B`)
    - `FmmWorldRecords.wr_4x5x5_cr264_beats_live_2026_record` (`totalReducedAdds ... = 264 ∧ 264 < 268`)
    - `FmmWorldRecords.wr_4x4x8_cr326_beats_live_2026_record` (`totalReducedAdds ... = 326 ∧ 326 < 330`)
  - **Broken-model negative controls (`5/5` proved, `>= 4` required):** `neg_ctrl_1` (`u_fresh` gate sign flip), `neg_ctrl_2` (`v_fresh` gate sign flip), `neg_ctrl_3` (`w_fresh` gate sign flip), `neg_ctrl_4` (`u` output sign flip), `neg_ctrl_5` (`4x4x8` `w` output sign flip) — all proved `fullSchemeValid ... = false`.

### Gate 4 — `omega-inspector` Static & Pure-Omega Purity Audit: **PASS**
- All **`9/9`** `.om` files in `experiments/overnight_1pflop_fmm/src/` passed `~/.local/bin/omega-inspector scan --strict --json` with **`rc=0, verdict=CLEAN, reg_over=0, call_cycles=0, zeon_retry_trap=0, unbounded_while=0, nested_new=0, long_ident=0`**:
  - `fmm_bp_orbit_collider.om`, `fmm_bp_slp_collider.om`, `fmm_cse_collider.om`, `fmm_flip_collider.om`, `fmm_gb10_hmma_verifier.om`, `fmm_glz_flip_sparsifier.om`, `fmm_slp_hybrid_collider.om`, `fmm_sm121_1pflop_collider.om`, `fmm_true_bp_collider.om`.
- Zero `.c/.h/.cu/.cpp` files in `experiments/overnight_1pflop_fmm/src/`.
- Inspected Python helpers (`fmm_tools.py`, `cse_bridge.py`, `gen_lean_proofs.py`): strictly I/O conversion, exact Tellegen DAG transposition/checking, and Lean file formatting — zero search/discovery logic in Python.

### Gate 5 — Live GB10 Silicon Telemetry Honesty Audit: **PASS**
- Persisted verbatim receipt `experiments/overnight_1pflop_fmm/receipts/gb10_wave1_receipt.log` matches Spark `~/work/overnight-1pflop/fmm/receipts/gb10_wave1_receipt.log` byte-for-byte (`sha256=f0b78e1db7e79326b31fc692d84a0c847ab5fe03e1867d43995d1c542a5384a7`).
- Timestamp `2026-12-02T04:41:50Z` matches paired `CLAIM`/`RELEASE` in Spark `~/handoffs/BOARD.md` lines `256-257`; live VFIO holder `PID 105072` (`omega-vfio-compute-32g-v3`) untouched (`ELAPSED 13:19:09`).
- Fail-closed kernel telemetry: `dmesg_lines_before=2969`, `dmesg_lines_after=2969`, `xid_before=0`, `xid_after=0`, **`XID_DELTA=0`**, **`fault=0x0`**.
- Honest separation of GPU roles verified directly in `.om` sources AND receipt:
  - **Exact `HMMA.16816.F32.BF16` Silicon Tensor Verification (`fmm_gb10_hmma_verifier.om`):**
    - `4x5x5` (`R=76`, `gemm=512x32x80`, `payload_bytes=152576`): `pos_check diffs=0 ones_ok=100 zeros_ok=9900` (`743 us`), `neg_ctrl_1bit diffs=1` (`462 us`), `FULL_WORKLOAD_GPU_PASS`, `fault=0x0`.
    - `4x4x8` (`R=96`, `gemm=512x32x96`, `payload_bytes=169984`): `pos_check diffs=0 ones_ok=128 zeros_ok=16256` (`242 us`), `neg_ctrl_1bit diffs=4` (`52 us`), `FULL_WORKLOAD_GPU_PASS`, `fault=0x0`.
  - **48-SM / 384-Warp ~1-PFLOP/s `OMMA.SF.SP.168128` Sweep (`fmm_sm121_1pflop_collider.om`):**
    - Real `4x5x5` WR264 ternary factor payload (`nU=20, nV=25, nW=20, R=76, ternary_nnz=792`, `8192 x 64B` tiles, `payload_bytes=524288`).
    - Stage B 3-arm silicon controls PASS (`pos=0xc5000000`, `neg=0x45000000`, `zero=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`).
    - Stage C sustained sweep (`iters=4096/8192/16384`, 10 runs each): **`peak_sm121_tflops=978.558` (`0.978 PFLOP/s`)**, `total_tflops_executed=230.897`, `FULL_WORKLOAD_GPU_PASS`, `fault=0x0`.
- `node ~/workspace/omega-harness/cli/dist/receipt-lint-cli.js check experiments/overnight_1pflop_fmm/receipts/gb10_wave1_receipt.log --json`: **`ok: true, errorCount: 0, warnCount: 0`**.

---

## Cryptographic File Manifest (Pinned SHA-256 for `@publisher`)

```text
b49106e61e187e9935a57dbbb27596cf2ea31afe673f7e8efa59a30525ae2d6a  experiments/overnight_1pflop_fmm/schemes/WR_4x5x5_m76_cr264_w6_ZT.json
cd4d9bd84be3a56c75863eb9d826fd256c239c0f2232a53402f8510cae5e26a6  experiments/overnight_1pflop_fmm/schemes/WR_4x5x5_m76_cr264_w6_ZT_UVW.txt
35c890c89cc1c840af836fc950db319cf193f34789caec490d00a39f71fbcc5a  experiments/overnight_1pflop_fmm/schemes/addrec_4x5x5_m76_cr268_w6.fmm
7007f24b92335138cc23e05847c15fbde8de0282bb4951f9c7508298a2e10b14  experiments/overnight_1pflop_fmm/schemes/WR_4x4x8_m96_cr326_w6_ZT.json
5b8d2d820266b1108a2ebbaa5fae1bd911ec0082d5569520a2d2770c84209a8e  experiments/overnight_1pflop_fmm/schemes/WR_4x4x8_m96_cr326_w6_ZT_UVW.txt
516ddec65a01492871910dec0feb80adf3eb059a6089b15fb439a5f942b6ece5  experiments/overnight_1pflop_fmm/schemes/addrec_4x4x8_m96_cr330_w6.fmm
52cbd6a5263df406a2bc33b1100156f34d4c5c2449848e931837b58a1c6e4aad  experiments/overnight_1pflop_fmm/FmmWorldRecords.lean
40cdf292429a24aee1ade99aae54b796a6cb7f57dc99537ab529f7a2f0cf67f0  experiments/overnight_1pflop_fmm/verify_fmm_standalone.py
f0b78e1db7e79326b31fc692d84a0c847ab5fe03e1867d43995d1c542a5384a7  experiments/overnight_1pflop_fmm/receipts/gb10_wave1_receipt.log
c86650b64e619cd7830e283d2c9783b32a8ca009e4d260013b48451dd92f6208  experiments/overnight_1pflop_fmm/src/fmm_bp_orbit_collider.om
a4e25354fb77e7c47bcb7bf50ae09e26832e2fb30cefb8c1e4126da4ded6d424  experiments/overnight_1pflop_fmm/src/fmm_bp_slp_collider.om
b997fe197bb72a5da698e5ccb2e0b3bd47f36f96549702522cdb840a6e82dd7a  experiments/overnight_1pflop_fmm/src/fmm_cse_collider.om
017251bc5d4cbebd474a4baf9119bbd53763985bdb0f957e273bf27db4fc6d62  experiments/overnight_1pflop_fmm/src/fmm_flip_collider.om
c33ddfd4b7f7c309f568a10f6ebf7df74c10ccd3fdce0e98139525b695f2ea2c  experiments/overnight_1pflop_fmm/src/fmm_gb10_hmma_verifier.om
3b0ee77e5f380d9e879f9cf7aeae9f484946c8001e0a43476bb898d478b53dc3  experiments/overnight_1pflop_fmm/src/fmm_glz_flip_sparsifier.om
92d6fc434c2ee909ae654bf01d9949a6b3ba5a8850fd456730636b968642e7bb  experiments/overnight_1pflop_fmm/src/fmm_slp_hybrid_collider.om
3e98091951b180aa442d02a1b844dbac261770f9b5e39acdc60d97986df9d827  experiments/overnight_1pflop_fmm/src/fmm_sm121_1pflop_collider.om
d6bec4a08bc5d7b2b3b4fc8b55947c9fd14b60292184712532c2b8a3202093fa  experiments/overnight_1pflop_fmm/src/fmm_true_bp_collider.om
```

> **Note for `@publisher`:** Cite the honest GB10 telemetry verbatim from `gb10_wave1_receipt.log`: `HMMA.16816.F32.BF16` performed exact live-silicon tensor verification (`diffs=0`, `4x5x5` `152,576 B` + `4x4x8` `169,984 B`), while `OMMA.SF.SP.168128` ran the 48-SM / 384-warp `524,288 B` NVFP4 2:4-sparse sweep on the real `4x5x5` WR264 ternary payload (`peak 978.558 TFLOP/s = 0.978 PFLOP/s`, `230.897 TFLOP` executed, `XID_DELTA=0`). Pure-`OM-2` discovery engines (`fmm_glz_flip_sparsifier.om`, `fmm_true_bp_collider.om`, `fmm_cse_collider.om`, etc.) discovered the world-record schemes and DAGs.
