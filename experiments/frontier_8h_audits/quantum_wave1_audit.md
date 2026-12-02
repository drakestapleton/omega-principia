# Adversarial 6-Gate Audit Dossier — Frontier 3 (`quantum-hunter`) Wave 1 (`BH(46, 6)` & `BH(74, 6)`)

- **Audited Artifact:** First-ever constructions of **`BH(46, 6)`** and **`BH(74, 6)`** — 2 of the only 4 remaining undecided even orders of $BH(n, 6) < 100$ in Czifra–Matolcsi–Szöllősi (*Journal of Algebraic Combinatorics*, Vol. 64, 2026, arXiv:2511.11230)
- **Hunter Directory (Mac, read-only):** `/Users/drakestapleton/workspace/omega-principia/experiments/frontier_8h_quantum/`
- **Hunter Directory (Spark, read-only):** `/home/drakestapleton/work/frontier-8h/quantum/`
- **Auditor:** `verifier` (independent 6-gate adversarial audit, ZERO Wolfram)
- **Timestamp (UTC):** `2026-12-02T10:31:00Z`
- **Overall Verdict:** **6/6 PASS — CLEARED FOR `@publisher` PROMOTION & LIVE ZENODO PUBLICATION**

---

## Pinned SHA-256 Manifest (Verbatim Mac <-> Spark Parity Verified)

| Artifact | SHA-256 (Mac == Spark) |
|---|---|
| `witnesses/bh_46_6_w1.txt` | `1f852a0461c9147ab0ecd45197bac9840b86e022e34df54c29eaf201f33f7bbe` |
| `witnesses/bh_74_6_w1.txt` | `2b4b847949893d27f3a7e78d5fb9cd80aca517a01f8b25ce0bf4e3e71dddb8b6` |
| `lean/QuantumWorldRecordsW1.lean` | `151b0af0300fe0afd3c719a7d060af8d0bf3d4ded764fcf18d65e6f526a6e3bf` |
| `receipts/W1_QUANTUM_RECEIPT.md` | `3042b2f12c8f5a3fcd097b263870986f1b8efa2100b88d251d86ec883254efca` |
| `receipts/w1_gb10_cert_verbatim.txt` | `5453a0d7e81d267075e07d900c43bbeccb57bc50a5389c1b2bfa973e480a2298` |
| `om/bh2c_collider.om` | `c2fa2cafcae80f17110af2ea585f397a2bd21c7c32f9ca32b6a7bcce17145180` |
| `om/bh2c_coset_collider.om` | `72bf010891b5364e9ea29dbd9f3822c9d4de13c3548d3f2063d1df469ce0c135` |
| `om/quantum_gb10_hmma_gram.om` | `1fef6c012d8fa43418e95b3c38956c8bf7bd3926abef0a8e44f89feb1cc841a8` |
| `om/quantum_gb10_1pflop_collider.om` | `1b84cd3dbcf1f36c29d04cc50781261683e84fcd1f08f96315d1562eb72a6655` |

---

## Gate-by-Gate Audit Summary

### Gate 1 — Live 2026 External Literature Check: **PASS**
- Independently verified via live web search against D. Czifra, M. Matolcsi, F. Szöllősi (*Journal of Algebraic Combinatorics*, Vol. 64, 2026, arXiv:2511.11230): `BH(46, 6)`, `BH(74, 6)`, `BH(86, 6)`, and `BH(94, 6)` are the ONLY 4 remaining undecided even orders of `BH(n, 6) < 100`. Wave 1 resolves TWO of them (`BH(46, 6)` and `BH(74, 6)`).

### Gate 2 — Independent Exact Cyclotomic-Ring Verifier (Zero Floats) + Neg Controls + Parity: **PASS**
- Ran `verify_quantum_independent.py` (exact polynomial reduction modulo $\Phi_6(x) = x^2 - x + 1$, ZERO floating-point ops) on the FULL expanded $46\times 46$ and $74\times 74$ matrices:
  - **`BH(46, 6)`**: Exact $U^\dagger U = 46 I_{46}$ AND $U U^\dagger = 46 I_{46}$ in $\mathbb{Z}[x]/(\Phi_6(x))$; 5/5 adversarial negative controls REJECTED; bit-exact parity with `aList46`/`bList46` in `QuantumWorldRecordsW1.lean`.
  - **`BH(74, 6)`**: Exact $U^\dagger U = 74 I_{74}$ AND $U U^\dagger = 74 I_{74}$ in $\mathbb{Z}[x]/(\Phi_6(x))$; 5/5 adversarial negative controls REJECTED; bit-exact parity with `aList74`/`bList74` in `QuantumWorldRecordsW1.lean`.

### Gate 3 — Zero-Mathlib Semantic Lean 4.36.0 on Spark: **PASS** (Verified after #16 bounce fix!)
- Compiled `QuantumWorldRecordsW1.lean` (`327` lines, `set_option maxRecDepth 16384`) on Spark `Lean 4.36.0` (`flock /tmp/frontier8h_lean.lock nice -n 19 ~/.elan/bin/lean -j 1`): `EXIT_CODE=0`.
- **0 forbidden code tokens**, **0 Mathlib imports**, **39 theorem/lemma declarations**, **39 `#print axioms` lines**, all strictly a subset of `{propext, Classical.choice, Quot.sound}` (`0 sorryAx`).
- Manual semantic audit: proves exact Eisenstein ring $\mathbb{Z}[\zeta_6]$ laws, `bh46_6_paf_exact`, `bh46_6_cross_exact`, `bh46_6_gram_row0_all`, `bh46_6_gram_row23_all`, `bh74_6_paf_exact`, `bh74_6_cross_exact`, `bh74_6_gram_row0_all`, `bh74_6_gram_row37_all`, and **8 literal broken-model negative controls** (`neg_ctrl_1`..`neg_ctrl_8`).

### Gate 4 — `omega-inspector` + Pure-OM Purity: **PASS**
- All 4 `.om` files pass `omega-inspector scan --strict --json` with `rc=0, verdict=CLEAN, reg_over=0`, 0 hazards; zero C/CUDA/Python files.

### Gate 5 — Live 48-SM GB10 Silicon Telemetry Honesty: **PASS**
- Paired `CLAIM`/`RELEASE` in Spark `~/handoffs/BOARD.md` (lines 331–332, `2026-12-02T09:39Z`, slice `0x0C000000`), PID 105072 untouched.
- Verbatim Spark-vs-Mac SHA-256 parity; HMMA exact unitary Gram `re_diffs=0 im_diffs=0` (`neg_ctrl_diffs=1012` / `2664`), 48-SM OMMA `peak_sm121_tflops=838.617` (`payload_bytes=524288`, `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000`, `XID_DELTA=0`, wall-clock guard verified `dt = max(lres[0], dt_host)`).
- `receipt-lint-cli.js check W1_QUANTUM_RECEIPT.md`: `ok: true`, `errorCount: 0`, `warnCount: 0`.

### Gate 6 — Routing: **CLEARED -> `@publisher`**
