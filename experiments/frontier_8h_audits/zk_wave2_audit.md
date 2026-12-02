# Adversarial 6-Gate Audit Dossier — Frontier 4 (`zk-hunter`) Wave 2 (`OMFHE01`)

- **Audited Artifact:** OMFHE01 — HES v1.1 128-Bit RLWE/BFV Fully Homomorphic Encryption at $N = 4096$, $\log_2(Q) = 107.99 \le 109$, Multiplicative Depth 2
- **Hunter Directory (Mac, read-only):** `/Users/drakestapleton/workspace/omega-principia/experiments/frontier_8h_zk/`
- **Hunter Directory (Spark, read-only):** `/home/drakestapleton/work/frontier-8h/zk/`
- **Auditor:** `verifier` (independent 6-gate adversarial audit, ZERO Wolfram)
- **Timestamp (UTC):** `2026-12-02T10:30:30Z`
- **Overall Verdict:** **6/6 PASS — CLEARED FOR `@publisher` PROMOTION & LIVE ZENODO PUBLICATION**

---

## Pinned SHA-256 Manifest (Verbatim Mac <-> Spark Parity Verified)

| Artifact | Bytes | SHA-256 (Mac == Spark) |
|---|---:|---|
| `omfhe01_bfv.om` | — | `e2e9de6af9b9ea046415c58d7b01b38dd5bf149314ecbe00d125739468dee76f` |
| `omfhe01_gb10_1pflop.om` | — | `b6a055e68c4ac09f560be8eb7b8ba681225c615c5c8fcd7347fa79612a645640` |
| `OmfheRlweLaw.lean` | — | `d42bc2452f76e508f772fdd3e76009afed9465b3923b76dea45cdc6713a2d073` |
| `omfhe01_witness.bin` | 294,912 | `b6ed97c13aafc7620fef146336254bfa2acd3d88b03e32a8bb441ded1ac32fab` |
| `omfhe01_gb10_receipt.log` | — | `b283d0f2391286c1d8860e75c633a24b479d02a107a785fb4fb473438206c667` |
| `omfhe01_lean_receipt.log` | — | `60afbc8912fc232f96504344236c386c49bd6c412802636714b4a915808535dd` |
| `omfhe01_spark_receipt.log` | — | `7622ca92423793cdd2421a554e7a24c99324db53415b75559ba2b0a0682d26fb` |
| `omfhe01_wave2_receipt.json` (Mac) | — | `000612834b78f5b5428404f6bc0a3be4eb429a1e69c145398aee8f59026815ec` |

---

## Gate-by-Gate Audit Summary

### Gate 1 — 2026-11-28 HES v1.1 128-Bit RLWE/FHE Floor: **PASS**
- Power-of-2 ring dimension $N = 4096 \ge 4096$ (required for `Depth >= 2`).
- 4 verified NTT-friendly primes ($q_i \equiv 1 \pmod{8192}$), exact product $Q = 323055075087819968400205070909441$, $\log_2(Q) = 107.9935 \le 109.0$ (HES v1.1 128-bit ternary secret ceiling at $\sigma = 3.2$).
- All 4 primitive 8192nd negacyclic roots independently verified: $\psi_i^{4096} \equiv q_i - 1 \pmod{q_i}$.

### Gate 2 — Independent From-Scratch Binary Verification + Neg Controls + Parity: **PASS**
- Ran `verify_omfhe01_witness.py` directly on raw 294,912-byte `omfhe01_witness.bin`:
  - **0/4096 mismatches** against independently computed exact Depth-2 negacyclic cubic `((pt_a*pt_b + pt_c*pt_d)*pt_e) mod (X^4096 + 1, 257)`.
  - All 32,768 RNS ciphertext residues verified strictly in $[0, q_j)$ with full entropy ($>4000/4096$ distinct per limb).
  - **5/5 adversarial negative controls REJECTED** (`pt_bit_flip`, `rns_oob`, `n2048_depth2`, `log2q_110`, `bad_psi0`).
  - Bit-exact parity of `Q`, `q0..q3`, `psi0..psi3` against `OmfheRlweLaw.lean`.

### Gate 3 — Zero-Mathlib Semantic Lean 4.36.0 on Spark: **PASS**
- Compiled `OmfheRlweLaw.lean` (`174` lines) on Spark `Lean 4.36.0` (`flock /tmp/frontier8h_lean.lock nice -n 19 ~/.elan/bin/lean -j 1`): `EXIT_CODE=0`.
- **0 forbidden code tokens**, **0 Mathlib imports**, **20 theorem/lemma declarations**, **40 `#print axioms` lines**, all strictly a subset of `{propext, Classical.choice, Quot.sound}`.
- Manual anti-toy semantic audit: proves exact `bigQ_exact`, `2^107 < bigQ < 2^108 < 2^109`, `primes_ntt_friendly`, `psi0..psi3_negacyclic_root`, `omfhe01_clears_hes128`, symbolic `bfv_add_homomorphism`, `bfv_mul_tensor_identity`, `bfv_relin_identity`, and **7 literal broken-model negative controls** (`neg_ctrl_1`..`neg_ctrl_7`).

### Gate 4 — `omega-inspector` + Pure-OM Purity: **PASS**
- `omfhe01_bfv.om` & `omfhe01_gb10_1pflop.om`: both `omega-inspector scan --strict --json` -> `rc=0, verdict=CLEAN, reg_over=0`, 0 hazards; 0 C/CUDA/Python files.

### Gate 5 — Live 48-SM GB10 Silicon Telemetry Honesty: **PASS**
- Paired `CLAIM`/`RELEASE` in Spark `~/handoffs/BOARD.md` (lines 335–336, `2026-12-02T09:45:37Z..09:45:38Z`, assigned slice `0x0E000000`).
- PID 105072 untouched; verbatim Spark-vs-Mac SHA-256 match on all 7 artifacts; `XID_DELTA=0`, `fault=0x00000000`, `FULL_WORKLOAD_GPU_PASS`, `payload_bytes=524288`, wall-clock-guarded `peak_sm121_tflops=840.541` (`dt = max(lres[0], host_ns)`), honest `gpu_role_note`, `receipt-lint-cli.js check omfhe01_wave2_receipt.json` -> `errorCount: 0`.

### Gate 6 — Routing: **CLEARED -> `@publisher`**
