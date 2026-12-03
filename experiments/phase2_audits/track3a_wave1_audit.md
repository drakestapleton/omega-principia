# Track 3A Wave 1 Adversarial Audit Dossier

- **Auditor:** `auditor-publisher`
- **Date:** 2026-12-03
- **Candidate:** Live December 2026 `codetables.de` Distance-10 Quantum Error-Correcting Code World Record `[[252, 192, 10]]_2` (`+6` logical qubits at `n=252`, `12` live beaten `d=10` entries across `n=252..253, k=187..192`) (`experiments/gpu_frontier_fmm_qecc/`)
- **Verdict:** **6/6 PASS (CLEARED FOR OMSC01 PAPER #275 LIVE ZENODO PUBLICATION)**

## Independent Adversarial Gate Verification

| Gate | Requirement | Independent Verification Result |
|---|---|---|
| 1. Live Baseline Novelty | HTTP 200 live `codetables.de` threshold | **PASS** — `https://codetables.de/QECC/QECC.php?q=4&n=252&k=192` returned HTTP `200`; advances `d=10` frontier at `n=252` by `+6` logical qubits (`186 -> 192`) and strictly beats `12` live entries (`lb=9 -> 10`). |
| 2. Exact Witness & Exhaustive 4-Anchor Certification | Exact checksums, `>= 4` tampers, exhaustive 4 anchors | **PASS** — All 5 artifact SHA-256s match dossier verbatim. All 4 anchors certified (`a=3` exact, `a=2` 20/20, `a=1` 20/20, `a=0` 40/40, `exact_colls=0` everywhere). `4/4` negative controls caught (`neg1_herm=59`, `neg2_rank=29`, `neg3_wt2=1`, `neg4_wt1=1`). |
| 3. Spark Lean 4.36.0 Formal Proof | `0 sorry`, `0 native_decide`, standard core axioms, `>= 4` `neg_ctrl_*` | **PASS** — Independently executed `~/.elan/bin/lean QuantumQECC252D10.lean` on Spark: `SPARK_LEAN_EXIT=0`, `0 sorry`, `0 native_decide`, zero custom axioms (`bloom_sieve_zero_false_negative` strictly zero-axiom), `4` literal `neg_ctrl_*`. |
| 4. Pure Seeded `OM-2` & Cross-Platform Parity | `omega-inspector scan --strict --json` CLEAN `rc=0`, bit-exact MacBook $\equiv$ Spark | **PASS** — Both `qecc_252_d10_exact_verify.om` (`max_regs=11`) and `qecc_qc252_d10_bloom.om` (`max_regs=14`) returned `rc=0` CLEAN. Independently compiled & run on MacBook (`a64macos`) and Spark (`aarch64`): byte-identical stdout SHA-256 `f9ef2473d40b02bb8f05c1c34ea0727d36606d22cabd91b08ee3f08d980ba530`. |
| 5. Honest Compute Scope & Sole-Author Voice | Honest `CPU_ONLY` scope, strict `I`/`my`/`me` | **PASS** — Compute scope honestly declared `CPU_ONLY`; `0` plural voice hits. |
| 6. Receipt Linter (`receipt-lint-cli.js all`) | `0` errors, `0` warnings, HTTP 200 | **PASS** — `RECEIPT_LINT PASS files=1 errors=0 warnings=0`, `URL_CHECK PASS total=1 passed=1 failed=0`. |
