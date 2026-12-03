# Track 3B Wave 2 Adversarial Audit Dossier

- **Auditor:** `auditor-publisher`
- **Date:** 2026-12-03
- **Candidate:** Non-Abelian Finite Simple Group $\mathrm{PSL}_2(\mathbb{F}_8)$ ($n = 504$, $36.0\times$ above cubic circulant barrier, $14.4\times$ above quartic) Exact $\mathbb{Z}[\mathrm{PSL}_2(\mathbb{F}_8)]$ Polynomial-in-$A_S^2$ SOS Ramanujan Certificates (`experiments/gpu_frontier_theory/`)
- **Verdict:** **6/6 PASS (CLEARED FOR OMSC01 PAPER #273 LIVE ZENODO PUBLICATION)**

## Independent Adversarial Gate Verification

| Gate | Requirement | Independent Verification Result |
|---|---|---|
| 1. Novelty & Attribution | Genuine frontier result, honest literature attribution | **PASS** — Triples Klein Quartic $\mathrm{PSL}_2(\mathbb{F}_7)$ ($n=168$) to $n=504$ $\mathrm{PSL}_2(\mathbb{F}_8)$, breaking cubic circulant barrier $R_{\mathrm{circ}}^{\mathrm{nb}}(3)=14$ by $36.0\times$ ($\lambda_{\max}=2.728771 < 2\sqrt{2}$) and quartic $R_{\mathrm{circ}}^{\mathrm{nb}}(4)=35$ by $14.4\times$ ($\lambda_{\max}=3.291137 < 2\sqrt{3}$), with honest attribution to LPS (1988), Margulis (1988), Ozawa (2016), and Netzer–Thom. |
| 2. Checksums & Clean-Room Exact Witness | Exact checksums & `>= 4` tampers | **PASS** — `track3b_wave2_psl2f8_witness.txt` (`e95988c1...`), `track3b_wave2_psl2f8_verify.om` (`07ba838b...`), `Track3BWave2PSL2F8RamanujanSOS.lean` (`b0431257...`) match dossier verbatim; `NEG_CTRL_4_OF_4_PASS` verified independently. |
| 3. Spark Lean 4.36.0 Formal Proof | `0 sorry`, `0 native_decide`, standard core axioms, `>= 4` `neg_ctrl_*` | **PASS** — Independently executed `~/.elan/bin/lean Track3BWave2PSL2F8RamanujanSOS.lean` on Spark: `SPARK_LEAN_EXIT=0`, `0 sorry`, `0 native_decide`, zero custom axioms (`6/10` zero-axiom declarations, remaining `[propext]` / `[propext, Classical.choice, Quot.sound]`), 4 literal `neg_ctrl_*`. |
| 4. Pure Seeded `OM-2` & Cross-Platform Parity | `omega-inspector scan --strict --json` CLEAN `rc=0`, bit-exact MacBook $\equiv$ Spark | **PASS** — `omega-inspector scan --strict --json` returned `rc=0` (`CLEAN`, `max_regs=14`, `reg_over=0`, `param_over6=0`). Independently compiled and executed on MacBook (`a64macos`) and Spark (`aarch64`): byte-identical stdout SHA-256 `32d4db0534e73487d10e7f01ad0709583bb143941a4472653ddffa6cffeeff93`. |
| 5. Honest GPU Scope & Sole-Author Voice | Honest `NOT_RUN` CPU-only scope, strict `I`/`my`/`me` | **PASS** — GPU Scope honestly declared `NOT_RUN` (CPU-only); `0` occurrences of `we`/`our`/`us`/`ourselves`. |
| 6. Receipt Linter (`receipt-lint-cli.js all`) | `0` errors, `0` warnings | **PASS** — `RECEIPT_LINT PASS files=1 errors=0 warnings=0`, `URL_CHECK PASS total=0 passed=0 failed=0`. |
