---
audit_metadata:
  stem: combinatorics_catalan_ballot_derangements
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/CombinatoricsCatalanBallotLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 154
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: CombinatoricsCatalanBallot.neg_ctrl_01_catalan_off_by_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_02_catalan_truncated_segner
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_03_ballot_wrong_numerator
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_04_ballot_tie_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_05_ballot_reflection_wrong_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_06_vandermonde_missing_last_term
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_07_hockey_stick_wrong_col
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_08_central_sq_off_by_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_09_binom_alt_sum_at_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_10_binom_symm_unbounded
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_11_derange_no_alt_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_12_derange_positive_inclusion_exclusion
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_13_derange_parity_perturbed
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_14_rencontres_with_factorial
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_15_stirling_orthog_unsigned
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_16_stirling1_ne_stirling2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_17_falling_fact_without_stirling
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_18_bell_not_factorial
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_19_touchard_fails_composite_4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatoricsCatalanBallot.neg_ctrl_20_touchard_fails_composite_6
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `combinatorics_catalan_ballot_derangements`

- **Title:** Exact Zero-Float Enumerative Combinatorics: Universal Bertrand Ballot, Catalan Segner–Binomial Equivalence, Vandermonde–Chu, Derangements Inclusion–Exclusion, Bidirectional Stirling Inversion, and Bell–Touchard Congruences
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proof sources; `cc-by-4.0` preprint metadata)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Universal prime-modulus Frobenius proofs of Touchard's congruence over `F_p[x]`, analytic generating-function asymptotics (Stirling's formula `C_n ~ 4^n / (n^(3/2) sqrt(pi))`, `D_n / n! -> e^(-1)`, Dobinski's infinite series for `B_n`), and `q`-analog combinatorics remain **strictly outside** this exact finite-integer algebraic scope. All `102` universal Lean 4 algebraic theorems (finite summation, alternating signs, Pascal/absorption/symmetry/row-sum/alternating-sum, Hockey-Stick, Vandermonde–Chu, central binomial sum-of-squares, Bertrand Ballot, André reflection, Catalan Segner–Binomial equivalence, Dyck-path Segner recursion, derangement recurrences, Rencontres, Inclusion–Exclusion, falling-factorial expansions, Bell recurrence, and bidirectional Stirling inversion orthogonality), all `32` exact Lean 4 kernel witnesses, all `20` formal `neg_ctrl_*` refutations, and all `2,213/2,213` pure-`OM-2` integer checks are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_combinatorics_catalan_ballot_derangements.om` | `CLEAN` | `0` | `110` | `10` | `0` | `0` | `0` | `0` | `PASS` (`39868` B) | `23560a8289e0b5229c0a8b333d665613fc360a742fc773c7cf67b598dbc9e7a4` |
| `src/omsci_combinatorics_catalan_ballot_derangements_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30176` B) | `71bea6b123331ed006787ee4d94795dc3114e82f8e0b4bc18acefd65c1dd5752` |
| `experiments/combinatorics_catalan_ballot_derangements/combinatorics_catalan_cert.om` | `CLEAN` | `0` | `69` | `10` | `0` | `0` | `0` | `0` | `PASS` (`26012` B) | `950de2e6fd0245643c598e74b52582babb9d81c027827cb6b4f98e1f7098276c` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/combinatorics_catalan_ballot_derangements.omp` (`672` bytes, SHA-256 `bf1fcec387e4b16c7a86101dbc06a4b9b1d8ddc03634ac11cb5889af9858cde1`)
- **`omh08_x0`:** `0x3da89ba8b0be5a51`
- **`root_digest`:** `0x301d0122050daa44`
- **`CERT_HASH_MOD`:** `316248241`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x3da89ba8b0be5a51` (`rc=0`).
  - `--verify-capsule` stdin read on valid capsule: `VERI_PASS omh08_x0=0x3da89ba8b0be5a51` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, witness `--verify-capsule` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_combinatorics_catalan_ballot_derangements.om` (`ALL_CHECKS PASS=2213 FAIL=0`):**
  - **Pillar 1 (Catalan, Dyck Paths & Bertrand Ballot — `86` checks):** Exact Catalan numbers `C_0..C_20` (`21/21` Segner vs Binomial, `C_10=16796`, `C_20=6564120420`, `BIN40_20=137846528820`), exhaustive brute-force Dyck path generation `n=1..10` across all `2^(2n)` bitstrings (`10/10`, `DYCK_TOTAL=23713`, `DYCK_N10=16796`), and three-way Bertrand Ballot parity (DP vs André reflection vs closed form `(a+b)*Good(a,b) = (a-b)*binom(a+b,a)`) across all `55` pairs `0 <= b < a <= 10` (including all `45` positive pairs `1 <= b < a <= 10`).
  - **Pillar 2 (Pascal, Vandermonde–Chu, Hockey-Stick & Central Binomial — `1,610` checks):** Pascal triangle rows `n=0..30` (`31/31` symmetry, `2^n` sum, alternating sum `0`), Vandermonde–Chu convolution (`1,331/1,331` triples `0 <= m, n <= 10, 0 <= r <= m+n`), Hockey-Stick identity (`231/231` pairs `0 <= k <= n <= 20`), and Central Binomial sum-of-squares (`17/17` for `n=0..16`, `BIN32_16=601080390`).
  - **Pillar 3 (Derangements, Rencontres & Exhaustive `S_n` — `98` checks):** Three-way exact derangements `D_0..D_18` (`19/19` two-term recurrence, one-term recurrence, Inclusion–Exclusion; `D_8=14833`, `D_18=2355301661033953`, `FACT18=6402373705728000`), Rencontres partition (`19/19` for `n=0..18`), and exhaustive `S_n` permutation enumeration `n=1..8` (`60` histogram/count checks over `SN_PERMS=46233` permutations, `40320` at `n=8` yielding `SN_D8=14833`).
  - **Pillar 4 (Stirling 1st/2nd Kind, Bell Numbers, Falling Factorials & Touchard — `403` checks):** Stirling numbers `c(n,k)` (`n <= 12`) and `S(n,k)` (`n <= 22`), Bell numbers `B_0..B_22` (`23/23` Stirling row sum vs recurrence, `B_15=1382958545`, `B_21=474869816156751`), bidirectional Stirling inversion orthogonality (`182/182` checks for `0 <= m <= n <= 12`), falling-factorial power expansion (`143/143` checks for `0 <= n <= 10, 0 <= x <= 12`), and Touchard's congruence for primes `p in {2,3,5,7,11}` (`55/55` checks for `0 <= n <= 10`).
  - **Pillar 5 (Controls & Guards — `16` NCs + `6` Guards):** `16/16` runtime negative controls PASS (`nc_mask=65535`, including composite Touchard failures at `m=4` and `m=6`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/combinatorics_catalan_ballot_derangements/verify_combinatorics_exact.py` (SHA-256 `91df96a96d7018d3d822f25ea3d61d378e688d05046a2e7353ece79f6de8f796`): `PYTHON_ORACLE_PASS parity=EXACT om_pass=2213 om_fail=0 C20=6564120420 D18=2355301661033953 B15=1382958545 nc=16/16`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/CombinatoricsCatalanBallotLaw.lean` (SHA-256 `7ad961ac303ebb6305a119bc6977a09f419ca9d6ec9941f583af9e2204723fa2`)
- **Command:** `lean -DwarningAsError=true proofs/CombinatoricsCatalanBallotLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `154/154` verified public theorems (`102` universal algebraic theorems + `32` exact kernel witnesses + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS, plus `4` private helper lemmas), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`/`dif_pos`/`dif_neg` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`154/154` public theorems audited; standard core axioms only: `76` completely axiom-free `[]`, `5` `[propext]`, `71` `[propext, Quot.sound]`, `2` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/combinatorics_catalan_ballot_derangements.omp` | `672` B, `verify-capsule rc=0` | `bf1fcec387e4b16c7a86101dbc06a4b9b1d8ddc03634ac11cb5889af9858cde1` |
| `paper/combinatorics_catalan_ballot_derangements.tex` | `PLURAL_PRONOUN_COUNT=0` | `667544b4fcefb6a1455b6f0d0beac815d1e7613057d73514ef221f7f752ca151` |
| `paper/combinatorics_catalan_ballot_derangements.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `6027317bd5e68497bc1de2563c59b049586444cc920d004aba113988bb7df3c6` |
| `paper/combinatorics_catalan_ballot_derangements.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `ef72a78c3a3965f32e84a782a6761ac88facc07706a7f1a77ec64d7f64d4fc11` |
| `paper/combinatorics_catalan_ballot_derangements.cff` | `PLURAL_PRONOUN_COUNT=0` | `143a8388e30d0dd0cacd6eaa58ff95cb20ffdb1310da8c3642e63f989e80772b` |
