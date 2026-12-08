---
audit_metadata:
  stem: number_theory_mobius_partitions
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/NumberTheoryMobiusPartitionsLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 230
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: NumberTheoryMobiusPartitions.neg_ctrl_totient_not_completely_mult
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_mobius_not_completely_mult
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_tau_not_completely_mult
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_sigma1_not_completely_mult
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_mobius_sum_not_const_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_mobius_sum_not_const_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_broken_mobius_inv_unsigned
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_mertens_not_monotone
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_mertens_not_nonneg
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_pentagonal_wrong_sign_p10
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_pentagonal_trunc_k1_p5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_non_pentagonal_coeff_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_broken_div_rec_tau_p4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_ramanujan_mod5_shift3_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_ramanujan_mod7_shift4_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_ramanujan_mod11_shift5_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_ramanujan_mod13_no_linear_cong
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_dyson_rank_mod11_obstructed
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_distinct_ne_even_and_glaisher_n6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_pow2_not_upper_bound
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NumberTheoryMobiusPartitions.neg_ctrl_prime_le_n_not_dvd_central_binom
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `number_theory_mobius_partitions`

- **Title:** Exact Zero-Float Analytic and Additive Number Theory: Universal Dirichlet Convolution and Möbius Inversion, Euler's Pentagonal Number Theorem, Exact Partition Recurrence to `p(200)`, Ramanujan's Three Congruences (`5, 7, 11`), Dyson–Andrews–Garvan Crank, and Universal Erdős Primorial Bounds
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proof sources; `cc-by-4.0` preprint metadata)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Analytic complex-variable continuation of `zeta(s)`, the Prime Number Theorem (`pi(x) ~ x / ln x`), Riemann Hypothesis / Mertens disproof bounds, Hardy–Ramanujan–Rademacher circle-method asymptotics for `p(n)`, and all-`n` modular-form/Hecke proofs of Ramanujan's congruences and Dyson–Andrews–Garvan crank generating functions remain **strictly outside** this exact algebraic and finite-witness scope. All `182` universal Lean 4 algebraic and number-theoretic theorems (finite summation/products, Euclid's lemma, Dirichlet convolution commutative monoid, least-prime-factor Möbius cancellation and bidirectional Möbius inversion, Gauss totient sum and inversions for `phi, tau, sigma_1`, formal power series ring, universal Euler Distinct = Odd and Glaisher `k=3`, `q`-derivative logarithmic differentiation, universal divisor-sum and pentagonal partition recurrences, and universal Erdős–Chebyshev central-binomial and primorial bounds `prod_{p <= n} p < 4^n`), all `27` exact Lean 4 kernel witnesses, all `21` formal `neg_ctrl_*` refutations, and all `9,808/9,808` pure-`OM-2` integer and BigInt checks are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_number_theory_mobius_partitions.om` | `CLEAN` | `0` | `126` | `10` | `0` | `0` | `0` | `0` | `PASS` (`43868` B) | `3ec1266f7ced1a1101723c17aa42d97f494f2d4f8f3b74eca62399d9ec3f2f37` |
| `src/omsci_number_theory_mobius_partitions_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30612` B) | `4848651c6fd135dfb7e832b0667379dfd8ed9305fedec8e502e144c8ab2e6e47` |
| `experiments/number_theory_mobius_partitions/mobius_partitions_cert.om` | `CLEAN` | `0` | `85` | `9` | `0` | `0` | `0` | `0` | `PASS` (`34316` B) | `5d34a4b07faefdc19a3fe7f505ec143092164c482ff3940e3f0a5e01ba668cf4` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/number_theory_mobius_partitions.omp` (`672` bytes, SHA-256 `031580c52cbbd695ddaa88b2c7ec4e4f3ccab9eed802941f37ca081f05dca766`)
- **`omh08_x0`:** `0x588b6f851ab24077`
- **`root_digest`:** `0xe31553fb4c864c55`
- **`CERT_HASH_MOD`:** `31320729`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x588b6f851ab24077` (`rc=0`).
  - `--verify-capsule` stdin read on valid capsule: `VERI_PASS omh08_x0=0x588b6f851ab24077` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, witness `--verify-capsule` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on `TEX1`, `ZENO`, and `CFF1`.
- **Runtime suites verified inside `src/omsci_number_theory_mobius_partitions.om` (`ALL_CHECKS PASS=9808 FAIL=0`):**
  - **Pillar 1 (Dirichlet Ring, Möbius Inversion, Totient, Mertens & Farey — `8,641` checks):** Sieved primes, `phi`, `mu`, `tau`, `sigma_1`, `sigma_2` to `10,000`; Möbius fundamental identity (`500/500`), Gauss totient sum (`500/500`), Möbius inversion for `phi`, `tau`, `sigma_1` (`1,500/1,500`); simultaneous multiplicativity across all `6,087/6,087` coprime pairs in `[1..100]^2`; Mertens landmarks `M(100)=1`, `M(500)=-6`; and Farey sequence lengths `|F_n| = 1 + sum_{k=1}^n phi(k)` matched against brute-force reduced fractions (`50/50`, `|F_100|=3045`, `|F_500|=76117`).
  - **Pillar 2 (Euler Pentagonal Number Theorem & 4-Limb BigInt `p(0)..p(200)` — `405` checks):** Exact signed product expansion `prod_{m=1}^{200} (1 - q^m) mod q^201` (`201/201`, `23` nonzero in `{-1, 1}`), exact 4-limb base-`10^9` BigInt partition values `p(0)..p(200)` matching the divisor-sum recurrence `n*p(n) = sum_{k=1}^n sigma_1(k)*p(n-k)` (`200/200`), and exact landmarks (`p(10)=42`, `p(50)=204226`, `p(100)=190569292`, `p(200)=3972999029388`).
  - **Pillar 3 (Ramanujan Congruences, Dyson Rank vs. Crank, Euler & Glaisher — `274` checks):** Ramanujan mod `5` (`40/40`), mod `7` (`28/28`), mod `11` (`18/18`); Dyson rank balance at `(4,5)` and `(5,7)` vs. mod-`11` obstruction at `n=6` (`r_1=2, r_4=0`) resolved by Andrews–Garvan crank (`11/11`); Euler Distinct = Odd (`101/101`, `p_dist(100)=444793`); and Glaisher `k=3` (`81/81`, `p_no3(80)=841570`).
  - **Pillar 4 (12-Limb BigInt Erdős–Chebyshev Central-Binomial & Primorial Bounds — `470` checks):** For `n=1..60`, `C(2n,n) < 4^n` (`60/60`), `(2n+1)*C(2n,n) >= 4^n` (`60/60`), middle primorial divisibility `prod_{n < p <= 2n} p | C(2n,n)` (`60/60`), middle primorial `< 4^n` (`60/60`), Legendre `p`-adic valuation reconstruction (`60/60`; `C(120,60)=96614908840363322603893139521372656`); primorial upper bound `prod_{p <= n} p < 4^n` for `n=1..120` (`120/120`, `60#=1922760350154212639070`); and Chebyshev lower bound `(prod_{p <= n} p)^2 > 2^n` for `n=11..60` (`50/50`).
  - **Pillar 5 (Controls & Guards — `18` NCs + `6` Guards):** `18/18` runtime negative controls PASS (`nc_mask=262143` = `0x3ffff`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/number_theory_mobius_partitions/verify_mobius_partitions_exact.py` (SHA-256 `d1b7636f8e63f0330cf65acf39d6ea19895aced31f7bd764662c9ee5618dc93b`): `BIT_EXACT_PARITY OM2_VS_PYTHON=PASS` (`ALL_CHECKS PASS=18 FAIL=0`, `P200=3972999029388`, `M500=-6`, `F500=76117`, `PDIST100=444793`, `PNO3_80=841570`, `NC_PASS=18/18`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/NumberTheoryMobiusPartitionsLaw.lean` (SHA-256 `27ee6d7249798b3b16ec2cfdecb41993a4bfe6d87a7789fb56017595888dda99`)
- **Command:** `lean -DwarningAsError=true proofs/NumberTheoryMobiusPartitionsLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `230/230` verified public theorems (`182` universal algebraic & number-theoretic theorems + `27` exact kernel witnesses + `21` `neg_ctrl_*` broken-model negative controls refuted and PASS; `0` private theorems), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`/`dif_pos`/`dif_neg` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`230/230` public theorems audited; standard core axioms only: `31` completely axiom-free `[]`, `50` `[propext]`, `135` `[propext, Quot.sound]`, `14` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/number_theory_mobius_partitions.omp` | `672` B, `verify-capsule rc=0` | `031580c52cbbd695ddaa88b2c7ec4e4f3ccab9eed802941f37ca081f05dca766` |
| `paper/number_theory_mobius_partitions.tex` | `PLURAL_PRONOUN_COUNT=0` | `ac3ebe79d9b4b7044c8ab267c97ef2a9e66ea5023b7fec70ed39fbde6022586c` |
| `paper/number_theory_mobius_partitions.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `3eeb2d8e7328c0ed84b69a20783d74e3f65953b0fa58b3bc07c540100dbf5acb` |
| `paper/number_theory_mobius_partitions.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `73e98cb02caf3985c0f5109155787ba583c100df4fe44dd6e9a067d340aa24c5` |
| `paper/number_theory_mobius_partitions.cff` | `PLURAL_PRONOUN_COUNT=0` | `0f97472ca3ac9ef6596d7f35400646a241475b07635df186b82590f5d49ba93e` |
