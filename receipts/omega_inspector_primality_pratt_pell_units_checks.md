---
audit_metadata:
  stem: primality_pratt_pell_units
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/PrimalityPrattPellLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 111
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: PrimalityPrattPellLaw.neg_ctrl_carmichael_561_fermat_base2_composite
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_carmichael_1105_fermat_base2_composite
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_carmichael_1729_fermat_base2_composite
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_pocklington_bound_fail_341
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_pocklington_gcd_fail_561
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_goldilocks_base2_not_primitive
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_goldilocks_tampered_plus2_composite
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_fermat5_pepin_fail
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_mersenne11_composite_not_prime
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_mersenne67_cole_composite
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_neg_pell_D3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_neg_pell_D7_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_neg_pell_D11_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_neg_pell_D19_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_neg_pell_D21_mod4eq1_still_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_neg_pell_D8_dvd4_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_perfect_square_D4_trivial_only
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: PrimalityPrattPellLaw.neg_ctrl_perfect_square_D9_trivial_only
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `primality_pratt_pell_units` (Paper #533)

- **Title:** Deterministic Primality Certificates, Goldilocks Primitive-Root Proof, Mersenne Lucas-Lehmer up to M_127, Exact Continued-Fraction Pell Units, and 111-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** The **infinitude of Fermat primes**, the **infinitude of Mersenne primes**, and the **complete asymptotic density of negative-Pell discriminants** remain **OPEN** problems in mathematics and are **explicitly NOT claimed**. The universal Pocklington–Lehmer primality theorem, unconditional primality and primitive root `a=7` of Omega Goldilocks `P_Gold = 2^64 - 2^32 + 1`, universal Korselt pseudoprimality, Brahmagupta infinite Pell towers, universal Euler-criterion negative-Pell obstructions (`D % 4 = 3`, `4 | D`, `p % 4 = 3` dividing `D`), and all `157` concrete BigInt certificates and controls are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_primality_pratt_pell_units.om` | `CLEAN` | `0` | `101` | `10` | `0` | `0` | `0` | `0` | `PASS` (`42116` B) | `e01083eede83c1e19bef47f08621a1059608cdf39620f98c1b57fb186fccdba0` |
| `src/omsci_primality_pratt_pell_units_publish.om` | `CLEAN` | `0` | `24` | `9` | `0` | `0` | `0` | `0` | `PASS` (`31128` B) | `c29a4fbab25db8df10b2251595969353c043557b2d7c49c1e1b5d3a2b5e49d14` |
| `experiments/primality_pratt_pell_units/pratt_pell_cert.om` | `CLEAN` | `0` | `62` | `10` | `0` | `0` | `0` | `0` | Reference source | `fe47f09437bd7e271fe9a8db8157ea4ce0a888d25bbd7e2c44d261fd48a149f1` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/primality_pratt_pell_units.omp` (`672` bytes, SHA-256 `88a70ecf44948f706255aedd60cf1d82e96599bc1e023646043d1289745691d6`)
- **`omh08_x0`:** `0x476931da5df364f0`
- **`root_digest`:** `0x8edf835511254875`
- **`receipt_fnv64`:** `5815288635706358128`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x476931da5df364f0` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_primality_pratt_pell_units.om` (`157` live certificates & controls):**
  - Fermat `F_0..F_4` deterministic Pepin/Pocklington primality (`a=2` for `F_0`, `a=3` for `F_1..F_4`) + exact BigInt composite factorizations `F_5 = 641 * 6700417` (Euler 1732) and `F_6 = 274177 * 67280421310721` (Landry 1880).
  - Omega 64-bit Goldilocks prime `P_Gold = 2^64 - 2^32 + 1`: exact factorization `P_Gold - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537`, Pocklington bound `F = 2^32 * 3` (`F^2 > P_Gold`), `7^(P_Gold - 1) == 1`, and primitive-root verification across all `6/6` prime factors (`q in {2, 3, 5, 17, 257, 65537}`).
  - All `12` classic Mersenne primes `M_2..M_127 = 2^127 - 1` via exact 480-bit Base-`2^30` BigInt Lucas-Lehmer (`ll_res = 0`) + composite factorizations and nonzero Lucas-Lehmer residues for `M_11 = 23 * 89`, `M_23 = 47 * 178481`, `M_29 = 233 * 1103 * 2089`, and Cole's `M_67 = 193707721 * 761838257287`.
  - Exhaustive Carmichael refutations (`561, 1105, 1729, 2465, 2821`): exact 3-prime factorizations, Korselt criterion `(p_i - 1) | (n - 1)`, and exhaustive coprime Fermat pseudoprimality across all `6,336/6,336` coprime bases (`320 + 768 + 1296 + 1792 + 2160`).
  - All `110` non-square continued-fraction fundamental Pell units `D in [2, 120]` (`24` odd-period negative Pell units + `86` even-period discriminants, max period `L=16` at `D=94`, `D=61` `x1=1766319049`, `D=97` `x1=62809633`, Fermat's 15-digit challenge `D=109` `x1=158070671986249`) plus verified quadratic and cubic Brahmagupta towers `(x2, y2)`, `(x3, y3)` for all `110/110` discriminants.
  - `18/18` runtime negative controls PASS.
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/primality_pratt_pell_units/verify_pratt_pell.py` (SHA-256 `3e8a3582ffcea5c245f7ba5efb51ee3315a1deadd623512d131b295fb090a382`): `ORACLE_CROSSCHECK_PASS: fermat=5+2 goldilocks=P_64(6_factors,a=7) mersenne=12+4(up_to_M127) carmichael=5 pell=110(odd=24,even=86,max_L=16@D=94,max_x1=158070671986249@D=109) neg_ctrl=18`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/PrimalityPrattPellLaw.lean` (SHA-256 `36ce75efe1aa9cf3094adf2667a1ff95122acac60c1fef78eb042021d4aa24ed`)
- **Command:** `lean -DwarningAsError=true proofs/PrimalityPrattPellLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `111/111` verified theorems (`93` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`111/111` theorems, standard core axioms only; `14/111` concrete certificate theorems are completely axiom-free `[]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/primality_pratt_pell_units.omp` | `672` B, `verify-capsule rc=0` | `88a70ecf44948f706255aedd60cf1d82e96599bc1e023646043d1289745691d6` |
| `paper/primality_pratt_pell_units.tex` | `PLURAL_PRONOUN_COUNT=0` | `c5438c39e3049cee629412ced74596cb952f790003f528bdeeeabd9d95d83862` |
| `paper/primality_pratt_pell_units.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `0007a41b14edddc26a16cf20b9e2e5c87c9edfc60a89614e53d430d7d6c4060f` |
| `paper/primality_pratt_pell_units.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `f2db25144a67e6e5ae2f3eff05691ab7ef6324b6a7c00c97d98077bebcea7bd6` |
| `paper/primality_pratt_pell_units.cff` | `PLURAL_PRONOUN_COUNT=0` | `d09eda73d47c5796ebe03d90aad34dc4680eaec1220b6faf8ae0cb86ebea0bf2` |
