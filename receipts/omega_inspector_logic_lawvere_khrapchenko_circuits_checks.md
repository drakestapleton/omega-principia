---
audit_metadata:
  stem: logic_lawvere_khrapchenko_circuits
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/LogicLawvereKhrapchenkoLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 140
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: LogicLawvereKhrapchenko.neg_ctrl_01_lawvere_no_surjection_bool
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_02_lawvere_no_surjection_nat
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_03_lawvere_fin3_fixed_point_free
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_04_russell_nat_membership_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_05_khrapchenko_par2_size3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_06_khrapchenko_par4_size15_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_07_khrapchenko_par8_size63_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_08_khrapchenko_par12_size143_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_09_khrapchenko_maj3_size3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_10_not_in_monotone_clone_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_11_xor_in_monotone_clone_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_12_and_in_affine_clone_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_13_or_in_affine_clone_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_14_shannon_n3_size2_cover_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_15_shannon_n5_size6_bound_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_16_php3_2_injective_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_17_php5_4_injective_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_18_tseitin_k4_odd_charge_sat_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_19_tseitin_triangle_odd_charge_sat_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: LogicLawvereKhrapchenko.neg_ctrl_20_tampered_tseitin_xor_clause_unsound
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `logic_lawvere_khrapchenko_circuits`

- **Title:** Exact Zero-Float Formal Logic, Diagonalization, and Boolean Circuit Complexity: Universal Lawvere Fixed-Point Theorem, Khrapchenko Omega(n^2) Parity Bound, Shannon Counting Bound, and Exact Tseitin & Pigeonhole Unsatisfiability
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Super-polynomial general circuit lower bounds (`NP` not in `P/poly`), Razborov-Rudich natural-proofs barriers, Godel's incompleteness theorem for full first-order Peano arithmetic with explicit recursive arithmetization, Cook-Levin Turing-machine tableau reductions, and exponential Resolution/Frege proof-size lower bounds for arbitrary `n`-variable PHP/Tseitin formulas remain **strictly outside** this exact algebraic-combinatorial scope. All universal Lawvere fixed-point theorems and diagonalization corollaries (Cantor, Russell, Barber, abstract Halting, Tarski truth undefinability, `Fin 3` and finite-table obstructions), universal Khrapchenko `Omega(n^2)` parity lower bounds and matching `Theta(n^2)` power-of-two upper bounds, universal Post clone separation and Shannon counting lower bounds, universal arbitrary-`n` odd-charge Tseitin and PHP unsatisfiability, and all five pure-`OM-2` combinatorial witness pillars are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_logic_lawvere_khrapchenko_circuits.om` | `CLEAN` | `0` | `130` | `10` | `0` | `0` | `0` | `0` | `PASS` (`50388` B) | `09261183553e1287681f83a41e3b5604f7280364139705042dab2237ea1ccfc7` |
| `src/omsci_logic_lawvere_khrapchenko_circuits_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`32100` B) | `ce15602ed3895ac2bf3e179ecc0a34a55ff171e8da5f7b9ba717331b7dbb7267` |
| `experiments/logic_lawvere_khrapchenko_circuits/logic_circuit_cert.om` | `CLEAN` | `0` | `91` | `10` | `0` | `0` | `0` | `0` | `PASS` (`34316` B) | `c01501f9028d4cd7a992d4a290a417c48a43f36e3363ed7c9ac3c5bf98905c72` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/logic_lawvere_khrapchenko_circuits.omp` (`672` bytes, SHA-256 `a77b1697dd85941cb13b6e738a4599891e81e84d209281a684d461e4ff2165b3`)
- **`omh08_x0`:** `0x247a46157da00268`
- **`root_digest`:** `0x2efb00fea9ba6209`
- **`CERT_HASH_MOD`:** `173304667`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x247a46157da00268` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_logic_lawvere_khrapchenko_circuits.om` (`39/39` PASS, `0` FAIL):**
  - **Pillar 1 (Khrapchenko Lower Bound, Optimal Parity Trees & Majority):** Exact `K(PAR_n) = n^2` for `n=1..12` (`PAR12_K=144`, `12/12`), explicit optimal `n^2`-leaf De Morgan parity formulas for `PAR_2` (`4`), `PAR_4` (`16`), and `PAR_8` (`64`) with `165/165` node-by-node Khrapchenko subadditivity checks, and exact `MAJ_{2k+1}` Khrapchenko bounds `(k+1)^2` for `k=1..5` (`5/5`, sum `90`).
  - **Pillar 2 (Post's Clones & Exact Shannon Counting):** Exhaustive closure over all `16` two-input Boolean functions (`2` Sheffer strokes `NAND=16`, `NOR=16`; `Monotone=6`; `Affine=8`; `{AND,NOT}=16`), exact Catalan formula counts `SHANNON_F3_2=78 < 2^8`, `SHANNON_F4_3=4232 < 2^16`, `SHANNON_F5_6=1366808210 < 2^32`, `SHANNON_F6_10=156046429449838380 < 2^63`, and `SHANNON_C5_5=145814540 < 2^32`.
  - **Pillar 3 (Propositional Proof Complexity: PHP, Tseitin & 3-SAT Gadgets):** Exhaustive UNSAT of `PHP_2^3` (`64`), `PHP_3^4` (`4096` + exact CNF parity `0` mismatches), and `PHP_4^5` (`1048576`) vs `n! = 2, 6, 24` for `PHP_n^n`; exact `F_2` handshaking + odd-charge Tseitin UNSAT (`0, 0, 0, 0`) vs `2^(|E|-|V|+1) = 8, 16, 32, 64` even-charge solutions on `K4`, `K3,3`, `Q3`, and Petersen `P10` (`32768` assignments); plus `52/52` Tseitin 3-SAT gate-gadget and circuit equisatisfiability checks.
  - **Pillar 4 (Finite Lawvere Diagonalization):** Exhaustive `66066` tables for `n=1..4`, deterministic LCG sampled `16384` tables for `n=5..8`, and exhaustive `81` 3-valued mod-3 tables with zero diagonal collisions.
  - **Pillar 5 (Controls & Guards):** `18/18` runtime negative controls PASS (`nc_mask = 262143`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/logic_lawvere_khrapchenko_circuits/verify_logic_circuits_exact.py` (SHA-256 `5016def80e12d458c8cea2740eafbcff78e537584f84c0bdb59876cb0a5635e4`): `PYTHON_EXACT_ORACLE_PARITY_PASS: all 5 pillars, 39/39 checks, 18/18 negative controls bit-exact with OM-2.`

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/LogicLawvereKhrapchenkoLaw.lean` (SHA-256 `eb56089b3d58374b2b1b70d1bd9e46ac71313e2b016dad0940835ae122a860bd`)
- **Command:** `lean -DwarningAsError=true proofs/LogicLawvereKhrapchenkoLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `140/140` verified public theorems (`120` universal and certificate theorems + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`140/140` public theorems, standard core axioms only: `38` completely axiom-free `[]`, `32` `[propext]`, `46` `[propext, Quot.sound]`, `24` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/logic_lawvere_khrapchenko_circuits.omp` | `672` B, `verify-capsule rc=0` | `a77b1697dd85941cb13b6e738a4599891e81e84d209281a684d461e4ff2165b3` |
| `paper/logic_lawvere_khrapchenko_circuits.tex` | `PLURAL_PRONOUN_COUNT=0` | `aa56f0617d5b611ffd4cad6063479b8d31a6f25c3e3aa7d8ca4135d4a6481cd8` |
| `paper/logic_lawvere_khrapchenko_circuits.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `6840a66ff4a301b7425a499d25514ab296585fda24018eea7acc7ad74f20077b` |
| `paper/logic_lawvere_khrapchenko_circuits.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `0e3b968d2cb8cea68d786b25b7cf62b07c049593c37799a8bbeb036dc274dd08` |
| `paper/logic_lawvere_khrapchenko_circuits.cff` | `PLURAL_PRONOUN_COUNT=0` | `06ceb57f0b9858202b73c77470729840a069c3e00c8cbde6628c80c46643c992` |
