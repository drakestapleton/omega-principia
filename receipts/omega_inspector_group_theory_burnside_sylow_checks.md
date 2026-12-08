---
audit_metadata:
  stem: group_theory_burnside_sylow
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/GroupTheoryBurnsideSylowLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 172
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_no_normal_subgroup_order_16
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_no_normal_subgroup_order_12
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_no_normal_subgroup_order_15
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_no_normal_subgroup_order_20
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_no_normal_subgroup_order_30
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_5cycles_not_single_class
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_not_abelian
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a5_center_not_nontrivial
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_s5_not_simple
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_s5_transposition_not_even
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_a4_lagrange_converse_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_q8_not_abelian
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_q8_center_not_trivial
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_pgroup_center_cannot_be_trivial
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_burnside_corrupted_cube_not_div24
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_bracelet6_not_equal_necklace6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_unlabeled_graphs_n4_not_naive_div
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GroupTheoryBurnsideSylowLaw.neg_ctrl_sylow_violations_a5
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `group_theory_burnside_sylow`

- **Title:** Exact Zero-Float Finite Group Theory, Burnside-Polya Enumeration, Class-Equation p-Group Center Theorem, and Unconditional Simplicity of A_5: A 172-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** General Sylow existence, conjugacy, and congruence theorems for arbitrary finite groups of arbitrary order (certified here exhaustively on `A_5` with `n_2 = 5, n_3 = 10, n_5 = 6` plus universal Lagrange, Orbit-Stabilizer, Burnside, Class Equation, and prime-power `p`-group center theorems in Lean 4), the Feit-Thompson odd-order theorem, and the Classification of Finite Simple Groups remain **strictly outside** this exact finite-group and Burnside-Polya scope. All universal theorems (`lagrange_theorem`, `orbit_stabilizer_theorem`, `burnside_lemma`, `class_equation`, `pgroup_center_nontrivial`), unconditional simplicity of `A_5` (`a5_is_simple`), the `A_4` Lagrange-converse counterexample (`a4_no_subgroup_of_order_6`), Hamiltonian normality of `Q_8` (`q8_hamiltonian_nonabelian`), and exact Burnside-Polya enumerations (`unlabeled_graphs_n4_eq_11`, etc.) are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | `eager_bounds` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_group_theory_burnside_sylow.om` | `CLEAN` | `0` | `135` | `10` | `0` | `0` | `0` | `0` | `0` | `PASS` (`47428` B) | `f1b093c026c8026a4afbbe9de7b455978ad8cbdf511ab8fc6d11adb6a58dddd0` |
| `src/omsci_group_theory_burnside_sylow_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `0` | `PASS` (`30988` B) | `af830ead04d70f02e0f7299716b0870b018dbe32cc23a0ee6d20a79cc77a5cbc` |
| `experiments/group_theory_burnside_sylow/group_burnside_cert.om` | `CLEAN` | `0` | `95` | `11` | `0` | `0` | `0` | `0` | `0` | `PASS` (`33152` B) | `5050c5f54b35062054d551ce48dc15cc005e796a67a2d5cbb512d4d575bbc655` |

- **Spark Linux `omc` Hazard Check (`src/omsci_group_theory_burnside_sylow.om` and `_publish.om`):** `max_regs <= 10`, `0` variables named `rem`, `0` lines with `>= 3` `get` or `>= 3` `mul` calls.

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/group_theory_burnside_sylow.omp` (`672` bytes, SHA-256 `79e425500ce09fb8f6a1a6036b7d6d94fc1862f8de89cece42d25201d1c4cb71`)
- **`omh08_x0`:** `0xc551b29a906a3a00`
- **`root_digest`:** `0x1c45c7eeaf1d969c`
- **`pillar1_group_hash`:** `3217567696608417616`
- **`pillar2_burnside_hash`:** `11660670803780864179`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - Witness human-summary mode (`< /dev/null`): `OMSC01_GROUP_THEORY_BURNSIDE_SYLOW_WITNESS: PASS` (`rc=0`).
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xc551b29a906a3a00` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_group_theory_burnside_sylow.om`:**
  - **Pillar 1 (Exact Finite Groups: `S_5`, `A_5`, Sylow, `A_4`, `Q_8`, `D_3..D_12`):**
    - `S_5` (`120` elements via Lehmer codes): exhaustive identity/inverse, `14,400` parity homomorphism pairs, `1,728,000` associativity triples (`120^3`), `7` conjugacy classes (`1+10+15+20+20+24+30=120`).
    - `A_5` (`60` even permutations): `5` conjugacy classes (`1+12+12+15+20=60`, `5`-cycles split), unconditional simplicity (`2` valid normal sizes `{1, 60}` across all `16` class-union subsets), perfectness `[A_5, A_5] = A_5` (`60/60` single commutators), exact Sylow counts `n_2=5, n_3=10, n_5=6` with `n_p = 1 (mod p)`, `n_p | 60`, and single-orbit conjugacy (`conj=1`).
    - `A_4` (`12` elements): exhaustive scan over `2,048` subsets yields `10` total subgroups and `0` subgroups of order `6` (Lagrange converse counterexample).
    - `Q_8` (`8` elements): associative, non-abelian, `|Z(Q_8)|=2`, all `6/6` subgroups normal (Hamiltonian).
    - Dihedral groups `D_3..D_12`: `10/10` centers and class equations verified.
  - **Pillar 2 (Burnside-Polya Enumeration, Platonic Solids & Unlabeled Graphs):**
    - Necklaces (`C_n`) and bracelets (`D_n`) for `n=1..12, k=2..4`: `72/72` exact checks plus `16/16` exhaustive binary brute-force matches (`n=1..8`; chiral split at `n=6`: `14` necklaces vs `13` bracelets).
    - Cube `24`-rotation group from `(R_x, R_y)` on `6` faces & `8` vertices: face colorings `k=2..6 -> (10, 57, 240, 800, 2226)`, vertex colorings `k=2,3 -> (23, 333)`, brute-force orbit-stabilizer over `64` faces (`10` orbits) and `256` vertices (`23` orbits).
    - Dodecahedron (`k=2: 96`) and icosahedron (`k=2: 17,824`) `60`-rotation `A_5` Polya colorings.
    - Unlabeled graphs `n=2..5` (`2, 4, 11, 34`; OEIS A000088) via `S_n` edge-cycle Burnside + brute-force verification on `n=2,3,4` (`11` orbits over `64` labeled `4`-vertex graphs, `5/5` orbit-stabilizer checks).
  - **Pillar 3 (Controls & Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/group_theory_burnside_sylow/verify_group_burnside_exact.py` (SHA-256 `61f8162e46b6fea904085b21c3fa2aebae782cc1f37d929e61b9abd08347665f`): `PYTHON_ORACLE_CROSS_CHECK=PASS matched_fields=41`, `pillar1_group_hash=3217567696608417616`, `pillar2_burnside_hash=11660670803780864179`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/GroupTheoryBurnsideSylowLaw.lean` (SHA-256 `a74815223e486ba82067beabad8324151185b1531ec5afa115f373c8461b67d0`)
- **Command:** `lean -DwarningAsError=true proofs/GroupTheoryBurnsideSylowLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `172/172` verified public theorems (`154` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS, backed by `5` private helpers), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`172/172` public theorems, standard core axioms only: `26` completely axiom-free `[]`, `11` `[propext]`, `62` `[propext, Quot.sound]`, `73` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/group_theory_burnside_sylow.omp` | `672` B, `verify-capsule rc=0` | `79e425500ce09fb8f6a1a6036b7d6d94fc1862f8de89cece42d25201d1c4cb71` |
| `paper/group_theory_burnside_sylow.tex` | `PLURAL_PRONOUN_COUNT=0` | `3908a81e346ed2aae4d3a8d8751d1ffcb69dc32b5601730dd0902719621cfc6a` |
| `paper/group_theory_burnside_sylow.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `d043ea916256d8b822118480dcff34e564dc6de34cc37322d32932559d870fed` |
| `paper/group_theory_burnside_sylow.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `5dcf5d4399ee541bc2ee8daaaeb042fbf547dc94955df8c5cfd370425d299a97` |
| `paper/group_theory_burnside_sylow.cff` | `PLURAL_PRONOUN_COUNT=0` | `bdb056de79eb5121eed83d9f4a2219bc66603decfac2a7bc7c268c18b1d3f3fa` |
