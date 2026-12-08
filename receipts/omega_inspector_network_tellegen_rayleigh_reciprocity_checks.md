---
audit_metadata:
  stem: network_tellegen_rayleigh_reciprocity
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/NetworkTellegenRayleighFosterLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 164
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_01_kcl_violation_breaks_tellegen
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_02_nonconservative_voltage_breaks_tellegen
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_03_thomson_strict_excess_on_circulation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_04_dirichlet_strict_excess_on_perturbation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_05_cube_wrong_space_diag_4_5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_06_cube_wrong_adjacent_1_2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_07_cube_wrong_face_diag_2_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_08_octahedron_wrong_adjacent_1_2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_09_octahedron_wrong_opposite_2_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_10_petersen_wrong_adjacent_1_2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_11_petersen_wrong_nonadj_3_4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_12_cube_wrong_foster_sum_8
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_13_petersen_wrong_foster_sum_10
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_14_octahedron_wrong_foster_sum_6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_15_unbalanced_wheatstone_nonzero_bridge
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_16_rayleigh_violation_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_17_broken_star_delta_swapped_denom
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_18_asymmetric_directed_breaks_reciprocity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_19_fake_metric_violates_triangle
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: NetworkTellegenRayleighFosterLaw.neg_ctrl_20_kn_wrong_resistance_1_n
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `network_tellegen_rayleigh_reciprocity`

- **Title:** Exact Zero-Float Electrical Network Theory and Discrete Potential Theory: Universal Tellegen's Theorem, Thomson's Minimum-Power Principle, Rayleigh Monotonicity Law, Foster's Effective-Resistance Sum Rule, and Exact Platonic & Petersen Resistor Networks
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + stock Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **License:** Code `Apache-2.0 WITH LLVM-exception`; Preprint `CC-BY-4.0`.
- **Honest Claim-to-Proof Boundary:** Infinite resistor lattices (`Z^d` Green's functions and Polya recurrence/transience), continuum elliptic PDE boundary-value problems (`-div(sigma grad u) = f`), nonlinear/non-ohmic/active/non-reciprocal or AC reactive RLC elements, and general spectral Markov mixing bounds remain **strictly outside** this exact finite ohmic network scope. All finite-multigraph universal theorems (Discrete Divergence, Tellegen orthogonality & cross-circuit power balance, Thomson minimum power & strict minimum, Rayleigh monotonicity / no ohmic Braess paradox, Dirichlet minimum energy, Laplacian self-adjointness & reciprocity, discrete clamping minimum principle, effective-resistance triangle inequality, series/parallel, Kennelly Star-Delta Schur/Dirichlet equivalence, Wheatstone balance iff `R1*R4 = R2*R3`, arbitrary-`n` `K_n` & `C_n` closed forms and Foster sums) and all Platonic/Petersen/weighted certificates (`1,942` exact positive OM-2 checks + `18` runtime negative controls + `20` Lean 4 formal negative controls) are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_network_tellegen_rayleigh_reciprocity.om` | `CLEAN` | `0` | `185` | `10` | `0` | `0` | `0` | `0` | `PASS` (`81564` B) | `949bb9caf40a49e6a2839fd989e25925410c6fb96ff8eecc36c5d767a15110ca` |
| `src/omsci_network_tellegen_rayleigh_reciprocity_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`33576` B) | `529453cfb883d91f7fda651955e06080984b1bf81c92b71f12b8779f13f03b9c` |
| `experiments/network_tellegen_rayleigh_reciprocity/network_tellegen_cert.om` | `CLEAN` | `0` | `131` | `10` | `0` | `0` | `0` | `0` | `PASS` (`65532` B) | `0b63b8b6f752eb234d71e80d1a3870b25b3f3f0fb7c672e306a437a321cec17b` |

- **Spark Linux `omc` Safety Scan:** `0` variables named `rem`, `0` lines with `>= 2` `get` calls, `0` lines with `>= 3` `mul` calls, `0` `put` lines with nested `add mul`, `max_regs <= 10` across both `src/omsci_network_tellegen_rayleigh_reciprocity.om` (`max_regs=10`) and `src/omsci_network_tellegen_rayleigh_reciprocity_publish.om` (`max_regs=8`).

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/network_tellegen_rayleigh_reciprocity.omp` (`672` bytes, SHA-256 `ce94704b37d08a94c200e49551025f4dee1a6e73f0422a0c488b4b799d1adc66`)
- **`omh08_x0`:** `0xfacfcae6f7dd224f`
- **`root_digest`:** `0xe09092448abbddfd`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xfacfcae6f7dd224f` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`, `omh08_x0=0xfacfcae6f7dd224f`, `root_digest=0xe09092448abbddfd`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes across `TEX1`, `ZENO`, and `CFF1`.
- **Runtime suites verified inside `src/omsci_network_tellegen_rayleigh_reciprocity.om` (bit-exact parity with `network_tellegen_cert.om` and Python `Fraction` oracle):**
  - **Pillar 1 (Universal Tellegen Orthogonality & Laplacian Reciprocity):** `7` topologies (Wheatstone, `K_4`, 3D Cube `Q_3`, Octahedron, Petersen, Ladders `L_4` & `L_5`), `44` Tellegen checks (`V^T f = 0`, cross-circuit `V^(A)^T I^(B) = phi^(A)^T j^(B)`, weighted multi-cycle combinations), `130` pairwise Laplacian reciprocity checks `V_b^(a) = V_a^(b)`, FNV-1a `pillar1_hash=7655206530470267167`.
  - **Pillar 2 (Thomson's Minimum-Power & Dual Dirichlet Principle):** `6` weighted topologies, `26` fundamental-cycle Thomson perturbations and `28` interior-node Dirichlet perturbations with zero cross terms and exact primal-dual equality `E_flow(I*) = E_Dir(phi*) = R_eff(s,t)`, FNV-1a `pillar2_hash=586819592067038321`.
  - **Pillar 3 (Iconic Resistor Networks, Foster's First Theorem & Kirchhoff Matrix-Tree):** `17` networks passing Foster's sum rule `sum c_e R_eff(e) = n - 1` and `23` fraction-free Bareiss Kirchhoff Matrix-Tree ratios `R_eff(u,v) = tau(G/uv)/tau(G)` across `K_3..K_8`, 3D Cube `Q_3` (`tau=384`; `7/12, 3/4, 5/6`), Octahedron (`tau=384`; `5/12, 1/2`), Petersen (`tau=2000`; `3/5, 4/5`), `3` balanced & `2` unbalanced Wheatstone bridges, weighted `K_4`/`Q_3`/Octahedron, and ladders `L_4, L_5`, FNV-1a `pillar3_hash=17257271573222098182`.
  - **Pillar 4 (Rayleigh Monotonicity, Star-Delta `Y-Delta` Equivalence & Resistance Metric):** `106` edge-resistance increase checks (`R'_eff >= R_eff`, strict iff `I_e* != 0`), `28` Kennelly Star-Delta equivalence checks across `4` resistance triples (round-trip involutions + isolated & externally loaded circuits), and `1,560` ordered distinct-triple resistance metric triangle inequality checks across `6` graphs, FNV-1a `pillar4_hash=4023953182062630692`.
  - **Pillar 5 (Controls & Guards):** `18/18` runtime negative controls PASS (`nc_mask = 262143`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/network_tellegen_rayleigh_reciprocity/verify_network_tellegen_exact.py` (SHA-256 `cbb4a92a1a366ae6a8938ea20567a73f27835cacaff9715c5514b2086dc980a3`): `ALL_CHECKS_VERDICT=PASS`, `OM2_PYTHON_PARITY_VERDICT=BIT_EXACT_PASS` (all 17 metrics and all 4 FNV-1a hashes match identically).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/NetworkTellegenRayleighFosterLaw.lean` (SHA-256 `7f4b6d48f86fbb5021e9b477b6620a59a94518f043532d864df38279084ec537`)
- **Command:** `lean -DwarningAsError=true proofs/NetworkTellegenRayleighFosterLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `164/164` verified public theorems (`144` universal/certificate theorems + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS, plus `3` private helper lemmas), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`164/164` public theorems, standard core axioms only: `25` completely axiom-free `[]`, `10` `[propext]`, `128` `[propext, Quot.sound]`, and `1` theorem — `thomson_strict_minimum_universal` — using `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/network_tellegen_rayleigh_reciprocity.omp` | `672` B, `verify-capsule rc=0` | `ce94704b37d08a94c200e49551025f4dee1a6e73f0422a0c488b4b799d1adc66` |
| `paper/network_tellegen_rayleigh_reciprocity.tex` | `PLURAL_PRONOUN_COUNT=0` | `f93ad1923912ae49da62d64eff8758692886c1541c021ccd950e30b2c13786ea` |
| `paper/network_tellegen_rayleigh_reciprocity.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `5762fb2e6262c0bec6344742c56ff525607092eef70abcd392a28c49e55f74b2` |
| `paper/network_tellegen_rayleigh_reciprocity.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `1a0eed6b82fea626a93d642b3ddfa7a200f8f0a36a43e8b0888d0c09b34886d6` |
| `paper/network_tellegen_rayleigh_reciprocity.cff` | `PLURAL_PRONOUN_COUNT=0` | `64fd53db9b4764b8558a2400d01cbdeee0468912d407de28efa2d69190b9549f` |
