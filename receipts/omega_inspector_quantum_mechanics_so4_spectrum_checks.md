---
audit_metadata:
  stem: quantum_mechanics_so4_spectrum
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/QuantumMechanicsSO4Law.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 87
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: QuantumMechanicsSO4Law.neg_ctrl_01_sub_heisenberg_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_02_wrong_ladder_comm_ghost_norm
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_03_wrong_su2_casimir_j_sq
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_04_missing_zero_point_energy
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_05_wrong_su2_comm_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_06_finite_dim_heisenberg_obstruction
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_07_wrong_balmer_h_alpha
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_08_wrong_hydrogen_degeneracy
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_09_wrong_hermite_ode_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_10_wrong_laguerre_ode_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_11_correlated_gaussian_not_heisenberg_sat
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_12_rs_covariance_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_13_wrong_coulomb_virial_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_14_missing_pauli_so4_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_15_missing_cg_singlet
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumMechanicsSO4Law.neg_ctrl_16_wrong_hf_inv_r
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `quantum_mechanics_so4_spectrum` (Paper #536)

- **Title:** Exact Zero-Float Algebraic Quantum Mechanics: Pauli SO(4) Hydrogen Spectrum, Harmonic Oscillator Ladder, SU(2) Casimir, Robertson-Schrodinger Uncertainty, Virial and Hellmann-Feynman Laws, and 87-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (`PHYSICAL_QPU_NOT_RUN`; Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Relativistic Dirac/QED radiative corrections (Lamb shift, anomalous magnetic moment) and interacting multi-electron continuum scattering remain **strictly outside** this non-relativistic algebraic quantum mechanics scope. All five finite/exact algebraic pillars — Harmonic Oscillator Fock ladder & Hermite polynomials, `SU(2)` Chevalley irreps & Clebsch-Gordan dimension conservation, Pauli `SO(4) ~= SU(2) x SU(2)` Hydrogen spectrum & Laguerre radial polynomials, exact Robertson-Schrodinger Lagrange uncertainty over `Z[i]^d`, and Quantum Virial / Hellmann-Feynman theorems — are `100%` unconditionally certified.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_quantum_mechanics_so4_spectrum.om` | `CLEAN` | `0` | `134` | `11` | `0` | `0` | `0` | `0` | `PASS` (`53220` B) | `29d7d31b6c6fec74b343c1cb975b7bd43c58f360d391a3dac3811001251136f5` |
| `src/omsci_quantum_mechanics_so4_spectrum_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30136` B) | `2e71bc7b6a964000e0307fd84fdd0335cb81547f9ea1258503aca1b2b1ad2b7c` |
| `experiments/quantum_mechanics_so4_spectrum/qm_so4_spectrum_cert.om` | `CLEAN` | `0` | `89` | `11` | `0` | `0` | `0` | `0` | `PASS` (`36036` B) | `0d766fea130cb05fe155cb3de1d60fca4d9df2ec5ad21f98556e97d4bba6e32f` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/quantum_mechanics_so4_spectrum.omp` (`672` bytes, SHA-256 `4ecd4f1849493a42330fa2db8662af4a9609e9d15dadc202bf8e3116d8e177ab`)
- **`omh08_x0`:** `0x18b150c586c3be7c`
- **`root_digest`:** `0x0c74fe00e7b4265e`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x18b150c586c3be7c` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_quantum_mechanics_so4_spectrum.om`:**
  - **Pillar 1 (Harmonic Oscillator & Hermite):** `N=16` exact integer Fock matrices (`[a, a^dag] = I` on physical levels `n=0..14`, boundary `-15`, `Tr([a, a^dag]) = 0`, `E_n = n + 1/2`, `DeltaX^2 * DeltaP^2 = (2n+1)^2/4` from `1/4` to `841/4`, dilation virial operator identity `[2H, D4] = 4(2X^2 - 2P^2)` on `0..12`), plus Hermite `H_0..H_12` exact ODE, derivative ladder `H_n' = 2n H_{n-1}`, and `169/169` exact Gaussian orthogonality integrals (`max|int| = 34362319799808000 < 2^63`).
  - **Pillar 2 (`SU(2)` Casimir & Clebsch-Gordan):** `6/6` exact `Z[i]` Chevalley irreps (`j = 1/2..3`, `dim = 2..7`, cyclic `[2J_a, 2J_b] = 2i(2J_c)`, `4J^2 = s(s+2)I` with `4j(j+1) in {3,8,15,24,35,48}` sum `133`, exact metric Hermiticity `G*M = M^dag*G`) and `121/121` Clebsch-Gordan dimension conservation pairs (`0 <= 2j1, 2j2 <= 10`, dimension sum `4356`).
  - **Pillar 3 (Pauli `SO(4)` Hydrogen, Rydberg & Laguerre):** Explicit `n^2 x n^2` Kronecker matrices for `n=1..4` (`dim = 1, 4, 9, 16`, `9` cyclic `SO(4)` commutators, `L.A = A.L = 0`, `(2L)^2 + (2A)^2 + 4I = 4n^2 I`, `E_n = -1/(2n^2)`, `sum Tr(4L^2) = 648`), shell degeneracy `sum_{l=0}^{n-1}(2l+1) = n^2` for `n=1..30` (`sum = 9455`), `13` exact reduced Rydberg/Lyman/Balmer/Paschen/Brackett transitions, `120` Rydberg-Ritz triples (`1 <= n1 < n2 < n3 <= 10`), and `21` scaled associated Laguerre radial polynomials (`n <= 6`) across both radial ODE and `91/91` exact orthogonality pairs (`max|int| = 834624000`).
  - **Pillar 4 (Robertson-Schrodinger Uncertainty):** Exact Lagrange sum-of-squares identity over `Z[i]^d`: `3/3` spin-1/2 exact saturations (`surplus = 0`, including generic states `(2, 1+i)` and `(3-i, 1+2i)` with nonzero covariance and commutator), spin-1 coherent state `(1, i, 0)` exact saturation (`surplus = 0`) vs generic state `(1, 2+i, 3-i)` strict inequality (`surplus = 6062080`), and `5/5` correlated Gaussian wavepackets.
  - **Pillar 5 (Quantum Virial & Hellmann-Feynman):** `15` harmonic virial levels (`k=2`), `12` Coulomb virial levels (`k=-1`), `30` Hydrogen `(Z, n)` Hellmann-Feynman derivative pairs, and `4/4` exact `2x2` Pythagorean Hermitian families (`(3,4,5), (5,12,13), (8,15,17), (7,24,25)`, `sum r^2 = 1108`).
  - **Pillar 6 (Controls & Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/quantum_mechanics_so4_spectrum/verify_qm_so4_exact.py` (SHA-256 `c56a53c64ed112e8f7b499e2a37f1532cce60263dc924a99256c0ee76eb2d481`): `status: ALL_PASS`, `negative_controls_count: 16`, `negative_controls_all_rejected: true`, `100%` exact parity with pure-`OM-2`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/QuantumMechanicsSO4Law.lean` (SHA-256 `063a258c41ad9ed2b3c3ab80ddae82ead7cfc8a517c0041b044bfd942dbecee5`)
- **Command:** `lean -DwarningAsError=true proofs/QuantumMechanicsSO4Law.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `87/87` verified theorems (`71` universal/structural/certificate theorems + `16` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` `if_pos`/`if_neg`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`87/87` theorems, standard core axioms only: `32` completely axiom-free `[]`, `4` `[propext]`, `48` `[propext, Quot.sound]`, `3` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/quantum_mechanics_so4_spectrum.omp` | `672` B, `verify-capsule rc=0` | `4ecd4f1849493a42330fa2db8662af4a9609e9d15dadc202bf8e3116d8e177ab` |
| `paper/quantum_mechanics_so4_spectrum.tex` | `PLURAL_PRONOUN_COUNT=0` | `09a7ef799e78df661d4cc525ea927f7d434584bab2e7dda4197951b1a8defd4d` |
| `paper/quantum_mechanics_so4_spectrum.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `5b7596a91d00e0350d6d7f1e677fb7ab986749535e94e194613c887e199363fe` |
| `paper/quantum_mechanics_so4_spectrum.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `73a8bb29b1202038ba8cb00a52c6d90f1ccf7bd2d236cf1ac13cfe845d50155a` |
| `paper/quantum_mechanics_so4_spectrum.cff` | `PLURAL_PRONOUN_COUNT=0` | `d9b279f688ecfa148e086c81ff840de908bc003c0c929cce762b8beaac612342` |
