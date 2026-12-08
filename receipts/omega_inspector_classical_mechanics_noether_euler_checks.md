---
audit_metadata:
  stem: classical_mechanics_noether_euler
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/ClassicalMechanicsNoetherEulerLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 110
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_01_broken_newton3_momentum_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_02_noncentral_force_angmom_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_03_explicit_euler_angmom_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_04_dissipative_drag_energy_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_05_wrong_lrl_sign_not_conserved
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_06_lrl_with_L_component_not_ortho
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_07_non_inverse_square_precession
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_08_wrong_eccentricity_energy_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_09_wrong_kepler_conic_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_10_wrong_euler_sign_energy_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_11_wrong_euler_sign_angmom_drift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_12_intermediate_axis_not_posdef
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_13_intermediate_axis_not_negdef
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_14_minor_axis_not_unstable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_15_major_axis_not_unstable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalMechanicsNoetherEuler.neg_ctrl_16_non_orthogonal_cayley_breaks_L2
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `classical_mechanics_noether_euler` (Paper #550)

- **Title:** Exact Zero-Float Analytical Mechanics: Universal Noether Conservation, Discrete Stormer-Verlet Variational Integrators, Kepler Laplace-Runge-Lenz Conic Law, Rigid-Body Euler Equations, Dzhanibekov Intermediate-Axis Instability, and 110-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Non-integrable general 3-body long-time chaos / KAM invariant tori and continuous PDE field-theoretic Noether currents on infinite-dimensional jet bundles remain **strictly outside** this finite-DOF exact algebraic scope. All arbitrary-$N$ discrete and continuous Noether conservation laws, Stormer-Verlet symplecticity and time-reversibility, Kepler LRL conic identities and 4-regime classification, rigid-body Euler invariants, minor/major Lyapunov stability barriers, unconditional Dzhanibekov intermediate-axis instability, exact rational-square separatrix planes, discrete Cayley rotations, and all 26 runtime suites are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_classical_mechanics_noether_euler.om` | `CLEAN` | `0` | `120` | `11` | `0` | `0` | `0` | `0` | `PASS` (`53060` B) | `7c8f2b930e9d8d15110c2bf77b08e01d975b7a594f4ca3f36940b530b6442764` |
| `src/omsci_classical_mechanics_noether_euler_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30704` B) | `85e7a69c66a587f4ed86f1ad07488eeff89a45383a2488b2ffd3de17aaed7430` |
| `experiments/classical_mechanics_noether_euler/classical_noether_euler_cert.om` | `CLEAN` | `0` | `82` | `11` | `0` | `0` | `0` | `0` | `PASS` (`35832` B) | `3d6917cb3274f7e0ed547d1742e7ef551871a34a8eb04b84c71d845af6f36882` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/classical_mechanics_noether_euler.omp` (`672` bytes, SHA-256 `1d9a058b2ce77e0e65be0485fd5f99d266bbf2b3619ddadc286ba957a49dfde8`)
- **`omh08_x0`:** `0x6ac59ec591461d4b`
- **`root_digest`:** `0x45ed484b8a8058ed`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x6ac59ec591461d4b` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_classical_mechanics_noether_euler.om` (`26/26` PASS):**
  - **Pillar 1 (Discrete & Continuous Noether Conservation):**
    - `5` states × `500` steps = `2,500` unreduced `Z` 3-body Stormer-Verlet steps (`P_drift=0`, `L_drift=0`).
    - `5` states × `500` steps = `2,500` unequal-mass `m=(2,3,5)` nonlinear quartic `F_p` (`p=1000000007`) Velocity-Verlet steps (`P_drift=0`, `L_drift=0`).
    - `12` continuous 3D multi-particle Noether states (`sum F = 0`, `sum r x F = 0`, Beltrami `dT + dV = 0`).
  - **Pillar 2 (Kepler Conic & Laplace-Runge-Lenz Vector Algebra):**
    - `12` 3D Pythagorean quadruple states (`A.L=0`, `|A|^2 = mu^2 + 2E|L|^2`, `A.r + mu*r = |L|^2`, `dA/dt = 0`).
    - Exact 4-regime partition: `circular=2`, `elliptic=4`, `parabolic=3`, `hyperbolic=3`.
  - **Pillar 3 (Rigid-Body Euler Equations, Dzhanibekov Instability & Discrete Cayley Splitting):**
    - `12` asymmetric inertia triples (`0 < I1 < I2 < I3`) × `24` angular-velocity states = `288` pairs (`d(2T)/dt=0`, `d(L^2)/dt=0`, Lyapunov `V1 >= 0`, `V3 >= 0`, exact `S2` factorization).
    - `12` Dzhanibekov intermediate-axis instability checks (`S2` indefinite, `lam2^2 > 0`, `lam1^2 < 0`, `lam3^2 < 0`).
    - `6` exact rational-square separatrix triples (`(2,3,6)` `s=3`, `(1,5,9)` `s=3`, `(2,5,8)` `s=2`, `(3,5,15)` `s=5`, `(1,4,16)` `s=8`, `(1,13,25)` `s=5`; `S2(±s*w3, w2, w3) = 0`).
    - `200` zero-drift discrete Cayley rotation steps (`100` McLachlan Lie-Poisson `F_p` steps + `100` unreduced `Z` Pythagorean Cayley steps).
  - **Pillar 4 (Negative Controls & Capsule Guards):**
    - `16/16` runtime negative controls PASS (`nc_mask = 65535`).
    - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/classical_mechanics_noether_euler/verify_classical_mechanics_exact.py` (SHA-256 `11257e04594bc33fc9765aeef3c6fde8e1978a0331eea02741f955419da8fe96`): `ALL_EXACT_FRACTION_ORACLE_CHECKS PASS` (`ORACLE_OM2_BINARY_PARITY rc=0 pass=26 fail=0 PASS`, including unreduced `Q -> F_p` homomorphism verification).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/ClassicalMechanicsNoetherEulerLaw.lean` (SHA-256 `0fb599c02aa0fd5f77963bf349b4d2fa974d164c7f03ed825c9aed4b8caa1e46`)
- **Command:** `lean -DwarningAsError=true proofs/ClassicalMechanicsNoetherEulerLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `110/110` verified theorems (`94` universal/structural/certificate theorems + `16` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`/`unfold` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`110/110` theorems, standard core axioms only: `3` `[propext]`, `23` `[propext, Quot.sound]`, `84` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/classical_mechanics_noether_euler.omp` | `672` B, `verify-capsule rc=0` | `1d9a058b2ce77e0e65be0485fd5f99d266bbf2b3619ddadc286ba957a49dfde8` |
| `paper/classical_mechanics_noether_euler.tex` | `TEX1` bit-exact, `PLURAL_PRONOUN_COUNT=0` | `7f078aa23fd5263f0e3874f2ae42cad70b43b626c1c3dc4c37787b73e631f4e4` |
| `paper/classical_mechanics_noether_euler.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `1bd0bee18eebef06f4a2de72163185d5ef40023bd1a3012fd608ac7081378017` |
| `paper/classical_mechanics_noether_euler.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `c3fce667b83b8fe2478eff223e0d46b42f204f113ea4a06cf78b34e90cc0e1f0` |
| `paper/classical_mechanics_noether_euler.cff` | `PLURAL_PRONOUN_COUNT=0` | `d8badd4654bdccb15951b8847abe802b28b481b3e82181dfb01386ef46b0fd1e` |
