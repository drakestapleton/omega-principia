---
audit_metadata:
  stem: celestial_symplectic_3body
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/CelestialSymplecticLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 83
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: CelestialSymplectic.neg_ctrl_01_explicit_euler_not_symplectic
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_02_explicit_euler_strict_energy_growth
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_03_implicit_euler_not_symplectic
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_04_perturbed_verlet_not_symplectic
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_05_verlet_step_too_large_indefinite
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_06_ruth3_perturbed_inconsistent
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_07_naive_yoshida_fails_order4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_08_noncentral_torque_breaks_angmom
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_09_asymmetric_force_breaks_momentum
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_10_non_equilateral_fails_lagrange
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_11_pluto_charon_fails_gascheau_routh
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_12_asymmetric_235_fails_gascheau_routh
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_13_bogus_mu_R_lower_bound_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_14_equal_mass_rho2_not_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CelestialSymplectic.neg_ctrl_15_disjoint_bracket_no_sign_change
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `celestial_symplectic_3body` (Paper #527)

- **Title:** Exact Celestial Mechanics, Sp(2) Symplectic Integrators, 76,439-Bit Zero-Drift Shadow Hamiltonians, Lagrange-Gascheau-Routh & Euler Quintic Laws, and 83-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero floats, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Nonlinear KAM stability of the general 3-body problem, full global regularity / Arnold diffusion, and continuous-time non-integrable chaotic orbits remain outside this exact algebraic, symplectic-integrator, and linearized Gascheau-Routh scope (`NOT_RUN`); every reported symplectic identity, 76,439-bit BigInt shadow-Hamiltonian trajectory, dyadic conservation law, algebraic stability boundary, and quintic root bracket is 100% machine-checked.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_celestial_symplectic_3body.om` | `CLEAN` | `0` | `101` | `11` | `0` | `0` | `0` | `0` | `PASS` (`50688` B) | `483fa784f9aeb6c3293e45c6cf1b5f868d46808b361bd403a9ab9cc0ac04b52c` |
| `src/omsci_celestial_symplectic_3body_publish.om` | `CLEAN` | `0` | `24` | `8` | `0` | `0` | `0` | `0` | `PASS` (`34488` B) | `d5f29168fe7f8dbf6327e909a6b3863d4c225544a866648ac46c3c6a4669703c` |
| `experiments/celestial_symplectic_3body/celestial_symplectic_cert.om` | `CLEAN` | `0` | `71` | `11` | `0` | `0` | `0` | `0` | Reference source | `0b1bdd8a1803a409de7dda6e6170704cd8b20797ceca347b7a135982eb497227` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/celestial_symplectic_3body.omp` (`672` bytes, SHA-256 `6d8bbf8a753470ef7223e063ab97dd08f32812889aa59f88438508e12b15441a`)
- **`omh08_x0`:** `0xd41e9d4e140ee634`
- **`root_digest`:** `0x37a32849cd5a8af3`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xd41e9d4e140ee634` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified live inside `src/omsci_celestial_symplectic_3body.om` (`0.91s` user on Apple Silicon):**
  - `Section 1`: Exact `Sp(2)` symplecticity for Kick, Drift, Störmer-Verlet (`D=4000`), Ruth-3 (`D=1728000000`), and exact `Q(2^(1/3))` Yoshida-4 order-1/order-4 conditions and stage symplecticity (`D=864000`).
  - `Section 2`: Live 10,000-step 76,439-bit (`2,548` limbs) BigInt Störmer-Verlet zero-drift shadow Hamiltonian (`q_mod=384867108, p_mod=600201581, d_mod=586507352`) vs 10,000-step 33,220-bit (`1,108` limbs) Explicit Euler `> 10^43x` secular blowup (`q_mod=849856276, p_mod=627986372, d_mod=501244611`).
  - `Section 3`: Exact dyadic 2-body Kepler (`120` steps, `lz0=1200000, rmin=536, rmax=1154`) and 3-body central-force (`100` steps, `lz0=2060000, rmin=200, rmax=6438`) zero-ULP conservation of `P`, `CM`, and `L_z`.
  - `Section 4`: Lagrange equilateral `Z[sqrt(3)]` force balance (`6/6` mass triples), `Z[sqrt(69)]` Routh critical ratio (`3852089/10^8 < mu_R < 3852090/10^8`), and Gascheau-Routh linear stability across `6/6` systems (Sun-Jupiter `delta=1070035`, Sun-Earth `delta=110844715267`, Earth-Moon `delta=457819` stable; Pluto-Charon `delta=-508779`, `(1,1,1)` `delta=-72`, `(2,3,5)` `delta=-737` unstable).
  - `Section 5`: Euler collinear quintic exact equal-mass root (`r=1`) and `6/6` `10^-6` rational sign-change root isolation brackets for Sun-Earth and Earth-Moon `L1, L2, L3`.
  - `Section 6`: `15/15` runtime negative controls (`nc_mask=0x7fff`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/celestial_symplectic_3body/verify_celestial_exact.py` (SHA-256 `d52a1113eaa7bb6d9615e503c75179bdf50c8adbc727a40f2e526f353c1271ab`): `100% BIT-EXACT PARITY` across all `38` checks (`23` positive + `15` negative controls).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/CelestialSymplecticLaw.lean` (SHA-256 `bc247bee03336991b21bcb70eadc7858cbb66afc5f3f0b4b42cdd21e23ab11ce`)
- **Command:** `lean -DwarningAsError=true proofs/CelestialSymplecticLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `83/83` verified public theorems (+ `2` private helper lemmas = `85` theorem declarations: `68` universal/algebraic/certificate theorems + `15` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`83/83` public theorems, standard core axioms only).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/celestial_symplectic_3body.omp` | `672` B, `verify-capsule rc=0` | `6d8bbf8a753470ef7223e063ab97dd08f32812889aa59f88438508e12b15441a` |
| `paper/celestial_symplectic_3body.tex` | `PLURAL_PRONOUN_COUNT=0` | `f541179b752d27ce4932c0536c7dc316f1808e4c67bcf34dad441179fb89ae01` |
| `paper/celestial_symplectic_3body.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `4e1a6da8ba50fe121b49c7c2a3c1259b2fb4e1043d631655cc770159bdf1d529` |
| `paper/celestial_symplectic_3body.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `4222383a648c1eb4b0f0a292ebb7d24721d124266459cd4cd373c0024c4cffa4` |
| `paper/celestial_symplectic_3body.cff` | `PLURAL_PRONOUN_COUNT=0` | `3d7a4a9bb2c8d9ad8bb0036ada737e17e43abd61d8f66ca9df9f591442084744` |
