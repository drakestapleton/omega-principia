---
audit_metadata:
  stem: thermodynamics_carnot_clausius
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/ThermodynamicsCarnotClausiusLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 122
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: ThermodynamicsCarnotClausius.neg_ctrl_01_pmm1_energy_creation_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_02_pmm2_kelvin_planck_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_03_super_carnot_engine_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_04_super_carnot_refrigerator_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_05_super_carnot_heatpump_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_06_spontaneous_cold_to_hot_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_07_three_reservoir_clausius_violation_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_08_equilibration_entropy_decrease_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_09_over_carnot_cascade_work_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_10_mayer_zero_diff_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_11_otto_exceeding_carnot_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_12_photon_wrong_eos_gibbs_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_13_photon_wrong_entropy_breaks_maxwell
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_14_photon_wrong_adiabatic_exponent_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_15_negative_canonical_variance_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_16_nondegenerate_zero_heat_capacity_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_17_nonuniform_exceeds_uniform_maxent_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ThermodynamicsCarnotClausius.neg_ctrl_18_gouy_stodola_mismatch_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `thermodynamics_carnot_clausius` (Paper #546)

- **Title:** Exact Zero-Float Classical and Statistical Thermodynamics: Universal Carnot Optimality, Kelvin-Planck-Clausius Equivalence, Thermal Equilibration AM-GM Second Law, Photon-Gas Maxwell Reciprocity, Ensemble Heat-Capacity Stability, and 122-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + stock Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Non-equilibrium Boltzmann H-theorem kinetic transport PDEs, transcendental Planck blackbody spectral integrals ($\zeta(4) = \pi^4/90$), and interacting quantum phase transitions remain **strictly outside** this exact zero-float algebraic thermodynamic scope. All classical Carnot/Gouy-Stodola/Clausius laws, constructive Kelvin-Planck $\Leftrightarrow$ Clausius equivalence, weighted AM-GM thermal equilibration and reversible cascade max-work laws, ideal-gas and photon-gas exact identities, and finite-spectrum statistical mechanics theorems are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_thermodynamics_carnot_clausius.om` | `CLEAN` | `0` | `98` | `10` | `0` | `0` | `0` | `0` | `PASS` (`44880` B) | `91c2b6620c94116081a5f82713e684438528056f7a3aef8d5b6683e0c8fe8a04` |
| `src/omsci_thermodynamics_carnot_clausius_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30320` B) | `2610c9218a98ff0e623c9441c5fbccf0e04ae076c400d353087e96104e848a4d` |
| `experiments/thermodynamics_carnot_clausius/thermo_carnot_cert.om` | `CLEAN` | `0` | `60` | `10` | `0` | `0` | `0` | `0` | `PASS` (`46680` B) | `7f6aa742356029694855cd172c28b8121fbba39a0cc1814f56e03210f4acbbc7` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/thermodynamics_carnot_clausius.omp` (`672` bytes, SHA-256 `189ed2249c1baa3e4ce51db8a0b117f96cc3ac0cc2eb53f413b2cc064b132817`)
- **`omh08_x0`:** `0xfce12363de49a805`
- **`root_digest`:** `0x9c795927fa7a3c62`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xfce12363de49a805` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_thermodynamics_carnot_clausius.om` (`156/156` checks):**
  - **Pillar 1 (`36` checks):** `24` Carnot reservoir pairs (engines, refrigerators, heat pumps, `COP_HP = COP_R + 1`, Gouy-Stodola lost work `W_rev - W = TC * dS_irr`) + `12` multi-reservoir Clausius cycles (`6` three-reservoir, `6` four-reservoir, exact integer LCM denominators, `sum Q_i / T_i <= 0`).
  - **Pillar 2 (`38` checks):** `26` weighted AM-GM thermal equilibrations (`(C1*T1 + C2*T2)^(C1+C2) > (C1+C2)^(C1+C2) * T1^C1 * T2^C2` for unequal temperatures) + `12` exact reversible Carnot-cascade max-work tuples (`Trev^(C1+C2) = T1^C1 * T2^C2`, `Wmax = C1*T1 + C2*T2 - (C1+C2)*Trev > 0`).
  - **Pillar 3 (`31` checks):** `3` ideal-gas Mayer families (`f = 3, 5, 6`), `6` Otto cycles (`eta_Otto < eta_Carnot`), `6` Brayton cycles (`eta_Brayton < eta_Carnot`), `4` regenerative Stirling cycles (`eta = eta_Carnot`), `8` blackbody photon-gas thermodynamic states (`U = a*V*T^4`, `P = u/3`, `S = (4/3)*a*V*T^3`, `F = -P*V`, `G = 0`, Euler, Maxwell reciprocity `dS/dV = dP/dT`), and `4` photon-gas 4-leg Carnot cycles (`eta = (TH - TC)/TH`).
  - **Pillar 4 (`35` checks):** `11` Schottky microcanonical rows (`N = 2..12`, `sum = 2^N`, symmetric, unimodal peak), `6` Einstein-solid Vandermonde convolutions, `10` canonical ensemble heat-capacity variance checks (`Z*S2 - S1^2 = sum_{i<j} w_i w_j (E_i - E_j)^2 >= 0`, zero iff energy-degenerate), and `8` Tsallis-2 / Gini-Simpson uniform max-entropy checks (`N*sum(w_i^2) - Z^2 = sum_{i<j}(w_i - w_j)^2 >= 0`, zero iff uniform).
  - **Pillar 5 (`16` checks):** `16/16` runtime negative controls PASS (`nc_mask = 65535`).
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/thermodynamics_carnot_clausius/verify_thermo_exact.py` (SHA-256 `78da0b158770ae2a1600391645ab337831af2f9fa6c3d736b73dcec3599a043b`): `PYTHON_ORACLE_BITEXACT_PASS checked=156/156 fail=0`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/ThermodynamicsCarnotClausiusLaw.lean` (SHA-256 `d79515a7b72aebad3cbba91235c98d8b61bd772261dbe241f7b534c56f210149`)
- **Command:** `lean -DwarningAsError=true proofs/ThermodynamicsCarnotClausiusLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `122/122` verified theorems (`104` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` or recursive `unfold`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`122/122` theorems, standard core axioms only: `2` completely axiom-free `[]`, `3` `[propext]`, `42` `[propext, Quot.sound]`, `75` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/thermodynamics_carnot_clausius.omp` | `672` B, `verify-capsule rc=0` | `189ed2249c1baa3e4ce51db8a0b117f96cc3ac0cc2eb53f413b2cc064b132817` |
| `paper/thermodynamics_carnot_clausius.tex` | `PLURAL_PRONOUN_COUNT=0` | `462b1ae0184a0aa5b4749ac44369efd261d330cbde33fe00d17fe97f2e3576f8` |
| `paper/thermodynamics_carnot_clausius.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `b0f19a3aa42f0675db91fcc44255bb36594efe573ce6ce6ec3f5e7889627c069` |
| `paper/thermodynamics_carnot_clausius.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `612f6e0eb51516a4f96a2fd5c5b4fcc8ba1e1628a3936aed8308b374640d0772` |
| `paper/thermodynamics_carnot_clausius.cff` | `PLURAL_PRONOUN_COUNT=0` | `6de22696a4849d09cf2d24b7abd12ac61efc9258772183f35a5c332993ce4f5d` |
