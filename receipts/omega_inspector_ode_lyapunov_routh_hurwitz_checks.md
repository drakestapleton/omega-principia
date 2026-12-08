---
audit_metadata:
  stem: ode_lyapunov_routh_hurwitz
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/DynamicalSystemsLyapunovRouthLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 133
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_01_rh3_all_pos_fails_delta2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_02_rh4_fails_delta2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_03_rh4_delta2_pos_fails_delta3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_04_rh5_delta2_pos_fails_delta3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_05_hopf_not_strictly_hurwitz
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_06_rh3_nonneg_root_refutes_hurwitz
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_07_lyap2_nonneg_trace_no_pd_sol
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_08_lyap2_nonpos_det_no_pd_sol
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_09_lyap2_tampered_P_fails_eq
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_10_lyap3_unstable_companion_not_pd
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_11_jury2_root_outside_unit_circle
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_12_jury2_fails_p1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_13_jury3_only_fourth_cond_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_14_stein2_unstable_no_pd_sol
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_15_duffing_neg_damping_energy_grows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_16_vdp_origin_not_lyapunov_decay
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_17_lorenz_inside_ellipsoid_grows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_18_lorenz_neg_sigma_outside_grows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_19_euler_breaks_kahan_hirota_integral
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DynamicalSystemsLyapunovRouth.neg_ctrl_20_nonzero_trace_not_center
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `ode_lyapunov_routh_hurwitz`

- **Title:** Exact Zero-Float Dynamical Systems, Stability Theory, and Differential Equations: Universal Routh-Hurwitz Polynomial Stability, Algebraic Lyapunov and Stein Equations, Lorenz Global Absorbing Ellipsoid, and Kahan-Hirota Lotka-Volterra Exact Integrators
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Continuous-time ODE existence/uniqueness (Picard-Lindelof on `R^n`), topological Hartman-Grobman linearization, center-manifold reduction, computer-assisted strange-attractor chaos proofs (Tucker's Lorenz proof), and arbitrary-dimension `n >= 4` continuous/discrete Lyapunov solvability remain **strictly outside** this exact finite-algebraic scope. All universal degree `2..5` Routh-Hurwitz and degree `3..4` Hopf bifurcation theorems, bidirectional continuous `2x2` Lyapunov (`lyap2_iff_hurwitz`) and discrete `2x2` Stein (`stein2_iff_jury`) equivalences, exact `6x6` fraction-free Bareiss `3x3` Lyapunov certificates, exact Mobius-bilinear Jury-Schur bridges, nonlinear Duffing/LaSalle/Lienard/Van der Pol/cubic/gradient Lyapunov theorems, universal Lorenz global trapping/absorbing-ellipsoid theorems for all `sigma, r, b > 0` (including classic `(10, 28, 8/3)`), conservative Poisson/Hamiltonian/LV first integrals, `9`-regime `2D` trace-det classification, and `500`-step Kahan-Hirota `2D` Lotka-Volterra exact `Q` and `F_p` integrators are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_ode_lyapunov_routh_hurwitz.om` | `CLEAN` | `0` | `152` | `10` | `0` | `0` | `0` | `0` | `PASS` (`67332` B) | `18f59a4ab09137a577dc226d3711f74fba5327de829d7c408b2b3985eb89e305` |
| `src/omsci_ode_lyapunov_routh_hurwitz_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`32624` B) | `c46ec3da3c27d32cd8ca4c46d99c64822a8dc3229bc86af50d5d1dd4b911610a` |
| `experiments/ode_lyapunov_routh_hurwitz/dynamical_stability_cert.om` | `CLEAN` | `0` | `108` | `9` | `0` | `0` | `0` | `0` | `PASS` (`53696` B) | `ccd154c6c076c503807924492a2c312b759f7a835d4c2866a9228e3202e5d2a4` |

- **Spark Linux `omc` Codegen Safety:** Both `src/omsci_ode_lyapunov_routh_hurwitz.om` and `src/omsci_ode_lyapunov_routh_hurwitz_publish.om` verified with `multi_get=0` (`0` lines with `>= 2` `get` calls), `multi_mul=0` (`0` lines with `>= 3` `mul` calls), `rem_vars=0`, and `max_regs <= 10`.

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/ode_lyapunov_routh_hurwitz.omp` (`672` bytes, SHA-256 `f43a4eeaa3cd224f3300796c31db2843a25a7449fad0e2924d62498d644ddadb`)
- **`omh08_x0`:** `0x26ff0d8f7c711029`
- **`root_digest`:** `0xebfaf256e0bcca8a`
- **`cert_hash_mod`:** `463508835`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x26ff0d8f7c711029` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_ode_lyapunov_routh_hurwitz.om` (`3,458` exact algebraic checks + `18` runtime NCs + `6` capsule guards):**
  - **Pillar 1 (Universal Routh-Hurwitz Stability & Hopf Boundary):** `34` polynomial cases (`6` deg-2, `6` deg-3 with exact factored `Delta_2`, `6` deg-4 with exact factored `Delta_3`, `6` deg-5 including `(s+1)^5` with exact `Delta_4=1024`, and `10` Hopf bifurcation boundaries: `6` deg-3 + `4` deg-4 with exact zero minor and `P(i*omega)=0`).
  - **Pillar 2 (Continuous 2x2/3x3 Lyapunov, Discrete 2x2 Stein & Jury-Schur):** `30` matrix/polynomial cases (`8` continuous `2x2` Lyapunov `A^T P + PA = -Q` with `resid=0`, PD `P`/`Q`, and negative `Vdot`; `4` continuous `3x3` Lyapunov via `6x6` fraction-free Jordan-Bareiss elimination with `resid=0` and Sylvester PD `P`/`Q`; `6` discrete `2x2` Stein `A^T PA - P = -Q`; and `12` Jury-Schur cases: `6` deg-2 + `6` deg-3 with exact Mobius-bilinear bridge `Delta_2 = 8(a0^2 - a3^2 - a0*a2 + a1*a3)`).
  - **Pillar 3 (Nonlinear Polynomial Lyapunov & Lorenz Global Absorbing Ellipsoid):** `318` state/parameter evaluations (`72` Duffing + LaSalle across `6x12`, `48` Lienard across `4x12`, `6` Van der Pol interior-pumping vs exterior-dissipation sign checks, `48` cubic feedback stabilization, `48` quartic gradient flows, and `96` Lorenz trapping/absorbing-ellipsoid evaluations across `6` parameter sets including classic chaotic `(10, 28, 8/3)` x `16` states).
  - **Pillar 4 (Conservative First Integrals, Trace-Det & 500-Step Kahan-Hirota LV):** `3,076` checks (`60` conservative evaluations across `12` states x `5` systems: Poisson bracket, undamped Duffing, `2`-DOF Henon-Heiles, `2D` and `3D` Lotka-Volterra; `9` trace-det phase-portrait regimes + `4` trace-zero center ellipses; `1,500` exact rational `Q` Kahan-Hirota LV steps across `3x500` orbits + `3` growing rational `eps=3` steps + `1,500` exact `F_p` steps at `p=10^9+7` across `3x500` orbits with `0` modified-integral drift and exact time-reversibility).
  - **Pillar 5 (Controls & Guards):** `18/18` runtime negative controls PASS (`nc_mask = 262143`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/ode_lyapunov_routh_hurwitz/verify_ode_stability_exact.py` (SHA-256 `4e89040311eb4adcd7add21886896cd58d3d5baae441df445e5a57da898d7bdc`): `ORACLE_VERIFICATION_PASS zero_float=1 exact_fraction=1 om2_parity_lines=37/37 neg_ctrls=18/18` against `dynamical_stability_cert.om` (`SUMMARY pass=36 fail=0`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/DynamicalSystemsLyapunovRouthLaw.lean` (SHA-256 `4a2a7a533996342e1dae4d281f4b9e8cfb96bfcc6f395f2f1c09d32c2adc5d73`)
- **Command:** `lean -DwarningAsError=true proofs/DynamicalSystemsLyapunovRouthLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `133/133` verified public theorems (`24` foundations + `22` Routh-Hurwitz/Hopf + `10` continuous Lyapunov + `15` Jury-Schur/Stein + `16` nonlinear Lyapunov/LaSalle + `10` Lorenz global absorbing ellipsoid + `16` conservative/trace-det/Kahan-Hirota + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`133/133` public theorems, standard core axioms only: `4` axiom-free `[]`, `3` `[propext]`, `20` `[propext, Quot.sound]`, `106` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/ode_lyapunov_routh_hurwitz.omp` | `672` B, `verify-capsule rc=0` | `f43a4eeaa3cd224f3300796c31db2843a25a7449fad0e2924d62498d644ddadb` |
| `paper/ode_lyapunov_routh_hurwitz.tex` | `PLURAL_PRONOUN_COUNT=0` | `fe715a78c790b33d22c6925eb32c0c83725561fc57e89dec104a2ad4fc2c003a` |
| `paper/ode_lyapunov_routh_hurwitz.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `1e94d877d86b327d78628c2815b377f38f0a3f27550a9b3c929f2b2898b3c537` |
| `paper/ode_lyapunov_routh_hurwitz.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `8bc9fc4fcd87c3ccc9afd79306a66d7c66c97ebd84c5fb2f268724c6a45abca4` |
| `paper/ode_lyapunov_routh_hurwitz.cff` | `PLURAL_PRONOUN_COUNT=0` | `22f73872fe2f28ecdc0115f7746cd049a001e7f8d3a4d37b3bde83835298b958` |
