# Verification Receipt — `navier_stokes_high_shell_blowup_cert`

- **Title:** Multi-Shell ($N=16\text{--}32$) Dyadic 3D Navier–Stokes Finite-Time Blow-Up Trapping Cones and Exact Lions Criticality ($\alpha_c = 5/4$) in Pure OM-2 and Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`)
- **Date:** 2026-12-01
- **Compute Mode:** `CPU_ONLY_PURE_OM2` (honest CPU-only pure seeded `OM-2` + standalone Lean 4.36.0; zero Wolfram; zero decoupled GPU GEMM claims)
- **Strict Scope Statement:** Certifies exact multi-shell ($N=16, 24, 32$) discrete Leray–Hopf energy balance, positive-cone weighted Lyapunov telescoping, exact Lions critical threshold ($\alpha_c = 5/4$), and outward-rounded finite-time blow-up bounds ($T_{32}^* < 4/3$) for the 3D Katz–Pavlović / Tao-averaged dyadic shell model. Does **not** solve the full 3D incompressible Navier–Stokes Clay Millennium Problem (which remains open).

## Lean 4.36.0 Formal Proof Audit (`proofs/NavierStokesHighShellBlowupLaw.lean`)
- **Compiler:** Lean 4.36.0 on DGX Spark (`~/.elan/bin/lean`, standalone zero-Mathlib)
- **Theorems:** `34` (`26` positive + `8` `neg_ctrl_*` broken-model controls; `16` zero-axiom theorems)
- `sorry_count: 0`
- `native_decide_count: 0`
- `axioms: [propext, Classical.choice, Quot.sound]`
- **Broken-Model Negative Controls (`8/8 PASS`):**
  1. `neg_ctrl_lions_critical_no_subcritical_gap` — Lions critical $\alpha = 5/4$ has zero subcritical gap
  2. `neg_ctrl_supercritical_alpha_3_2_cannot_blowup` — supercritical $\alpha = 3/2$ cannot satisfy $2\alpha < 5/2$
  3. `neg_ctrl_negative_viscosity_violates_leray_hopf` — $\nu = -1$ violates energy monotonicity
  4. `neg_ctrl_mismatched_coupling_breaks_conservation` — $c_{\mathrm{in}} \ne c_{\mathrm{out}}$ breaks telescoping energy conservation
  5. `neg_ctrl_decreasing_weights_break_lyapunov_positivity` — $w_1 < w_0$ breaks positive-cone cascade sign
  6. `neg_ctrl_negative_shell_breaks_cone_sign` — $u_1 = -2$ breaks positive-cone Lyapunov positivity
  7. `neg_ctrl_unit_step_time_diverges` — decay ratio $r = 1$ diverges linearly past $4/3$
  8. `neg_ctrl_inverted_interval_empty` — inverted interval $[10, 5]$ is empty
- **Evidence Log:** `experiments/navier_stokes_high_shell_blowup_cert/spark_lean436_axioms.txt`

## Pure-`OM-2` Multi-Shell Outward-Rounded Sweep (`src/omsci_ns_high_shell_sweep.om`)
- **`omega-inspector scan --strict`:** `CLEAN` (`functions=15`, `max_regs=13`, `reg_over=0`)
- **Result (`experiments/navier_stokes_high_shell_blowup_cert/spark_multi_shell_sweep.txt`):**
  - `N=16, 24, 32` ($\alpha=1$): `exact_flux_sum=0`, `lyap_pos=1`, `T_32* in [1266175, 1266209]/1e6 < 4/3`, `cone_ratio_j32=25600`
  - `N=32` ($\alpha=9/8$): `T_32* in [1238808, 1238843]/1e6 < 4/3`
  - `N=32` ($\alpha=5/4$): `viscous_dom_shells=32`
  - `N=32` ($\alpha=3/2$): `viscous_excess_j31=32768`

## 3-Node Bit-Exact `OMSC01` Capsule Parity
- **Verifier:** `src/omsci_ns_high_shell.om` (`omega-inspector scan --strict`: `CLEAN`, `reg_over=0`)
- **Capsule:** `paper/navier_stokes_high_shell_blowup_cert.omp` (`672` bytes)
- **`omega-inspector verify-capsule`:** `rc=0`, `verdict: PASS`
- **`omh08_x0`:** `0xa75645eb2add2fe2`
- **`root_digest`:** `0xe801e3cb56dcc26c`
- **Runtime Controls:** 1-bit tamper `rc=61 PASS`, Lean `sorry` injected `rc=64 PASS`, mismatched-flux & negative-shell controls PASS
- **3-Node SHA-256 (`experiments/navier_stokes_high_shell_blowup_cert/three_node_om2_parity.txt`):**
  - MacBook (`Darwin/arm64`): `b97cf022e9a12a4471e145242acdaf75dcc44105eddd90acd7ce14167f2142bb`
  - DGX Spark (`Linux/aarch64`): `b97cf022e9a12a4471e145242acdaf75dcc44105eddd90acd7ce14167f2142bb`
  - Raspberry Pi 5 `hub` (`Linux/aarch64`): `b97cf022e9a12a4471e145242acdaf75dcc44105eddd90acd7ce14167f2142bb`

## Fail-Closed Publisher & Typesetting Audit
- **Publisher:** `src/omsci_ns_high_shell_publish.om` (`omega-inspector scan --strict`: `CLEAN`, `reg_over=0`)
- **1-Bit Tamper Rejection:** `rc=61 PASS`
- **Voice Check:** Sole-author first-person singular (`I`/`my`/`me`), `0` plural pronouns (`we`/`our`/`us`/`ourselves`)
- **Tectonic PDF:** `paper/navier_stokes_high_shell_blowup_cert.pdf` (`92,203` bytes), **`OVERFULL_HBOX: 0`**
- **Metadata:** `paper/navier_stokes_high_shell_blowup_cert.zenodo.json` (canonical `{"metadata":{...}}`, valid JSON), `paper/navier_stokes_high_shell_blowup_cert.cff`
