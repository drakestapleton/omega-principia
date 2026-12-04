# Planetary Climate & Geophysical Fluid Dynamics Exact Stability & Dual-Cascade Receipt (Wave 2 Track 3)

- **Lane:** `gravity-causal` (Wave 2 Track 3: Planetary Climate & GFD)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `24` declarations -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` CPU binaries. Live 48-SM Blackwell silicon execution of the Wave 2 Climate GFD stencil workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 2 (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysClimateGfd.lean` | Lean 4.36.0 Planetary Climate & GFD Proofs (`24` decls, `5` `neg_ctrl_*`) | `403` lines | `52af0c8842f0113868f363ffe52730cab825e0bea93e996369c97800c62d5111` |
| `src/omsci_phys_climate_gfd_witness.om` | Pure Seeded `OM-2` Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=11`, `reg_warn=0`, `reg_over=0`, Spark static ELF `16,744 B`, MacBook Mach-O `67,584 B`) | `710` lines | `03e5aca00870eb54109885e22757aa271a27860ab9fc0b14af22f3686233bcb7` |
| `src/omsci_phys_climate_gfd_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse Climate GFD SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, Spark static ELF `9,608 B`, MacBook Mach-O `51,168 B`) | `307` lines | `54ca0974a99e59968edbd4102973d316eaed5cfbb2dc7fcd52fc092ba0af5277` |
| `experiments/physics_1pflop_climate_gfd/phys_climate_gfd_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x626a3d9ca555eecc`, `root_digest=0x66385c3361436a27`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `50d11d5e8e365d4782dfa1095d06bb48a5a4605901e4ed92876ae8439073c97f` |
| `experiments/physics_1pflop_climate_gfd/SM121_CLIMATE_GFD_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 2 Climate GFD tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Planetary Climate & GFD Theorems (`24` Decls, `5` Broken-Model Controls)

- **`broken_model_controls` (`5/5` proved in `proofs/PhysClimateGfd.lean`):**
  1. `neg_ctrl_phillips_supercritical_shear_unstable` (supercritical baroclinic shear $\beta=2, F=1, u=2, K^2=1$ yields $\Delta_{\mathrm{Ph}}/4 = -8 < 0$)
  2. `neg_ctrl_rayleigh_kuo_easterly_jet_inflection` (strong easterly parabolic jet flips PV gradient negative: $-2 < 0$)
  3. `neg_ctrl_broken_rossby_speed_nonzero_residual` (omitting $-\beta/K^2$ breaks the barotropic vorticity PDE)
  4. `neg_ctrl_ebm_supercritical_feedback_tipping` (supercritical ice-albedo feedback $\gamma^2 = 16 > 9 = 3\sigma\lambda_P$ yields $-f'(1) = -2 < 0$ fold-bifurcation tipping)
  5. `neg_ctrl_pure_forward_cascade_violates_enstrophy` (purely downscale energy transfer violates enstrophy conservation)

- **Key Proved Universal Theorems:**
  1. **Exact Finite-Amplitude Nonlinear Rossby–Haurwitz Waves (`rossby_beta_plane_exact_nonlinear`, `rossby_haurwitz_sphere_dipole_precession`):** Proves exact nonlinear Jacobian cancellation $J(\psi, \nabla^2\psi) = -U K^2 \tilde\psi_x$ at arbitrary amplitude, exact dispersion $(c - U)K^2 + \beta = 0$, and spherical dipole precession $c_{\mathrm{RH}} = -\Omega$ at $\ell = 1$.
  2. **Exact Two-Layer Baroclinic Phillips Dispersion & SOS Critical-Shear Stability (`phillips_2layer_dispersion_and_discriminant`, `phillips_critical_shear_sos_identity`, `phillips_global_baroclinic_stability`, `phillips_short_wave_cutoff`):** Proves $\Delta_{\mathrm{Ph}}/4 = \beta^2 F^2 + K^4(K^4 - 4F^2)u^2 = (K^4 - 2F^2)^2 u^2 + F^2(\beta^2 - 4F^2 u^2) \ge 0$ for all $K^2$ whenever $|U_1 - U_2| \le \beta/k_d^2$, and unconditionally for all short waves $K^2 \ge 2F$.
  3. **Exact Arnol'd I & II Nonlinear Energy–Enstrophy Lyapunov Stability & Rayleigh–Kuo Criterion (`arnold_first_lyapunov_coercive`, `arnold_second_lyapunov_coercive`, `rayleigh_kuo_westerly_parabolic_jet_stable`):** Proves coercive Lyapunov bounds for arbitrary $n$-mode/grid perturbations and strict absence of inflection points for all westerly parabolic jets.
  4. **Exact Charney–Fjørtoft Dual-Cascade Triadic Conservation (`fjortoft_dual_cascade_exact`, `fjortoft_geometric_triad_inverse_energy_forward_enstrophy`):** Proves exact triadic transfer laws for all $0 < \kappa_1 < \kappa_2 < \kappa_3$, strict positivity of both $\Delta E_1, \Delta E_3 > 0$ when $\Delta E_2 < 0$, and strict inverse-energy ($\Delta E_1 = r \Delta E_3 > \Delta E_3$) + forward-enstrophy ($\Delta Z_3 = r \Delta Z_1 > \Delta Z_1$) dominance on geometric triads.
  5. **Exact Planetary Radiative-Convective Energy-Balance Global Lyapunov No-Tipping SOS (`ebm_local_damping_sos`, `ebm_global_lyapunov_sos_identity`, `ebm_global_no_tipping_contraction`):** Proves strict global nonlinear Lyapunov contraction $(x - x_*)(f(x) - f(x_*)) < 0$ for all $x \neq x_*$ whenever $3\sigma\lambda_P > \gamma^2$ via an exact 3-term SOS identity, guaranteeing a unique global attractor with zero fold bifurcations.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- `omega-inspector scan src/omsci_phys_climate_gfd_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=11, reg_warn=0, reg_over=0, 0 hazards`)
- `omega-inspector scan src/omsci_phys_climate_gfd_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, 0 hazards`)
- `omega-inspector verify-capsule experiments/physics_1pflop_climate_gfd/phys_climate_gfd_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x626a3d9ca555eecc`, `root_digest=0x66385c3361436a27`)
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`
- 3-node bit-exact `.omp` SHA-256 parity (MacBook `a64macos` == Spark `aarch64` static ELF == Pi 5 `hub` `aarch64` static ELF): `50d11d5e8e365d4782dfa1095d06bb48a5a4605901e4ed92876ae8439073c97f` (`PASS`).
