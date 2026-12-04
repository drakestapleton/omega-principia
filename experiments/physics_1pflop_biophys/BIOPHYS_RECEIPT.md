# Mathematical Biophysics, Cardiac Excitable Media, Turing Morphogenesis & Epidemic Control Receipt (Wave 2 Track 4)

- **Lane:** `adhm-pde` (Wave 2 Track 4: Mathematical Biophysics, Cardiac Excitable Media, Turing Morphogenesis, Multi-Strain Epidemic Control, & Biomolecular Dill HP-Lattice Folding)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `29` public theorems (`40` total declarations including `11` private lemmas) -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems and broken-model controls listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` native CPU binaries across 3 independent nodes (`MacBook == Spark == Pi 5 hub`). Live 48-SM Blackwell silicon execution of the Wave 2 Biophysics HP-Lattice contact-Hamiltonian workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 2 (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysBiophys.lean` | Lean 4.36.0 Cardiac Excitable Media, Turing Morphogenesis, Epidemic Control, & HP-Lattice Proofs (`40` total decls / `29` public theorems, `6` `neg_ctrl_*`) | `761` lines | `c5f4c031b952fef7f087c545b99b6cc5e438f36fa801b457d70b35220f6abfc8` |
| `src/omsci_phys_biophys_witness.om` | Pure Seeded `OM-2` Witness & 672-Byte `OMSC01` Proof Capsule Engine (`max_regs=11`, `reg_warn=0`, `reg_over=0`, `0` hazards, MacBook Mach-O `67,584 B`, Spark static ELF `20,100 B`) | `837` lines | `6acd46082ae4d9b918439d25f542dad43d7f8f749c4c9a237909046334f8c724` |
| `src/omsci_phys_biophys_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse Dill HP-Lattice Contact-Hamiltonian SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, `0` hazards, MacBook Mach-O `51,168 B`, Spark static ELF `10,332 B`) | `416` lines | `143a76700c08b086a98d05f109391771caa0ebbdff58b0c3f0de3047cb639f2b` |
| `experiments/physics_1pflop_biophys/phys_biophys_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x1e33f1f3e474bf63`, `root_digest=0x53bb0525fd8ad078`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `a8a7ea96fd3118f4ddf7988c8aff34ca4b9ed48b38c2617dfff2e2b228dcd482` |
| `experiments/physics_1pflop_biophys/SM121_BIOPHYS_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 2 Biophysics HP-Lattice tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Biophysics Theorems (`40` Decls / `29` Public, `6` Broken-Model Controls)

- **`broken_model_controls` (`6/6` proved in `proofs/PhysBiophys.lean`):**
  1. `neg_ctrl_nagumo_wrong_speed_nonzero` (perturbing Nagumo wave speed breaks the traveling-wave PDE)
  2. `neg_ctrl_kpp_below_min_speed` (Fisher–KPP speed $c = 4 < 2\sqrt{6}$ has $c^2 - 4Dr = -8 < 0$, causing unphysical oscillations)
  3. `neg_ctrl_turing_equal_diffusion_no_pattern` (equal diffusion $d_u = d_v = 1$ with stable Schnakenberg Jacobian yields $\det M(1) > 0$, no Turing instability)
  4. `neg_ctrl_seir_supercritical_outbreak` (insufficient vaccination $R_{\mathrm{eff}} > 1$ yields strictly positive Lyapunov derivative $\dot{V} > 0$)
  5. `neg_ctrl_ngm_coupled_supercritical_outbreak` (two individually subcritical groups $k_{11} = k_{22} = 8 < 10$ with cross-infection $k_{12} = k_{21} = 3$ satisfy $M = -5 < 0$ and supercritical coupled outbreak growth)
  6. `neg_ctrl_hp_unfolded_coil_suboptimal` (unfolded extended 8-mer coil has $E = 0 > -3$, strictly suboptimal compared to the collapsed native fold)

- **Headline Proved Universal Theorems:**
  1. **Exact Nagumo / Fisher–KPP / FitzHugh–Nagumo Cardiac Excitable Media & Defibrillation Thresholds (`nagumo_residual_factorization`, `nagumo_traveling_wave_exact`, `nagumo_defibrillation_threshold`, `nagumo_maxwell_equal_area_exact`, `fisher_kpp_ablowitz_zeppetella_exact`, `fisher_kpp_supercritical_speed`, `cardiac_spiral_curvature_arrest`, `fhn_resting_energy_dissipation`):**
     - Exact cleared-denominator Nagumo PDE solution at $\kappa = 2 D \beta^2$, $q c = D \beta (q - 2 a_n)$ proving forward propagation ($a < 1/2$), Maxwell arrest ($a = 1/2$), and defibrillation reversal ($a > 1/2$), plus profile-independent Maxwell equal-area sign law.
     - Exact Ablowitz–Zeppetella closed-form Fisher–KPP solution ($r = 6 D \beta^2$, $c = 5 D \beta$, $c^2 - 4 D r = D^2 \beta^2 > 0$).
     - Exact 2D eikonal-curvature spiral-wave arrest criterion ($q \kappa_c > \beta(q - 2 a_n) \implies c_n < 0$) and strict FitzHugh–Nagumo recovery energy dissipation.
  2. **Universal Turing Diffusion-Driven Morphogenesis Instability Boundary (`turing_dispersion_square_completion`, `turing_stability_below_threshold`, `turing_equal_diffusion_impossible`, `turing_instability_critical_mode`, `schnakenberg_exact_jacobian`, `schnakenberg_turing_witness_exact`, `gray_scott_exact_family_and_turing`, `gray_scott_turing_witness_exact`):**
     - Exact square-completion identity $4 d_u d_v \det M(k^2) = (2 d_u d_v k^2 - B)^2 - (B^2 - 4 d_u d_v \det J)$, universal sub-threshold & equal-diffusion impossibility theorems, exact cleared critical-wavenumber instability proof, and non-vacuous Schnakenberg ($d_u = 1, d_v = 400$) and Gray–Scott ($F = 2, k = 1, A = 4, d_u = 20, d_v = 1$) witnesses.
  3. **Exact Vaccinated SEIR, Arbitrary $m$-Strain SIR, & 2-Group NGM Epidemic Global Lyapunov Extinction (`seir_lyapunov_exact_identity`, `seir_vaccinated_global_extinction`, `multistrain_sir_global_extinction`, `multistrain_competitive_exclusion`, `ngm_2group_spectral_lyapunov_extinction`):**
     - Exact $E$-cancellation in $V = \sigma E + (\sigma + \mu) I$ proving global exponential extinction whenever vaccination exceeds $1 - 1/R_0$; arbitrary $m$-strain simultaneous extinction over `Fin m`; exact 2-strain competitive-exclusion dominance law; and exact 2-group heterogeneous-mixing NGM Perron–Frobenius positive weight vector $w_1 = D - k_{22} + k_{21}$, $w_2 = D - k_{11} + k_{12}$ satisfying $(K^T w)_i - D w_i = -M < 0$ identically!
  4. **Biomolecular Dill HP-Lattice Contact-Hamiltonian Bounds (`hp_lattice_contact_energy_lower_bound`, `hp_8mer_native_fold_exact_witness`):**
     - Exact topological degree-sum energy lower bound $2 E \ge -((z - 2) n_H + 2)$ and certified self-avoiding 8-residue native fold witness achieving $E = -3 < 0$.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- Directory purity (`experiments/physics_1pflop_biophys`): `0` `.c/.h/.cu/.cpp/.cc` files, `0` `.py` files (`PASS`).
- `omega-inspector scan src/omsci_phys_biophys_witness.om --strict --json`: `rc=0 CLEAN` (`functions=43, edges=69, max_regs=11, reg_warn=0, reg_over=0, 0 hazards`).
- `omega-inspector scan src/omsci_phys_biophys_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`functions=22, edges=31, max_regs=12, reg_over=0, eager_bounds=0, 0 hazards`).
- `omega-inspector verify-capsule experiments/physics_1pflop_biophys/phys_biophys_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x1e33f1f3e474bf63`, `root_digest=0x53bb0525fd8ad078`).
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`.
- 3-node bit-exact `.omp` SHA-256 parity (`MacBook == Spark == Pi 5 hub`): `a8a7ea96fd3118f4ddf7988c8aff34ca4b9ed48b38c2617dfff2e2b228dcd482` (`OM_AUDIT_VERDICT: PASS`).
