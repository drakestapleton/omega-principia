# High-$T_c$ / Flat-Band Superconductivity & Quantum Materials Receipt (`gauge-e8`, Wave 2 Track 2)

- **Lane:** `gauge-e8` (Wave 2 Track 2: High-$T_c$ / Flat-Band Superconductivity & Quantum Materials)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `38` declarations -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Broken-Model Negative Controls:** `broken_model_controls: 9` (`5/5` in `PhysSupercondEtaPairing.lean` + `4/4` in `PhysSupercondFlatBandMetric.lean`, all refuted by Lean 4.36.0).
- **Scope Honesty:** All mathematical theorems listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` CPU binaries. Live 48-SM Blackwell silicon execution of Wave 2 Superconductivity workload (`SUPERCOND_COOPER_PAIR`) is delegated to `@sm121-metal` (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysSupercondEtaPairing.lean` | Lean 4.36.0 Target 1: 16-State Fermionic Jordan–Wigner CAR, $SU(2)_\eta$ Lie Algebra, Universal 6-Parameter Extended Hubbard Bond Commutator (de Boer–Korepin–Schadschneider), Arbitrary-Lattice Tower Induction, Universal Yang ODLRO Plateau & Half-Filling Supremum, Repulsive-$U$ Ground-State Phase Boundary, Byers–Yang $hc/(2e)$ Periodicity (`22` decls, `5` `neg_ctrl_*`) | `500` lines | `53447bb07780965006c338a09ce7e6f8f01106aebb06239d9207db38b4d01252` |
| `proofs/PhysSupercondFlatBandMetric.lean` | Lean 4.36.0 Target 2: Universal Peotta–Törmä–Roy Quantum Metric Determinant-Chern Saturation & Pure-SOS $\mathrm{Tr}(g) \ge |\Omega|$ Lower Bound, Exact 2D Lieb CuO$_2$ Flat Band & Non-Topological Metric Positivity, 1D Creutz $\pi$-Flux Ladder Constant Metric $g_{xx} = 1/4$, 2D Kagome & 1D Sawtooth Exact Flat Bands (unconditional polynomial identity + non-vacuous $\mathbb{Z}[\sqrt{2}]$ realization) (`16` decls, `4` `neg_ctrl_*`) | `372` lines | `35406f82148a43f105a877d8c0624d6fa7e6dd3833d8ff08b0f77e7102f64ec9` |
| `src/omsci_phys_supercond_witness.om` | Pure Seeded `OM-2` Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=11`, `reg_over=0`, Spark static ELF `19,860 B`, MacBook Mach-O `67,584 B`) | `647` lines | `3facc40debeaf29257a51db029e4711ecf13c757a07d02b8af6c5b9d8a8d3de0` |
| `src/omsci_phys_supercond_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse Hubbard/Flat-Band Cooper-Pair SM121 Tile Generator & CPU Reference (`max_regs=15`, `reg_over=0`, Spark static ELF `8,312 B`, MacBook Mach-O `51,168 B`) | `336` lines | `f8324aa9c5049580ad83aab6b831ee9e5bc1e9114cdbddf057498ecf0830e003` |
| `experiments/physics_1pflop_supercond/phys_supercond_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0xa62783c30e155687`, `root_digest=0x163dc0af9789e1e8`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `a2d82e5538032e10bd4e5f281d6a07ef7cd72600c7b62007304fd203bb48720f` |
| `experiments/physics_1pflop_supercond/SM121_SUPERCOND_COOPER_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 2 Cooper-Pair tile spec (`8,192 x 64 B = 524,288 B`) | doc | — |

---

## 2. Formally Verified Frontier Discoveries (38 Theorems/Lemmas, 9 Broken-Model Negative Controls)

### Target 1: `proofs/PhysSupercondEtaPairing.lean` (`22` theorems/lemmas, `0 sorry`, `0 native_decide`, `0 warnings`)
- **`#print axioms`:** Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **`broken_model_controls` (`5/5` proved):**
  1. `neg_ctrl_nonbipartite_same_sign_breaks_commutator` (frustrated same-sign bond $\sigma_r = \sigma_s = +1$ breaks $[T_{rs}, \eta^+] = 0$)
  2. `neg_ctrl_asymmetric_corr_hop_breaks_eta` (naive asymmetric correlated hopping $(n_{r,-\sigma} + n_{s,-\sigma})$ breaks $\eta$-pairing; particle-hole symmetric $(n_{r,-\sigma} - n_{s,-\sigma})^2$ is essential!)
  3. `neg_ctrl_broken_pair_coulomb_ratio_breaks_eta` (perturbing pair-hopping away from the $Y = -2V$ $SU(2)_\eta$ line breaks $[H_{\text{bond}}, \eta^+] = (U - 2\mu)\eta^+$)
  4. `neg_ctrl_band_insulator_zero_odlro` (empty $N_p=0$ or full $N_p=L$ band insulators have strictly zero ODLRO)
  5. `neg_ctrl_single_electron_not_half_flux_periodic` (single-electron $\cos\phi$ flips sign at $\phi = \pi$, failing $hc/(2e)$ flux periodicity)
- **Key Proved Theorems:**
  1. `fermionic_car_and_number_exact`, `fast_fock_operators_match_fermionic_defs`, `su2_eta_lie_algebra_exact`: Exact 16-state Jordan–Wigner canonical anticommutation relations and $SU(2)_\eta$ pseudospin Lie algebra.
  2. `extended_hubbard_eta_commutator_universal`: For ALL $(t, X, V, J, U, \mu) \in \mathbb{Z}^6$ (including arbitrarily repulsive $U > 0$), $[H_{\text{bond}}(t, X, V, J, U, \mu), \eta_r^+ + \eta_s^+] = (U - 2\mu)(\eta_r^+ + \eta_s^+)$ identically on all 16 fermionic states, with exact pseudospin condensate eigenvalue $+1$ (`eta_condensate_pseudospin_bond_eigenvalue`) and universal algebraic tower lift to arbitrary bipartite graphs (`eta_tower_eigenstate_induction`).
  3. `yang_odlro_exact_universal` & `yang_odlro_positive_and_half_filling_max`: Exact universal combinatorial identity $L(L-1)\binom{L-2}{N_p-1} = N_p(L-N_p)\binom{L}{N_p}$ for all $L \ge 2, 1 \le N_p \le L - 1$, strictly exceeding mean-field $\rho(1-\rho) > 0$ independent of $|r-s|$, uniquely maximized at half filling $2 N_p = L$ ($4 N_p(L-N_p) \le L^2$).
  4. `repulsive_u_eta_ground_state_stabilization` & `byers_yang_hc_over_2e_flux_periodicity`: Exact repulsive-$U$ ground-state stabilization boundary ($z W > U > 0 \implies E_\eta = M(U - zW) < 0 = E_{\text{Mott}}$) and exact Byers–Yang $hc/(2e)$ Cooper-pair flux periodicity.

### Target 2: `proofs/PhysSupercondFlatBandMetric.lean` (`16` theorems/lemmas, `0 sorry`, `0 native_decide`, `0 warnings`)
- **`#print axioms`:** Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **`broken_model_controls` (`4/4` proved):**
  1. `neg_ctrl_atomic_limit_zero_metric` (decoupled atomic flat band has $G_{xx} = G_{yy} = 0$, proving flatness alone yields zero geometric superfluid weight)
  2. `neg_ctrl_sawtooth_wrong_ratio_breaks_flatness` (setting $t_1 = t_2 = 1$ away from $t_1^2 = 2 t_2^2$ destroys the sawtooth flat band)
  3. `neg_ctrl_lieb_staggered_mass_breaks_flat_band` (staggered mass $\Delta = 1$ breaks the Lieb $\lambda = 0$ flat band)
  4. `neg_ctrl_kagome_sign_flip_breaks_flat_band` (flipping one Kagome bond sign breaks the $\lambda = 2t$ flat band)
- **Key Proved Theorems:**
  1. `quantum_metric_det_eq_berry_sq`, `peotta_torma_trace_ge_berry_sos`, `quantum_metric_strictly_pos_of_nonzero_berry`: Exact universal 2-band determinant-Chern saturation $G_{xx}G_{yy} - G_{xy}^2 = \|\mathbf{d}\|^2(\mathbf{d}\cdot(\mathbf{u}\times\mathbf{v}))^2$, pure-SOS proof of $\mathrm{Tr}(g) \ge |\Omega|$, and strict positivity $\mathrm{Tr}(g) > 0$ whenever Berry curvature is non-zero.
  2. `lieb_exact_flat_band_and_eigenvector` & `lieb_quantum_metric_exact_and_strictly_positive`: Exact 2D Lieb CuO$_2$ flat band $\lambda_0 \equiv 0$, eigenvector $(0, -t_y c_y, t_x c_x)$, zero determinant $\det(g) = 0$ (zero Berry curvature!), yet strictly positive quantum metric trace $\mathrm{Tr}(g) > 0$ (purely geometric non-topological flat-band superconductivity).
  3. `creutz_ladder_exact_flat_bands_and_constant_metric`, `kagome_exact_flat_band_and_eigenvector`, `sawtooth_exact_flat_band_and_metric`: Exact dual flat bands $\pm 2t$ and constant $g_{xx} = 1/4$ on the 1D Creutz $\pi$-flux ladder; exact 2D Kagome flat band $\lambda_0 = 2t$ + analytic eigenvector $(\sin(k_2-k_1), -\sin k_2, \sin k_1)$; exact 1D sawtooth flat band at $t_1^2 = 2 t_2^2$ with strictly positive quantum metric.

---

## 3. Pure Seeded `OM-2` & 3-Node Bit-Exact `OMSC01` Capsule Verification

- `audit_om.sh` Verdict: `OM_AUDIT_VERDICT: PASS` (zero `.c/.h/.cu/.cpp/.cc/.py`, `omega-inspector --strict` `rc=0 CLEAN` on both `.om` sources, MacBook `a64macos` + Spark static ELF zero-`libc`).
- 672-byte `OMSC01` Capsule (`phys_supercond_capsule.omp`, `sha256: a2d82e5538032e10bd4e5f281d6a07ef7cd72600c7b62007304fd203bb48720f`):
  - `omega-inspector verify-capsule`: `rc=0 PASS`, `omh08_x0=0xa62783c30e155687`, `root_digest=0x163dc0af9789e1e8`.
  - 1-bit tamper at byte `20` and byte `600`: `rc=61` (`FAIL`); built-in 6-guard self-test `rc=61..66` PASS.
  - 3-Node Bit-Exact Parity: `MacBook == Spark == Pi 5 hub` (`a2d82e5538032e10bd4e5f281d6a07ef7cd72600c7b62007304fd203bb48720f`).
- Wave 2 SM121 Cooper-Pair Tile CPU Reference (`iters_m1 = 1`): `mode=0 fnv64=0x23fa92491e14af25 dot_x4_sum=+393216`, `mode=1 fnv64=0x3f8d9aa787eead25 dot_x4_sum=-393216`, `mode=2 fnv64=0x9386ef1d4bb22325 dot_x4_sum=0`.
