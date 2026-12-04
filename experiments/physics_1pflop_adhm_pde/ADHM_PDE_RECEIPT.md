# Exact 4D Self-Dual Yang–Mills ADHM Multi-Instantons & Exact Nonlinear PDEs Receipt

- **Lane:** `adhm-pde` (Wave 1: Exact Nonlinear Field Theory, 4D SDYM ADHM Multi-Instantons, 3D Nahm BPS Monopoles, 3D Navier–Stokes Helical-Beltrami Vortices, & Hirota KdV Multi-Solitons)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `173` declarations (`125` in `PhysAdhmPdeInstantons.lean` + `48` in `PhysAdhmPdeSolitons.lean`) -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All `173` mathematical theorems and `9` broken-model negative controls listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` native CPU binaries across 3 independent nodes (`MacBook == Spark == Pi 5 hub`). No SM121 GPU tile kernel was claimed in this lane (`live_gpu_status: NOT_RUN`; pure exact analytic/algebraic PDE & ADHM lane).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysAdhmPdeInstantons.lean` | Lean 4.36.0 Universal All-$k$ ($k \ge 3$) Irreducible $SU(3)$ & All-$k$ ($k \ge 2$) Symplectic $Sp(1) \cong SU(2)$ ADHM Multi-Instanton Proofs (`125` decls, `5` `neg_ctrl_*`) | `2,522` lines | `ff6389ee3e373f5c56dec2e7b502169a60cd82b1cab69af8b9c790e80a5e5b84` |
| `proofs/PhysAdhmPdeSolitons.lean` | Lean 4.36.0 Nahm–Hitchin Lax/Casimir BPS Monopoles, 3D Navier–Stokes Pythagorean-Sphere Beltrami Vortices, & Hirota KdV 2-/3-Soliton Proofs (`48` decls, `4` `neg_ctrl_*`) | `1,005` lines | `41e61387d949311f70133e929cb4cce17210957d5b4a73486a9b3b073958099f` |
| `src/omsci_phys_adhm_pde_witness.om` | Pure Seeded `OM-2` Discovery, Exact Verification, & 672-Byte `OMSC01` Proof Capsule Engine (`max_regs=12`, `reg_over=0`, `0` hazards, MacBook Mach-O `100,416 B`, Spark static ELF `48,880 B`) | `1,710` lines | `a08772fe73dcf3373dd4e1782658c82a2161b88a23220ed9b442a15896350d1b` |
| `experiments/physics_1pflop_adhm_pde/phys_adhm_pde_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0xb5e36215a3db8c4d`, `root_digest=0xbd62ea0c421876f8`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `786e223895069776e59a463dc1f5233bd315b2f6f5673b630d2b7ca58a775d54` |

---

## 2. Formally Verified Theorems (`173` Decls, `9` Broken-Model Negative Controls)

- **`broken_model_controls` (`9/9` proved across both Lean 4.36.0 files):**
  1. `PhysAdhmPdeInstantons.neg_ctrl_broken_complex_adhm` (perturbing arc weight breaks complex ADHM $[B_1, B_2] + I J = 0$)
  2. `PhysAdhmPdeInstantons.neg_ctrl_broken_real_adhm` (flipping framing sign breaks real ADHM $[B_1, B_1^\dagger] + [B_2, B_2^\dagger] + I I^\dagger - J^\dagger J = 0$)
  3. `PhysAdhmPdeInstantons.neg_ctrl_singular_degenerate_modulus` (setting modulus $r = 0$ produces a literal zero-mode vector $v \neq 0$ with $Q(z_1, z_2, v) = 0$, breaking smoothness/non-degeneracy)
  4. `PhysAdhmPdeInstantons.neg_ctrl_reducible_su2_embedding` (reducible $SU(2) \oplus 1 \subset SU(3)$ embedding admits a non-scalar commutant $P = \mathrm{diag}(1, 1, 0)$ commuting with $\{J I, J B_1 I\}$, failing Schur irreducibility)
  5. `PhysAdhmPdeInstantons.neg_ctrl_su2_broken_symplectic_sign` (wrong sign on $J = \varepsilon I^T$ breaks $Sp(1) \cong SU(2)$ ADHM compatibility)
  6. `PhysAdhmPdeSolitons.neg_ctrl_nahm_broken_sign` (flipping $\dot{T}_3 = -[T_1, T_2]$ breaks the Hitchin Lax equation $\dot{L}(z) = [L(z), M(z)]$)
  7. `PhysAdhmPdeSolitons.neg_ctrl_ns_off_sphere_wavevector` (off-sphere wavevector $\mathbf{k} = (2, 1, 0)$ with $|\mathbf{k}|^2 = 5 \neq 9$ fails the 3D viscous Navier–Stokes equation at $\lambda = 3$)
  8. `PhysAdhmPdeSolitons.neg_ctrl_hirota_2soliton_linear_superposition` (naive linear superposition $A_{12} = 0$ fails the Hirota/KdV 2-soliton equation)
  9. `PhysAdhmPdeSolitons.neg_ctrl_hirota_3soliton_missing_triple` (omitting the triple-scattering term $A_{12} A_{13} A_{23} e^{\eta_1 + \eta_2 + \eta_3}$ fails the Hirota/KdV 3-soliton equation)

- **Headline Proved Universal Theorems:**
  1. **Universal All-$k$ ($k \ge 3$) 3-Parameter Separated Cyclic-Ring Irreducible $SU(3)$ 4D SDYM ADHM Multi-Instanton Family (`PhysAdhmPdeInstantons.lean`):**
     - Parameterized by all integers $m > n > 0, r > 0$ via Pythagorean triple $(p, q, h) = (2mn, m^2 - n^2, m^2 + n^2)$ ($p^2 + q^2 = h^2$).
     - `su3_cyclic_complex_adhm_all_k` & `su3_cyclic_real_adhm_all_k`: Exact complex & real ADHM matrix equations for **every** Pontryagin charge $k \ge 3$.
     - `su3_cyclic_delta_factorization_all_k` & `su3_cyclic_global_smoothness_all_k`: Exact quaternionic block factorization $\Delta(z_1, z_2)^\dagger \Delta(z_1, z_2) = \mathbf{1}_2 \otimes H(z_1, z_2)$ and explicit uniform global positive-definiteness lower bound $4^{k-3} h^2 Q_k(z_1, z_2, v) \ge h^2 \min(q^2, p^2 + r^2) \|v\|^2$ for **ALL** $(z_1, z_2) \in R[i]^2 \cong \mathbb{R}^4$ over any linearly ordered commutative ring $R$ (including $\mathbb{R}$), proving global non-degeneracy / smoothness of the 4D Yang–Mills curvature $F_{\mu\nu}$ everywhere on $\mathbb{R}^4$.
     - `su3_cyclic_non_thooft_all_k`, `su3_cyclic_non_nilpotent_all_k`, `su3_cyclic_schur_irreducible_all_k`, & `su3_instanton_k3_k4_k5_certified`: Proves strict non-'t Hooft non-commutativity ($\mathrm{rank}[B_1, B_2] = 3$), non-nilpotent separated $k$-gon cyclic ring ($(B_1^k)_{ii} = p r h^{k-2} > 0$), and Schur-Lemma strict $SU(3)$ rank-3 holonomy irreducibility (commutant of $\{J I, J B_1 I\}$ is strictly scalar for all $m > n > 0, r > 0$), explicitly certified at $k = 3, 4, 5$.
  2. **Universal All-$k$ ($k \ge 2$) Symplectic $Sp(1) \cong SU(2)$ ADHM Multi-Instanton Family (`PhysAdhmPdeInstantons.lean`):**
     - `su2_symplectic_reality`, `su2_symplectic_adhm_all_k`, & `su2_symplectic_global_smoothness_all_k`: Exact real symmetric $(B_1, B_2)$ and symplectic framing $J = \varepsilon I^T$ solving Complex & Real ADHM plus global zero-kernel non-degeneracy for every charge $k \ge 2$.
  3. **Exact 3D Nahm BPS Monopole–Hitchin Lax Equivalence & Spectral Casimir Conservation (`PhysAdhmPdeSolitons.lean`):**
     - `nahm_implies_hitchin_lax`, `nahm_hitchin_casimir_conservation`, & `nahm_triaxial_spin1_exact`: Proves the 3D $SU(2)$ Nahm equations imply Hitchin's spectral Lax pair $\dot{L}(z) = [L(z), M(z)]$ for all spectral parameters $z \in \mathbb{Z}[i]$, exact conservation of quadratic & cubic spectral-curve Casimirs $\mathrm{Tr}(L \dot{L}) = 0$, $\mathrm{Tr}(L^2 \dot{L}) = 0$, and exact charge-3 spin-1 triaxial BPS monopole solutions.
  4. **Exact 3D Incompressible Euler & Viscous Navier–Stokes Multi-Wave Pythagorean-Sphere Helical-Beltrami Vortex Families (`PhysAdhmPdeSolitons.lean`):**
     - `lamb_vector_and_navier_stokes_beltrami`, `beltrami_superposition`, `pythagorean_sphere_navier_stokes_6wave_exact`, & `pythagorean_sphere_navier_stokes_lam5_exact`: Proves exact zero Lamb-vector advection with Bernoulli pressure balance and exact exponential viscous decay $\partial_t \mathbf{u} + (\mathbf{u} \cdot \nabla)\mathbf{u} + \nabla p - \nu \Delta \mathbf{u} = \mathbf{0}$ for 6-wave integer Pythagorean-sphere families at $\lambda = 3$ ($|\mathbf{k}|^2 = 9$) and 4-wave families at $\lambda = 5$ ($|\mathbf{k}|^2 = 25$).
  5. **Exact Hirota Bilinear-to-KdV Equivalence & Exact 2-Soliton / 3-Soliton KdV Identities (`PhysAdhmPdeSolitons.lean`):**
     - `hirota_bilinear_to_kdv_exact`, `hirota_2soliton_exact`, `hirota_3soliton_triple_identity`, & `hirota_3soliton_exact`: Proves $\tau^5(u_t + 6 u u_x + u_{xxx}) = 2 \tau^2 (\tau H_x - 2 \tau_x H)$ where $u = 2 (\ln \tau)_{xx}$ and $H = D_x(D_t + D_x^3)\tau \cdot \tau$, plus exact polynomial vanishing of the 2-soliton and full 8-term 3-soliton Hirota KdV residuals for arbitrary integer wavevectors $(k_1, k_2, k_3)$ and exponential phases $(e_1, e_2, e_3)$.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- Directory purity (`experiments/physics_1pflop_adhm_pde`): `0` `.c/.h/.cu/.cpp/.cc` files, `0` `.py` files (`PASS`).
- `omega-inspector scan src/omsci_phys_adhm_pde_witness.om --strict --json`: `rc=0 CLEAN` (`functions=116, edges=195, max_regs=12, reg_over=0, param_over6=0, 0 hazards`).
- Dual-platform native compilation: MacBook `a64macos` Mach-O (`100,416 B`) + Spark `aarch64` static ELF zero-`libc` (`48,880 B`), live run `PASS` across Stage 0 (`24` $SU(3)$ configs $k = 3..8$, `4` NCs), Stage 1 (`4` $SU(2)$ charges $k = 2..5$, `1` NC), Stage 2 (Nahm/Beltrami/Hirota, `4` NCs), and `6/6` capsule negative controls (`rc=61..66`).
- `omega-inspector verify-capsule experiments/physics_1pflop_adhm_pde/phys_adhm_pde_capsule.omp`: `rc=0 PASS` (`omh08_x0=0xb5e36215a3db8c4d`, `root_digest=0xbd62ea0c421876f8`).
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`.
- 3-node bit-exact `.omp` SHA-256 parity (`MacBook == Spark == Pi 5 hub`): `786e223895069776e59a463dc1f5233bd315b2f6f5673b630d2b7ca58a775d54` (`OM_AUDIT_VERDICT: PASS`).
