# Discrete Quantum Gravity, Spacetime Geometry & Exact Higher-Derivative Gravity Receipt (`gravity-causal`)

- **Lane:** `gravity-causal`
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `98` declarations -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` CPU binaries. Live 48-SM Blackwell silicon execution of Workload 1 (`GRAVITY_CAUSAL_BD4`) is delegated to `@sm121-metal` (`live_gpu_status: NOT_RUN` in this lane; awaiting authorized 1x Spark reboot for `ch 0xcec0` recovery; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysGravityCausalBD.lean` | Lean 4.36.0 Target 1: 4D Causal-Set BD4 Holographic Gluing, New 5-Layer Pure $R^2$ (`HD4`) & Symanzik Actions, KR3 4-Regime Phase Transition, Chains, $B_4$ (`69` decls, `5` `neg_ctrl_*`) | `1,027` lines | `0918b7afcf056f8839b47d2dcaddc563d863a5208393a47aed4a46929d4dca78` |
| `proofs/PhysGravityRegularBHRegge.lean` | Lean 4.36.0 Target 2: 4D Curvature Algebra, Bach Bianchi Conservation & Mannheim–Kazanas Vacuum, New Minkowski-Core Regular BH Family, 4D Vacuum Regge & Kuhn 4-Simplex Cayley–Menger (`29` decls, `5` `neg_ctrl_*`) | `599` lines | `1283fe13d2d26f1e6095542dad2f02cb69f195a2953a15679aa8cc4568d25669` |
| `src/omsci_phys_gravity_witness.om` | Pure Seeded `OM-2` Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=13`, `reg_over=0`, Spark static ELF `23,228 B`, MacBook Mach-O `67,584 B`) | `1,063` lines | `19b8b13a1303d1f1db9e86223d12622b887c8084b008640b17ae3cf80d63f4c5` |
| `src/omsci_phys_gravity_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse 4D Causal-Set SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, Spark static ELF `9,952 B`, MacBook Mach-O `51,168 B`) | `369` lines | `fd9bf7c2dd75b91bf759a95f88d2f894952d9edf46af0aa23701352e0b533353` |
| `experiments/physics_1pflop_gravity/phys_gravity_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x8ca60988bec3d9b6`, `root_digest=0x1d81aa9a1587a5c5`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `db2145b81965e65c7f11ec31b58c65ca30ad6a1d8f2175de73e994574bc1fe27` |
| `experiments/physics_1pflop_gravity/SM121_CAUSAL_BD_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Workload 1 spec delivered to `@sm121-metal` (#11) | doc | — |

---

## 2. Formally Verified Frontier Discoveries (98 Theorems/Lemmas, 10 Broken-Model Negative Controls)

### Target 1: `proofs/PhysGravityCausalBD.lean` (`69` theorems/lemmas, `0 sorry`, `0 native_decide`, `0 warnings`)
- **`#print axioms`:** Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **`broken_model_controls` (`5/5` proved):**
  1. `neg_ctrl_naive_gluing_additivity_false` (`B₄ ⊕ B₄`: `-889 ≠ -800`)
  2. `neg_ctrl_perturbed_bd4_breaks_uv_cancellation` ($c_2 = -9 \to -8$ breaks $\alpha = 1$ cosmological-constant cancellation)
  3. `neg_ctrl_perturbed_hd4_breaks_ricci_decoupling` ($d_1 = -14 \to -13$ breaks $\alpha = 2$ Ricci decoupling)
  4. `neg_ctrl_kr3_thermodynamic_not_positive` ($K(2,4,2)$ has $S_{\mathrm{BD}}^{(4)} = -8 < 0$)
  5. `neg_ctrl_cyclic_relation_not_transitive` (3-cycle breaks causal-set transitivity)
- **Key Proved Theorems:**
  1. **Universal Causal Matrix-Square Identity (`intervalCard_eq_matSq`):** For ALL finite causal sets $C$ of arbitrary size $n$, $|I_C(i, j)| = (C^2)_{ij}$ identically (grounding lossless NVFP4 `{0, 1}` matrix-square contractions on SM121).
  2. **Universal Holographic 4D Benincasa–Dowker Gluing / GHY Boundary Defect Law (`bdAction4_ordinalSum_holographic_defect`, `bdAction4_holographic_shielding`):** For ALL finite causal sets $A, B$ of arbitrary sizes $n, m$, $\Delta S_{\mathrm{BD}}^{(4)}(A \oplus B) = \sum_{k=0}^3 c_{k+1} \sum_{r+s=k} M_A(r) m_B(s)$ depends EXCLUSIVELY on the 4-layer boundary shells $(M_A(0..3), m_B(0..3))$, yielding exact 4-layer bulk shielding, kernel factorization $P_{\mathrm{BD}}^{(4)}(x) = (x-1)(8x^2-8x+1)$, and $\det(K_{\mathrm{BD}}^{(4)}) = 4096 \neq 0$.
  3. **Exact Time-Reversal / CPT Bounce Invariance (`bdAction4_dual_invariant`, `hdAction4_dual_invariant`, `lovelockAction4_dual_invariant`):** Universal invariance under $C \mapsto C^{\mathrm{op}}$ for all $n, C, \lambda$.
  4. **NEW Minimal 5-Layer Pure Higher-Derivative ($R^2$) & Symanzik-Improved 4D Causal-Set Actions (`bd4_moment_poly_factor`, `hd4_pure_r2_moment_poly_factor`, `lovelock4_moment_family`, `symanzik4_exact_r2_free_and_l2_free`, `smeared_bd4_gf_uv_factor`):**
     - Standard 4D BD moment polynomial: $384 Q_{\mathrm{BD}}^{(4)}(t/2) = -64(t-1)(t-2)(t-3)$.
     - **NEW 5-layer pure $R^2$ integer action** $S_{\mathrm{HD}}^{(4)}(C) = -N_1 + 14 N_2 - 41 N_3 + 44 N_4 - 16 N_5$: $384 Q_{\mathrm{HD}}^{(4)}(t/2) = 16(t-1)(t-2)(t-3)(t-4)$ — simultaneously annihilates all 3 UV poles $\alpha \in \{1/2, 1, 3/2\}$ AND the Einstein–Hilbert Ricci scalar ($\alpha = 2$), isolates pure $R^2$ ($Q(3) = +5$), has gluing double-root $(x-1)^2(16x^2-12x+1)$, and vanishes identically on ALL timelike chains $C_n$ ($n \ge 5$)!
     - Exact 1-parameter 4D Discrete Einstein–Lovelock family $S_{\mathrm{BD}}^{(4)} + \lambda S_{\mathrm{HD}}^{(4)}$, yielding the unique $O(R^2)$-free ($\lambda = 2$: `(3, -37, +98, -96, +32)`) and $O(\ell^2)$-free ($\lambda = 4$: `(5, -65, +180, -184, +64)`) Symanzik-improved 4D causal-set actions.
  5. **Exact Non-Perturbative 4-Regime Curvature-Sign Phase Transition on Kleitman–Rothschild 3-Layer Orders (`kr3_bdAction4_exact_4regimes`), Chains (`chain_bd4_exact`, `chain_hd4_vanishes_all`), and 4D Hypercube $B_4$ (`hypercubeB4_exact_invariants`, `hypercubeB4_glued_action`):**
     - Universal proof on $K(a, b, c) = A_a \oplus A_b \oplus A_c$ ($\forall a, c \ge 1$): $b = 1 \implies 1 + 9ac > 0$; $b = 2 \implies 2 - a - c - 16ac < 0$; $b = 3 \implies 3 - 2(a+c) + 8ac \ge 3 > 0$; $b \ge 4 \implies b - (b-1)(a+c) \le -2 < 0$.
     - Universal chains: $S_{\mathrm{BD}}^{(4)}(C_n) = n - 1$ ($\forall n \ge 4$), $S_{\mathrm{HD}}^{(4)}(C_n) = 0$ ($\forall n \ge 5$).
     - 4D Hypercube $B_4$: $N_1 = 32, N_3 = 24, S_{\mathrm{BD}}^{(4)}(B_4) = -400$, and $S_{\mathrm{BD}}^{(4)}(B_4 \oplus B_4) = -889$ ($\Delta S = -89$).

### Target 2: `proofs/PhysGravityRegularBHRegge.lean` (`29` theorems/lemmas, `0 sorry`, `0 native_decide`, `0 warnings`)
- **`#print axioms`:** Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **`broken_model_controls` (`5/5` proved):**
  1. `neg_ctrl_subextremal_bh_has_horizon_interior` ($M=2, \beta=16 \implies 16\beta < 27M^4$ and $f(3) < 0$)
  2. `neg_ctrl_schwarzschild_exceeds_finite_core_bound` ($48 \cdot 10^6 > 18252$)
  3. `neg_ctrl_broken_bach_constraint_nonzero` ($a_1^2 - 1 \neq 3a_0 a_2 \implies B \neq 0$)
  4. `neg_ctrl_broken_regge_hodge_violates_vacuum` (breaking $\omega_{01} = \omega_{23}$ violates $\sum_{b \neq a} \omega_{ab} = 0$)
  5. `neg_ctrl_degenerate_4simplex_zero_volume` ($L_3 = 0 \implies \det(2 G_4) = 0$)
- **Key Proved Theorems:**
  1. **Universal 4D Curvature-Invariant Algebra (`curv4d_weyl_kretschmann_decomp`, `curv4d_chern_gauss_bonnet_identity`, `curv4d_conformally_flat_desitter_rindler`, `curv4d_schwarzschild_exact_vacuum`):** Exact cleared-denominator polynomial proofs of $K = C^2 + 2 R_{\mu\nu}R^{\mu\nu} - \frac{1}{3} R^2$ and $\mathcal{G} = K - 4 R_{\mu\nu}R^{\mu\nu} + R^2 = \frac{4}{r^2}((f')^2 - f''(1-f))$.
  2. **Exact 4D Conformal Weyl–Bach Bianchi Conservation & Mannheim–Kazanas Vacuum (`bach4_bianchi_conservation_identity`, `bach4_general_cubic_ansatz_exact`, `mannheim_kazanas_exact_bach_vacuum`):** Exact identity $\frac{d}{dr}(4\mathcal{B}[f]) = -2r^2(rf' - 2f)(rf^{(4)} + 4f''')$ over all 4-jets, proving $4\mathcal{B}[f] = 4(a_1^2 - 1 - 3 a_0 a_2)$ on general cubic-numerator $r f(r)$ and exact vanishing for all Mannheim–Kazanas parameters $(\beta, \gamma, k)$.
  3. **NEW Exact Rational Minkowski-Core Singularity-Free Regular Black Hole Family (`minkowski_core_bh_2horizon_factorization`, `minkowski_core_bh_extremal_sos_identity`, `minkowski_core_bh_no_horizon_above_extremal`, `minkowski_core_bh_extremal_zero_temp`, `minkowski_core_bh_kretschmann_exact`, `minkowski_core_bh_zero_core_curvature`, `minkowski_core_bh_global_kretschmann_bound`, `minkowski_core_bh_wec_and_cloaked_nec`):**
     - Metric $f(r) = 1 - \frac{2Mr^3}{r^4 + \alpha r^2 + \beta}$: exact 2-horizon factorization, exact SOS extremality threshold $16(r^4 - 2Mr^3 + \beta) = (2r - 3M)^2((2r+M)^2 + 2M^2) + (16\beta - 27M^4) \ge 0$, exact zero-curvature Minkowski core $K(0) = 0$, exact global finite Kretschmann bound $K(r)^2 \beta^3 \le 18252 M^4$ for ALL $r$ via pure SOS + quartic AM-GM identity $27(x+\beta)^4 - 256 x\beta^3 = (3x-\beta)^2(3x^2+14\beta x+27\beta^2) \ge 0$, exact WEC positivity $\rho(r) \ge 0$ everywhere, and cloaked NEC-violation core $r_{\mathrm{NEC}}^4 = \beta/7 < 3\beta = r_0^4$.
  4. **Exact 4D Anisotropic Weyl-Curved Vacuum Regge Calculus & 6×6 Kuhn 4-Simplex Cayley–Menger Volume (`regge4d_vacuum_iff_hodge_traceless`, `regge4d_vacuum_zero_action_and_weyl_positivity`, `regge4d_gw_polarizations_exact`, `kuhn4d_cayley_menger_exact`):**
     - Exact iff equivalence between the 4 vacuum Regge–Einstein equations and Hodge self-duality ($\omega_{01}=\omega_{23}, \omega_{02}=\omega_{13}, \omega_{03}=\omega_{12}$) plus tracelessness ($\omega_1+\omega_2+\omega_3=0$).
     - Exact zero Regge action ($S_{\mathrm{Regge}} = 0$) combined with strictly positive, anisotropy-invariant discrete Gauss–Bonnet / Weyl tidal density $V_4 \mathcal{G}_{\mathrm{disc}} = 2(\omega_1^2 + \omega_1\omega_2 + \omega_2^2) > 0$ for all non-flat vacuum cells, decomposing into Petrov Type D ($+$-mode, $6w^2$) and pure shear ($\times$-mode, $2w^2$) polarizations.
     - Exact 4D anisotropic Kuhn 4-simplex Cayley–Menger determinant $\det(\mathrm{CM}_4) = -\det(2 G_4) = -16(L_0 L_1 L_2 L_3)^2$, proving $V_4 = L_0 L_1 L_2 L_3 / 24$ for arbitrary edge lengths $(L_0, L_1, L_2, L_3)$.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- `omega-inspector scan src/omsci_phys_gravity_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=13, reg_over=0, 0 hazards`)
- `omega-inspector scan src/omsci_phys_gravity_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, 0 hazards`)
- `omega-inspector verify-capsule experiments/physics_1pflop_gravity/phys_gravity_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x8ca60988bec3d9b6`, `root_digest=0x1d81aa9a1587a5c5`)
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`
- 3-node bit-exact `.omp` SHA-256 parity (MacBook `a64macos` == Spark `aarch64` static ELF == Pi 5 `hub` `aarch64` static ELF): `db2145b81965e65c7f11ec31b58c65ca30ad6a1d8f2175de73e994574bc1fe27` (`PASS`).
