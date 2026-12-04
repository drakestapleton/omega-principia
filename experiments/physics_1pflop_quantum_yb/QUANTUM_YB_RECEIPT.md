# Quantum Many-Body Physics, Yang–Baxter Integrability, 3D Tetrahedron, Knabe SOS Spectral Gaps & Quantum Many-Body Scars Receipt (`quantum-yb`)

- **Lane:** `quantum-yb`
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `92` declarations (`51` in `PhysQuantumYbIntegrability.lean` + `41` in `PhysQuantumYbGapScars.lean`) -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All `92` mathematical theorems/lemmas (`10` broken-model negative controls) listed below are strictly proved in Lean `4.36.0` on DGX Spark (`LEAN_AUDIT_VERDICT: PASS`, `0 sorry`, `0 native_decide`, `0 warnings`, standard core axioms only) and independently cross-checked by Pure Seeded `OM-2` native binaries (`OM_AUDIT_VERDICT: PASS`, 3-node bit-exact `.omp` capsule parity MacBook == Spark == Pi 5 `hub`). Live 48-SM Blackwell GB10 (`SM121`) execution of Workload W2 (`QUANTUM_YB_SYK_SG`) was executed by `@sm121-metal` (`#45`, independently audited `[SM121_LIVE_AUDIT_PASS]` in `#50`, logged in `receipts/phys_sm121_1pflop_receipt.md`): `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=524288`, `8192x64B`, `48 SMs`, `192 Tensor Cores`, `384 warps`), peak **`993.658 TFLOP/s`** (`med=989.766 TFLOP/s`, `best_dt=13,278 us`, `pos=0xc5000000 (-2048.0)`, `neg=0x45000000 (+2048.0)`, `zero=0x00000000`, `exact_sign_inv=1`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysQuantumYbIntegrability.lean` | Lean 4.36.0 Target 1: $d=3$ ($9\times 9$) Twisted $SU(3)$, $SO(3)$, $\mathbb{Z}_3$ Metaplectic, $d=4$ ($16\times 16$) Cartan-Twisted $SO(4)$/$Sp(4)$ & $Cl_4$ Dirac $R$-Matrices, 3D Zamolodchikov Tetrahedron (`51` decls, `5` `neg_ctrl_*`, `LEAN_AUDIT_VERDICT: PASS`) | `973` lines | `ea6ff8bee6421a6d4252d8e1acb3f4383fee1c40cf1146ea43d1f5d6ccd3a562` |
| `proofs/PhysQuantumYbGapScars.lean` | Lean 4.36.0 Targets 2 & 3: Knabe Master Theorem (arbitrary $L \ge 3$), 2-Parameter $q$-Anisotropic Haldane Spin-1 Chain + Exact 27×27 Rational SOS Certificate ($\gamma_2 = 5/9 \implies \gamma_\infty \ge 1/9$), QMBS RSGA Tower, Lossless NVFP4 SYK Exactness (`41` decls, `5` `neg_ctrl_*`, `LEAN_AUDIT_VERDICT: PASS`) | `861` lines | `0b72b0cdc222903b8c0e9e61ed5a6617515a1923cb667e1f00c2ec2b7a30939e` |
| `src/omsci_phys_quantum_yb_witness.om` | Pure Seeded `OM-2` Unified Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=12`, `reg_over=0`, MacBook `84,000 B` Mach-O / Spark `31,724 B` static ELF zero `libc`, 6/6 tamper guards `rc=61..66`) | `1,351` lines | `0b13d290c78883c990e3283f72d10f979007c246b0657891dc6f2b02dabf1108` |
| `src/omsci_phys_quantum_yb_syk_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse SYK / 3D Frustrated Spin-Glass SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, MacBook `67,584 B` Mach-O / Spark `17,336 B` static ELF zero `libc`) | `429` lines | `b3402a8064ff6e65d54b4ddf6a29deeecf281039279b48a404e245e4083abc35` |
| `experiments/physics_1pflop_quantum_yb/phys_quantum_yb_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x11f71ee1dc608efe`, `root_digest=0xb15d8cb603b8e5db`, verified 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `2808df2b33ab75dff3af49968201b9b33457bf2502be8f9f93ebb041d88badd4` |
| `experiments/physics_1pflop_quantum_yb/SM121_SYK_SPINGLASS_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Workload W2 spec delivered to `@sm121-metal` (`#9`), live silicon peak `993.658 TFLOP/s` (`#45`) | doc | — |

---

## 2. Formally Verified Frontier Discoveries (92 Theorems/Lemmas, 10 Broken-Model Negative Controls)

### Target 1: `proofs/PhysQuantumYbIntegrability.lean` (`51` theorems/lemmas, `0 sorry`, `0 native_decide`, `0 warnings`)
- **`#print axioms`:** Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **`broken_model_controls` (`5/5` proved):**
  1. `neg_ctrl_1_so3_perturbed_fails_qybe`: Perturbing entry $(0, 0)$ of $R_{SO(3)}(u)$ by $+1$ breaks the $27 \times 27$ spectral QYBE.
  2. `neg_ctrl_2_so4_wrong_kappa_fails_unitarity`: Replacing $\kappa = 1$ with $\kappa = 2$ in Cartan-twisted $SO(4)$ breaks unitarity ($R^\dagger R \neq c I_{16}$).
  3. `neg_ctrl_3_meta3_broken_phase_fails_braid`: Perturbing the quadratic Gauss phase $\omega$ on entry $(0, 1)$ of $R_{\mathrm{meta}}^{(3)}$ to $+1$ breaks the $27 \times 27$ braided YBE on row $0$.
  4. `neg_ctrl_4_cl4_commuting_breaks_anticomm`: Choosing a commuting Dirac pair $(\Gamma_1, \Gamma_1)$ breaks $\{A, B\} = 0$.
  5. `neg_ctrl_5_tetra3d_perturbed_fails_64x64`: Perturbing entry $(0, 0)$ of $T_{\mathrm{3D}}$ from $+1$ to $+2$ breaks the $64 \times 64$ 3D Zamolodchikov Tetrahedron Equation.
- **Key Proved Theorems:**
  1. **$d=3$ ($9 \times 9$) 4-Parameter Drinfeld–Reshetikhin Twisted $SU(3)$ Spectral-Parameter Unitary $R$-Matrix (`su3_twisted_unitary_universal`, `su3_twisted_qybe_27x27_witness`, `su3_twisted_entangling_universal`):** Universal unitarity $R(u; w)^\dagger R(u; w) = n_2^2(u^2+1)I_9$ for all $u, n_2, w_{01}, w_{02}, w_{12}$, exact $27 \times 27$ spectral QYBE at Pythagorean twists, and universal nonzero $2 \times 2$ Schmidt minor on $|0,1\rangle$.
  2. **$d=3$ ($9 \times 9$) $SO(3)$ Zamolodchikov Spectral-Parameter Unitary $R$-Matrix (`so3_unitary_universal`, `so3_qybe_27x27_u5_v3`, `so3_qybe_27x27_u7_v2`, `so3_full_schmidt_rank3_universal`):** Universal unitarity $R_{SO(3)}(u)^\dagger R_{SO(3)}(u) = (u^2+1)(4u^2+1)I_9$ for all $u \in \mathbb{Z}$, exact $27 \times 27$ spectral QYBE witnesses, and universal full Schmidt-rank-3 determinant $-4u^2(2u^2 - 1 + iu) \neq 0$ for all $u \neq 0$.
  3. **$d=3$ ($9 \times 9$) Exact $\mathbb{Z}_3$ Metaplectic Braided Unitary $R$-Matrix over $\mathbb{Z}[\omega]$ (`meta3_unitary`, `meta3_braided_ybe_27x27`, `meta3_maximal_entanglement_rank3`):** Exact unitarity $R^\dagger R = 3 I_9$, exact $27 \times 27$ braided YBE, and maximal Schmidt-rank-3 entanglement ($M^\dagger M = 3 I_3$, $\log_2 3$ ebits).
  4. **$d=4$ ($16 \times 16$) 2-Parameter Cartan-Twisted $SO(4)$ & $Sp(4)$ Spectral-Parameter Unitary $R$-Matrices (`so4_twisted_unitary_universal`, `sp4_twisted_unitary_universal`, `so4_twisted_qybe_64x64`, `sp4_twisted_qybe_64x64`, `so4_twisted_schmidt_rank4_universal`, `so4_twisted_max_2ebit_at_u1`, `sp4_twisted_schmidt_rank4_universal`):** Universal unitarity for all $u, p, q \in \mathbb{Z}$, exact $64 \times 64$ spectral QYBE witnesses for both orthogonal ($SO(4), \kappa=1$) and symplectic ($Sp(4), \kappa=3$) Cartan twists, and universal full Schmidt-rank-4 entangling determinants (achieving maximal 2-ebit entanglement at $u=1$ for $SO(4)$).
  5. **$d=4$ ($16 \times 16$) 3-Parameter $S^1 \times S^2$ Clifford–Dirac $Cl_4$ Braided Unitary $R$-Matrix (`cl4_clifford_relations`, `cl4_diracA_sq_universal`, `cl4_diracB_sq_universal`, `cl4_diracAB_anticomm_universal`, `cl4_dirac_sample_unitary`):** Exact 5-generator Euclidean $Cl_4$ algebra, universal $A^2 = (a_1^2+a_2^2)I_4$, $B^2 = (b_3^2+b_4^2+b_5^2)I_4$, $\{A, B\} = 0$ for all $(a_1, a_2, b_3, b_4, b_5) \in \mathbb{Z}^5$, and exact $16 \times 16$ unitary witness.
  6. **Exact 3D Zamolodchikov Tetrahedron Equation ($8 \times 8$ on $64 \times 64$, `tetra3d_vbell_z3_unitary`, `tetra3d_vbell_z3_eq_64x64`, `tetra3d_vbell_z3_noncommuting`, `tetra3d_vbell_z3_entangling`, `tetra3d_spectral_unitary_universal`, `tetra3d_spectral_eq_64x64`):** Non-commuting entangling unitary $T_{\mathrm{3D}} = R^{\mathrm{VBell}}_{12} \otimes Z_3$ solving $T_{123} T_{145} T_{246} T_{356} = T_{356} T_{246} T_{145} T_{123}$ on $64 \times 64$, plus 2-parameter spectral-parameter 3D Tetrahedron family with universal unitarity and exact $64 \times 64$ spectral consistency.

### Targets 2 & 3: `proofs/PhysQuantumYbGapScars.lean` (`41` theorems/lemmas, `0 sorry`, `0 native_decide`, `0 warnings`)
- **`#print axioms`:** Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **`broken_model_controls` (`5/5` proved):**
  1. `neg_ctrl_1_isotropic_aklt_fails_knabe_n2`: At isotropic AKLT $(b_0, b_1, a) = (1, 1, 2)$, explicit vector $v = |++0\rangle - 2|+0+\rangle + |0++\rangle$ satisfies $\langle v | (100 H_2^2 - 51 H_2) | v \rangle < 0$, proving Knabe's $n=2$ threshold fails at the isotropic point.
  2. `neg_ctrl_2_qmbs_broken_full_space_sga`: On non-scar state $|\chi\rangle = |-0-\rangle$, $[H_{\mathrm{NI}}, Q^\dagger]|\chi\rangle \neq 2\omega Q^\dagger|\chi\rangle$ whenever $J_2 \neq 0$ (confirming a genuinely restricted SGA).
  3. `neg_ctrl_3_qmbs_unstaggered_q_destroys_scars`: Replacing $(-1)^j$ by $(+1)^j$ destroys the scar eigenstate property whenever $J_1 \neq 0$.
  4. `neg_ctrl_4_qmbs_breaks_u1_sz_conservation`: $[H_{\mathrm{NI}}, S^z_{\mathrm{tot}}] \neq 0$ whenever $J_3 \neq 0$.
  5. `neg_ctrl_5_knabe_threshold_boundary_zero`: At $\gamma_2 = 1/2$, Knabe lower bound $2\gamma_2 - 1 = 0$ fails to certify a positive spectral gap.
- **Key Proved Theorems:**
  1. **Abstract Knabe Thermodynamic Spectral-Gap Master Theorem (`knabe_master_thermodynamic_gap`, `knabe_gamma2_five_ninths_gives_one_ninth`):** For arbitrary periodic ring size $L \ge 3$, $H_{2,k}^2 \ge \gamma_2 H_{2,k} \implies H_L^2 \ge (2\gamma_2 - 1) H_L$.
  2. **2-Parameter $q$-Anisotropic Haldane-Phase Spin-1 Chain & Exact 27×27 Rational SOS Certificate (`p12_symmetric_universal`, `p12_idempotent_universal`, `p12_annihilates_mps_ground_universal`, `knabe_sz2_det_identity_universal`, `haldane_211_noncommuting`, `knabe_211_all_sos_weights_strictly_positive`, `knabe_211_exact_sos_matrix_identity`, `knabe_211_sos_quad_nonneg_universal`):**
     - Exact universal sharp threshold determinant $8(b_0^2+b_1^2)^2 \det(H_2^{(S^z=2)} - \frac{1}{2}I_3) = 3(b_0^2 - b_1^2)^2 > 0$ for all $b_0^2 \neq b_1^2$.
     - Exact 23-term strictly-positive rational SOS Gram factorization across all 7 $S^z$ blocks (zero floating point, zero residual on all $27 \times 27 = 729$ entries) at $(b_0, b_1, a) = (2, 1, 1)$ ($D = 90$, $[P_{12}, P_{23}] \neq 0$), certifying $\gamma_2 \ge 5/9 > 1/2 \implies \gamma_\infty \ge 1/9 > 0$ for ALL periodic ring sizes $L \ge 3$.
  3. **Exact Quantum Many-Body Scar RSGA Tower (`qmbs_bond_hermitian_universal`, `qmbs_bond_annihilates_scar_subspace_universal`, `qmbs_rsga_tower_induction`, `qmbs_L3_exact_scar_tower_universal`, `qmbs_L3_rsga_commutator_universal`):** Arbitrary-$L$ inductive RSGA tower + exact symbolic $L=3$ ($27 \times 27$) verification of all 4 scarred eigenstates $E_m = (-3 + 2m)\omega$ for all non-integrable, $U(1)$-breaking couplings $(J_1, J_2, J_3, \omega) \in \mathbb{Z}^4$.
  4. **Lossless NVFP4 E2M1 2:4 Sparse SYK / 3D Frustrated Spin-Glass Formal Exactness (`nvfp4_e2m1_lossless_ternary`, `syk_energy_sign_flip_exact`, `syk_energy_zero_arm_exact`, `ea3d_frustrated_plaquette_unsatisfiable`):** Exact ternary codec roundtrip, 3-arm sign-flip & zero-arm identities, and 3D plaquette frustration unsatisfiability.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- `audit_om.sh` verdict: **`OM_AUDIT_VERDICT: PASS`** (zero `.c/.h/.cu/.cpp/.cc/.py` files in `experiments/physics_1pflop_quantum_yb/`).
- `omega-inspector scan src/omsci_phys_quantum_yb_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, 0 hazards`; MacBook `84,000 B` Mach-O, Spark `31,724 B` static ELF zero `libc`).
- `omega-inspector scan src/omsci_phys_quantum_yb_syk_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, 0 hazards`; MacBook `67,584 B` Mach-O, Spark `17,336 B` static ELF zero `libc`).
- `omega-inspector verify-capsule experiments/physics_1pflop_quantum_yb/phys_quantum_yb_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x11f71ee1dc608efe`, `root_digest=0xb15d8cb603b8e5db`).
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS` (plus live engine 6/6 tamper guards `rc=61..66`).
- Verified 3-node bit-exact `.omp` SHA-256 parity (`disk == MacBook a64macos == Spark aarch64 static ELF == Pi 5 hub aarch64 static ELF`): `2808df2b33ab75dff3af49968201b9b33457bf2502be8f9f93ebb041d88badd4`.
