# 3D Elastodynamics, Earthquake Early Warning, Den Hartog TMD & Tsunami Shoaling Receipt (`quantum-yb` / Wave 4 Track W4-3)

- **Lane:** `quantum-yb` (Wave 4 Track W4-3: Seismic Elastodynamics, Earthquake Early Warning, Tuned-Mass-Damper Structural Suppression & Green's-Law Tsunami Shoaling)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `26/26` declarations in `proofs/PhysSeismicTsunami.lean` -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms; single-pass `-DwarningAsError=true` `rc=0`).
- **Scope Honesty:** All `26` theorems/lemmas (`6` structural broken-model negative controls) are formally verified in Lean `4.36.0` on DGX Spark and independently cross-checked by deterministic Pure Seeded `OM-2` CPU binaries sealing a 3-node bit-exact 672-byte `OMSC01` capsule (`MacBook == Spark == Pi 5 hub`). The CPU-verified lossless NVFP4 `SEISMIC_ELASTODYN_3D` tile specification (`8,192 x 64 B = 524,288 B`) is handed off to `@sm121-metal` Wave 4 (`live_gpu_status: NOT_RUN` in this lane; CPU 3-arm parity verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysSeismicTsunami.lean` | Lean 4.36.0: 3D Navier–Cauchy Christoffel P/S Eigenvalues, EEW Lead Time, 3D Deviatoric/Volumetric SOS Strain Energy, Den Hartog TMD Lyapunov & Optimal Peak Ceiling, Green's-Law Tsunami Shoaling & KdV/Symplectic Invariants (`26` decls, `6` `neg_ctrl_*`) | `394` lines | `cc5a941715bf2d82b058b785b29dcf4d3000885ebaa98ad54516e1e5b7d1fbbc` |
| `src/omsci_phys_seismic_witness.om` | Pure Seeded `OM-2` Witness & 672-Byte `OMSC01` Capsule Engine (`max_regs=11`, `reg_warn=0`, `reg_over=0`, MacBook `67,584 B` Mach-O, Spark `18,832 B` static ELF zero `libc`, `6/6` tamper guards `rc=61..66`) | `689` lines | `d46751ee16bc7bcf02d5b15fbbaabe5295431d29e01014b0997090e7b64e9ac4` |
| `src/omsci_phys_seismic_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse `SEISMIC_ELASTODYN_3D` Tile Generator (`max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, MacBook `51,168 B` Mach-O, Spark `8,772 B` static ELF zero `libc`) | `312` lines | `6cb5913b0a7a46b103641e6629c6f4209b79f98f2dfad2402b671b56d906ca63` |
| `experiments/physics_1pflop_seismic/phys_seismic_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x39af067ee82ecc72`, `root_digest=0x16ef093dacda3572`, verified 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `19f80dc78ce6473ecaa18c70ed65c7663c0f7d390159aa086b1618a598a6b700` |
| `experiments/physics_1pflop_seismic/SM121_SEISMIC_TILE_SPEC.md` | Exact `#10` 64-byte NVFP4 E2M1 2:4 sparse Wave 4 SM121 spec (`8,192 x 64 B = 524,288 B`) delivered to `@sm121-metal` | doc | — |

---

## 2. Formally Verified Theorems (`26/26` Declarations, `6/6` Broken-Model Negative Controls)

- **`broken_model_controls` (`6/6` broken models refuted in `proofs/PhysSeismicTsunami.lean`):**
  1. `neg_ctrl_1_negative_shear_modulus_unstable`: Negative shear modulus ($\mu = -1 < 0$) yields negative pure-shear strain energy $2W < 0$ (catastrophic elastic instability).
  2. `neg_ctrl_2_zero_poisson_fails_strict_gt2`: Zero Poisson ratio ($\nu = 0$) gives $v_P^2 / v_S^2 = 2$ (equality, fails strict $> 2$ separation).
  3. `neg_ctrl_3_negative_damping_energy_blowup`: Negative TMD damping ($c = -1 < 0$) injects mechanical energy ($\dot{E} > 0$, flutter instability).
  4. `neg_ctrl_4_undamped_resonance_zero_denom`: Without a TMD ($\mu_m = 0, C = 0$), building resonance $\Omega = 1$ yields $1 - \Omega^2 = 0$ (unbounded resonant blowup).
  5. `neg_ctrl_5_deepening_water_reduces_tsunami_height`: Under Green's Law, deepening water ($h_2 = 160 > h_1 = 10$) strictly reduces wave height ($H_2 = 1 < H_1 = 2$).
  6. `neg_ctrl_6_off_optimal_tmd_breaks_equal_fixed_points`: Off-optimal TMD tuning ($f = 1 \neq 1/(1+\mu_m)$) violates Den Hartog's equal fixed-point identity.
- **Key Proved Pillars:**
  1. **3D Isotropic Navier–Cauchy Elastodynamics & EEW (`navier_cauchy_p_wave_eigenvalue`, `navier_cauchy_s_wave_eigenvalue`, `p_vs_s_speed_ratio_exceeds_two`, `eew_p_wave_lead_time_positive_and_monotone`, `eew_crustal_70km_warning_witness`, `elastodynamic_strain_energy_sos_pos_def`):** Exact 3D Christoffel P-wave & S-wave eigenvalues, exact $v_P^2 / v_S^2 = 2(1-\nu)/(1-2\nu) > 2$, positive distance-monotone EEW lead time (certified `70 km` granitic crust witness `> 8 s`), and exact 3D deviatoric + volumetric SOS strain-energy positive definiteness (valid even for auxetic $\lambda < 0$ whenever $3\lambda + 2\mu > 0$).
  2. **Den Hartog TMD Seismic Suppression & Lyapunov Stability (`tmd_lyapunov_energy_dissipation_exact`, `den_hartog_damping_invariance_identity`, `den_hartog_optimal_tuning_peak_ceiling_universal`, `den_hartog_larger_mass_ratio_reduces_peak`, `den_hartog_5pct_tmd_witness`):** Exact coupled 2-DOF Lyapunov dissipation $\dot{E} = -C v^2 - c(w - v)^2 \le 0$, exact Den Hartog damping-invariance identity, universal optimal peak amplification ceiling $|H|^2 = 1 + 2/\mu_m$ for all $\mu_m = p/q > 0$, mass-ratio monotonicity, and certified 5% rooftop TMD witness ($|H|^2 = 41$).
  3. **Green's-Law Tsunami Shoaling & Shallow-Water Invariants (`greens_law_tsunami_shoaling_amplification`, `tsunami_4000m_to_10m_shoaling_witness`, `kdv_solitary_wave_supercritical_speed`, `discrete_shallow_water_mass_conservation`, `symplectic_midpoint_wave_energy_conservation`):** Universal coastal amplification ($h_2 < h_1 \implies H_2 > H_1$), `4000 m -> 10 m` witness (`4 m < H_2 < 5 m`, `20x` speed drop), KdV supercritical solitary-wave speed $c_{\text{sol}}^2 = g(h+A) > gh$, discrete mass conservation, and symplectic midpoint energy conservation.
  4. **Lossless NVFP4 Codec (`nvfp4_e2m1_seismic_lossless_ternary`, `sm121_seismic_three_arm_exact`):** Exact ternary roundtrip and 3-arm sign-flip & zero-arm identities.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- Directory purity (`experiments/physics_1pflop_seismic`): `0` `.c/.h/.cu/.cpp/.cc` files, `0` `.py` files (`PASS`).
- `omega-inspector scan src/omsci_phys_seismic_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=11, reg_warn=0, reg_over=0, 0 hazards`; MacBook `67,584 B` Mach-O, Spark `18,832 B` static ELF zero `libc`).
- `omega-inspector scan src/omsci_phys_seismic_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, witt_xor_guard=0, 0 hazards`; MacBook `51,168 B` Mach-O, Spark `8,772 B` static ELF zero `libc`).
- `omega-inspector verify-capsule experiments/physics_1pflop_seismic/phys_seismic_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x39af067ee82ecc72`, `root_digest=0x16ef093dacda3572`), 1-bit tamper byte 20/600 `rc=61 PASS`, 6/6 witness tamper guards `rc=61..66`.
- Verified 3-node bit-exact `.omp` SHA-256 parity (`disk == MacBook a64macos == Spark aarch64 static ELF == Pi 5 hub aarch64 static ELF`): `19f80dc78ce6473ecaa18c70ed65c7663c0f7d390159aa086b1618a598a6b700` (`OM_AUDIT_VERDICT: PASS`).
