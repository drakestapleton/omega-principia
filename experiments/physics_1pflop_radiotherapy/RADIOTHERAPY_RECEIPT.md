# Cancer Radiotherapy LQ Fractionation, Convex IMRT Dose Planning & Low-Dose CT/MRI RIP Uniqueness Receipt (`quantum-yb` / Wave 3 Track W3-3)

- **Lane:** `quantum-yb` (Wave 3 Track W3-3: Life-Saving Cancer Radiotherapy LQ Fractionation, Convex IMRT Optimization & Compressed-Sensing Low-Dose CT/MRI Uniqueness)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `37/37` declarations in `proofs/PhysRadiotherapyImaging.lean` -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms; single-pass `-DwarningAsError=true` `rc=0`).
- **Scope Honesty:** All `37` theorems/lemmas (`6` structural broken-model negative controls) are formally verified in Lean `4.36.0` on DGX Spark and independently cross-checked by deterministic Pure Seeded `OM-2` CPU binaries sealing a 3-node bit-exact 672-byte `OMSC01` capsule (`MacBook == Spark == Pi 5 hub`). The CPU-verified lossless NVFP4 `RADIOTHERAPY_IMRT_DOSE` tile specification (`8,192 x 64 B = 524,288 B`) is handed off to `@sm121-metal` Wave 3 (`live_gpu_status: NOT_RUN` in this lane; CPU 3-arm parity verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysRadiotherapyImaging.lean` | Lean 4.36.0: LQ Iso-Effect OAR-Sparing Dominance, Arbitrary-Dimension IMRT Strict Convexity & Unique Global Optimum, Compressed-Sensing Mutual-Coherence RIP & Universal Welch Bound, NVFP4 Codec (`37` decls, `6` `neg_ctrl_*`) | `1,188` lines | `8f07e1cad69419b1f38a082e03c54dbae78755d26a9c89467323d6c61e8dd388` |
| `src/omsci_phys_radiotherapy_witness.om` | Pure Seeded `OM-2` Witness & 672-Byte `OMSC01` Capsule Engine (`max_regs=11`, `reg_warn=0`, `reg_over=0`, MacBook `67,584 B` Mach-O, Spark `19,460 B` static ELF zero `libc`, `6/6` tamper guards `rc=61..66`) | `724` lines | `55df38eea15d1faf9fc3ae808c2f51a990fe6e6b81f2cde1c4a2d8128ac8bed5` |
| `src/omsci_phys_radiotherapy_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse `RADIOTHERAPY_IMRT_DOSE` Tile Generator (`max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, MacBook `51,184 B` Mach-O, Spark `8,780 B` static ELF zero `libc`) | `312` lines | `1202f11267d543906f168dd6cd33ae350fc1d19d8fb19e80a0c07a943e30f09b` |
| `experiments/physics_1pflop_radiotherapy/phys_radiotherapy_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0xce32d470f1ce533b`, `root_digest=0xf05d9108dcd93b0f`, verified 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `b8f8789f319d61781c8e82b91403c32c104c9ef109e5cab76537f4cf70170bdb` |
| `experiments/physics_1pflop_radiotherapy/SM121_RADIOTHERAPY_TILE_SPEC.md` | Exact `#10` 64-byte NVFP4 E2M1 2:4 sparse Wave 3 SM121 spec (`8,192 x 64 B = 524,288 B`) delivered to `@sm121-metal` | doc | — |

---

## 2. Formally Verified Theorems (`37/37` Declarations, `6/6` Broken-Model Negative Controls)

- **`broken_model_controls` (`6/6` broken models refuted in `proofs/PhysRadiotherapyImaging.lean`):**
  1. `neg_ctrl_1_hypofrac_hurts_oar_high_ab_tumor`: Applying hypofractionation ($3.0\text{ Gy} > 2.0\text{ Gy}$) to a high-$\alpha/\beta$ tumor ($r_T = 10\text{ Gy} > r_O = 3\text{ Gy}$) at equal tumor BED strictly increases OAR toxicity.
  2. `neg_ctrl_2_unregularized_collinear_imrt_nonunique`: Removing Tikhonov regularization ($\lambda = 0$) with collinear beamlets breaks IMRT uniqueness (`x1 = (2,0)` vs `x2 = (0,2)` give identical cost).
  3. `neg_ctrl_3_negative_oar_weight_breaks_convexity`: Unphysical negative OAR weight ($w_O = -5 < 0$) destroys IMRT midpoint convexity.
  4. `neg_ctrl_4_coherence_boundary_2sparse_nonunique`: Right at the Donoho–Elad sharpness boundary $2s = 4 = 1 + 1/\mu$ on the $3 \times 4$ ETF ($\mu = 1/3$), two distinct 2-sparse images produce identical measurements.
  5. `neg_ctrl_5_sub_welch_coherence_impossible`: Claiming $\mu = 0 < 1/3$ for a $3 \times 4$ unit-norm frame violates the Welch inequality.
  6. `neg_ctrl_6_collinear_columns_break_1sparse_uniqueness`: Collinear columns ($\mu = 1$) break uniqueness even for 1-sparse images.
- **Key Proved Pillars:**
  1. **Linear-Quadratic Cancer Radiotherapy Fractionation (`lq_isoeffect_oar_sparing_identity`, `lq_hyperfractionation_spares_oar`, `lq_hypofractionation_spares_oar`, `lq_head_neck_hyperfrac_clinical_witness`, `lq_prostate_sbrt_hypofrac_clinical_witness`):** Exact master identity $(r_T + d_1)(r_T + d_2)(\mathrm{BED}_O^{\mathrm{sc}}(1) - \mathrm{BED}_O^{\mathrm{sc}}(2)) = E_T(r_T - r_O)(d_1 - d_2)$, proving hyperfractionation spares OARs iff $r_T > r_O$ (Head & Neck `39x2 Gy` vs `24x3 Gy` spares `14 Gy_3` on spinal cord) and hypofractionation/SBRT spares OARs iff $r_T < r_O$ (Prostate SBRT `7x6 Gy` vs `45x2 Gy` spares `24 Gy_3` on rectum).
  2. **Convex Multi-Beam IMRT Dose Optimization (`imrt_quadratic_expansion_exact`, `imrt_strictly_convex_sos_universal`, `imrt_stationary_is_unique_global_min`, `imrt_4beam_unique_optimum_witness`):** Exact universal second-order expansion, strict SOS midpoint convexity, and zero-local-minima strict global uniqueness ($Q(y) - Q(x^*) \ge \lambda \|y - x^*\|^2 > 0$) across arbitrary beamlet/voxel dimensions, plus certified 4-beamlet clinical witness.
  3. **Low-Dose CT/MRI Compressed-Sensing RIP & Universal Welch Bound (`sumInt_cauchy_schwarz_sos`, `sensing_energy_eq_gram_quad`, `cs_coherence_rip_bounds`, `cs_unique_sparse_recovery_from_coherence`, `welch_gram_frobenius_lower_bound`, `welch_coherence_lower_bound_universal`, `etf_3x4_achieves_welch_equality`):** Elementary zero-Mathlib universal proof of exact coherence RIP bounds, Donoho–Elad $2s < 1 + 1/\mu$ unique sparse recovery, the universal Welch coherence lower bound $M(N-1)m_\mu^2 \ge (N-M)c^2$ for arbitrary $M \times N$ matrices, and exact $3 \times 4$ Equiangular Tight Frame equality ($\mu = 1/3$).
  4. **Lossless NVFP4 Codec (`nvfp4_e2m1_imrt_lossless_ternary`, `sm121_imrt_three_arm_exact`):** Exact ternary roundtrip and 3-arm sign-flip & zero-arm identities.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- Directory purity (`experiments/physics_1pflop_radiotherapy`): `0` `.c/.h/.cu/.cpp/.cc` files, `0` `.py` files (`PASS`).
- `omega-inspector scan src/omsci_phys_radiotherapy_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=11, reg_warn=0, reg_over=0, 0 hazards`; MacBook `67,584 B` Mach-O, Spark `19,460 B` static ELF zero `libc`).
- `omega-inspector scan src/omsci_phys_radiotherapy_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, witt_xor_guard=0, 0 hazards`; MacBook `51,184 B` Mach-O, Spark `8,780 B` static ELF zero `libc`).
- `omega-inspector verify-capsule experiments/physics_1pflop_radiotherapy/phys_radiotherapy_capsule.omp`: `rc=0 PASS` (`omh08_x0=0xce32d470f1ce533b`, `root_digest=0xf05d9108dcd93b0f`), 1-bit tamper byte 20/600 `rc=61 PASS`, 6/6 witness tamper guards `rc=61..66`.
- Verified 3-node bit-exact `.omp` SHA-256 parity (`disk == MacBook a64macos == Spark aarch64 static ELF == Pi 5 hub aarch64 static ELF`): `b8f8789f319d61781c8e82b91403c32c104c9ef109e5cab76537f4cf70170bdb` (`OM_AUDIT_VERDICT: PASS`).
