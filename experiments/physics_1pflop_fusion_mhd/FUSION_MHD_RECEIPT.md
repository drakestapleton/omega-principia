# Clean Fusion Energy & Ideal MHD Exact Equilibria, Stability & Quasisymmetry Receipt (Wave 2 Track 1)

- **Lane:** `gravity-causal` (Wave 2 Track 1: Clean Fusion Energy)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `23` declarations -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` CPU binaries. Live 48-SM Blackwell silicon execution of the Wave 2 Fusion MHD stencil workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 2 (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysFusionMhd.lean` | Lean 4.36.0 Clean Fusion MHD Proofs (`23` decls, `5` `neg_ctrl_*`) | `419` lines | `f1d93adc967cd6cbebd93020693881cca36dc159d95ba81af12a835fdfdf7567` |
| `src/omsci_phys_fusion_mhd_witness.om` | Pure Seeded `OM-2` Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=11`, `reg_over=0`, Spark static ELF `18,648 B`, MacBook Mach-O `67,584 B`) | `764` lines | `83e776d61bc12e4fbb7a1e321306642ffb6b4b3131ad6701510d839c89de5586` |
| `src/omsci_phys_fusion_mhd_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse Fusion MHD SM121 Tile Generator & CPU Reference (`max_regs=12`, `reg_over=0`, Spark static ELF `9,472 B`, MacBook Mach-O `51,168 B`) | `289` lines | `54eaef4c199d1fca9007af823c6955002e2d0a5fc796d4a3d4b0d5dc4698daa5` |
| `experiments/physics_1pflop_fusion_mhd/phys_fusion_mhd_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x59d3ef018b494982`, `root_digest=0x0172d2b98389e7b8`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `ae140627ba41ec6f522d45e02703d9bc660fc2769c90dc4b80bb16e5a558a89c` |
| `experiments/physics_1pflop_fusion_mhd/SM121_FUSION_MHD_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 2 Fusion MHD tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Clean Fusion MHD Theorems (`23` Decls, `5` Broken-Model Controls)

- **`broken_model_controls` (`5/5` proved in `proofs/PhysFusionMhd.lean`):**
  1. `neg_ctrl_broken_gs_deg6_harmonic_nonzero` (perturbing degree-6 harmonic `-12 -> -11` breaks `R Δ*ψ = 0`)
  2. `neg_ctrl_negative_triangularity_magnetic_hill` (outboard X-point $R_X = 5 > R_a = 4$ flips the magnetic well into a destabilizing magnetic hill $2s + R_a^2 = -2 < 0$)
  3. `neg_ctrl_suydam_beta_violation_unstable` (exceeding exact Suydam beta limit yields negative interchange discriminant at edge $r = a$)
  4. `neg_ctrl_non_quasisymmetric_ripple_causes_drift` (adding non-quasisymmetric ripple $(1, 4)$ to QA $(1, 0)$ breaks helical canonical-momentum conservation with residual `24 ≠ 0`)
  5. `neg_ctrl_outside_separatrix_unconfined` (point $(6, 4)$ outside D-shaped separatrix has $\psi(6, 4) > 0$)

- **Key Proved Universal Theorems:**
  1. **Exact Degree-4, Degree-6, and Degree-8 Homogeneous Grad–Shafranov Harmonics & 7-Parameter Inhomogeneous PDE (`gs_harmonics_deg4_deg6_deg8_exact`, `gs_7param_deg8_exact_pde`):** Proves `R Δ*ψ₃ = 0`, `R Δ*ψ₄ = 0`, `R Δ*ψ₅ = 0`, and `R Δ*(8ψ) = 8 R (A R² + C)` over all $(A, C, c_1, c_2, c_3, c_4, R, Z) \in \mathbb{Z}^8$.
  2. **Exact 4-Parameter Double-Null D-Shaped Divertor Tokamak Family (`dn_tokamak_exact_gs_pde`, `dn_tokamak_strictly_positive_pressure`, `dn_tokamak_magnetic_axis_elliptic`, `dn_tokamak_double_null_xpoints_hyperbolic`, `dn_tokamak_separatrix_factorization`, `dn_tokamak_global_core_confinement`, `dn_tokamak_outward_shafranov_shift`, `dn_tokamak_exact_magnetic_well`, `dn_tokamak_magnetic_well_always_favorable`):**
     - Exact Grad–Shafranov PDE with strictly positive plasma pressure $A = 8k(2 Z_X^2 + R_a^2 - R_X^2) > 0$ for all $R_a > R_X > 0, Z_X > 0, k > 0$.
     - Exact elliptic O-point magnetic axis $(R_a, 0)$ ($\det H_\psi > 0$, $\psi = -2 k Z_X^2 (R_a^2 - R_X^2)^2 < 0$) and hyperbolic double-null X-points $(R_X, \pm Z_X)$ ($\psi = 0, \nabla\psi = 0, \det H_\psi = -256 k^2 (R_a^2 - R_X^2)^2 R_X^2 Z_X^2 < 0$).
     - Exact separatrix factorization $\psi(R,Z) = 2k(R^2 - R_X^2)[Z_X^2(R^2 + R_X^2 - 2 R_a^2) + 2(R_a^2 - R_X^2)Z^2]$ proving global core confinement ($\psi < 0$ everywhere inside the D-shaped boundary), exact outward Shafranov shift $R_a^2 = R_0^2 + a^2 > R_0^2$, and exact favorable toroidal magnetic well ($3\varepsilon_s^2$ exact cancellation leaving $-4\varepsilon_a(2\varepsilon_a + \varepsilon_s) < 0$, deepened by D-shape triangularity).
  3. **Exact Global Suydam Interchange-Stability Beta-Window Certificate (`suydam_global_interchange_stability_window`):** Proves non-negativity of the Suydam discriminant at every radius $0 \le r \le a$ for $q(r) = q_0 + q_2 r^2$ and $p(r) = p_0(1 - r^4/a^4)$ across the exact plasma-beta window $8 \mu_0 p_0 (q_0 + q_2 a^2)^2 \le B_z^2 q_2^2 a^4$.
  4. **Universal Boozer-Coordinate $(M, N)$-Quasisymmetry Helical Canonical-Momentum Conservation & Zero Bounce-Averaged Radial Drift (`boozer_helical_canonical_momentum_identity`, `boozer_quasisymmetric_exact_drift_cancellation`, `boozer_trapped_bounce_zero_net_radial_drift`, `boozer_two_mode_nqs_drift_residual`):** Proves $(M\iota - N)(G\partial_\theta B - I\partial_\zeta B) - (GM + IN)(\iota \partial_\theta B + \partial_\zeta B) = -(G + \iota I)(N\partial_\theta B + M\partial_\zeta B)$, establishing exact zero net trapped-particle bounce radial drift for $(M,N)$-quasisymmetric stellarators/tokamaks and exact non-zero symmetry-breaking residual $(G + \iota I)(M N' - M' N) B_2'$ under secondary helical ripple.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- `omega-inspector scan src/omsci_phys_fusion_mhd_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=11, reg_warn=0, reg_over=0, 0 hazards`)
- `omega-inspector scan src/omsci_phys_fusion_mhd_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, 0 hazards`)
- `omega-inspector verify-capsule experiments/physics_1pflop_fusion_mhd/phys_fusion_mhd_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x59d3ef018b494982`, `root_digest=0x0172d2b98389e7b8`)
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`
- 3-node bit-exact `.omp` SHA-256 parity (MacBook `a64macos` == Spark `aarch64` static ELF == Pi 5 `hub` `aarch64` static ELF): `ae140627ba41ec6f522d45e02703d9bc660fc2769c90dc4b80bb16e5a558a89c` (`PASS`).
