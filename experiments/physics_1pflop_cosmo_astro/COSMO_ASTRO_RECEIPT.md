# Cosmology, Dark Energy, Buchdahl Compactness & Gravitational-Wave Inspiral Receipt (Wave 2 Track 8)

- **Lane:** `gravity-causal` (Wave 2 Track 8: Relativistic Cosmology, Dark Energy, Compact Stars & GW Binary Inspiral)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `22` declarations -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` CPU binaries. Live 48-SM Blackwell silicon execution of the Wave 2c GW Matched-Filter Bank stencil workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 2c (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysCosmoAstro.lean` | Lean 4.36.0 Cosmology, Compact Stars & GW Inspiral Proofs (`22` decls, `6` `neg_ctrl_*`) | `483` lines | `d0dfc9116d9aaf5a88cace5d662068e074e536c0d965a017e29da68c695ffb2d` |
| `src/omsci_phys_cosmo_astro_witness.om` | Pure Seeded `OM-2` Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=12`, `reg_over=0`, Spark static ELF `20,576 B`, MacBook Mach-O `67,584 B`) | `858` lines | `5bfa846c0a94843bf7d448abc9c2cd660bfc148134fc1a2bdf6bb35e293ae34f` |
| `src/omsci_phys_cosmo_astro_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse GW Matched-Filter Bank SM121 Tile Generator & CPU Ref (`max_regs=12`, `reg_over=0`, Spark static ELF `9,316 B`, MacBook Mach-O `51,168 B`) | `317` lines | `e3d648cfe264ec91cc7c399834c148673f9f6da9e4f80da3c9994e61b77a5b5c` |
| `experiments/physics_1pflop_cosmo_astro/phys_cosmo_astro_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0xbd8b5eacf86f7c82`, `root_digest=0x257e87eb34a6d908`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `8cb188773d205508c66806ba376524f907a00a03afb64fbc67a6074247ffd951` |
| `experiments/physics_1pflop_cosmo_astro/SM121_COSMO_ASTRO_TILE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 2c GW Matched-Filter Bank tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Cosmology, Compact-Star & GW Inspiral Theorems (`22` Decls, `6` Broken-Model Controls)

- **`broken_model_controls` (`6/6` proved in `proofs/PhysCosmoAstro.lean`):**
  1. `neg_ctrl_matter_dust_decelerates` (pressureless dust $w=0$ strictly decelerates)
  2. `neg_ctrl_phantom_violates_nec_superaccelerates` (phantom fluid $w=-2$ violates NEC $\rho+p=-1<0$ and yields $\dot{H}>0$)
  3. `neg_ctrl_buchdahl_limit_collapse_singularity` (at $2M/R = 8/9$, $M=4, R=9, s_n=1, s_d=3$: TOV central-pressure denominator $3s_n - s_d = 0$ diverges)
  4. `neg_ctrl_sub_isco_orbit_unstable` (sub-ISCO circular orbit $r = 5M$, $M=2, L^2=50, r=10$: $V_1 = 0, V_2 = -100 < 0$)
  5. `neg_ctrl_unequal_mass_strictly_below_chirp_ceiling` (unequal-mass binary $(3,1)$ has $64(m_1 m_2)^3 = 1728 < 4096 = M^6$)
  6. `neg_ctrl_broken_bianchi_breaks_friedmann_evolution` (violating covariant Bianchi conservation produces a strictly non-zero Friedmann–Raychaudhuri defect)

- **Key Proved Universal Theorems:**
  1. **Exact FLRW Friedmann–Raychaudhuri–Bianchi Syzygy & Dark-Energy Phase Classification (`flrw_friedmann_raychaudhuri_bianchi_syzygy`, `flrw_dark_energy_acceleration_iff`, `flrw_hubble_dot_de_sitter_and_nec`, `flrw_flat_deceleration_parameter`):** Proves the exact algebraic Bianchi conservation syzygy, exact cosmic acceleration iff $w < -1/3$, exact de Sitter fixed point ($w = -1, \dot{H} = 0, \dot{\rho} = 0$), exact NEC ($\dot{H} \le 0$) vs phantom crossing ($\dot{H} > 0$), and exact flat deceleration parameter $2q = 1 + 3w$.
  2. **Exact Relativistic Buchdahl Compactness Limit $2M/R < 8/9$ & Surface Redshift Ceiling $z_s < 2$ (`buchdahl_compactness_factorization`, `buchdahl_regularity_and_redshift_iff`, `buchdahl_interior_pressure_pos_and_monotone`):** Proves $(3s_n - s_d)(3s_n + s_d)R = s_d^2(8R - 18M)$, finite Schwarzschild-interior TOV central pressure iff $2M/R < 8/9$ iff surface redshift $z_s < 2$, and strict radial pressure decrease from core to surface.
  3. **Exact Schwarzschild ISCO ($r = 6M$) & Global Photon-Sphere Peak ($r = 3M$) (`schwarzschild_isco_identity`, `schwarzschild_circular_orbit_stability`, `schwarzschild_no_circular_orbit_inside_photon_sphere`, `schwarzschild_photon_sphere_global_peak`):** Proves $(r - 3M)V_2 + 3(r - 4M)V_1 = M r^2 (r - 6M)$ (circular stability for $r > 6M$, exact ISCO inflection at $r = 6M, L^2 = 12M^2$, instability for $3M < r < 6M$, no circular timelike orbits for $r \le 3M$) and global null-potential dominance $r^3 - 27 M^2 r + 54 M^3 = (r - 3M)^2 (r + 6M) > 0$ for all $r \neq 3M$ (shadow $b_{\mathrm{crit}}^2 = 27 M^2$).
  4. **Exact Peters–Mathews GW Symmetric Mass Ratio, Chirp-Mass Ceiling & Binary Inspiral Chirp (`gw_symmetric_mass_ratio_bound`, `gw_chirp_mass_ceiling_exact`, `gw_peters_mathews_eccentricity_and_chirp`):** Proves $\eta \le 1/4$ and $M^6 - 64(m_1 m_2)^3 = (m_1 - m_2)^2(M^4 + 4 m_1 m_2 M^2 + 16 m_1^2 m_2^2) \ge 0$ (equality iff $m_1 = m_2$), strict Peters–Mathews eccentricity power enhancement, monotone orbital inspiral $\dot{a} < 0$, and positive GW frequency chirp $\dot{\omega} > 0$.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- `omega-inspector scan src/omsci_phys_cosmo_astro_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, 0 hazards`)
- `omega-inspector scan src/omsci_phys_cosmo_astro_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, 0 hazards`)
- `omega-inspector verify-capsule experiments/physics_1pflop_cosmo_astro/phys_cosmo_astro_capsule.omp`: `rc=0 PASS` (`omh08_x0=0xbd8b5eacf86f7c82`, `root_digest=0x257e87eb34a6d908`)
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`
- 3-node bit-exact `.omp` SHA-256 parity (MacBook `a64macos` == Spark `aarch64` static ELF == Pi 5 `hub` `aarch64` static ELF): `8cb188773d205508c66806ba376524f907a00a03afb64fbc67a6074247ffd951` (`PASS`).
