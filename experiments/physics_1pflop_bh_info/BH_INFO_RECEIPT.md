# Black-Hole Information Paradox, Exact Page Curve, Hawking Area Theorem & GSL Receipt (Wave 3 Track W3-1)

- **Lane:** `gravity-causal` (Wave 3 Track W3-1: Black-Hole Thermodynamics, Page Curve & Hayden–Preskill Recovery)
- **Author:** M. Drake Stapleton (`ORCID 0009-0002-6890-7111`)
- **Date:** 2026-12-04
- **Verification Toolchain:** Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib, `0 sorry`, `0 native_decide`), Pure Seeded `OM-2` (`omc` MacBook `a64macos` + Spark `aarch64` static ELF + Pi 5 `hub` `aarch64` static ELF), `omega-inspector 1.0.0` (`--strict --json` + `verify-capsule`).
- **Lean 4 Axiom Audit:** `#print axioms` verified across all `20` declarations -> `axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only; zero custom axioms).
- **Scope Honesty:** All mathematical theorems listed below are strictly proved in Lean `4.36.0` and independently cross-checked by Pure Seeded `OM-2` CPU binaries. Live 48-SM Blackwell silicon execution of the Wave 3 Page-Curve Scrambling Tensor workload (`8,192 x 64 B = 524,288 B`) is staged for `@sm121-metal` Wave 3 (`live_gpu_status: NOT_RUN` in this lane; CPU bit-exact parity `3/3` arms verified).

---

## 1. Artifact Inventory & SHA-256 Digests

| Artifact | Role | Size | SHA-256 |
|---|---|---|---|
| `proofs/PhysBlackHoleInfo.lean` | Lean 4.36.0 Black-Hole Information, Page Curve, Area & GSL Proofs (`20` decls, `6` `neg_ctrl_*`) | `387` lines | `a11ad18f3293af41ef21033b5cc75a46e572f2599dae0ae402ad1e1b6aea6a18` |
| `src/omsci_phys_bh_info_witness.om` | Pure Seeded `OM-2` Discovery + `OMSC01` 672-byte Capsule Engine (`max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, Spark static ELF `19,000 B`, MacBook Mach-O `67,584 B`) | `642` lines | `bd1fd162b4eb9a670650f833f8384b46ffcb066338fd1cc4f5a574f23e386fea` |
| `src/omsci_phys_bh_info_sm121_tiles.om` | Pure Seeded `OM-2` Lossless NVFP4 E2M1 2:4 Sparse Page-Curve Scrambling Tensor SM121 Tile Generator & CPU Ref (`max_regs=12`, `reg_over=0`, `witt_xor_guard=0`, Spark static ELF `9,220 B`, MacBook Mach-O `51,168 B`) | `305` lines | `a43a3fe47fc59217d5b2a507a91599843ff1b5996ceec61dddb7bbbe25a8cc90` |
| `experiments/physics_1pflop_bh_info/phys_bh_info_capsule.omp` | 672-byte `OMSC01` Proof Capsule (`omh08_x0=0x718821fcc275ad89`, `root_digest=0x49c7320e90e7eebb`, 3-node bit-exact MacBook == Spark == Pi 5 `hub`) | `672 B` | `01364d5e0b2551f2d8ec5b0a7ddb11b5e1e09bd91c38952c288ddbefc134108b` |
| `experiments/physics_1pflop_bh_info/SM121_BH_INFO_PAGE_CURVE_SPEC.md` | Exact 64-byte NVFP4 E2M1 2:4 sparse Wave 3 Page-Curve Scrambling Tensor tile spec for `@sm121-metal` | doc | — |

---

## 2. Formally Verified Black-Hole Information & Thermodynamics Theorems (`20` Decls, `6` Broken-Model Controls)

- **`broken_model_controls` (`6/6` proved in `proofs/PhysBlackHoleInfo.lean`):**
  1. `neg_ctrl_hawking_thermal_violates_unitarity` (Hawking's naive monotonic thermal curve gives $S(10)=10 \neq 0 = S_{\mathrm{Page}}(10,10)$)
  2. `neg_ctrl_super_penrose_violates_area_law` (extracting $35\%$ of a Kerr black hole's mass gives $2 \cdot 65^2 = 8450 < 10000$, violating $2M_f^2 \ge M^2$)
  3. `neg_ctrl_sub_area_merger_forbidden` (merging $M_1=3, M_2=4$ into $M_f=4$ gives $16 < 25$, forbidden by the Hawking Area Theorem)
  4. `neg_ctrl_bekenstein_violation_breaks_gsl` (super-Bekenstein infalling entropy $\delta S_{\mathrm{out}} = 100 > 20 = \Delta S_{\mathrm{BH}}$ yields $\Delta S_{\mathrm{tot}} = -80 < 0$)
  5. `neg_ctrl_pre_page_diary_unrecoverable` (pre-Page $n=20, d=2, k=4, c=2$ gives $I(D : R \cup C) = 0 < 4 = 2d$)
  6. `neg_ctrl_super_extremal_kerr_no_horizon` (super-extremal spin $a=5 > M=4$ gives $M^2 - a^2 = -9 < 0$, naked singularity)

- **Key Proved Universal Theorems:**
  1. **Exact Hawking Area Theorem & 29.29% GW Radiation Ceiling (`hawking_area_merger_and_gw_ceiling`):** Proves $(M_1+M_2)^2 - (M_1^2+M_2^2) = 2M_1M_2 > 0$, $2(M_1^2+M_2^2) = (M_1+M_2)^2 + (M_1-M_2)^2$, and $M_f^2 \ge M_1^2+M_2^2 \implies 2M_f^2 \ge (M_1+M_2)^2$ ($\eta_{\mathrm{GW}} \le 1 - 1/\sqrt{2}$).
  2. **Exact Kerr Christodoulou–Ruffini Mass Formula, Penrose Ceiling, Smarr Formula & Third Law (`kerr_christodoulou_ruffini_and_penrose_ceiling`, `kerr_finite_second_law_requires_spin_extraction`, `kerr_smarr_formula_and_third_law`, `kerr_higher_spin_reduces_area`):** Proves $4I(M^2 - I) = J^2$, $2I \ge M^2$ ($\eta_{\mathrm{Penrose}} \le 1 - 1/\sqrt{2}$), exact finite-difference Kerr Second Law forcing spin extraction $J'^2 < J^2$ whenever energy is extracted, exact Smarr identity $2(2I-M^2)(2I) + 2J^2 = 4M^2 I$, Third-Law equivalence $s > 0 \iff a^2 < M^2$, and area monotonicity in spin.
  3. **Exact Generalized Second Law (`gsl_bekenstein_absorption_strict_positivity`, `gsl_hawking_radiation_clausius_positivity`):** Proves strict GSL positivity $\Delta S_{\mathrm{BH}} - \delta S_{\mathrm{out}} > 0$ under the Bekenstein universal bound $\delta S_{\mathrm{out}} \le 2\pi R \delta E$ ($R \le 2M$) and strict Clausius-GSL positivity for Hawking thermal emission into colder baths ($\beta_{\mathrm{rad}} \ge \beta_H$).
  4. **Exact Unitary Page Curve, Strong Subadditivity, QES Island Transition & Hayden–Preskill Recovery (`page_curve_unitarity_symmetry_and_peak`, `page_curve_subadditive_ssa_and_concave`, `page_curve_pre_page_diary_hiding`, `page_curve_qes_island_and_hayden_preskill`):** Proves $S_{\mathrm{Page}}(n,0)=S_{\mathrm{Page}}(n,n)=0$, mirror symmetry, unique Page-time peak at $k=n/2$, subadditivity, Strong Subadditivity (SSA), discrete concavity with Page-time kink $\Delta^2 S = -2$, odd-$n$ Page plateau, QES Island saddle dominance ($2k > n$), pre-Page diary hiding $I(D : R \cup C) = 0$, and post-Page Hayden–Preskill maximal recovery $I(D : R \cup C) = 2d$.
  5. **Exact Hawking Thermal Runaway & $M^3$ Lifetime Scaling (`hawking_evaporation_runaway_and_m3_lifetime`):** Proves negative heat capacity luminosity runaway ($M_2^2 < M_1^2$), finite $M^3$ evaporation law $M(t)^3 = M_0^3 - 3\alpha t$, and exact $8\times$ lifetime scaling under mass doubling.

---

## 3. Pure-`OM-2`, `omega-inspector`, & 3-Node Capsule Parity Evidence
- `omega-inspector scan src/omsci_phys_bh_info_witness.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, witt_xor_guard=0, 0 hazards`)
- `omega-inspector scan src/omsci_phys_bh_info_sm121_tiles.om --strict --json`: `rc=0 CLEAN` (`max_regs=12, reg_over=0, witt_xor_guard=0, 0 hazards`)
- `omega-inspector verify-capsule experiments/physics_1pflop_bh_info/phys_bh_info_capsule.omp`: `rc=0 PASS` (`omh08_x0=0x718821fcc275ad89`, `root_digest=0x49c7320e90e7eebb`)
- 1-bit tamper negative controls (byte 20 and byte 600): `rc=61 PASS`
- 3-node bit-exact `.omp` SHA-256 parity (MacBook `a64macos` == Spark `aarch64` static ELF == Pi 5 `hub` `aarch64` static ELF): `01364d5e0b2551f2d8ec5b0a7ddb11b5e1e09bd91c38952c288ddbefc134108b` (`PASS`).
