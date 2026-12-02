---
title: "Verification Receipt — 4D SU(3) Lattice Yang-Mills Closed-Surface Polymer Contraction (yang_mills_4d_su3_closed_surface_canyon_breakthrough)"
paper_stem: "yang_mills_4d_su3_closed_surface_canyon_breakthrough"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_su3_paper89_naive_a6_fails_at_248", "neg_ctrl_su3_superunit_ratio_at_beta_300", "neg_ctrl_su3_vs_su2_multiplicity_distinct", "neg_ctrl_su3_open_surface_violates_link_conservation", "neg_ctrl_su3_zero_gap_abelian_free_photon", "neg_ctrl_su3_reflection_positivity_sign_flip", "neg_ctrl_su3_energy_strip_vs_lorentz_hyperboloid", "neg_ctrl_su3_canyon_widening_refuted"]
compute_mode: "CPU-only deterministic 3-node pure-OM-2 + standalone Lean 4.36.0 (zero decoupled GPU GEMM, zero Wolfram)"
---

# Verification Receipt — 4D $SU(3)$ Lattice Yang–Mills Closed-Surface Polymer Contraction (`yang_mills_4d_su3_closed_surface_canyon_breakthrough`)

- **Zero-Wolfram Open Oracles:** Verified 100% via standalone zero-Mathlib Lean 4.36.0, `omega-inspector` (`scan --strict`, `verify-capsule`), and 3-node bit-exact CPU-only pure seeded `OM-2` (`receipts/exact_algebra_yang_mills_su3_closed_surface_checks.md`). No decoupled GPU GEMM benchmark is used or claimed.
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp` (`672`-byte capsule, `omh08_x0=0x28f97fa85e7efcd2`, `root_digest=0xddec8522fe20b75c`, SHA-256 `63b609614fa405d7ccb64a35e1c469370c06578dcb0a757206c0d6a5a2cb76ae` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64).
- **`omega-inspector` Audit:**
  - `src/omsci_yang_mills_su3_closed_surface.om`: `CLEAN` (`max_regs=12`, `reg_over=0`, `param_over6=0`).
  - `src/omsci_yang_mills_su3_closed_surface_publish.om`: `CLEAN` (`reg_over=0`, `rc=61` / `0` bytes on 1-bit tamper).
  - `omega-inspector verify-capsule paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp`: `PASS` (`rc=0`).
- **Standalone Lean `4.36.0` (`proofs/YangMillsSu3ClosedSurfaceLaw.lean`):** `34/34` theorems (`26` positive + `8` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, `0` errors, `0` warnings, strictly standard core axioms `[propext, Classical.choice, Quot.sound]` (`23` theorems with `0` axioms).
- **Scientific Breakthrough vs Paper #89 (`1.20`):**
  - Tier A (`5^{A-2}` tail): $\beta_{\mathrm{DS}}^{SU(3)} = 2.48$ (`2.06x` #89), $\sigma_{SU(3)} > 1.77$, $\Delta_{SU(3)} > 7.08$.
  - Tier B (`5^{A-3}` tail): $\beta_{\mathrm{DS}}^{SU(3)} = 2.62$ (`2.18x` #89), $\sigma_{SU(3)} \ge 1.72$, $\Delta_{SU(3)} \ge 6.88$.
  - Tier C (`4 * 5^{A-6}` tail): $\beta_{\mathrm{DS}}^{SU(3)} = 2.80$ (`2.33x` #89), $\sigma_{SU(3)} > 1.65$, $\Delta_{SU(3)} > 6.60$.
- **Broken-Model Negative Controls (`8/8` refuted in Lean 4.36.0):** `neg_ctrl_su3_paper89_naive_a6_fails_at_248`, `neg_ctrl_su3_superunit_ratio_at_beta_300`, `neg_ctrl_su3_vs_su2_multiplicity_distinct`, `neg_ctrl_su3_open_surface_violates_link_conservation`, `neg_ctrl_su3_zero_gap_abelian_free_photon`, `neg_ctrl_su3_reflection_positivity_sign_flip`, `neg_ctrl_su3_energy_strip_vs_lorentz_hyperboloid`, `neg_ctrl_su3_canyon_widening_refuted`.
- **Honest Scope Boundary:** Unconditional 4D $SU(3)$ lattice polymer theorems and exact rational Bars–Green/KP certificates are explicitly separated from the still-open Clay Millennium Problem (Part II continuum limit as $a \to 0$).
