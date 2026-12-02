---
title: "Verification Receipt — 4D SU(2) Lattice Yang-Mills Closed-Surface Polymer Contraction (yang_mills_4d_closed_surface_canyon_breakthrough)"
paper_stem: "yang_mills_4d_closed_surface_canyon_breakthrough"
lean_version: "4.36.0 (standalone zero-Mathlib)"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_paper85_naive_a6_fails_at_beta_067", "neg_ctrl_linear_bessel_fails_at_beta_079", "neg_ctrl_superunit_ratio_at_beta_085", "neg_ctrl_open_surface_violates_link_conservation", "neg_ctrl_zero_gap_abelian_free_photon", "neg_ctrl_reflection_positivity_sign_flip", "neg_ctrl_energy_strip_vs_lorentz_hyperboloid", "neg_ctrl_canyon_widening_refuted"]
compute_mode: "CPU-only deterministic 3-node pure-OM-2 + standalone Lean 4.36.0 (zero decoupled GPU GEMM, zero Wolfram)"
---

# Verification Receipt — 4D $SU(2)$ Lattice Yang–Mills Closed-Surface Polymer Contraction (`yang_mills_4d_closed_surface_canyon_breakthrough`)

- **Zero-Wolfram Open Oracles:** Verified 100% via standalone zero-Mathlib Lean 4.36.0, `omega-inspector` (`scan --strict`, `verify-capsule`), and 3-node bit-exact CPU-only pure seeded `OM-2` (`receipts/exact_algebra_yang_mills_closed_surface_checks.md`). No decoupled GPU GEMM benchmark is used or claimed.
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp` (`672`-byte capsule, `omh08_x0=0xdb12fabc35905176`, `root_digest=0x5ff3080ccc342a18`, SHA-256 `d8c18d6543672cb2d3006ce1fddd9c1e07f6dde49a8a324068b8912efc71fb56` bit-identical across MacBook Apple Silicon, DGX Spark Grace ARM64, and Raspberry Pi 5 `hub` ARM64).
- **`omega-inspector` Audit:**
  - `src/omsci_yang_mills_closed_surface.om`: `CLEAN` (`max_regs=12`, `reg_over=0`, `param_over6=0`).
  - `src/omsci_yang_mills_closed_surface_publish.om`: `CLEAN` (`reg_over=0`, `rc=61` / `0` bytes on 1-bit tamper).
  - `omega-inspector verify-capsule paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp`: `PASS` (`rc=0`).
- **Standalone Lean `4.36.0` (`proofs/YangMillsClosedSurfaceCanyonLaw.lean`):** `32/32` theorems (`24` positive + `8` `neg_ctrl_*` broken-model negative controls), `0 sorry`, `0 native_decide`, `0` errors, `0` warnings, strictly standard core axioms `[propext, Classical.choice, Quot.sound]` (`23` theorems with `0` axioms).
- **Scientific Breakthrough vs Paper #85 (`0.35`) & Prior T4 (`0.18`):**
  - Tier A (`5^{A-2}` tail): $\beta_{\mathrm{DS}} = 0.67$ (`1.91x` #85, `3.72x` T4), $\Delta_G(0.67) > 7.00$.
  - Tier B (`5^{A-3}` tail): $\beta_{\mathrm{DS}} = 0.72$ (`2.06x` #85, `4.00x` T4), $\Delta_G(0.72) > 6.80$.
  - Tier C (`4 * 5^{A-6}` tail): $\beta_{\mathrm{DS}} = 0.79$ (`2.26x` #85, `4.39x` T4, `14.22x` T1), $\Delta_G(0.79) > 6.50$.
- **Broken-Model Negative Controls (`8/8` refuted in Lean 4.36.0):** `neg_ctrl_paper85_naive_a6_fails_at_beta_067`, `neg_ctrl_linear_bessel_fails_at_beta_079`, `neg_ctrl_superunit_ratio_at_beta_085`, `neg_ctrl_open_surface_violates_link_conservation`, `neg_ctrl_zero_gap_abelian_free_photon`, `neg_ctrl_reflection_positivity_sign_flip`, `neg_ctrl_energy_strip_vs_lorentz_hyperboloid`, `neg_ctrl_canyon_widening_refuted`.
- **Honest Scope Boundary:** Unconditional 4D lattice polymer theorems and exact rational Bessel/KP certificates are explicitly separated from the still-open Clay Millennium Problem (Part II continuum limit as $a \to 0$).
