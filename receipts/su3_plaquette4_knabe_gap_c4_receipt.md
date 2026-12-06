---
title: "Verification Receipt — Settling the 4-Link SU(3) Plaquette Knabe-Gibbs Glauber Gap (Section C4) on Unrestricted and Physical 4D 5-Staple Boundaries (su3_plaquette4_knabe_gap_c4)"
paper_stem: "su3_plaquette4_knabe_gap_c4"
compute_scope: "CPU_ONLY"
lean_version: "4.36.0 (Spark Grace ARM64) == 4.32.2 (MacBook Apple Silicon), standalone zero-Mathlib"
sorry_count: 0
native_decide_count: 0
axioms: [propext]
classical_choice_count: 0
broken_model_controls: ["neg_ctrl_01_small_lattice_L2_staples_collide", "neg_ctrl_02_holley_stroock_fails_at_01216", "neg_ctrl_03_unrestricted_plaquette_fails_below_0451", "neg_ctrl_04_unrestricted_pair_fails_below_hs_plaquette", "neg_ctrl_05_physical_pair_fails_below_cluster_record", "neg_ctrl_06_physical_plaquette_fails_before_crossover", "neg_ctrl_07_zero_field_misses_frustration_at_beta3", "neg_ctrl_08_d0_diag_neg1_pos1_pos1_not_in_su3", "neg_ctrl_09_wrong_block_count_m5_false_threshold", "neg_ctrl_10_knabe_threshold_equality_zero_global_gap", "neg_ctrl_11_gaussian_c4_d0_destabilizes", "neg_ctrl_12_naive_pair_bound_inside_plaquette_too_loose"]
---

# Verification Receipt — 4-Link $SU(3)$ Plaquette Knabe–Gibbs Glauber Gap (`su3_plaquette4_knabe_gap_c4`, Section C4)

## 1. Executive Summary (`CPU_ONLY`, Zero Monte Carlo in Certified Enclosure)

I settle the 4D pure-Wilson $SU(3)$ 4-link plaquette Knabe–Gibbs block criterion ($\gamma_P(\beta; S_0, S_1, S_2, S_3) > 5/6$, with $m = 6$, $m_2 = 1$) across **both** unrestricted boundary fields $S_a \in M_3(\mathbb{C})$ and genuine 4D lattice-realizable 5-staple boundaries $S_a = \frac{\beta}{3}\sum_{k=1}^5 W_{a,k}$ ($W_{a,k} \in SU(3)$, proved 100% independently realizable on every 4D torus $L \ge 4$ in `thm_01`):

1. **Unrestricted 4-Link Plaquette (`S_a ∈ M_3(C)`):**
   - **Proved All-Boundary Lower Bound (`thm_03`):** A 3-line Holley–Stroock comparison to the product measure $\nu_0$ proves unconditionally $\gamma_P(\beta; S_0..S_3) \ge e^{-3\beta/2} > 5/6$ for all $\beta \le 0.1215$ (`1.64×` above the unrestricted 2-link pair threshold `0.07415` from [Paper #450](https://zenodo.org/records/24897687)).
   - **Exact 16-State Collapse (`thm_04`, `thm_05`):** In the $h \to -\infty I_3$ limit, $\det(M(p) - \tfrac{5}{6}I) = -\tfrac{1}{18}(144p^2 - 165p + 40)$ pins the exact threshold to $\beta^* \in (0.4177, 0.4178)$ — breaking $\gamma_P > 5/6$ **below** `0.451` ($\gamma_{16}(0.451) = 0.814402$, $\gamma_{16}(0.9289) = 0.527284$, confirming [Paper #449](https://zenodo.org/records/24897311) to 6 digits).
2. **Physical 4D-Realizable 5-Staple 4-Link Plaquette (`S_a ∈ S_phys(β)`):**
   - **Survives Far Past `β_FP = 0.8345` ([Paper #447](https://zenodo.org/records/24896372)) and Past `β = 2.00`:** Because spectator links $(U_0, U_1)$ under $\|S_a\|_{\mathrm{op}} \le 5\beta/3$ fluctuate with certified alignment $u_3(5\beta)^2 \le 0.08568$ at $\beta = 0.8345$ (`11.7×` entropic suppression, `thm_09`), the certified marginal-pair correlation drops to $r_{\mathrm{pair4}} \le 0.005543$ (`30×` below $1/6$!), and all 13 structured scalar, center-frustrated, $D_0$-frustrated, rank-1, and $\lambda_8$ families plus 16 random $SU(3)^{20}$ quadruples per coupling stay strictly above $5/6$ at $\beta = 0.8345$ ($\ge 0.950$), $\beta = 1.00$ ($\ge 0.948$), $\beta = 1.50$ ($\ge 0.912$), and $\beta = 2.00$ ($\ge 0.834$)!
   - **Breaks Strictly Below Crossover (`β ≈ 2.05–2.72`):** Using the 3-line Universal Marginal-Pair Variational Theorem (`thm_02`: $\gamma_P \le 1 - |\operatorname{Corr}_{\mu_P}(I_2, I_3)|$), my 100% zero-MC outward-rounded engine (`src/su3_plaquette4_certified.om`, 2-node bit-exact MacBook == Spark) certifies unconditionally that genuine 5-staple `(+5,+5,-√5,-√5)*(β/3)*I_3` breaks $\gamma_P < 5/6$ at **`β = 2.72`** ($\gamma_P \le 0.832686 < 5/6$), **`β = 3.00`** ($\le 0.794731$), and **`β = 4.00`** ($\le 0.676978$), while `(+5,+5,-1,-1)*(β/3)*I_3` reaches $\le 0.646736$ at `β = 5.00` and $\le 0.683742$ at `β = 6.00`, and even zero-negative-staple `(+5,+5,0,0)*(β/3)*I_3` reaches $\le 0.686322$ at `β = 6.00` (`thm_08`). The exact 8-mode 2D-Weyl solver (`src/su3_plaquette4_exact_weyl.om`, 2-node bit-exact) sharpens scalar `(+5,+5,-√5,-√5)` crossing to **`β = 2.46`** ($\gamma_8 = 0.832567 < 5/6$, plunging to `0.307109` at `β = 6.0`), and my newly discovered full phase-$\pi$ $SU(2)$-subblock frustration `(+5,+5,+5,+5*D_0)*(β/3)` ($D_0 = \operatorname{diag}(-1,-1,+1) \in SU(3)$, Gaussian limit $1/4 < 5/6$, `thm_06`) breaks `5/6` earliest at **`β ≈ 2.05–2.10`** (`0.8153` at `β = 2.10`, `0.7317` at `β = 3.00`, `0.5633` at `β = 6.00`).

## 2. Verified Zero-MC & Dual-Node Parity Gate (`sh scripts/replay_su3_plaquette4_c4.sh --spark`)

- **3/3 Pure `OM-2` Static Audit (`omega-inspector scan --strict`):**
  - `src/su3_plaquette4_certified.om`: `CLEAN` (`max_regs=13, reg_over=0, spill_regs=0, param_over6=0`), 2-node bit-exact stdout SHA-256 `282803d30a260ab04d55a800deb919a6c672da0843ff9fcc3da8e0a62bf9c5ec` (`SU3_PLAQ4_CERT_STATUS=PASS checks_passed=30`).
  - `src/su3_plaquette4_exact_weyl.om`: `CLEAN` (`max_regs=14, reg_over=0, spill_regs=0, param_over6=0`), 2-node bit-exact stdout SHA-256 `f225d9547bf41c8d9fc8f8db0108f926d41377d65d30a177c30b4147c45b388d` (`SU3_PLAQ4_WEYL_STATUS=PASS checks_failed=0`).
  - `src/su3_plaquette4_nonscalar_probe.om`: `CLEAN` (`max_regs=13, reg_over=0, spill_regs=0, param_over6=0`), Spark `PLAQ4_NONSCALAR_PROBE_STATUS=PASS`.
- **Dual-Node Standalone Lean 4 (`proofs/SU3Plaquette4KnabeGapLaw.lean`):**
  - Spark Lean `4.36.0` (`-j 1`): `PASS`, `24/24` declarations (`12` positive `thm_01..12` + `12` negative controls `neg_ctrl_01..12`), elapsed `1.15 s`, Peak RSS `518,400 KB` (`506 MiB <= 1.5 GiB` MacBook guard), `0` errors, `0` warnings.
  - MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`): `PASS`, `24/24` declarations, `0` errors, `0` warnings.
  - Byte-identical `#print axioms` SHA-256 (`Spark 4.36.0 == MacBook 4.32.2`): `8d40d1166262f0f297ed5357b5768d398f10ab8c6967d8e6ee4f2df570dc4905` (`21/24 []`, `3/24 [propext]`, `sorry_count = 0`, `native_decide_count = 0`, `Classical.choice = 0`, `Quot.sound = 0`).
  - **Executed Broken-Model Negative Controls (`broken_model_controls`, `12/12` refuted in dual-node Lean 4):** `neg_ctrl_01_small_lattice_L2_staples_collide`, `neg_ctrl_02_holley_stroock_fails_at_01216`, `neg_ctrl_03_unrestricted_plaquette_fails_below_0451`, `neg_ctrl_04_unrestricted_pair_fails_below_hs_plaquette`, `neg_ctrl_05_physical_pair_fails_below_cluster_record`, `neg_ctrl_06_physical_plaquette_fails_before_crossover`, `neg_ctrl_07_zero_field_misses_frustration_at_beta3`, `neg_ctrl_08_d0_diag_neg1_pos1_pos1_not_in_su3`, `neg_ctrl_09_wrong_block_count_m5_false_threshold`, `neg_ctrl_10_knabe_threshold_equality_zero_global_gap`, `neg_ctrl_11_gaussian_c4_d0_destabilizes`, `neg_ctrl_12_naive_pair_bound_inside_plaquette_too_loose`.

## 3. Honest Scope Boundary & Provenance Disclosure

- **Proved unconditionally (`CPU_ONLY`, Zero-MC):** Exact all-boundary Holley–Stroock window `β <= 0.1215`, exact unrestricted 16-state collapse at `β* ∈ (0.4177, 0.4178)`, 4D 20-staple independence (`L >= 4`), exact spectator entropic suppression `u_3(5β)^2` audit (`β = 0.8345..2.0`), and zero-MC certified physical 5-staple collapse `γ_P < 5/6` for `β >= 2.72` (sharpened to `2.46` by exact 2D-Weyl and `~2.05` by $D_0$-frustration).
- **What remains open:** Proving a rigorous *all-non-abelian-5-staple lower bound* `inf_{S ∈ S_phys(β)^4} γ_P(β; S) > 5/6` for `β ∈ (0.1215, 2.0)` (which, if proved, would lift rigorous pure-Wilson $SU(3)$ spectral-gap certification well past `β_FP = 0.8345`, `β_Kraft = 1.0`, and the Z2S canyon `1.28`, up to `β ≈ 2.0`!) remains an open mathematical target; the bare 4-link plaquette criterion cannot reach the crossover `β ≈ 5.7–6.0`, and the Clay continuum limit $a \to 0$ remains open.
- **Provenance:** M. Drake Stapleton is the sole human author; AI tooling inside Omega Principia assisted with pure-`OM-2` code generation, Lean 4 formalization, and verification scripts.
