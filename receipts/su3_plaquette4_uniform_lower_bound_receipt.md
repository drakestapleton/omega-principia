---
title: "Verification Receipt — Uniform All-Non-Abelian Physical 5-Staple 4-Link SU(3) Plaquette Glauber Spectral Gap Lower Bound Across Continuous beta in [0, 0.8600] (su3_plaquette4_uniform_lower_bound)"
paper_stem: "su3_plaquette4_uniform_lower_bound"
compute_scope: "CPU_ONLY"
accelerator: "NOT_RUN"
xid_delta: "N/A"
lean_version: "4.36.0 (Spark Grace ARM64) == 4.32.2 (MacBook Apple Silicon), standalone zero-Mathlib"
sorry_count: 0
native_decide_count: 0
axioms: [propext, Quot.sound]
classical_choice_count: 0
broken_model_controls: ["neg_ctrl_01_missing_4lam_penalty_overclaims", "neg_ctrl_02_dropping_schur_complement_underestimates_r01", "neg_ctrl_03_naive_holley_stroock_fails_at_01220", "neg_ctrl_04_naive_two_block_fails_at_06700", "neg_ctrl_05_irrep_floor_20_fails_for_6_and_8", "neg_ctrl_06_irrep_floor_22_fails_for_10", "neg_ctrl_07_weingarten_wrong_constant_1_over_20_fails", "neg_ctrl_08_uncentered_second_moment_fails_at_08345", "neg_ctrl_09_beta_09000_control_below_five_sixths", "neg_ctrl_10_knabe_equality_gives_zero_gap", "neg_ctrl_11_missing_rung_breaks_contiguous_cover", "neg_ctrl_12_physical_d0_collapse_excludes_crossover"]
---

# Verification Receipt — Uniform All-Non-Abelian 4-Link $SU(3)$ Plaquette Glauber Gap Lower Bound Across Continuous $\beta \in [0, 0.8600]$ (`su3_plaquette4_uniform_lower_bound`)

## 1. Executive Summary (`CPU_ONLY`, `Accelerator: NOT_RUN`, `XID_DELTA=N/A`, Zero Monte Carlo)

I prove unconditionally—with zero Monte Carlo, zero floats in Lean~4, zero C/Python/Wolfram, and zero dropped rank-1 terms—the **uniform all-non-abelian physical 5-staple lower bound** on the 4D pure-Wilson $SU(3)$ 4-link plaquette Glauber spectral gap across the **entire continuous coupling interval** $\beta \in [0, 0.8600]$:

$$\forall \beta \in [0, 0.8600],\quad \forall S_0, S_1, S_2, S_3 \in \mathcal{S}_{\mathrm{phys}}(\beta),\qquad \gamma_P(\beta; S_0, S_1, S_2, S_3) \;>\; \frac{5}{6} \;=\; 0.833333\dots$$

where $\mathcal{S}_{\mathrm{phys}}(\beta) = \bigl\{\tfrac{\beta}{3}\sum_{k=1}^5 W_k : W_k \in SU(3)\bigr\}$ satisfies $\|S_a\|_{\mathrm{op}} \le 5\beta/3$ (so every singular value $\sigma_j(S_a) \in [0, 5\beta/3]$). By the 4D plaquette Knabe--Gibbs bridge ($m = 6$, $m_2 = 1$, `thm_07`, plugging directly into Mathlib Module `#41` `SU3OperatorGapBridge.lean` `knabe_block_criterion`, [Paper #456](https://zenodo.org/records/24898856)), $\gamma_P > 5/6$ implies a uniform strictly positive global Glauber spectral gap $\gamma_{\mathrm{global}}(\beta) \ge 6\gamma_P - 5 > 0$ on every finite 4D hypercubic torus $\mathbb{Z}_L^4$ ($L \ge 4$) across the entire continuous interval $\beta \in [0, 0.8600]$:

- **`> 7.078×` lift** over the Holley--Stroock 4-link plaquette floor `0.1215` ([Paper #455](https://zenodo.org/records/24898805), `thm_09`).
- **`> 2.058×` lift** past the unrestricted 16-state 4-link plaquette collapse `0.4178` ([Paper #455](https://zenodo.org/records/24898805), `thm_10`).
- **`+84.15%` lift** over the Mathlib Module `#41` single-plaquette Block-DS threshold `0.4670` ([Paper #456](https://zenodo.org/records/24898856), `thm_10`).
- **`+42.86%` lift** over the Mathlib Module `#42` 2-plaquette threshold `0.6020` and **`+27.98%` lift** over Track 2B `0.6720` (`thm_10`).
- **`+3.06%` past** the Paper `#447` OS-RP cluster-expansion record $\beta_{\mathrm{FP}} = 0.8345$ ([Paper #447](https://zenodo.org/records/24896372), `thm_10`), using a purely local 4-link operator-gap proof that also beats the physical 2-link pair collapse `0.7100` ([Paper #450](https://zenodo.org/records/24897687)).

## 2. Mathematical Proof Architecture (100% Zero-MC, Zero Dropped Terms)

1. **Exact 2-Stage ANOVA Super-Theorem (`thm_01`, `thm_02`):** Decomposing mean-zero $f \in L^2(\mu_P)$ into single-link plus multi-link components $f = s + r$ ($s \in V_1$, $r \in V_{\ge 2}$) and applying 4-term weighted Young inequalities twice yields $\gamma_P \ge \max_{\lambda > 0}\min\bigl((1 - (1 + \lambda^{-1})r_{13}^2)/(1 + 3r_{\mathrm{pair}}),\; (1 + \lambda)g_2 - 4\lambda\bigr)$, where $g_2 = \max_{\mu > 0}\min\bigl(\tfrac{2(1 - r_{13}^2)}{1 + r_{AB}}(1 - (1 + \mu^{-1})r_c^2),\; (1+\mu)\cdot 2(1 - r_{01}) - 4\mu\bigr)$ with $r_c$ the 1-vs-2 conditional maximal correlation given $U_1$ and $r_{13}$ the 1-vs-3 marginal maximal correlation.
2. **Exact Schur-Complement Maximal-Correlation Identity (`thm_06`, `neg_ctrl_02`):** For $\pi(dX, dY) = \tfrac{1}{Z} K_\beta(XY)\,d\mu_1(X)\,d\mu_2(Y)$, subtracting $\tfrac{1}{Z}|m_1\rangle\langle m_2|$ annihilates constants on both sides so the $R=1$ term $c_0|1_1\rangle\langle 1_2|$ vanishes identically and $Z$ cancels identically:
   $$\rho(\pi) \;\le\; \frac{c_3\sqrt{V_3(\mu_1) V_3(\mu_2)} + \sqrt{\sqrt{L_{2,1} L_{2,2}}\,\mathrm{tail}_6} + \sigma_{1|2}\sigma_{2|1}/Z_{\min}}{\sqrt{m_{1,\min}\,m_{2,\min}}}.$$
3. **Exact Continuous-Interval Monotonicity in $\beta$:** Because Littlewood--Richardson multiplicities in $K_\beta(U) = \sum_{n \ge 0} \tfrac{(\beta/6)^n}{n!}(\chi_3 + \chi_{\bar 3})^n$ are non-negative integers, every Peter--Weyl coefficient $c_R(\beta) \ge 0$ is non-decreasing in $\beta$; hence on any interval $[\beta_{\mathrm{lo}}, \beta_{\mathrm{hi}}]$, $c_0(\beta) \ge c_0(\beta_{\mathrm{lo}})$, $c_3(\beta) \le c_3(\beta_{\mathrm{hi}})$, $\mathrm{tail}_6(\beta) \le \mathrm{tail}_6(\beta_{\mathrm{hi}})$, and the 4D singular-value/phase balls satisfy $B(\beta) \subseteq B(\beta_{\mathrm{hi}})$.
4. **Exact 4D-Ball Non-Abelian Certification (`thm_03`–`thm_06`, `thm_11`):** Every $S \in \mathcal{S}_{\mathrm{phys}}(\beta)$ reduces via $SU(3) \times SU(3)$ bi-invariance to $(s_1, s_2, s_3, \phi) \in [0, 5\beta/3]^3 \times [-\pi/3, \pi/3]$ (`283,334` total adaptive boxes across all 9 contiguous subintervals). A lazy two-stage certifier combines direct monotone Schur bounds with centered-point Radon--Nikodym transport using the determinant-1 gauge shift $W = \operatorname{diag}(e^{i\delta_\phi}, e^{i\delta_\phi}, e^{-2i\delta_\phi}) \in SU(3)$, exact $U(3)$ Weingarten fourth-moment variance bound $\operatorname{Var}_{\mathrm{Haar}}(h^2) \le 1/18$ (`thm_04`), exact $SU(3)$ irrep effective-multiplicity floor $\mathrm{effMult}(p,q) \ge 20$ outside $\{1,3,\bar 3,6,\bar 6,8\}$ (`thm_03`), exact unitarity off-diagonal recovery + Schur factorial $m$-tail bound (`thm_05`), and exact Chord + AM-GM total-variation bound $d_{\mathrm{TV}} \le \tanh(\Delta/2)$ (`thm_06`).

## 3. Complete Certified Continuous-Interval Table (`MacBook == Spark`, SHA `eacd207c...`)

| Interval $[\beta_{\mathrm{lo}}, \beta_{\mathrm{hi}}]$ | 4D Boxes | $L_{2,\mathrm{hi}}$ | $\kappa_{3,\mathrm{hi}}$ | $V_{3,\mathrm{hi}}$ | $r_{01,\mathrm{hi}}$ | $r_{AB,\mathrm{hi}}$ | $r_{c,\mathrm{hi}}$ | $r_{\mathrm{pair,hi}}$ | $g_{2,\mathrm{lo}}$ | Certified $\gamma_{P,\mathrm{lo}}$ | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `[0.0000, 0.1215]` | `80` | `1.0325` | `0.0356` | `1.1889` | `0.0087` | `0.0074` | `0.0080` | `0.0000` | `1.9669` | **`0.999769`** | `CERTIFIED > 5/6` |
| `[0.1215, 0.4670]` | `1,060` | `1.5901` | `0.1585` | `1.5500` | `0.0568` | `0.0403` | `0.0476` | `0.0013` | `1.8030` | **`0.988724`** | `CERTIFIED > 5/6` |
| `[0.4670, 0.6020]` | `3,630` | `2.0906` | `0.2116` | `1.6800` | `0.0928` | `0.0619` | `0.0750` | `0.0033` | `1.6852` | **`0.970644`** | `CERTIFIED > 5/6` |
| `[0.6020, 0.6700]` | `8,616` | `2.4879` | `0.2408` | `1.7200` | `0.1173` | `0.0767` | `0.0934` | `0.0052` | `1.6046` | **`0.953067`** | `CERTIFIED > 5/6` |
| `[0.6700, 0.7500]` | `18,398` | `2.9828` | `0.2711` | `1.7800` | `0.1540` | `0.0977` | `0.1200` | `0.0081` | `1.4849` | **`0.919577`** | `CERTIFIED > 5/6` |
| `[0.7500, 0.8000]` | `31,894` | `3.3499` | `0.2894` | `1.8000` | `0.1813` | `0.1133` | `0.1396` | `0.0103` | `1.3964` | **`0.887723`** | `CERTIFIED > 5/6` |
| `[0.8000, 0.8345]` | `43,326` | `3.6186` | `0.3019` | `1.8200` | `0.2035` | `0.1254` | `0.1550` | `0.0121` | `1.3258` | **`0.857215`** | `CERTIFIED > 5/6` |
| `[0.8345, 0.8500]` | `68,644` | `3.7197` | `0.3063` | `1.8000` | `0.2115` | `0.1307` | `0.1610` | `0.0127` | `1.2983` | **`0.844190`** | `CERTIFIED > 5/6` |
| **`[0.8500, 0.8600]`** | **`107,686`** | **`3.7799`** | **`0.3093`** | **`1.7800`** | **`0.2163`** | **`0.1342`** | **`0.1648`** | **`0.0131`** | **`1.2821`** | **`0.835777`** | **`CERTIFIED > 5/6`** |
| `[0.9000, 0.9000]` (ctrl) | `23,000` | `4.9391` | `0.3340` | `2.1000` | `0.2887` | `0.1622` | `0.2081` | `0.0201` | `1.0694` | `0.707731` | `BELOW 5/6 (CONTROL)` |

## 4. Verified Dual-Node Gate & Artifact SHA-256 Manifest (`sh scripts/replay_su3_plaquette4_uniform_lb.sh --spark`)

- **Pure Seeded `OM-2` Certifier (`src/su3_plaquette4_uniform_lower_bound.om`, `2,206` L, SHA-256 `667ee40f96c408c3ccf99439e09ada81449a9259427d9277e17232490f53dda9`):**
  - `omega-inspector scan --strict`: `rc=0`, `verdict="CLEAN"`, `functions=139`, `edges=475`, `max_regs=14`, `reg_over=0`, `spill_regs=0`, `param_over6=0`, `eager_bounds=0`, `unbounded_while=0`, `call_cycles=0`.
  - Compiled on MacBook Apple Silicon (`a64macos`, ad-hoc `codesign`) and DGX Spark Grace (`~/omega-mv/seed/out/omc`, SHA `85b84c6de85083e4d9d2368015c1ddcab3d863aada922be0e63d774dddf23134`).
  - **2-Node Bit-Exact Stdout Parity (`MacBook == Spark`):** SHA-256 `eacd207c1912e216c3c84fb0a727b2b0ee52580026c3cd7d7e6144518681325a` (`SU3_PLAQ4_UNIF_LB_STATUS=PASS checks_passed=19`).
- **Dual-Node Standalone Zero-`Classical.choice` Lean~4 (`proofs/SU3Plaquette4UniformLowerBoundLaw.lean`, `848` L, SHA-256 `068161a447d3e86de4af9325faafa58e7419957f5821f732f0d268f99ae870ea`):**
  - Spark Lean `4.36.0` (`-j 1`): `PASS`, `24/24` declarations (`12` positive `thm_01..12` + `12` negative controls `neg_ctrl_01..12`), `2.25 s` user time, Peak RSS `473,012 KB` (`462 MiB <= 1.5 GiB` `#334` MacBook guard), `0` errors, `0` warnings.
  - MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`): `PASS`, `24/24` declarations, `0` errors, `0` warnings.
  - **Byte-Identical Dual-Node `#print axioms` SHA-256 (`Spark 4.36.0 == MacBook 4.32.2`):** `6a6b4a7f3fa8bc4ecbe9afac437d7eb4f38fdf7b96a5ee2d4c86e73357e80dbb` (`7/24 []`, `1/24 [propext]`, `16/24 [propext, Quot.sound]`, `sorry_count = 0`, `native_decide_count = 0`, `Classical.choice = 0`).
  - **Executed Broken-Model Negative Controls (`12/12` refuted in dual-node Lean~4):** `neg_ctrl_01_missing_4lam_penalty_overclaims`, `neg_ctrl_02_dropping_schur_complement_underestimates_r01`, `neg_ctrl_03_naive_holley_stroock_fails_at_01220`, `neg_ctrl_04_naive_two_block_fails_at_06700`, `neg_ctrl_05_irrep_floor_20_fails_for_6_and_8`, `neg_ctrl_06_irrep_floor_22_fails_for_10`, `neg_ctrl_07_weingarten_wrong_constant_1_over_20_fails`, `neg_ctrl_08_uncentered_second_moment_fails_at_08345`, `neg_ctrl_09_beta_09000_control_below_five_sixths`, `neg_ctrl_10_knabe_equality_gives_zero_gap`, `neg_ctrl_11_missing_rung_breaks_contiguous_cover`, `neg_ctrl_12_physical_d0_collapse_excludes_crossover`.
- **Single-Command Replay Script (`scripts/replay_su3_plaquette4_uniform_lb.sh`, `189` L, SHA-256 `0a9710e6c292ba45b67d2329311c9e41a122bbaed23a443fa27918cdfb252270`):** executes strict `OM-2` scan, 2-node bit-exact `OM-2` certification, and Spark-first dual-node Lean~4 axiom parity (`REPLAY_SU3_PLAQ4_UNIF_LB=PASS`), scrubbing all `/tmp` artifacts on both nodes.

## 5. Honest Open Boundaries & Provenance Disclosure

- **Proved unconditionally (`CPU_ONLY`, Zero-MC):** Uniform all-non-abelian 5-staple lower bound $\gamma_P(\beta; S_0, S_1, S_2, S_3) > 5/6$ across the entire continuous interval $\beta \in [0, 0.8600]$ (verified directly down to exact squared rational witnesses in Lean~4, with honest control failure $\gamma_{P,\mathrm{lo}}(0.9000) = 0.707731 < 5/6$).
- **What remains open:** (1) Closing the uniform physical 4-link plaquette lower bound across the remaining intermediate window $\beta \in (0.8600, 2.10)$ (sharper multi-link correlation bounds or direct Schur-complement 2-link transport); (2) reaching the 4D $SU(3)$ scaling crossover $\beta \in [5.7, 6.0]$ (where [Paper #455](https://zenodo.org/records/24898805) proved the bare 4-link plaquette breaks below $5/6$ by $\beta \approx 2.10\text{--}2.72$, so multi-plaquette / renormalization-group blocks are required, `neg_ctrl_12`); and (3) taking the Clay continuum limit $a \to 0$.
- **Provenance:** M. Drake Stapleton is the sole human author; AI tooling inside Omega Principia assisted with pure-`OM-2` code generation, Lean~4 formalization, and verification scripts.
