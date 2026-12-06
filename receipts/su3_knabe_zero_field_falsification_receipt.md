---
title: "Verification Receipt — Certified Zero-MC Refutation of SU(3) Zero-Field Extremality and Exact Unrestricted and Physical 5-Staple Knabe-Gibbs Pair Thresholds (su3_knabe_zero_field_falsification)"
paper_stem: "su3_knabe_zero_field_falsification"
compute_scope: "CPU_ONLY"
lean_version: "4.36.0 (Spark Grace ARM64) == 4.32.2 (MacBook Apple Silicon), standalone zero-Mathlib"
sorry_count: 0
native_decide_count: 0
axioms: [propext]
classical_choice_count: 0
broken_model_controls: ["neg_ctrl_01_neg_identity_not_in_su3", "neg_ctrl_02_u1_unique_min_no_double_well", "neg_ctrl_03_u1_su2_zero_cubic_moment_zero_slope", "neg_ctrl_04_zero_field_not_local_max", "neg_ctrl_05_pr1_09289_refuted_by_phys_staples", "neg_ctrl_06_pr1_0750_refuted_by_phys_cold_staple", "neg_ctrl_07_unrestricted_00742_exceeds_knabe", "neg_ctrl_08_unphysical_6staple_exceeds_norm_cap", "neg_ctrl_09_wrong_sign_im_corr_negative", "neg_ctrl_10_signed_interval_spanning_zero_collapses", "neg_ctrl_11_unbounded_denominator_breaks_quotient", "neg_ctrl_12_cold_staple_drops_below_u3_at_beta2"]
---

# Verification Receipt — Certified Zero-MC Refutation of $SU(3)$ Zero-Field Extremality & Exact Knabe–Gibbs Pair Thresholds (`su3_knabe_zero_field_falsification`)

## 1. Executive Summary (`CPU_ONLY`, Zero Monte Carlo in Certified Enclosure)

I prove unconditionally that the $SU(3)$ Zero-Field Extremality Conjecture for the two-link Wilson conditional law
$$\mu_{\beta; S_1, S_2}(dU_1, dU_2) \propto \exp\!\Bigl(\tfrac{\beta}{3}\operatorname{Re}\operatorname{Tr}(U_1 U_2) + \operatorname{Re}\operatorname{Tr}(U_1 S_1) + \operatorname{Re}\operatorname{Tr}(U_2 S_2)\Bigr)\,dU_1\,dU_2$$
is **false for every $\beta > 0$**, both for unrestricted boundary fields $S_1, S_2 \in M_3(\mathbb{C})$ and for genuine 4D Wilson lattice-realizable 5-staple sums $S_i = \frac{\beta}{3}\sum_{a=1}^{5} W_{i,a}$ ($W_{i,a} \in SU(3)$). Because $-I_3 \notin SU(3)$ ($\det(-I_3) = -1 \neq 1$) and $\int_{SU(3)} (\operatorname{Tr} U)^3\,dU = 1 \neq 0$, zero boundary field is a strict **V-shaped local minimum** along the scalar axis ($\partial_\varepsilon \operatorname{Corr}(I_1, -I_2)|_0 = -\tfrac{1}{2}u_3(1-u_3) < 0$, $\partial_\varepsilon \operatorname{Corr}(R_1, R_2)|_0 = +\tfrac{1}{2}u_3(1-u_3) > 0$), and the isolated $\mathbb{Z}_2$ center double-well $\{\omega I_3, \omega^2 I_3\}$ saturates the unrestricted supremum at $\tanh(3\beta/4)$, collapsing the unrestricted Knabe pair threshold $18\rho < 1$ to $\beta^* = \tfrac{4}{3}\operatorname{artanh}(1/18) \in (0.0741, 0.0742)$ ($12.53\times$ below the proposed $0.9289$). Using 100% zero-Monte-Carlo outward-rounded interval arithmetic (`src/su3_knabe_pair_certified.om`, bit-identical across MacBook Apple Silicon and DGX Spark Grace ARM64), I certify that the genuine physical 5-staple cold boundary $S_1 = S_2 = +4.5(\beta/3)I_3$ already breaks the Knabe pair inequality $18\rho < 1$ at $\beta = 0.7100$ ($\rho \in [0.055629983, 0.055629989]$, $18\rho_{\mathrm{low}} = 1.001340 > 1$), strictly below the proved OS-RP pure-Wilson cluster-expansion record $\beta_{\mathrm{FP}} = 0.8345$ ([Zenodo 24896372](https://zenodo.org/records/24896372)). These zero-MC interval results independently agree to sub-1% with the companion non-abelian sweep `su3_gb10_v6_knabe_gibbs_counterexample`.

## 2. Verified Artifacts & Commit Provenance

- **Source Commit (`swarm-beta6-witness-encl-1404c443`):** `8aef0d7ce547b5253fa783c5802e47870a140763`
- **Replay Command:** `sh scripts/replay_su3_knabe_falsification.sh --spark` (`SU3_KNABE_FALSIFICATION_REPLAY=PASS`)

| File | Lines | SHA-256 | Static / Proof Gate |
|---|---:|---|---|
| `src/su3_knabe_pair_certified.om` | 958 | `ca59ff5e6cc4404ec65a1932e1d92dc9609d1387c3b1eb13f0def275ddc65843` | `omega-inspector scan --strict CLEAN` (`reg_over=0, spill_regs=0, param_over6=0`), 2-node bit-exact `30/30 PASS` |
| `src/su3_knabe_pair_exact_weyl.om` | 823 | `237d8e8bd43c9985c7571f74cfe4f6480c434d7b53d5c68b7be1539be62ed2c8` | `CLEAN` (`max_regs=10, reg_warn=0, spill_regs=0`), 2-node bit-exact `checks_failed=0` |
| `src/su3_knabe_pair_nonscalar_probe.om` | 793 | `1fe9db712925716e600fd8da67fcfcb56a06530170c9a60d448dfdf41510d1bb` | `CLEAN` (`spill_regs=0`), Spark `NONSCALAR_PROBE_STATUS=PASS` |
| `src/su3_knabe_pair_adversarial.om` | 1351 | `15c352975b1922e654656bd142f7c29d437c17bfadab04792873062f39005b44` | `CLEAN` (`spill_regs=0`), Spark `SU3_KNABE_ADVERSARIAL_STATUS=PASS` |
| `proofs/SU3KnabeZeroFieldFalsificationLaw.lean` | 969 | `28c1ec95f155b626f49fa07b80836740f73ebc89abfb4bef10042b0662985cdd` | Dual-node `24/24 PASS`, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0` warnings |
| `scripts/replay_su3_knabe_falsification.sh` | 224 | `9b3c1fd5c3d9f1e8f4b0841ea422a6a9409868e2858d6ae10b5ac6f087118b69` | `SU3_KNABE_FALSIFICATION_REPLAY=PASS` (`CPU_ONLY`) |

## 3. Certified Zero-MC Interval Table (`src/su3_knabe_pair_certified.om`)

- **2-Node Bit-Exact Stdout SHA-256 (`MacBook a64macos == Spark Grace aarch64`):**
  - `src/su3_knabe_pair_certified.om`: `e8e1ac0c50183200c1dfd5f4d84afea9f20a7bd622394749e027dd60dcf6ca1e` (`SU3_KNABE_CERT_STATUS=PASS checks_passed=30`)
  - `src/su3_knabe_pair_exact_weyl.om`: `bdc86e389baf3457ddd81f1043b068977381dda98c6afa72d6a1d7271332c81f` (`SU3_KNABE_WEYL_STATUS=PASS checks_failed=0`)

| $\beta$ | $u_3(\beta)$ (upper) | Physical 5-Staple Witness | Certified $[\rho_{\mathrm{low}}, \rho_{\mathrm{high}}]$ | $18\rho_{\mathrm{low}}$ | Unrestricted Witness $[\rho_{\mathrm{low}}, \rho_{\mathrm{high}}]$ |
|---:|---:|---|---:|---:|---:|
| `0.4510` | `0.025994912` | `+5.0*(b/3)*I_3` | `[0.033922650, 0.033922652]` | `0.610608` | `-8*I_3`: `[0.116901952, 0.116902003]` (`18*lo=2.104`) |
| `0.7090` | `0.041664186` | `+4.5*(b/3)*I_3` | `[0.055549587, 0.055549593]` | `0.999893` | — |
| **`0.7100`** | `0.041726801` | **`+4.5*(b/3)*I_3`** | **`[0.055629983, 0.055629989]`** | **`1.001340 > 1`** | — |
| `0.7500` | `0.044252658` | `+4.5*(b/3)*I_3` | `[0.058781571, 0.058781579]` | `1.058068 > 1` | `-8*I_3`: `[0.193615140, 0.193615226]` (`18*lo=3.485`) |
| `0.7500` | `0.044252658` | `-sqrt(5)*(b/3)*I_3` | `[0.055855568, 0.055855568]` | `1.005400 > 1` | — |
| `0.9289` | `0.055556851` | `-sqrt(5)*(b/3)*I_3` | `[0.073227318, 0.073227318]` | `1.318092 > 1` | `-8*I_3`: `[0.238622678, 0.238622792]` (`18*lo=4.295`) |
| `1.0000` | `0.060126555` | `-sqrt(5)*(b/3)*I_3` | `[0.080535108, 0.080535108]` | `1.449632 > 1` | `-8*I_3`: `[0.256255928, 0.256256055]` (`18*lo=4.613`) |
| `2.0000` | `0.128627785` | `-sqrt(5)*(b/3)*I_3` | `[0.204089934, 0.204089934]` | `3.673619 > 1` | `-8*I_3`: `[0.481367409, 0.481367698]` (`18*lo=8.665`) |
| `6.0000` | `0.422531740` | `-sqrt(5)*(b/3)*I_3` | `[0.746514910, 0.746514920]` | `13.437268 > 1` | `-6*I_3`: `[0.815226283, 0.815305320]` (`18*lo=14.674`) |

## 4. Dual-Node Standalone Lean 4 Audit (`proofs/SU3KnabeZeroFieldFalsificationLaw.lean`)

- **Spark Lean `4.36.0` (`-j 1`):** `PASS`, `24/24` declarations (`12` positive theorems `thm_01..12` + `12` broken-model negative controls `neg_ctrl_01..12`), elapsed `1.57 s`, Peak RSS `453,452 KB` (`443 MiB <= 1.5 GiB` MacBook guard), `0` errors, `0` warnings.
- **MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`):** `PASS`, `24/24` declarations, `0` errors, `0` warnings.
- **Byte-Identical `#print axioms` SHA-256 (`Spark 4.36.0 == MacBook 4.32.2`):** `9c03274ae3fa0e4925d4d438fafdffe4ee7928eff2a20c0f2304929c1a79071b`.
- **Axiom Breakdown (`24/24`):** `20` declarations depend on `[]` (no axioms), `4` declarations depend strictly on `[propext]`; `sorry_count = 0`, `native_decide_count = 0`, `Classical.choice = 0`, `Quot.sound = 0`.
- **Executed Broken-Model Negative Controls (`broken_model_controls`, `12/12` refuted in dual-node Lean 4):** `neg_ctrl_01_neg_identity_not_in_su3`, `neg_ctrl_02_u1_unique_min_no_double_well`, `neg_ctrl_03_u1_su2_zero_cubic_moment_zero_slope`, `neg_ctrl_04_zero_field_not_local_max`, `neg_ctrl_05_pr1_09289_refuted_by_phys_staples`, `neg_ctrl_06_pr1_0750_refuted_by_phys_cold_staple`, `neg_ctrl_07_unrestricted_00742_exceeds_knabe`, `neg_ctrl_08_unphysical_6staple_exceeds_norm_cap`, `neg_ctrl_09_wrong_sign_im_corr_negative`, `neg_ctrl_10_signed_interval_spanning_zero_collapses`, `neg_ctrl_11_unbounded_denominator_breaks_quotient`, `neg_ctrl_12_cold_staple_drops_below_u3_at_beta2`.

## 5. Honest Scope Boundary & Provenance Disclosure

- **What is proved unconditionally (`CPU_ONLY`, Zero-MC):** Algebraic refutation of $SU(3)$ zero-field extremality for every $\beta > 0$, exact unrestricted threshold $\beta^* \in (0.0741, 0.0742)$, exact 5-staple polynomial realizability of $+4.5 I_3$, $-\sqrt{5} I_3$, and rank-1 $\operatorname{diag}(5,0,0)$, and certified zero-MC enclosures proving $18\rho > 1$ at $\beta = 0.7100 < 0.8345 < 0.9289$.
- **What remains open:** Certifying a uniform *upper* bound $\sup_{S_1, S_2 \in \mathcal{S}_{\mathrm{phys}}(\beta)} \rho(\beta; S_1, S_2) < 1/18$ over all non-abelian $3\times 3$ 5-staple matrices below $\beta = 0.709$ still lacks a formal proof (and any such pair window already lies strictly below the proved OS-RP cluster record $\beta_{\mathrm{FP}} = 0.8345$), and the Clay continuum limit $a \to 0$ remains open.
- **Provenance:** M. Drake Stapleton is the sole human author; AI tooling inside Omega Principia assisted with pure-`OM-2` code generation, Lean 4 formalization, and verification scripts.
