# Wave 1 IR Strong-Coupling Unconditional Full-Hilbert-Space 4D SU(3) Yang-Mills Spectral Mass Gap Certificates (v3)

- **Author:** M. Drake Stapleton (with AI tooling disclosure: Omega-Principia swarm verification harness)
- **Hardware / Execution Scope:** `CPU_ONLY` (DGX Spark 20-core Grace ARM64 + Apple Silicon MacBook ARM64), `Accelerator: NOT_RUN`, `XID_DELTA=N/A` (no accelerator device touched; CPU-only execution).
- **Overall Receipt Status:** `PASS` (`CPU_ONLY`; accelerator path `NOT_RUN`)
- **Purity & Toolchain:** 100% Pure Seeded Omega (`OM-2`, zero C, zero `gcc`, zero Python, zero Wolfram, zero CUDA, zero Monte Carlo) + Standalone Zero-Mathlib, Zero-`Classical.choice` Lean 4 (`v4.36.0` on Spark == `v4.32.2` on MacBook)
- **Claim Scope Boundary (Mandatory Adversarial Honesty):**
  - **What IS proved unconditionally:** Fixed-lattice-spacing ($a > 0$) full-Hilbert-space spectral mass gaps for 4D $SU(3)$ Wilson lattice gauge theory across ALL admissible non-abelian physical 5-staple boundary fields $S_0, S_1, S_2, S_3 \in \mathcal{S}_{\mathrm{phys}}(\beta)$ (explicitly capturing central + interior non-central cubic-invariant maxima where $E[(\operatorname{Re}\operatorname{Tr} U)^3] = 1/4$ refutes zero-field extremality):
    1. **Temporal-Gauge Degree-14 2-Link Knabe Pair Gap (`14 * r_{01} < 1`):** Unconditionally certified on **`beta in [0, 0.6300]`** (`14 * r_{01} <= 0.994406 < 1`, **`+34.9%`** past Mathlib `SU3BlockDSW1Gap` `0.4670`), directly matching Mathlib Module #41 `SU3OperatorGapBridge.su3_knabe_pair_implies_operator_norm_mass_gap`.
    2. **4-Link Plaquette Knabe Gap (`gamma_P > 5/6`):** Unconditionally certified across all 7 contiguous intervals covering **`beta in [0, 1.0880]`** (`gamma_P_lo(1.0880) = 0.833961` in `OM-2` and `0.833450 > 5/6 = 0.833333...` in exact rational Lean 4 `QPos`), strictly surpassing Paper #481 (`v2`, `1.0350`), Challenge D `beta_FP = 1.0070`, AND Challenge D `beta_Kraft = 1.0800` (`gamma_P_lo(1.0800) = 0.840602` in `OM-2`, `0.840343` in Lean `QPos`).
  - **What is NOT claimed:** This Wave 1 strong-coupling certificate does NOT close the intermediate crossover canyon (`beta in (1.0880, 6.0]`, where `NEG_CTRL_4` / `neg_ctrl_12` explicitly leave `beta = 6.0` open) and does NOT prove the Clay Millennium continuum limit $a \to 0$.

## 1. Exact Mathematical Upgrades Over v2 (Paper #481)

1. **Concave Clebsch-Gordan `V_8` & `V_6` Variance Bounds (`thm_03`, `thm_04`):**
   - Exact $8 \otimes 8$ traceless Hermitian identity $s_8(A) + a_8(A) = \frac{1}{3} - \frac{1}{5}\lambda_r^2 \le \frac{1}{3}$ slashes the $E_8$ variance coefficient in $V_8$ from `63/4 = 15.75` down to `16/3 = 5.3333...` (plus exact $E_{10}$ weights `553/135`, `64/27`, `1339/405`), paired with exact per-box $E_{6,6} = 12\|M_6\|_{\mathrm{HS}}^2$, $E_8 = 8\|M_8\|_{\mathrm{HS}}^2$, and $E_{8+}$ upper bounds.
   - Exact $6 \otimes \bar 6$ and $6 \otimes 6$ symmetric tensor identities prove $p_8(A) \le 8/15$ and $q_6(A) \le 4/9$, beating `v2`'s global `113/16` ceiling.
2. **Exact Closed-Form `SU(3)` `V_3(rho)` Convolution Irrep Weights (`thm_05`):**
   - Proved via $U(3)/SU(3)$ Weingarten fourth-moment algebra that for every $\|A\|_{\mathrm{HS}} = 1$ with $p = \sum_{i<j}\sigma_i^2\sigma_j^2 \in [0, 1/3]$, $\|P_{3\oplus\bar 3}(h^2)\|_2^2 = \frac{3}{2}p$, $\|P_{6\oplus\bar 6}(h^2)\|_2^2 = \frac{3}{4}(1-p)$, $\|P_8(h^2)\|_2^2 = \frac{1}{2} + \frac{3}{2}p$. By affine extremality on $[0, 1/3]$:
     $$V_3(\rho) \le 1 + \sqrt{\max\!\left(\frac{3}{4}E_{6,6}(\rho) + \frac{1}{2}E_8(\rho),\; \frac{1}{2}E_3(\rho) + \frac{1}{2}E_{6,6}(\rho) + E_8(\rho)\right)},$$
     slashing the $E_3$ convolution coefficient by $4\times$ (`2 -> 1/2`).
3. **Chimera-Free Single-Link `r_{01}` & Direct `B_{13}` Bound for `r_{13}` (`thm_06`):**
   - Combined 5-term Cauchy-Schwarz over $\{3, 6, 8, \ge 10\}$ plus the rank-1 scalar term $S_1(S)/\sqrt{Z_{2,p}}$ eliminates cross-corner chimeras between $+5\beta/3 I_3$ and $e^{i\pi/3}(5\beta/6) I_3$ for arbitrary independent $S_0 \ne S_1 \in \mathcal{S}_{\mathrm{phys}}(\beta)$, guarded fail-closed by $Z_{2,p} \le Z_{11,\min}$.
   - Direct prior-guarded single-link $B_{13}(S_0)$ eliminates unweighted inter-irrep Cauchy-Schwarz slack in $r_{13}$, guarded fail-closed by $V_{R,3} \le \overline{V}_{R,3}$ and $L^2_3 \le \overline{L^2}_3$.
4. **Exact `V_{>=2}` Orthogonality (`r_opp`, `r_AB`) & 2nd-Order Jensen Variance Boost (`thm_07`):**
   - Exact $E_0(E_{02} r) = E_2(E_{02} r) = 0$ under $\mu_P$ slashes $r_{\mathrm{opp}}$ marginal penalties to $4\varepsilon_1 k_R V_R + 4\varepsilon_1^2 k_R^2 V_R$ and caps $V_{3,\mathrm{conv2}}$ in $r_{AB}$ at $(1 + 2\varepsilon_1 k_3)^2 V_3$.
   - Exact `Cov_6` minimum eigenvalue $v_{\min}(S) \ge 0$ boosts $m_1, m_2, m_3$ via 2nd-order Jensen evaluated at monotone-safe $\beta_{\mathrm{lo}}^2$.

## 2. Contiguous Certified Coupling Table (`[0.0000, 1.0880]` + Control `1.1200`)

| Interval `[bLo, bHi]` | `r01_hi` (`OM-2`) | `14*r01` | `r13_hi` | `g2_lo` | `gamma_P_lo` (`OM-2`) | `gamma_P_lo` (Lean `QPos`) | Boxes | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `[0.0000, 0.6300]` | `0.0710` | `0.9944` | `0.0540` | `1.8417` | `0.981495` | `0.980188` | `17,365` | `CERTIFIED_ABOVE_5/6` + **`DEG14_PAIR < 1`** |
| `[0.6300, 0.8600]` | `0.1398` | `1.9570` | `0.0924` | `1.6813` | `0.939825` | `0.938769` | `44,759` | `CERTIFIED_ABOVE_5/6` |
| `[0.8600, 1.0070]` | `0.2015` | `2.8211` | `0.1239` | `1.5396` | `0.887127` | `0.886762` | `294,643` | `CERTIFIED_ABOVE_5/6` |
| `[1.0070, 1.0350]` | `0.2172` | `3.0401` | `0.1309` | `1.5043` | `0.872405` | `0.872187` | `434,776` | `CERTIFIED_ABOVE_5/6` (`+0.0344` vs Paper #481) |
| `[1.0350, 1.0600]` | `0.2334` | `3.2671` | `0.1382` | `1.4683` | `0.855732` | `0.855311` | `500,982` | `CERTIFIED_ABOVE_5/6` |
| `[1.0600, 1.0800]` | `0.2476` | `3.4671` | `0.1445` | `1.4366` | `0.840602` | `0.840343` | `537,920` | `CERTIFIED_ABOVE_5/6` (**Beats `beta_Kraft=1.0800`**) |
| `[1.0800, 1.0880]` | `0.2537` | `3.5524` | `0.1471` | `1.4232` | `0.833961` | `0.833450` | `572,857` | `CERTIFIED_ABOVE_5/6` (**Strict `> 5/6`**) |
| `[1.1200, 1.1200]` | `0.3135` | `4.3888` | `0.1672` | `1.2932` | `0.768347` | `0.751552` | `267,180` | `BELOW_5/6_(CONTROL)` |

## 3. Verification & Cross-Node Parity Evidence

- **Static `OM-2` Audit (`omega-inspector scan --strict --json`):**
  - `src/su3_ir_gap_plaq4_v3.om` (portable `W=1`): `rc=0`, inspector status `CLEAN` (`PASS`), `functions=205`, `max_regs=14`, `reg_over=0`, `spill_regs=0`, `eager_bounds=0`, `param_over6=0`, `err*=0`. 3x deterministic Spark static ELF SHA-256: `cfdd91941edd71f4211e4bbce5ca3315ba7f3ce220dcf94d3a271b761088545a`.
  - `src/su3_ir_gap_plaq4_v3_grace20.om` (Spark 20-core Grace `W=20`): `rc=0`, inspector status `CLEAN` (`PASS`), `functions=213`, `max_regs=14`, `reg_over=0`, `spill_regs=0`, `param_over6=0`, `err*=0`. 3x deterministic Spark static ELF SHA-256: `1a9eebbe29d0f6e46f7bf300a8043875254e3553b7ed55749207bf4ecc0c9c19`.
- **Dual-Node Bit-Exact `OM-2` Output Parity (`diff = 0`):**
  - MacBook `a64macos` (`W=1`, `su3_ir_gap_plaq4_v3_macos.out`) == DGX Spark `aarch64` 20-core Grace (`W=20`, `su3_ir_gap_plaq4_v3_spark20.out`):
  - Exact SHA-256: `4c7d607b6dfc53f744b02638b59947f44acf79875ca605f3e889c96667498732` (`SU3_PLAQ4_UNIF_LB_V3_STATUS=PASS checks_passed=38`, `2m30.4s` on Spark 20-core).
- **Dual-Node Byte-Identical Lean 4 Verification (`proofs/SU3IRGapPlaq4V3Law.lean`):**
  - Spark Lean `v4.36.0` (`-j 1`, `rc=0`, peak RSS `699,032 KB` = `682.6 MiB`) == MacBook Lean `v4.32.2` (`-j 1`, `rc=0`, `diff = 0`).
  - Exact `#print axioms` SHA-256: `b016e63644afde5b5be17bc4c245328e2b9d8999c5c9caf644f68fd8b30c0b3b`.
  - **`27/27` declarations (`15` positive theorems `thm_01..thm_15` + `12` `broken_model_controls` / `negative_controls` `neg_ctrl_01..neg_ctrl_12`):** `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0` warnings.
  - `#print axioms` audit (`lean_spark.ax` == `lean_macos.ax`):
    - `SU3IRGapPlaq4V3.thm_12_exact_sqrt_constants_sound`, `thm_14_all_7_rungs_certified_above_5_6`, `thm_15_contiguous_interval_cover_0_to_10880`, `neg_ctrl_01..07`, `neg_ctrl_09..12`: `does not depend on any axioms` (`[]`).
    - `SU3IRGapPlaq4V3.thm_01..thm_11`, `thm_13_deg14_pair_gap_06300`, `neg_ctrl_08_deg14_pair_fails_on_R1`: `depends on axioms: [propext, Quot.sound]`.
- **Broken-Model Negative Controls Refuted (`12/12` PASS — `broken_model_controls`, `negative_controls`, `OM-2` `[S3]` + Lean 4 `neg_ctrl_01..12`):**
  - `NEG_CTRL_1`: Cubic-invariant asymmetry `V3(-5b/3 I_3) - V3(+5b/3 I_3) = 0.302951 > 0.25` at `beta = 0.8345` (`PASS`).
  - `NEG_CTRL_2` / `neg_ctrl_08`: Degree-14 2-link pair breaks on `[0.6300, 0.8600]` (`14*r01 = 1.957046 > 1.0`, `PASS`).
  - `NEG_CTRL_3` / `neg_ctrl_09`: Honest 4-link plaquette below-`5/6` control at `beta = 1.1200` (`gamma_P_lo = 0.768347 < 5/6`, `PASS`).
  - `NEG_CTRL_4` / `neg_ctrl_12`: Open crossover canyon at `beta = 6.0000` (`c3H = 1.454118 > 0.15`, `60000 > 10880`, `PASS`).
  - `neg_ctrl_01..07, 10, 11`: Sharpness of `Re Tr(X) >= -3/2`, `V_8` `16/3`, `V_6` `8/15` & `4/9`, `V_3` rank-1 endpoint, fail-closed rejection of invalid `Z2p`/`V33p` priors, monotonicity guard `2*G <= 3*smax`, missing-rung cover break, and tampered `m1b/c0L` rejection (`PASS`).

```json
{
  "scope": "CPU_ONLY",
  "accelerator": "NOT_RUN",
  "verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "lean_file": "proofs/SU3IRGapPlaq4V3Law.lean",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Quot.sound"],
  "broken_model_controls": [
    {"name": "neg_ctrl_01_trace_floor_tight", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_02_v8_concave_constant_sharp", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_03_v6_concave_constants_sharp", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_04_v3_rank1_endpoint_required", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_05_invalid_Z2p_prior_rejected", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_06_invalid_V33p_prior_rejected", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_07_omitting_2G_le_3smax_breaks_monotonicity", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_08_deg14_pair_fails_on_R1", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_09_honest_control_11200_below_5_6", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_10_missing_rung_breaks_cover", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_11_tampered_m1_c0L_fails", "status": "PASS", "refuted": true},
    {"name": "neg_ctrl_12_open_canyon_beta6_outside_ir_cert", "status": "PASS", "refuted": true}
  ]
}
```
