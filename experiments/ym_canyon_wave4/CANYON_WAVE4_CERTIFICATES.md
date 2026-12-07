# 4D SU(3) Yang-Mills Unconditional Canyon — Wave 4 Dual-Side Assault Certificates (Pure Seeded OM-2 + Standalone Lean 4)

- **Author:** M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes)
- **Hardware / Execution Scope:** `CPU_ONLY` (DGX Spark 20-core Grace ARM64 + Apple Silicon MacBook ARM64), `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A` (no GPU device touched; strictly CPU-only exact rational & certified interval verification).
- **Overall Receipt Status:** `PASS` (`CPU_ONLY`; GPU `NOT_RUN`)
- **Toolchain Purity:** 100% Pure Seeded Omega (`OM-2`, zero C, zero `gcc`, zero Python, zero CUDA, zero Wolfram, zero Monte Carlo) + Standalone Zero-Mathlib Lean 4 (`v4.36.0` Spark == `v4.32.2` MacBook, `-DwarningAsError=true`, `0` errors, `0` warnings).
- **Lean 4 Audit Summary:**
  - `sorry_count: 0`
  - `native_decide_count: 0`
  - `axioms: [propext, Classical.choice, Quot.sound]`
    - `proofs/SU3UVFloorWave4Law.lean`: `22/22` theorems (`16` positive + `6` `neg_ctrl_01..06`), byte-identical `#print axioms` SHA-256 `7353e17bc9c9808de5069161379f92c33432350c85ad0616b06c308253af7298` (`12 []`, `1 [propext]`, `1 [propext, Quot.sound]`, `8 [propext, Classical.choice, Quot.sound]`).
    - `proofs/SU3IRGapPlaq4V4Law.lean`: `32/32` theorems (`18` positive + `14` `neg_ctrl_01..14`), byte-identical `#print axioms` SHA-256 `840935559e8bba12502a63bedd487319f14b2abf7d136a66fcfc8b8295a1a55f` (`16 []`, `16 [propext, Quot.sound]`, **zero `Classical.choice`**).
  - `broken_model_controls: PASS` (`20/20` Lean 4 `neg_ctrl_*` + `10/10` live pure-`OM-2` controls, explicitly keeping physical `beta = 6.0` OPEN).

---

## 1. Plain-English Overview & Unconditional Canyon Deltas

**What this unlocks:** In 4D $SU(3)$ lattice Yang–Mills theory at fixed spacing $a > 0$, unconditional mathematical proofs live on two opposite cliffs — strong coupling (small $\beta$, where lattice plaquettes fluctuate wildly) and weak coupling (large $\beta$, where fields stay near the identity and Balaban's renormalization group controls multi-scale fluctuations). Wave 4 advances **BOTH cliffs simultaneously** using 100% deterministic pure seeded `OM-2` certifiers and standalone zero-`sorry` Lean 4 proofs, shrinking the remaining unconditional fixed-spacing 4D $SU(3)$ canyon from Wave 3's `[1.0880, 26 / 36 ALL-M]` (`23.90×` / `33.09×` ALL-`M`) down to **`[1.0960, 19 / 20 / 25 ALL-M]`** (**`17.34×`** at $\theta = 1$, **`18.25×`** at $\theta = 1/2$, **`22.81×`** ALL-$M \ge 1$) — while also extending the temporal-gauge Degree-14 2-link Knabe pair gap from `0.6300` to **`0.6500`**.

| Canyon Metric (Fixed Spacing `a > 0`, 4D $SU(3)$ Wilson Theory) | Prior Baseline (Wave 1 IR / Wave 3 UV) | **Wave 4 Certified Result** | Exact Delta |
|---|---:|---:|---|
| **UV Axial 4-Ch KP (`δ=5/4, θ=1/2`, ALL `M >= 1` / `L = 2`)** | `β >= 36` | **`β >= 25`** (`prod=0.446855 <= 0.500`) | **`-11` units (`-30.6%`)** — beats Wave 3's `L -> inf` `26` at ALL volumes |
| **UV Axial 4-Ch KP (`δ=5/4, θ=1/2`, `L = 4`)** | `β >= 31` | **`β >= 21`** (`prod=0.426865 <= 0.500`) | **`-10` units (`-32.3%`)** |
| **UV Axial 4-Ch KP (`δ=5/4, θ=1/2`, `L = 8, 16, 32, inf`)** | `β >= 28 / 27 / 26` | **`β >= 20`** (`prod=0.413473 <= 0.500` at `L -> inf`) | **`-6` to `-8` units** |
| **UV Axial 4-Ch KP (`δ=5/4, θ=1`, `L = 8, 16, inf`)** | `N/A` (Wave 3 `θ=1/2` only) | **`β >= 19` (SUB-20)** (`prod=0.834353 <= 1.000` at `L -> inf`) | **First sub-20 coupled live-LF floor** |
| **UV Axial 4-Ch KP Vortex (`δ=1, θ=1/2`, `L=2 / 4 / 16 / inf`)** | `β >= 45 / 38 / 34 / 32` | **`β >= 31 / 27 / 26 / 26`** | **`-6` to `-14` units** |
| **UV Full Inter-Block `D_bdry=504` 2-Sp FP (`δ=5/4`, ALL `M >= 1`)** | `β >= 40` (`L=2`) / `35` (`L=4`) / `33` (`L>=16`) | **`β >= 33` AT ALL VOLUMES `L = 2, 4, 16, inf`** | **`-7` units ALL-`M`** (saturates zero-LF ceiling) |
| **UV Standalone `938e-9` Peierls (`δ=5/4`, `L=2 / 4 / 16 / inf`)** | `β >= 44 / 38 / 35 / 34` | **`β >= 32 / 28 / 27 / 27`** | **`-7` to `-12` units** |
| **IR Degree-14 2-Link Knabe Pair Gap (`14 * r_{01} < 1`)** | `β <= 0.6300` (`+34.9%` vs Mathlib `0.4670`) | **`β <= 0.6500`** (`[0, 0.5600] U [0.5600, 0.6500]`, `14*r01 <= 0.993356` Lean `QPos`) | **`+0.0200` (`+39.2%` vs Mathlib `0.4670`, `32.5x` OS `0.020`)** |
| **IR 4-Link Plaquette Knabe Gap (`γ_P > 5/6 = 0.833333...`)** | `β <= 1.0880` (`γ_P_lo = 0.833450` Lean) | **`β <= 1.0960`** (`γ_P_lo = 0.834395` `OM-2`, `0.834351` Lean `QPos`) | **`+0.0080` (`+0.0160` vs `β_Kraft=1.0800`, `+0.0610` vs Paper `#481`)** |
| **Remaining Unconditional Canyon Ratio** | `23.90x` (`L -> inf`) / `33.09x` (`ALL M`) | **`17.34x` (`θ=1`) / `18.25x` (`θ=1/2`) / `22.81x` (`ALL M`)** | **Up to `-31.1%` narrower ALL-`M` canyon** |

### Honest Claim Scope Boundary (Zero Overclaiming)
- **What IS proved unconditionally:** Fixed-lattice-spacing ($a > 0$) weak-coupling coupled 4-channel Balaban UV floor closures (`β >= 25` ALL-$M$ / `20` / `19`) and fixed-spacing strong-coupling full-Hilbert-space spectral gaps (`[0, 0.6500]` Degree-14 2-link pair and `[0, 1.0960]` 4-link plaquette $\gamma_P > 5/6$) across all admissible non-abelian 5-staple boundary fields.
- **What is NOT proved (Explicitly OPEN):** Physical coupling **`β = 6.0`**, the remaining finite crossover canyon **`(1.0960, 19 / 20 / 25 ALL-M)`**, and the **Clay Millennium continuum limit $a \to 0$** remain **EXPLICITLY OPEN** (formally verified open by `SU3UVFloorWave4Law.neg_ctrl_01_physical_beta6_strictly_open` and `SU3IRGapPlaq4V4.neg_ctrl_14_open_canyon_beta6_outside_ir_cert`).

---

## 2. Wave 4 UV Zero-Float Coupled 4-Channel Closure (`src/su3_uv_floor_wave4_joint_closure.om`)

100% zero floats (`ulong`/`long` outward-rounded interval arithmetic at `SCALE = 10^12`, verified inline by `ARITH_SELF_CHECK`). Eliminates every hardcoded LF constant by feeding the live outward-rounded `Z_other(β) / Z_Λ(β)` Peierls activity `6 * p_LF(β, δ, L)` directly into Module #51 Theorem 2E (Axial 4-Channel KP) and Theorem 2D (`D_bdry = 504` Bipartite KP & 2-Species FP).

### Four New Wave 4 UV Mathematical Theorems (Proved in `proofs/SU3UVFloorWave4Law.lean`)
1. **Exact $h^{1/2}$ Parallelogram Surplus + Universal Midpoint-CS Shell Min (`R_0 = 3`, `δ_0 = 15/16 < 4/3`):** On $SU(3)$, $d(g) + d(g^{-1}h) = 2 d(h^{1/2}) + \frac{2}{3}\sum_j \cos(\theta_j/2)(1 - \operatorname{Re} w_{jj}) \ge 2 d(h^{1/2}) + 2 c_{\min} d(w)$ with $4 d(h^{1/2}) \ge \frac{r^2}{6}(1 - \frac{r^2}{96})$. Taking shell-wise $\min(\text{parallelogram}, \text{midpoint-CS})$ across 64 shells of $B(0, 3)$ eliminates outer-shell $1/(2c_{\min})^8$ blowup while slashing the outer tail by $80\times$ (`thm_01..thm_05`, `thm_09`).
2. **Widened Exact Haar Jacobian Enclosure (`r_max = 1.60`):** Using $-\ln J(X) \le \frac{r^2}{4} + \frac{1}{250} r^4$ on $r \le 1.60$ (`0.003406 < 0.004`), driving `neg_ln_z1_lo` / `neg_ln_z1_hi` gap to `0.0084–0.0298` across $\gamma \in \{25, 50, 120, 150\}$.
3. **Migdal–Peter–Weyl 2D-YM Spectral Suppression (ALL $L \ge 2$):** On $T_L^2$, $Z_{\text{2D-YM}}(L, \beta) = \sum_R (c_R/d_R)^{L^2}$. Because $SU(3)$ has **exactly 6 irreps with $d(p, q) < 10$** (`{1, 3, 3bar, 6, 6bar, 8}`) and every remaining irrep satisfies $d_R^2 \ge 100$ (`thm_06_su3_weyl_dim_lt10_exact_six`), $Z_{\text{2D-YM}}(L, \beta) \le 6 Z_1(\beta)^{L^2} + \frac{1}{100} Z_1(\beta)^{L^2 - 4} I_4(\beta)$ — gaining `+0.8014`/site at $L = 2$ and pushing ALL-$M$ straight to **`β >= 25`**.
4. **Exact 5-Orientation Hölder-Coupled `Z_other / Z_Λ` & Temporal-Tree Gibbs Monotonicity (`thm_07`, `thm_08`):** Tightens the finite-volume tree count on $T_L^4$ and preserves monotone `L = 2 -> 4 -> 8 -> 16 -> 32 -> inf` closure (`NEG_CTRL_W4_5`).

### Exact Wave 4 UV Results Table (Bit-Exact `MacBook a64macos == Spark aarch64`)

| Channel & Torus Scope | `θ` | `δ` | Wave 3 Floor | **Wave 4 Floor** | Proved `6·p_LF(β)` | `ε_tot` / Witness | `ε_tot·e^θ <= θ` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Pillar 4A Axial 4-Ch KP — ALL `M >= 1` (`L = 2`)** | `1/2` | `5/4` | `β >= 36` | **`β >= 25`** | `0.014045` | `0.271031` | **`0.446855 <= 0.500`** |
| Pillar 4A Axial 4-Ch KP — `L = 4` | `1/2` | `5/4` | `β >= 31` | **`β >= 21`** | `0.007503` | `0.258907` | `0.426865 <= 0.500` |
| Pillar 4A Axial 4-Ch KP — `L = 8 / 16 / 32 / inf` | `1/2` | `5/4` | `β >= 28 / 27 / 26` | **`β >= 20`** | `0.004832` (`inf`) | `0.250784` | `0.413473 <= 0.500` |
| **Pillar 4A Axial 4-Ch KP — `L = 8 / 16 / inf`** | **`1`** | `5/4` | `N/A` | **`β >= 19`** | `0.011181` (`inf`) | `0.306941` | **`0.834353 <= 1.000`** |
| Pillar 4A Axial 4-Ch KP Vortex — `L = 2 / 4 / 16 / inf` | `1/2` | `1` | `β >= 45 / 38 / 34 / 32` | **`β >= 31 / 27 / 26 / 26`** | `0.010632` (`inf`) | `0.240374` | `0.396310 <= 0.500` |
| **Pillar 4B `D_bdry=504` 2-Sp FP — ALL `M >= 1` (`L = 2..inf`)** | `Z>0` | `5/4` | `β >= 40` (`L=2`) | **`β >= 33` (ALL `L`)** | live `p_LF` | `p_f=0.0018, p_c=0.0024` | Exact 2-sp FP PASS |
| Pillar 4B `D_bdry=504` 2-Sp FP Vortex — `L = 2 / 4..inf` | `Z>0` | `1` | `β >= 45 / 38 / 37` | **`β >= 36 / 33`** | live `p_LF` | `p_f=0.0019, p_c=0.0026` | Exact 2-sp FP PASS |
| Pillar 4C Standalone `938e-9` Peierls — `L = 2 / 4 / 16 / inf` | — | `5/4` | `β >= 44 / 38 / 35 / 34` | **`β >= 32 / 28 / 27 / 27`** | `< 938e-9` | `ln_act=15.002 > 13.880` (`L=2`) | Strict Peierls PASS |

---

## 3. Wave 4 IR Full-Hilbert-Space Spectral Mass Gaps (`src/su3_ir_gap_plaq4_v4.om`)

### Four New Wave 4 IR Mathematical Upgrades (Proved in `proofs/SU3IRGapPlaq4V4Law.lean`)
1. **Exact `L^2`-Orthogonality Density Convolution Bound (`thm_13_l2_orthogonality_density_conv_le`):** Proves $(1 + \sqrt{(L^2_1 - 1)(L^2_2 - 1)})^2 \le L^2_1 L^2_2$, strictly sharpening Cauchy–Schwarz on asymmetric 1-link / 3-link densities in `evalBoxB10` and `rhoSchurIdx` (`neg_ctrl_12` confirms strict gain).
2. **Exact Plancherel Effective-Multiplicity Floor `>= 200` (`thm_14_c10_effective_multiplicity_200`):** Outside `{1, 3, 3bar, 6, 6bar, 8}`, conjugate pairs contribute $2 d_R^2 \ge 200$ and self-conjugate irreps contribute $d_R^2 \ge 27^2 = 729 \ge 200$, tightening $c_{10} \le \sqrt{\text{tail}_{10} / 200}$ by $\sqrt{2}\times$ (`neg_ctrl_13` proves sharpness at the decuplet `(3, 0)`).
3. **Exact 2-Link Infimum Floor `Z_{11} >= m_2` (`thm_15_z11_jensen_m2_floor`):** Uses the 2nd-order Jensen variance-boosted 2-link infimum $m_2 \le Z_{11}(W)$ uniformly over all $W \in SU(3)$, tightening $Z_{11}$ and the fail-closed $Z_{2,p} \le Z_{11}$ gate across all rungs.
4. **Exact Per-Box Irrep Energies (`E_3, E_{6,6}, E_8`) in `evalBoxS1PartB` + Refined `R_{01}/B_{13}` Tolerances (`1.018`):** Eliminates remaining box slack while keeping total traversal bounded (`599,291` boxes on `[1.0880, 1.0960]`, `4m4.1s` total across all 10 rungs on Spark 20-core Grace).

### Contiguous Certified IR Coupling Table (`[0.0000, 1.0960]` + Control `1.1300`)

| Interval `[bLo, bHi]` | `r01_hi` (`OM-2`) | `14*r01` (`OM-2` / Lean `QPos`) | `r13_hi` | `g2_lo` | `gamma_P_lo` (`OM-2`) | `gamma_P_lo` (Lean `QPos`) | Boxes | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `[0.0000, 0.5600]` | `0.0565` | `0.7911` / `0.791112` | `0.0450` | `1.8756` | `0.987860` | `0.986863` | `15,191` | `CERTIFIED_ABOVE_5/6` + **`DEG14_PAIR < 1`** |
| **`[0.5600, 0.6500]`** | `0.0710` | **`0.9933` / `0.993356`** | `0.0547` | `1.8409` | `0.981033` | `0.979840` | `153,952` | `CERTIFIED_ABOVE_5/6` + **`NEW DEG14 RECORD (0.6500)`** |
| `[0.6500, 0.8600]` | `0.1330` | `1.8615` (`NEG_CTRL_2`) | `0.0914` | `1.6912` | `0.941117` | `0.940324` | `136,238` | `CERTIFIED_ABOVE_5/6` |
| `[0.8600, 1.0070]` | `0.1960` | `2.7447` | `0.1216` | `1.5488` | `0.890742` | `0.890702` | `347,808` | `CERTIFIED_ABOVE_5/6` |
| `[1.0070, 1.0350]` | `0.2120` | `2.9686` | `0.1282` | `1.5133` | `0.876713` | `0.876677` | `467,912` | `CERTIFIED_ABOVE_5/6` |
| `[1.0350, 1.0600]` | `0.2279` | `3.1908` | `0.1352` | `1.4780` | `0.861348` | `0.861306` | `525,009` | `CERTIFIED_ABOVE_5/6` |
| `[1.0600, 1.0800]` | `0.2416` | `3.3831` | `0.1413` | `1.4474` | `0.847158` | `0.846777` | `558,598` | `CERTIFIED_ABOVE_5/6` |
| `[1.0800, 1.0880]` | `0.2473` | `3.4628` | `0.1437` | `1.4349` | `0.841028` | `0.840607` | `592,659` | `CERTIFIED_ABOVE_5/6` (`+0.0071` vs Wave 1) |
| **`[1.0880, 1.0960]`** | `0.2533` | `3.5463` | `0.1463` | `1.4217` | **`0.834395`** | **`0.834351`** | `599,291` | **`NEW 4-LINK RECORD (> 5/6 = 0.833333)`** |
| `[1.1300, 1.1300]` | `0.3153` | `4.4135` | `0.1687` | `1.2846` | `0.763266` | `0.741274` | `301,622` | `BELOW_5/6_(CONTROL)` (`NEG_CTRL_3`) |

---

## 4. Static Audit, 3× Deterministic Static ELFs & Cross-Node Parity

- **`omega-inspector scan --strict --json` (`rc=0 CLEAN`, zero spills, zero register overflows, identical on MacBook & Spark):**
  - `src/su3_uv_floor_wave4_joint_closure.om`: `functions=57, edges=180, max_regs=14, reg_warn=6, reg_over=0, spill_regs=0, param_over6=0, unbounded_while=0, call_cycles=0`.
  - `src/su3_ir_gap_plaq4_v4.om`: `functions=207, edges=723, max_regs=14, reg_warn=10, reg_over=0, spill_regs=0, eager_bounds=0, param_over6=0, unbounded_while=0, call_cycles=0`.
  - `src/su3_ir_gap_plaq4_v4_grace20.om`: `functions=215, edges=733, max_regs=14, reg_warn=10, reg_over=0, spill_regs=0, param_over6=0, unbounded_while=0, call_cycles=0`.
- **3× Deterministic Spark Static AArch64 ELFs (`readelf -d`: `There is no dynamic section in this file.`):**
  - `su3_uv_floor_wave4_joint_closure`: `44,948` bytes, 3/3 bit-identical SHA-256 `85050a7db1880bfacb0cd320977977607c8de9c127751f1563818689c65a12f8`.
  - `su3_ir_gap_plaq4_v4` (portable `W=1`): `249,336` bytes, 3/3 bit-identical SHA-256 `a448b2445d3dc3affc298c031a41a9aad5f75305ef5c8411432e4a1dea81c064`.
  - `su3_ir_gap_plaq4_v4_grace20` (20-core Grace `W=20`): `255,108` bytes, 3/3 bit-identical SHA-256 `534a8aee96920e379e20cae0910f7bcda1b1d9f0b607ef8be61f6b3af0c091db`.
- **Cross-Platform Bit-Exact `.out` Parity (`MacBook a64macos == Spark aarch64`):**
  - UV Wave 4 (`su3_uv_floor_wave4_joint_closure.txt`): **`e435437a763772ab29f9c908b6563194683f5a0ed88c2ea7b91056b1031d9e1c`** (`ALL_WAVE4_UV_GATES_PASS=1`, `6/6` `NEG_CTRL_W4_1..6` PASS).
  - IR Wave 4 (`su3_ir_gap_plaq4_v4_spark20.txt`): **`fb8cbd8d422ed8901c5a526c7892d749a5b468f59f3d878398cafc2f491323b6`** (`SU3_PLAQ4_UNIF_LB_V4_STATUS=PASS checks_passed=45`, `4/4` `[S3]` controls PASS; **bit-exact parity verified: MacBook `a64macos` `W=1` `28m45.4s` == DGX Spark 20-core Grace `aarch64` `W=20` `4m4.1s`**, `diff = 0`).
- **Dual-Node Byte-Identical Lean 4 Verification (`MacBook v4.32.2 == Spark v4.36.0`, `-DwarningAsError=true`):**
  - `proofs/SU3UVFloorWave4Law.lean` (`51d7c235...`): `lean_uv4_macos.ax == lean_uv4_spark.ax` (`diff = 0`, SHA-256 `7353e17bc9c9808de5069161379f92c33432350c85ad0616b06c308253af7298`, `22/22` theorems).
  - `proofs/SU3IRGapPlaq4V4Law.lean` (`5bc8eac1...`): `lean_ir4_macos.ax == lean_ir4_spark.ax` (`diff = 0`, SHA-256 `840935559e8bba12502a63bedd487319f14b2abf7d136a66fcfc8b8295a1a55f`, `32/32` theorems, zero `Classical.choice`).

```json
{
  "scope": "CPU_ONLY",
  "accelerator": "NOT_RUN",
  "verdict": "NOT_RUN",
  "gpu_verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "broken_model_controls": [
    {"name": "SU3UVFloorWave4Law.neg_ctrl_01_physical_beta6_strictly_open", "status": "PASS", "refuted": true},
    {"name": "SU3UVFloorWave4Law.neg_ctrl_02_low_beta_12_and_supercritical_plf_fail", "status": "PASS", "refuted": true},
    {"name": "SU3UVFloorWave4Law.neg_ctrl_03_dropping_traceless_breaks_su3_identities", "status": "PASS", "refuted": true},
    {"name": "SU3UVFloorWave4Law.neg_ctrl_04_weyl_dim_30_and_dropped_low_irreps_fail", "status": "PASS", "refuted": true},
    {"name": "SU3UVFloorWave4Law.neg_ctrl_05_r0_four_breaks_parallelogram_positivity", "status": "PASS", "refuted": true},
    {"name": "SU3UVFloorWave4Law.neg_ctrl_06_supercritical_2sp_fp_rejected", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_01_trace_floor_tight", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_02_v8_concave_constant_sharp", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_03_v6_concave_constants_sharp", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_04_v3_rank1_endpoint_required", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_05_invalid_Z2p_prior_rejected", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_06_invalid_V33p_prior_rejected", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_07_omitting_2G_le_3smax_breaks_monotonicity", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_08_deg14_pair_fails_on_R2", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_09_honest_control_11300_below_5_6", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_10_missing_rung_breaks_cover", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_11_tampered_m1_c0L_fails", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_12_l2_orthogonality_strictly_tighter_than_cs", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_13_plancherel_floor_200_sharp", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_14_open_canyon_beta6_outside_ir_cert", "status": "PASS", "refuted": true}
  ]
}
```
