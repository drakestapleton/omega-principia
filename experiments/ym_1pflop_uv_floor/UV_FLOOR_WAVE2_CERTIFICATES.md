# 4D SU(3) Yang-Mills UV Balaban RG Floor — Wave 2 Exact Rational Certificates (Pure Seeded OM-2)

- **Author:** M. Drake Stapleton (`uv-mayer-cruncher`, Wave 2)
- **Toolchain Purity:** 100% Pure Seeded Omega (`OM-2`), zero C/GCC/Python, **zero floats** (`ulong`/`long` outward-rounded interval & exact rational arithmetic with `SCALE = 10^12`, `MAT_SC = 10^9`).
- **Execution Hardware:** Apple Silicon MacBook (`a64macos`) + DGX Spark 20-core Grace CPU (`10× Cortex-X925` CPUs `5..9,15..19` + `10× Cortex-A725` CPUs `0..4,10..14`; zero GPU touch, zero UEFI/SPI operations).
- **Lean 4 Baseline (`yang` `d4b3862` Modules #50-#52 + Paper #487 `10.5281/zenodo.24912270` — cited upstream reference; Wave 2 produces pure-OM-2 exact rational witnesses ready for Lean 4 intake):**
  - `sorry_count: 0`
  - `native_decide_count: 0`
  - axioms: [propext, Classical.choice, Quot.sound] (verified `#print axioms` strictly standard core axioms in `SU3BalabanSaddleDetBoundaryMayer.lean`, `SU3BalabanNonGaussianQuarticBridge.lean`, `SU3BalabanMultiScaleIteratedClosure.lean`; `SU3BalabanBipartiteKPHaarUVCollapseLaw.lean` in Paper #487 uses zero `Classical.choice`)
  - `broken_model_controls`: `8/8` executed Wave 2 pure-`OM-2` broken-model negative controls (`NEG_CTRL_W2_1..4`, `NEG_CTRL_W3_1..4`) all PASS (proving non-vacuity of every bound and honest open canyon boundary at `β = 6.0`).

---

## 1. Headline Wave 2 UV Floor Collapses (Zero-Float Outward-Rounded, `SCALE = 10^12`)

### A. Exact Temporal-Gauge `Z_other(β) / Z_Λ(β)` Peierls Cancellation (`src/su3_uv_floor_wave3_zother_peierls.om`)
By conditioning on temporal links `{U_{x,3}}` (Fubini) and applying Haar bi-invariance + 1-line Cauchy-Schwarz along the `3 L^3` independent temporal chains in orientations `(0,3), (1,3), (2,3)` inside `E_other`, we obtain for **ALL `L = 2M ≥ 2`** (`N = L^4`):
$$Z_{\text{other}}(\beta)^{1/N} \le Z_1(\beta)^{3(1 - 2/L)} \cdot Z_1(2\beta)^{3/L}$$
Combined with the exact 16-shell `ℝ^8` polar Gamma-4 upper bound on `Z_1(γ)` (via the global `su(3)` Cayley-Hamilton defect lower bound `d(exp iX) ≥ (r^2/6)(1 - r^2/24)`, `|det(d exp_X)| ≤ 1`, and outer tail `+ e^{-γ δ_0}`) and the exact Gibbs-Schur `ℝ^8` polar Gamma-4 lower bound `Z_Λ(β) ≥ Z_1(6β)^{N_dyn}`, the ratio `Z_1(β)/Z_1(6β)` collapses to a constant (`ln(Z_1(30)/Z_1(180)) ≤ 7.4272` vs continuum `4 ln 6 = 7.1670`; inline `ARITH_SELF_CHECK` verified: `exp(-15) ∈ [3.05901e-7, 3.05904e-7]`, `ln(1.99) ∈ [0.688134638720, 0.688134638752]`, `ln(31.8) ∈ [3.459466289768, 3.459466289806]`), **eliminating all 12 powers of `β` in the Peierls entropy factor**:

| Theorem Mode & Scope | `yang` `d4b3862` | Wave 1 (`exp`-ball) | Wave 2 Gibbs-Schur | **Wave 2 `Z_other/Z_Λ`** | Exact Witness (`ln_act ≥ ln_bud`) |
|---|---|---|---|---|---|
| **Unconditional All `M ≥ 1` (`L = 2`, drop-in `balAxialFix` `49/16`, unchanged `BUD_LF = 938/10^9` & `BUD_SF = 0.027798`, `δ = 5/4`)** | `β ≥ 93` | `β ≥ 70` | `β ≥ 66` | **`β ≥ 44`** (`2.11×` ALL `M ≥ 1`!) | `14.8314 ≥ 13.8795` |
| Finite-`M` drop-in `49/16`, unchanged `938/10^9`, `δ = 5/4`: `M = 2 (L=4)` / `M = 4 (L=8)` / `M = 8 (L=16)` / `M = 16 (L=32)` / `L → ∞` | `β ≥ 93` | `β ≥ 70` | `β ≥ 66` | **`38 / 35 / 34 / 33 / 33`** (`2.82×`) | `L=16: 14.8405 ≥ 13.8795`; `L→∞: 15.1377 ≥ 13.8795` |
| **Vortex-Exclusion `δ = 1`**, drop-in `49/16`, unchanged `938/10^9`: `L = 16` / `L → ∞` | `β ≥ 120` | `β ≥ 91` | `β ≥ 85` | **`β ≥ 42 / 40`** (`3.00×`!) | `L=16: 14.2543 ≥ 13.8795`; `L→∞: 13.9735 ≥ 13.8795` |
| Global spanning tree (`48/16 = 3`, `L → ∞`) + exact bipartite `N_33` high-LF (`p_LF = 1/500`, shifts `BUD_SF→0.020361`): `δ = 5/4` / `δ = 1` | `93 / 120` | `69 / 89` | `61 / 80` | **`β ≥ 29 / 36`** (`L=16, δ=5/4: 30`) | `11.1518 ≥ 10.3587` (`δ=5/4`); `11.1098 ≥ 10.3587` (`δ=1`) |
| *Gaussian-det benchmark:* `4D` correlated Gaussian `det(H_axial)` (`M=8` `ln_gain = 5.4865/site`, pending full non-Gaussian remainder) + `Z_other/Z_Λ`: `938/10^9` (`L=16 / L→∞`) & `p_LF=1/500` (`δ=5/4 / δ=1`) | `93 / 120` | `70 / 91` | `59 / 56 / 73` | **`28 / 27 / 25 / 30`** | `L→∞, 938e-9: 14.0212 ≥ 13.8795`; `p_LF=1/500: 11.3451 ≥ 10.3587` |

### B. Exact Bipartite `Ξ(N_33; p_SF)` + `K_{1,8}` Star 7-Species FP & Optimal `Q_4` Spanning Tree `T*` (`src/su3_uv_floor_wave2_tree_peierls.om`)
- **Exact Bipartite `Ξ(N_33; p_SF)` (`2^8 = 256`-subset exact sum over the bipartite decomposition `{0} ∪ C_24` vs `{±e_μ}`):**
  - **Max-SF point (`p_SF = 1/7, p_LF = 1/15000`):** Exact `Ξ(N_33) = 44.5751` vs crude `(8/7)^33 = 81.9850` (**`1.84×` tighter**); `ρ_SF = 0.0461766`, **`BUD_SF = 0.0300610` (`+8.1%` vs Lemma #16's `0.0277977`)**, `BUD_LF = 747.3 / 10^9` (cleared unconditionally by `Z_other/Z_Λ` at `β ≥ 34–44` and by pure Gibbs-Schur at `β ≥ 65`!).
  - **High-LF point (`p_SF = 1/8, p_LF = 1/500`):** Exact `Ξ(N_33) = 29.6598` vs crude `(9/8)^33 = 48.7566` (**`1.64×` tighter**); **`BUD_LF = 31.716 × 10^{-6}` (`33.8×` vs `938/10^9`)** (shifts `BUD_SF → 0.0203612`).
- **20-Core Grace Parallel `Q_4` Spanning-Tree Discovery (`400` Kruskal seeds + exhaustive 1-edge-swap steepest descent, strictly `n_4 = 0`, exact zero-Jacobian `balAxialFix` gauge equivalence):**
  - Exact `β/6`-calibrated `balTree15` baseline (`M = 1, β = 93` with `+0.1%` rounding guard): `sf_tot = 0.0265500` (`n_3 = 8, fb_active = 43`).
  - **Discovered Super-Balanced `Q_4` Spanning Tree `T*`:**
    - Exact 17 chord edge indices (in `mu ∈ 0..3, v ∈ 0..15` with bit `mu` = 0): **`0 3 5 6 8 11 13 14 17 18 21 23 24 25 28 30 31`**.
    - **`n_3 = 5`** (down from `balTree15`'s `8` 3-chord plaquettes!), **`n_4 = 0`**, **`fb_active = 45`** (up from `43`!).
    - `M = 1`: `sf_tot(93) = 0.0257062`, clears `0.027798` at **`β ≥ 89`** (vs `90` for `balTree15`).
    - **Finite-`M` 4D-Torus Haar-Damped SF (`M = 8` [4,096 modes] & `M = 16` [65,536 modes], 7-digit converged; All-`M` Star-9 Thomson Loewner certificate for `T*` is a clean Lean-4 follow-up):**
      - At `β = 93`: `M=8: 0.024253372` vs `M=16: 0.024253369`.
      - Unchanged `BUD_SF = 0.027798`: clears at **`β ≥ 86`** (`M=8: 0.027313068`, `M=16: 0.027313067`, down from `93 → 88 → 86`).
      - Exact `K_{1,8}` + bipartite `Ξ(N_33)` `BUD_SF = 0.030061`: clears at **`β ≥ 81`** (`M=8: 0.029927226`, `M=16: 0.029927225`, **12 full units below Lemma #16's `β = 93`!**).
      - Joint with `Z_other/Z_Λ` Peierls (`β ≥ 34–44`), **every LF species clears with >37 units of margin**, leaving SF as the sole remaining gate above `β = 81`.

### Honest Physical Canyon Boundary (Strictly Unclosed at `β = 6.0`)
- Wave 2 **does NOT claim** physical `β = 6.0` is closed by UV perturbation theory:
  - At `β = 6.0`, `T*` `M = 8` SF is **`7.4781 >> 0.030061`** and `Z_other/Z_Λ` Peierls gives `ln_act = 0 < 10.3583` (`NEG_CTRL_W2_4` & `NEG_CTRL_W3_4` PASS).

---

## 2. Broken-Model Negative Controls (8 / 8 Executed & Passing)

| Control | What Is Broken / Tested | Verified Output | Status |
|---|---|---|---|
| `NEG_CTRL_W2_1` | Drop `ℝ^8` Haar Jacobian `+(1/4 + (3/176)R^2)` at `β = 60` | `with_jac = 20.8618 > no_jac = 20.8440` | **PASS** |
| `NEG_CTRL_W2_2` | Replace exact bipartite `Ξ(N_33; 1/7)` with linear `1 + 33/7` | `exact_xi = 44.5751 >> lin_xi = 5.7143` | **PASS** |
| `NEG_CTRL_W2_3` | Naive axis-aligned Kruskal tree vs `T*` (`n_4 = 0` check) | `bfs_n4 = 7 > 0`, `best_n4 = 0` | **PASS** |
| `NEG_CTRL_W2_4` | Honest physical `β = 6.0` on `T*` SF & Gibbs-Schur Peierls | `best_sf_b6 = 7.4782 >> 0.0301`, `peierls_b6_ok = 0` | **PASS** |
| `NEG_CTRL_W3_1` | Drop outer tail `+ e^{-γ δ_0}` in `Z_1(4)*4^4` | `with_tail = 41.9598 >> no_tail = 7.3140` | **PASS** |
| `NEG_CTRL_W3_2` | Drop Cayley-Hamilton `(1 - r^2/24)` softening at `β = 20` | `with_ch = 27.9256 > no_ch = 22.1467` | **PASS** |
| `NEG_CTRL_W3_3` | Finite-`L` monotone Peierls penalty (`L = 2 > 8 > ∞`) | `mb_L2 = 44 > mb_L8 = 35 > mb_Linf = 33` | **PASS** |
| `NEG_CTRL_W3_4` | Honest physical `β = 6.0` on `Z_other/Z_Λ` (`L→∞`, corr-Gauss, `p_LF=1/500`) | `ln_act_b6 = 0 < ln_bud_hi = 10.3587` | **PASS** |

---

## 3. Strict Verification, Static ELF 3× Parity & Cross-Node Bit-Exact Parity

- **Strict `omega-inspector scan --strict --json` (`rc = 0 CLEAN`, `reg_over = 0, param_over6 = 0, unbounded_while = 0, call_cycles = 0`):**
  - `src/su3_uv_floor_wave2_tree_peierls.om`: `functions=84, edges=161, max_regs=17, reg_over=0`
  - `src/su3_uv_floor_wave3_zother_peierls.om`: `functions=30, edges=73, max_regs=16, reg_over=0`
- **3× Rebuild Static AArch64 ELF SHA-256 Parity (`readelf -d`: `There is no dynamic section in this file.`):**
  - `su3_uv_floor_wave2_tree_peierls`: `b057ce9cb055cbff62b102f88ebba1e3b45b80eefa1988532f48c8393573b27e` (3/3 identical)
  - `su3_uv_floor_wave3_zother_peierls`: `598eef10b3ea507f6ae111a312a1e6c26c212e3c17bc3e36e89b03508541e00f` (3/3 identical)
- **Cross-Platform Bit-Exact `.out` Parity (MacBook `a64macos` == Spark `aarch64`):**
  - `su3_uv_floor_wave3_zother_peierls`: SHA-256 `eacd27c90731018f16b9fa5c5d1394df9fada01f5b7bcab6fff71442044a6f44` (bit-exact)
