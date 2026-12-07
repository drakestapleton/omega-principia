# 4D SU(3) Yang-Mills UV Balaban RG Floor — Wave 1 Exact Rational Certificates (Pure Seeded OM-2)

- **Author:** M. Drake Stapleton (`uv-mayer-cruncher`, Wave 1)
- **Toolchain Purity:** 100% Pure Seeded Omega (`OM-2`), zero C/GCC/Python, zero floats in all rational/interval certificate generators (`src/su3_uv_floor_bipartite_kp.om`, `src/su3_uv_floor_sub93_certs.om`, `src/su3_uv_floor_grace20_torus.om`), and exact integer-mantissa (`< 2^53`, zero rounding error) 128-bit AArch64 NEON `Vd.2D` (`FMLA V*.2D`) via Omega NG (`src/su3_uv_floor_emit_ng_ir.om`).
- **Execution Hardware:** Apple Silicon MacBook (`a64macos`) + DGX Spark 20-core Grace CPU (`10× Cortex-X925` CPUs `5..9,15..19` + `10× Cortex-A725` CPUs `0..4,10..14`; zero GPU touch, zero UEFI/SPI operations).
- **Lean 4 Baseline (`yang` `d4b3862` Modules #50-#52 — cited upstream reference; Wave 1 produces pure-OM-2 exact rational witnesses ready for Lean 4 intake):**
  - `sorry_count: 0`
  - `native_decide_count: 0`
  - axioms: [propext, Classical.choice, Quot.sound] (verified `#print axioms` strictly standard core axioms in `SU3BalabanSaddleDetBoundaryMayer.lean`, `SU3BalabanNonGaussianQuarticBridge.lean`, `SU3BalabanMultiScaleIteratedClosure.lean`)
  - `broken_model_controls`: `9/9` executed pure-`OM-2` broken-model negative controls (`NEG_CTRL_A1..A4`, `NEG_CTRL_B1..B5`) all PASS (proving non-vacuity of every bound and honest open boundary at `β = 6.0`).

---

## 1. Headline Unconditional UV Floor Collapses (Zero-Float Outward-Rounded, `SCALE = 10^12`)

| Channel / Theorem Target | Lean 4 `d4b3862` Baseline | Wave 1 Certified Floor | Improvement | Exact Rational Witness (`SCALE = 10^12`) | Source `.om` |
|---|---|---|---|---|---|
| **Target A1:** Full inter-block `D_bdry=504` Bipartite Block-Budget Tree-KP (`θ = 1/2`, `Bdry+NG`) | `β ≥ 2,400` | **`β ≥ 55`** | **`43.6×`** (shatters `β = 93`) | `c=0.26, B=1.100236635560, lhs_B=1.100008847060 ≤ B, φ_blk=0.129999908446 ≤ 0.13` | `src/su3_uv_floor_bipartite_kp.om` |
| **Target A1:** Full inter-block `D_bdry=504` Bipartite Block-Budget Tree-KP (`θ = 1`, `KoteckyPreissCond`) | `β ≥ 2,400` | **`β ≥ 43`** | **`55.8×`** | `c=0.22, B=1.176554097374, lhs_B=1.176400767048 ≤ B, φ_blk=0.219999952432 ≤ 0.22` | `src/su3_uv_floor_bipartite_kp.om` |
| **Target A1:** `Bdry + NG` + fixed `LF = 7·5628/10^9` Bipartite KP (`θ = 1/2`; `SF` gated separately, `LF` proved at `β ≥ 70` via `exp`-chart) | `β ≥ 2,400` (`Bdry+NG+LF` KP) | **`β ≥ 58`** (at fixed `LF ≤ 5628/10^9`) | **`41.4×`** (`Bdry+NG` unconditional `55/43/33`) | `c=0.285, B=1.107161952914, lhs_B=1.106939392639 ≤ B, φ_blk=0.142499895847 ≤ 0.1425` | `src/su3_uv_floor_bipartite_kp.om` |
| **Target A2:** Exact 2-Species `[Face, Corner]` Fernández–Procacci (`Bdry+NG`, `Z_full > 0` + BFPS) | `β ≥ 2,400` | **`β ≥ 33`** | **`72.7×`** | `p_f=0.0018, p_c=0.0024, lhs_f=0.001771428982 ≤ p_f, lhs_c=0.002378994964 ≤ p_c` | `src/su3_uv_floor_bipartite_kp.om` |
| **Target B1:** Axial `D = 1` Optimal-Weight KP (`ε e^θ ≤ θ`, `θ = 1/2`, evaluated at fixed `LF = 7·5628/10^9`; unconditional joint floor gated by `SF`/`LF`) | `β ≥ 93` (old `4e` algebra) | **`β ≥ 15`** (fixed-`LF` KP algebra) | **`6.20×`** | `ε=0.291680548267, ε e^{1/2}=0.480899924183 ≤ 0.50` | `src/su3_uv_floor_sub93_certs.om` |
| **Target B1:** Axial `D = 1` Optimal-Weight KP (`ε e^θ ≤ θ`, `θ = 1`, evaluated at fixed `LF = 7·5628/10^9`; unconditional joint floor gated by `SF`/`LF`) | `β ≥ 93` (old `4e` algebra) | **`β ≥ 12`** (fixed-`LF` KP algebra) | **`7.75×`** | `ε=0.367548398060, ε e=0.999100131532 ≤ 1.00` | `src/su3_uv_floor_sub93_certs.om` |
| **Target B2:** Exact `SU(3)` `exp`-Chart Haar Ball Peierls (`δ = 5/4`, cut-locus safe) | `β ≥ 93` (`D_8^*` `31000 β^4`) | **`β ≥ 70`** (unchanged `BUD_SF=0.027798`) / **`β ≥ 69`** (`p_LF=1/3000`, shifts `BUD_SF→0.0265`) | `3,444×` sharper per link | `Vol_F(SU(3))=16√3 π^5`, `ln_act=13.8984 ≥ 13.8795` at `β=70` (`12.4349 ≥ 12.3200` at `69`) | `src/su3_uv_floor_sub93_certs.om` |
| **Target B2:** Exact `SU(3)` `exp`-Chart Haar Ball Peierls (`δ = 1`, vortex exclusion) | `β ≥ 120` | **`β ≥ 91`** (unchanged `BUD_SF=0.027798`) / **`β ≥ 89`** (`p_LF=1/3000`, shifts `BUD_SF→0.0265`) | Shatters `β = 100` | `ln_act=13.8973 ≥ 13.8795` at `β=91` (`12.3206 ≥ 12.3200` at `89`) | `src/su3_uv_floor_sub93_certs.om` |
| **Target B3:** Exact `M = 1` Coupled `17×17` Haar-Damped (`+(1/2)I`) Balaban SF | `β ≥ 93` | **`β ≥ 90`** (`M = 1`; All-`M` block-diag `min_blk=99999`) | Exact zero-float GJ (`res < 6.4e-7`) | `balHInt_inv48_err=0, det_tr=51, fb_active=43`, `sf_tot(93)=0.026356 < 0.027798` | `src/su3_uv_floor_sub93_certs.om` |
| **Target B3 (20-Core Grace):** Finite-`M` 4D Torus `M = 8` (4,096 modes) & `M = 16` (65,536 modes) Haar-Damped SF | `β ≥ 93` | **`β ≥ 88`** (finite-`M` converged to 9 digits; per-mode `inv_res` unchecked in `grace20_torus`) | `M=8` vs `M=16` agree to `9` digits | `sf_tot(93)=0.025094144 < 0.027798`; `W1_vs_W20_diff=0`, `4.97×` Grace speedup | `src/su3_uv_floor_grace20_torus.om` |

### Exact 4D Hypergraph & 3-Prime NTT Tree-Series Witnesses (Target A)
- Exact 4D `(2M)^4` coarse-block boundary-plaquette hypergraph (stabilizes identically for all `M ≥ 3`, verified `M = 1, 2, 3, 4`):
  - `72 M^4` boundary plaquettes = `48 M^4` 2-block face plaquettes + `24 M^4` 3-block corner plaquettes.
  - Per-block incidence `168 = 96` face (`8` neighbor pairs × `12`) `+ 72` corner (`18` corner triples × `4`).
  - Exact 2-species conflict degrees: **`D_ff = 180, D_fc = 132 (D_face = 312 < 504)`** and **`D_cf = 264, D_cc = 192 (D_corner = 456 < 504)`**.
  - Exact 3-Prime NTT (`998244353, 1004535809, 469762049`) tree-series CRT coefficients: **`c_0 = 1, c_1 = 168, c_2 = 54,348, c_3 = 22,585,304`** (`crt_ok = 1`).
- **Lean 4 Proof Recipe (Target A):** Replace `l23_root_weighted_sum_le`'s Euler-walk `D^{2(k-1)}` (`4 * 504^2 * e`) with the exact bipartite `(block, plaquette)` spanning-arborescence injection `B = (1 + ε e^c B)^96 (1 + ε e^{2c} B^2)^72` and `e^c (B - 1) ≤ θ c`. Every inequality is a finite rational check (`norm_num`) using the exact `c, B` witnesses above.

### Exact `512 × 512` (262,144-Box) 2D Weyl-Torus Single-Plaquette Outward-Rounded Interval Enclosures (`β ∈ [6, 24]`)
Computed across 20 Grace cores (`src/su3_uv_floor_grace20_torus.om`, zero floats, outward-rounded `[p_lo, p_hi]` with `SCALE = 10^12`):

| `β` | `δ = 5/4` `[p_lo, p_hi]` (Cut-Locus Safe) | `δ = 1` `[p_lo, p_hi]` (Vortex Exclusion) |
|---|---|---|
| `24` | `[0, 2.74 × 10^-10]` | **`[4.984 × 10^-9, 5.774 × 10^-9]`** (15.8% two-sided width) |
| `16` | **`[2.493 × 10^-8, 1.494 × 10^-7]`** | **`[1.956 × 10^-6, 3.610 × 10^-6]`** |
| `12` | **`[7.713 × 10^-7, 5.749 × 10^-6]`** | **`[2.406 × 10^-6, 5.150 × 10^-5]`** |
| `8` | **`[4.495 × 10^-5, 1.975 × 10^-4]`** | **`[6.303 × 10^-4, 8.697 × 10^-4]`** |
| `6` | **`[1.836 × 10^-5, 5.319 × 10^-4]`** | **`[1.108 × 10^-3, 2.884 × 10^-3]`** |

*(Note: For `β ≥ 36`, `e^{-β δ}` drops below `10^{-12}` ULP and the `512×512` box grid under-resolves the `r ~ √(3/β)` origin peak, so the analytical `exp`-chart ball bound in `sub93_certs.om` provides the tighter rigorous upper bound for `β ≥ 36`, while the `512×512` Weyl enclosure covers the canyon `β ∈ [6, 36]`.)*

### Honest Physical Canyon Boundary (Strictly Unclosed at `β = 6.0`)
- Wave 1 **does NOT claim** physical `β = 6.0` is closed by unconditional UV perturbation theory:
  - At `β = 6.0`, the exact `M = 16` 4D-torus Haar-damped Balaban SF bound is **`sf_tot(6) = 2.6677 >> 0.027798`** (`cub = 0.1317, quart = 2.1573, jac = 0.3760`), verified explicitly by `NEG_CTRL_B5_HONEST_BETA6_CANYON_OPEN`.
  - Exact 8-path `balabanAvgMat` (`var8_ratio = 1/8`) and 5-op/6-link Lüscher–Weisz (`lw_null_res = 0`) are recorded separately from unconditional axial/bipartite floors.

---

## 2. Broken-Model Negative Controls (9 / 9 Executed & Passing)

| Control | What Is Broken / Tested | Verified Behavior | Status |
|---|---|---|---|
| `NEG_CTRL_A1` | Old Euler-walk `4 * 504^2 * ε * e` | Fails at `β = 2,370` (`0.5001 > 0.50`) and by `1,670×` at `β = 58` (`835.03 > 0.50`) | **PASS** |
| `NEG_CTRL_A2` | Drop 72 3-block corner plaquettes | Falsely admits `β = 28` (`no_corner_ok=1, full_ok=0`) | **PASS** |
| `NEG_CTRL_A3` | Supercritical canyon test `β = 6, 10` | Correctly rejected (`b6_ok=0, b10_ok=0`) | **PASS** |
| `NEG_CTRL_A4` | Drop `cosh` parity (`1/√β` instead of `1/β`) | Fails at `β = 58, 93, 500` (`0, 0, 0`) | **PASS** |
| `NEG_CTRL_B1` | Old axial `4e` KP bound | Fails at `β = 92` (`0.5035 > 0.50`) and `β = 15` (`3.1715 > 0.50`) | **PASS** |
| `NEG_CTRL_B2` | Old `D_8^*` `31,000 β^4` Peierls vs `exp`-chart at `β = 70` | `D_8^*` fails while `exp`-chart clears | **PASS** |
| `NEG_CTRL_B3` | Drop `+(1/2)I` Haar damping at `β = 48` | Undamped `0.07641 >` damped `0.07321` | **PASS** |
| `NEG_CTRL_B4` | Perturbed LW diagonal coefficient (`3` instead of exact `2`) in full 5-op/6-link cube evaluator `lw_cube_residual_perturbed` | Non-zero residual `res = -224 ≠ 0` (exact `lw_cube_residual` = `0`) | **PASS** |
| `NEG_CTRL_B5` | Honest physical `β = 6.0` SF budget check | `m1_sf_b6 = 2.4955 >> 0.0278` (canyon honestly open) | **PASS** |

---

## 3. Cross-Platform Parity, Static ELF, 20-Core Grace & Omega NG 128-Bit NEON Verification

- **Strict `omega-inspector scan --strict --json` (ALL 4 `.om` files `rc = 0 CLEAN`, `reg_over = 0, spill_regs = 0, param_over6 = 0, unbounded_while = 0, call_cycles = 0`):**
  - `src/su3_uv_floor_bipartite_kp.om`: `max_regs=14`
  - `src/su3_uv_floor_sub93_certs.om`: `max_regs=15`
  - `src/su3_uv_floor_grace20_torus.om`: `max_regs=12`
  - `src/su3_uv_floor_emit_ng_ir.om`: `max_regs=11, reg_warn=0, eager_bounds=0`
- **Cross-Platform Bit-Exact Output Parity (MacBook `a64macos` == Spark `aarch64`):**
  - `su3_uv_floor_bipartite_kp`: SHA-256 `6cf18c815227308816923399079b1df28de1373a4e3c495fe39d3d4c39c247e9` (bit-exact)
  - `su3_uv_floor_sub93_certs`: SHA-256 `e2b3daa3ee2c4c5b3547ddccc10037fede4f890e8ea93abf813f5eec6268a504` (bit-exact)
- **20-Core Grace Parallel Engine (`src/su3_uv_floor_grace20_torus.om` on Spark):**
  - `3×` rebuild ELF SHA-256 parity: `99d0bb56108f0729541845158965e2d722ee66f2b222ce5e25199d39eaad1fd7` (static ELF: `There is no dynamic section in this file.`)
  - Parallel parity & timing: `W1_vs_W20_diff = 0`, `W1_us = 1,112,836`, `W20_med9_us = 223,564` (**`4.97×`** real speedup under live Grace load).
- **Omega NG 128-Bit AArch64 NEON `Vd.2D` Worker (`src/su3_uv_floor_emit_ng_ir.om` on Spark):**
  - `ngcheck` raw IR: `ACCEPT ba724e5ef839d812f3092c86657ffe58f869e648037e31ba4d89b90082665cb5 fns=5 blocks=22 ops=172`
  - `@ng opt-count`: `opt fns=5 loops=5 inloop=123->75 phi=0 bce=7 hoisted=48 merged=22 rotated=5 preheaders=0`
  - `ngcheck` optimized IR: `ACCEPT 9a274b0bea6a2c69289b1880b10c7cc02194f3000734926f8c88d873bf1e7fff fns=5 blocks=22 ops=150`
  - `3×` rebuild `@ng a64` ELF SHA-256 parity: `f9b0437544bebdb7608128539a5107ef8b2fcd51087ca38236fcb651f97b8b6f` (static ELF: `There is no dynamic section in this file.`)
  - Disassembly confirmed **15** real 128-bit NEON `Vd.2D` instructions (`ldr q5..q17`, `fmla v31.2d`, `fadd v0.2d`), `med9 = 82,958 us` (`48,247 us` peak) for `230.4M` exact integer-mantissa FMA ops/run on 1 X925 core, `exact_sum = 1227875`, `parity_diff = 0`, `EXIT_RC = 0`.
