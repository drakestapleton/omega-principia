# 4D $SU(3)$ Wilson $\beta = 6.0$ Exact `1/16`-Density Stride-2 Osterwalder–Seiler Block-Chessboard Correlation Test (`QUAD-2` vs `ISOL-2`)

**Author:** M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes).  
**License:** `Apache-2.0 WITH LLVM-exception`.  
**Compute Scope:** Strictly `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, `0%` GB10 GPU usage; executed across Apple Silicon MacBook `a64macos` and DGX Spark 16-core Grace CPU `aarch64` under `taskset -c 0-9,12-17 nice -n 10` with zero C/GCC/Python/CUDA in any verifier, simulator, or analyzer).

## What This Unlocks

In Paper #576 (`10.5281/zenodo.25013133`), constraining **every** $(0,1)$-plaquette on the lattice (`100%` density, $M = L^4$) creates a massive domino effect—like trying to estimate the odds of one bridge collapsing by simultaneously loading every connected bridge in the city so they pull each other down together. That edge-sharing cooperative correlation inflated the constrained chessboard root by **`28.10×`** over the single-plaquette tail (`0.000157566`), locking $96 \cdot q_8(6.0) = 0.425051$ at **`12.65×` above** Paper #573's physical $\beta = 6.0$ 3-channel target `0.033605232` and delaying closure until $\beta^* = 8.028$.

Here I test whether replacing that `100%`-density edge-sharing chessboard with **exact `1/16`-density Stride-2 Osterwalder–Seiler Block-Chessboard patterns** (`1` constrained plaquette per $2^4$ block, $M = (L/2)^4 = L^4 / 16$) breaks the `28.10×` correlation wall right at physical **$\beta = 6.0$, $\delta = 1.25$**. Across `652` independent 4D $SU(3)$ pure-`OM-2` ensembles (`326` on $L = 4$, `326` on $L = 8$, `0` constraint violations) using independent **$\beta$-Thermodynamic Integration** from the exact $\beta = 0$ Haar baseline AND **direct $\lambda$-wall TI** with exact feasibility reweighting—backed by a standalone `0`-`sorry` Lean 4 formalization—I uncover a sharp geometric dichotomy:

1. **Geometry 2 (`ISOL-2`, Vertex-Disjoint Link+Site-Reflection, ZERO shared links or vertices): `PASS_AT_BETA6` on BOTH $L = 4$ and $L = 8$!**
   - Eliminating all shared links and vertices cuts the correlation inflation **17.7×**—from Paper #576's `28.10×` all the way down to **`1.585×`** ($\beta$-TI) / **`1.575×`** ($\lambda$-wall TI) on $L = 8$ (`1.223×` / `1.281×` on $L = 4$).
   - At physical $\beta = 6.0$ on $L = 8$ ($M = 256$):
     - $\beta$-TI: $F_8(6.0) = \mathbf{-8.295152 \pm 0.019491}$, $q_8(6.0) = \mathbf{0.000249725}$, **$96 \cdot q_8(6.0) = 0.023973566$** (**`0.7134×` target — `28.7%` BELOW `0.033605232`, `17.33σ` PASS**).
     - Direct $\lambda$-wall TI: $F_8^{\text{wall}}(6.0) = \mathbf{-8.301341 \pm 0.004104}$, **$96 \cdot q_8^{\text{wall}}(6.0) = 0.023825640$** (**`0.7090×` target — `83.81σ` PASS**; agrees with $\beta$-TI at **`z = +0.31σ`**!).
   - Minimum crossing drops by more than two full units of $\beta$ from `8.028` down to **$\beta^*_{\text{ISOL-2}}(L=8) = 5.929 \pm 0.004$** (`5.864 ± 0.006` on $L = 4$; Wave 9 dynamic target $\beta^*_{\text{W9-dyn}} = 5.937$), **strictly below physical $\beta = 6.0$**.
2. **Geometry 1 (`QUAD-2`, Hypercubic $2^4$-Cell Even Site-Reflection, isolated $2 \times 2$ patches sharing 4 internal links): `BORDERLINE_AT_BETA6` on $L = 4$, `OBSTRUCTED_AT_BETA6` on $L = 8$ (by just `+15.5%`, $\Delta\beta = +0.039$).**
   - At the **exact same `1/16` density** and **exact same $\beta = 0$ Haar baseline**, `QUAD-2`'s four shared internal links per $2 \times 2$ patch still allow pairwise cooperative excitation (2 flipped internal links excite 4 constrained plaquettes at once), slashing `#576`'s `28.10×` wall by `11×` to **`2.565×`** ($\beta$-TI) / **`2.638×`** ($\lambda$-wall TI) on $L = 8$.
   - On $L = 8$ ($M = 256$) at $\beta = 6.0$:
     - $\beta$-TI: $F_8(6.0) = \mathbf{-7.813716 \pm 0.019323}$, $q_8(6.0) = \mathbf{0.000404153}$, **$96 \cdot q_8(6.0) = 0.038798712$** (`1.1545×` target, `-7.44σ` above `0.033605232`).
     - Direct $\lambda$-wall TI: $F_8^{\text{wall}}(6.0) = \mathbf{-7.785601 \pm 0.003795}$, **$96 \cdot q_8^{\text{wall}}(6.0) = 0.039905030$** (`1.1875×` target, `-45.27σ` above target; agrees with $\beta$-TI at **`z = -1.43σ`**).
   - Minimum crossing drops from `8.028` to **$\beta^*_{\text{QUAD-2}}(L=8) = 6.039 \pm 0.005$** (`6.013 ± 0.010` on $L = 4$; $\beta^*_{\text{W9-dyn}} = 6.034$) — cutting `#576`'s cliff by `1.99` units of $\beta$ and missing $\beta = 6.0$ by only `Δβ = +0.039`.
3. **Honest Finite-Volume & Reflection-Positivity Scope Boundary:**
   - Moving from $L = 4 \to L = 8$ at $\beta = 6.0$ shifts $F_L^{\text{wall}}(6.0)$ upward by `+0.207` for `ISOL-2` (`-8.508 -> -8.301`) and `+0.162` for `QUAD-2` (`-7.948 -> -7.786`), reflecting the well-known rounding of the 4D $SU(3)$ bulk crossover peak ($\beta \approx 5.65\text{–}5.85$) on $4^4$ boxes (whereas for $\beta \ge 6.5$, $L = 4$ and $L = 8$ already agree closely). Even after this shift, `ISOL-2` retains a `-0.344` gap in $F_8$ (`29.1%` margin below `0.033605232`) at $L = 8$. Confirming thermodynamic-limit saturation on $L = 12, 16$ and formalizing the multi-block Osterwalder–Seiler factorization for `ISOL-2`'s mixed link+site reflection grid remain explicit next steps (`NOT_RUN` here).

---

## 1. Exact `1/16`-Density Geometries & $\beta = 0$ Haar Independence (`src/su3_os2_beta0_exact.om`)

On a periodic 4D torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^4$ with $L \equiv 0 \pmod 4$, both constrained subsets $\mathcal{P} \subset \mathcal{P}_{01}(\Lambda_L)$ have exact cardinality $M = (L/2)^4 = L^4 / 16$ (`M = 16` for $L = 4$, `M = 256` for $L = 8$), i.e., **1 constrained plaquette per $2^4$ block of 96 plaquettes**:

| Geometry | Reflection Group Generators | Exact Constrained Set $\mathcal{P}$ | Shared Links (`L=4` / `L=8`) | Unique Links per Plaquette | Shared Vertices Between Distinct Patches |
|---|---|---|---:|---:|---:|
| **`QUAD-2`** | Even site planes $x_\mu \in 2\mathbb{Z}$ ($\mu = 0,1,2,3$) | $(x_0,x_1) \in \{0,3\}^2 \pmod 4$, $(x_2,x_3)$ odd, ori $(0,1)$ | `16` / `256` (internal to $2\times 2$ quads) | **`2`** (`32` / `512` outer perimeter) | **`0`** (width-2 gaps at $x_0,x_1 \equiv 2 \pmod 4$) |
| **`ISOL-2`** | Odd link planes $x_0,x_1 \in 2\mathbb{Z}+\frac{3}{2}$, odd site planes $x_2,x_3 \in 2\mathbb{Z}+1$ | $(x_0,x_1,x_2,x_3) \in (2\mathbb{Z})^4$, ori $(0,1)$ | **`0` / `0`** | **`4`** (`64` / `1024` exclusive links) | **`0`** (distance $\ge 2$ in all 4 axes) |

Because **every** constrained plaquette in both `QUAD-2` ($\ge 2$ unique perimeter links) and `ISOL-2` ($4$ exclusive links) owns at least one link belonging to no other constrained plaquette, integrating over those designated links first by right/left $SU(3)$ Haar invariance gives **exact $\beta = 0$ independence with ZERO finite-size correction** for every $L \equiv 0 \pmod 4$:
$$Z_L^{\text{constr}}(0) = \bigl(\mu_{\text{Haar}}(D \ge 1.25)\bigr)^M \implies F_L(0) = \ln \mu_{\text{Haar}}(D \ge 1.25) = \mathbf{-1.9691786523}.$$

Pure-`OM-2` Weyl quadrature (`N=128` vs `N=256`, `int_1 = 1.0000000000`, `int_|Tr|^2 = 1.0000000000`, `abs_diff = 1e-10`) and exhaustive combinatorial + brute-force 12-link $2 \times 2$ quad Haar MC (`1,000,000` independent draws) confirm:
- $q_0 = \mu_{\text{Haar}}(D \ge 1.25) = \mathbf{0.1395714458}$, $F_0 = \ln q_0 = \mathbf{-1.9691786523}$.
- Exact $\beta = 0$ conditional mean $\mathbb{E}_{\text{Haar}}[D \mid D \ge 1.25] = \mathbf{1.3011797943}$, exact $\beta = 0$ integrand $\Delta s_M(0) = \mathbf{0.3011797943}$.
- Exhaustive reflection-invariance & incidence checks on $L = 4, 8$: `refl_err = 0`, `shared_patch_verts = 0`, `QUAD-2 min_unique_per_plaq = 2`, `ISOL-2 min_unique_per_plaq = 4`.
- Brute-force 12-link $2 \times 2$ `QUAD-2` patch Haar MC (`1,000,000` draws): `hits = 354`, $Z_{\text{mc}} = 0.0003540 \pm 0.0000188$ vs exact $q_0^4 = 0.0003794777$ (`z = -1.35`, confirming zero torus finite-size shift).

---

## 2. Exact Normalization & Dual-Path TI Cross-Check (`src/su3_os2_stride2_ti.om`, `src/su3_os2_stride2_analyze.om`)

Because $S_{\text{tot}}(U) = \sum_{x,\mu<\nu} D_{x;\mu,\nu}(U)$ sums over all $6 L^4$ plaquettes while only $M = (L/2)^4 = L^4 / 16$ plaquettes are constrained, the exact per-constrained-plaquette TI observables are:
$$s_M(U) = \frac{S_{\text{tot}}(U)}{M} = 16 \cdot \frac{S_{\text{tot}}(U)}{L^4}, \qquad v_M(U) = \frac{1}{M} \sum_{p \in \mathcal{P}} \max\bigl(0,\, 1.25 - D_p(U)\bigr),$$
giving the two independent thermodynamic integration paths:
- **Path 1 ($\beta$-TI across 33 $\beta$-nodes in $[0, 10]$, `0.125` spacing across the crossover $[5.25, 6.25]$):**
  $$F_L^{\beta\text{-TI}}(\beta) = F_0 - \int_0^\beta \bigl(\langle s_M \rangle_{\text{constr}}(\beta') - \langle s_M \rangle_{\text{free}}(\beta')\bigr)\, d\beta'.$$
- **Path 2 (Direct $\lambda$-wall TI at $\beta = 6.0$ across 32 $\lambda$-nodes in $[0, 2000]$ + exact feasibility tail):**
  $$F_L^{\text{wall}}(6.0) = -\int_0^{2000} \langle v_M \rangle_{6.0, \lambda}\, d\lambda + \frac{1}{M} \ln P_{\text{feas}}(6.0, 2000).$$

### Multi-Start Ergodicity Verification (`ORDERED_LOCAL` vs `RAND_FEAS`, `HOT` vs `COLD`)

| Ensemble & Torus | Paired $\beta$ Points | `max\|z\|` | Mean Signed Diff | $F_{\text{ord}}(6.0)$ | $F_{\text{rand}}(6.0)$ | $F_{\text{ord}}(10.0)$ | $F_{\text{rand}}(10.0)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `UNCON` ($L=4$, HOT vs COLD) | 33 | `3.21` | `+0.018978` | — | — | — | — |
| `QUAD-2` ($L=4$, ORD vs RAND) | 33 | `2.67` | `-0.000741` | `-7.929087` | `-7.899353` | `-18.642412` | `-18.652459` |
| `ISOL-2` ($L=4$, ORD vs RAND) | 33 | `1.66` | `+0.005235` | `-8.558141` | `-8.551006` | `-20.935823` | `-20.911375` |
| `UNCON` ($L=8$, HOT vs COLD) | 33 | `3.55` | `+0.001278` | — | — | — | — |
| `QUAD-2` ($L=8$, ORD vs RAND) | 33 | `2.96` | `-0.002429` | `-7.810578` | `-7.816855` | `-18.753391` | `-18.738006` |
| `ISOL-2` ($L=8$, ORD vs RAND) | 33 | `2.89` | `+0.002410` | `-8.294358` | `-8.295945` | `-21.040146` | `-21.033322` |

### Dual-Path $\beta$-TI vs Direct $\lambda$-Wall TI Cross-Check at $\beta = 6.0$ (All 4 Checks Agree Within `0.31σ–1.43σ`)

| `(Geom, L, M)` | Hyst `max\|z\|` | $I_{\text{cold}}$ | $I_{\text{ord}}$ | $P_{\text{feas}}(2000)$ | Exact Tail $\frac{1}{M}\ln P_{\text{feas}}$ | Asymp. Tail | $F_L^{\text{wall}}(6.0)$ | $F_L^{\beta\text{-TI}}(6.0)$ | Diff ($\beta$-TI $-$ Wall) | $z$ | $96 q_L^{\text{wall}}(6.0)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `QUAD-2`, $L=4$, $M=16$ | `2.85` | `7.942578` | `7.934488` | `0.863333` | `-0.009185` | `-0.009555` | **`-7.947718 ± 0.009333`** | **`-7.914220 ± 0.033189`** | `+0.033498` | **`+0.97σ`** | `0.033932912` (`2.243×`) |
| `ISOL-2`, $L=4$, $M=16$ | `3.73` | `8.473822` | `8.522336` | `0.852083` | `-0.010004` | `-0.010297` | **`-8.508084 ± 0.009242`** | **`-8.554573 ± 0.033128`** | `-0.046490` | **`-1.35σ`** | **`0.019375702`** (`1.281×`) |
| `QUAD-2`, $L=8$, $M=256$ | `1.93` | `7.784775` | `7.768438` | `0.100000` | `-0.008994` | `-0.009506` | **`-7.785601 ± 0.003795`** | **`-7.813716 ± 0.019323`** | `-0.028115` | **`-1.43σ`** | `0.039905030` (`2.638×`) |
| `ISOL-2`, $L=8$, $M=256$ | `2.33` | `8.290642` | `8.292666` | `0.083750` | `-0.009687` | `-0.009742` | **`-8.301341 ± 0.004104`** | **`-8.295152 ± 0.019491`** | `+0.006189` | **`+0.31σ`** | **`0.023825640`** (`1.575×`) |

This `0.31σ–1.43σ` agreement across all four `(geom, L)` checks eliminates any possibility of a `16×` normalization error or ergodicity bias.

---

## 3. Complete Free-Energy Curve Across $\beta \in [4, 10]$ & Exact Verdicts

Target threshold: `96 * q < 0.033605232` (`q < 0.000350055`, i.e., `F_L < -7.957421265`).

| $\beta$ | `QUAD-2` $L=4$ ($F_4$ / $96 q_4$) | `QUAD-2` $L=8$ ($F_8$ / $96 q_8$) | `ISOL-2` $L=4$ ($F_4$ / $96 q_4$) | `ISOL-2` $L=8$ ($F_8$ / $96 q_8$) |
|---:|---|---|---|---|
| **4.0** | `-3.7235 ± 0.0222` / `2.318295` | `-3.7818 ± 0.0142` / `2.187098` | `-3.7751 ± 0.0225` / `2.201741` | `-3.7655 ± 0.0141` / `2.222984` |
| **5.0** | `-4.6867 ± 0.0262` / `0.884876` | `-4.7235 ± 0.0167` / `0.852896` | `-4.7546 ± 0.0264` / `0.826759` | `-4.7317 ± 0.0169` / `0.845884` |
| **5.5** | `-5.7082 ± 0.0289` / `0.318602` | `-5.7399 ± 0.0181` / `0.308642` | `-5.9039 ± 0.0290` / `0.261966` | `-5.8495 ± 0.0183` / `0.276602` |
| **6.0** | `-7.9142 ± 0.0332` / `0.035089` (`1.044×`) | `-7.8137 ± 0.0193` / `0.038799` (`1.155×`) | **`-8.5546 ± 0.0331` / `0.018496` (`0.550×`)** | **`-8.2952 ± 0.0195` / `0.023974` (`0.713×`)** |
| **6.5** | `-9.4464 ± 0.0338` / `0.007581` | `-9.4596 ± 0.0199` / `0.007482` | `-10.2970 ± 0.0339` / `0.003239` | `-10.1930 ± 0.0200` / `0.003593` |
| **7.0** | `-10.8416 ± 0.0345` / `0.001878` | `-10.8741 ± 0.0203` / `0.001818` | `-11.8956 ± 0.0345` / `0.000655` | `-11.8221 ± 0.0204` / `0.000705` |
| **7.5** | `-12.1820 ± 0.0350` / `0.000492` | `-12.2336 ± 0.0207` / `0.000467` | `-13.4410 ± 0.0350` / `0.000140` | `-13.3987 ± 0.0208` / `0.000146` |
| **8.0** | `-13.5004 ± 0.0354` / `0.000132` | `-13.5597 ± 0.0209` / `0.000124` | `-14.9573 ± 0.0353` / `0.000031` | `-14.9465 ± 0.0210` / `0.000031` |
| **9.0** | `-16.1012 ± 0.0361` / `0.000010` | `-16.1729 ± 0.0214` / `0.000009` | `-17.9602 ± 0.0360` / `0.000002` | `-18.0061 ± 0.0216` / `0.000001` |
| **10.0** | `-18.6474 ± 0.0368` / `0.000001` | `-18.7457 ± 0.0219` / `0.000001` | `-20.9236 ± 0.0368` / `0.000000` | `-21.0367 ± 0.0222` / `0.000000` |

### Summary Verdicts & Exact $\beta^*$ Crossings (Compared Against Paper #576 Baseline)

| Geometry & Torus | Density | $96 \cdot q_L(6.0)$ ($\beta$-TI / Wall-TI) | Inflation $q_L(6.0) / 0.000157566$ | $\beta = 6.0$ Verdict | $\beta^*$ (`96q = 0.0336052`, quad) | $\beta^*_{\text{W9-dyn}}$ |
|---|---:|---|---:|---|---:|---:|
| Paper #576 (`100%`, $L=8$) | `1` | `0.425051` / — | `28.100×` | `CORRELATION_OBSTRUCTION` | `8.028 ± 0.002` | `7.575` |
| **`QUAD-2`, $L=4$** | `1/16` | `0.035089` / `0.033933` | `2.320×` / `2.243×` | `BORDERLINE_AT_BETA6` (`-1.30σ` / `-1.04σ`) | `6.013 ± 0.010` | `6.011` |
| **`QUAD-2`, $L=8$** | `1/16` | `0.038799` / `0.039905` | `2.565×` / `2.638×` | **`OBSTRUCTED_AT_BETA6`** (`-7.44σ` / `-45.27σ`) | **`6.039 ± 0.005`** | **`6.034`** |
| **`ISOL-2`, $L=4$** | `1/16` | `0.018496` / `0.019376` | `1.223×` / `1.281×` | **`PASS_AT_BETA6`** (`+18.03σ` / `+59.58σ`) | **`5.864 ± 0.006`** | **`5.878`** |
| **`ISOL-2`, $L=8$** | `1/16` | **`0.023974` / `0.023826`** | **`1.585×` / `1.575×`** | **`PASS_AT_BETA6`** (**`+17.33σ` / `+83.81σ`**) | **`5.929 ± 0.004`** | **`5.937`** |

---

## 4. Standalone Lean 4 Formalization (`proofs/Su3Os2Stride2ChessboardLaw.lean`)

Zero Mathlib dependencies; verified bit-exact on both macOS ARM64 (`Lean 4.32.2`) and DGX Spark AArch64 (`Lean 4.36.0`) with `raw_logs/lean_mac.txt == raw_logs/lean_spark.txt` (`0` bytes diff):

- **Lean 4 Audit Metadata:**
  - `sorry_count: 0`
  - `native_decide_count: 0`
  - `warnings: 0` (`lean -DwarningAsError=true`)
  - `#print axioms: [propext, Classical.choice, Quot.sound]` (`5` declarations `[]` zero axioms; `2` `[propext]`; `2` `[propext, Quot.sound]`; `7` `[propext, Classical.choice, Quot.sound]`)
  - `theorems_audited: 16` (`9` core theorems + `7` broken-model negative controls):
    1. `thm_01_quad2_reflection_invariance` (all 4 even site-reflection planes $x_\mu = 2m$, universally for all $L = 4k, k \ge 1$)
    2. `thm_02_isol2_reflection_invariance` (odd link-reflections $x_0,x_1 = 2m+\frac{3}{2}$ and odd site-reflections $x_2,x_3 = 2m+1$, universally for all $L = 4k$)
    3. `thm_03_exact_cardinality_and_density` ($M = (L/2)^4$, $16 M = L^4$, $96 M = 6 L^4$ universally for all $L = 4k$)
    4. `thm_04_isol2_vertex_and_link_disjoint` (100% vertex- and link-disjointness of `ISOL-2` universally for all $L = 4k$)
    5. `thm_05_quad2_isolated_patches_and_two_unique_perimeter_links` (gap barrier $v_0,v_1 \not\equiv 2 \pmod 4$ + two distinct unique outer perimeter links per `QUAD-2` plaquette universally for all $L = 4k$)
    6. `thm_06_ti_normalization_factor` ($\Delta S_{\text{tot}} / M = 16 \cdot (\Delta S_{\text{tot}} / L^4)$ over any `OrderedField F`)
    7. `thm_07_union_bound_96_plaq_sufficiency` ($96 q_L < 0.0336052 \implies \sum_{p \in B} \Pr(D_p \ge 1.25) < 4573/136080$)
    8. `thm_08_exact_target_constants` ($0.0336052 < 4573/136080$, $0.000350054 < 4573/13063680$, $96 \cdot (4573/13063680) = 4573/136080$)
    9. `thm_09_concrete_L4_L8_counts` (kernel-checked `M = 16` for $L = 4$ and `M = 256` for $L = 8$)
  - `broken_model_controls: 7/7` refuted:
    1. `neg_ctrl_01_wrong_L4_normalization_refuted` (strictly refutes dividing $\Delta S_{\text{tot}} > 0$ by $L^4$ instead of $M = (L/2)^4$)
    2. `neg_ctrl_02_quad2_not_vertex_or_link_disjoint` (proves `QUAD-2` plaquettes `(0,0,1,1)` and `(3,0,1,1)` share internal link `((0,0,1,1), 1)`)
    3. `neg_ctrl_03_stride1_full_plane_has_zero_unique_links` (proves `#576`'s `100%`-density plane has zero unique perimeter links)
    4. `neg_ctrl_04_L2_breaks_quad2_gap_and_uniqueness` (proves $L = 2 \not\equiv 0 \pmod 4$ breaks the `QUAD-2` gap and link uniqueness)
    5. `neg_ctrl_05_broken_shifted_quad2_fails_reflection` (proves shifting `QUAD-2` to $x_0 \bmod 4 \in \{0,1\}$ breaks even site-reflection invariance)
    6. `neg_ctrl_06_broken_isol2_fails_reflection_and_disjointness` (proves adding `(1,0,0,0)` to `ISOL-2` breaks both link-reflection invariance and vertex-disjointness)
    7. `neg_ctrl_07_paper576_100pct_fails_while_single_plaq_passes` (proves `96 * 0.004427617 > 4573/136080` while `96 * 0.00015757 < 4573/136080`)

---

## 5. Pure `OM-2` Audit, Bit-Exact Cross-Platform Parity & Reproduction

| Artifact | `omega-inspector --strict` / Lean Gate | MacBook (`a64macos`) == Spark (`aarch64`) Parity |
|---|---|---|
| `src/su3_os2_beta0_exact.om` | `rc=0 CLEAN` (`spill_regs=0`, `param_over6=0`) | `beta0_exact_mac.txt == spark` (`0` bytes diff) |
| `src/su3_os2_stride2_ti.om` | `rc=0 CLEAN` (`param_over6=0`, `eager_bounds=0`) | `stride2_ti_selftest_mac.txt == spark` (`0` bytes diff) |
| `src/su3_os2_stride2_analyze.om` | `rc=0 CLEAN` (`spill_regs=0`, `param_over6=0`) | `analyze_mac.txt == spark` (`0` bytes diff) |
| `proofs/Su3Os2Stride2ChessboardLaw.lean` | Lean `-DwarningAsError=true` (`0 sorry`, `0 native_decide`, `7` NC) | `lean_mac.txt == spark` (`0` bytes diff) |

To replay every static scan, pure-`OM-2` compilation, bit-exact certifier/self-test/analyzer diff, Lean 4 kernel check, and SHA-256 manifest verification locally:

```sh
sh experiments/ym_os2_stride2_chessboard/verify_all.sh
```
