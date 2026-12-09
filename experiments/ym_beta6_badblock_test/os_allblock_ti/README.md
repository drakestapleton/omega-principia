<!-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception -->

# Direct All-Block Osterwalder–Seiler Site-Reflection Chessboard Test (`os_allblock_ti`)

**Execution Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, zero GB10 GPU usage; 100% DGX Spark 16-core Grace CPU `taskset -c 0-9,12-17 nice -n 10`, with bit-exact MacBook ARM64 replay parity).
**Pure Seeded `OM-2` Suite:** 3 standalone `.om` programs (`omega-inspector scan --strict --json` `rc=0 CLEAN` on all 3), zero C/GCC/Python/CUDA/Wolfram, `1,048` Spark Grace CPU runs across periodic even tori $L = 4$ ($M = 16$ blocks) and $L = 8$ ($M = 256$ blocks).

---

## What This Unlocks (Plain-English Summary)

When proving a lattice gauge mass gap via Osterwalder–Seiler reflection positivity, a bad-block event needs a per-block probability smaller than Paper #573's threshold $c = 4573/136080 \approx 0.0336052$.
Previously, dividing a single $2^4$ block into $96$ separate plaquettes and applying a $96\times$ union bound left a $96\times$ gap between what a computer could sample and what the proof actually needed.

**What this test does instead is test the real block event directly — with zero $96\times$ union bound — on every $2^4$ site-reflection cell of the periodic 4D torus simultaneously (`M = (L/2)^4 = L^4 / 16`).**
Think of tiling a 4D hypercube with alternating $2^4$ rooms. Two natural ways to draw a room's bad-plaquette check give dramatically different physics:

1. **Disjoint `OS-96` ($\tilde{B}_b^{96}$, 96 plaquettes/cell):** Each cell owns only the 96 plaquettes anchored at its interior/even-origin points ($x \in \prod_\mu \{2b_\mu, 2b_\mu + 1\}$), partitioning all $6 L^4$ lattice plaquettes cleanly with zero overlap. Because cells cannot reuse a neighbor's defect, **disjoint `OS-96` clears Paper #573's threshold directly at $\beta = 6.0$** on both $L = 4$ ($p_4 = 0.020884 \pm 0.000201 = 0.6215\times c$, crossing $\beta^* = 5.888 \pm 0.014$) and $L = 8$ ($p_8 = 0.025643 \pm 0.000131 = 0.7631\times c$, crossing $\beta^* = 5.941 \pm 0.009$), verified within `< 1σ` by two completely independent thermodynamic integration (TI) paths.
2. **Closed `OS-CELL` ($B_b^{\text{cell}}$, 216 plaquettes/cell):** Including all boundary faces and 2D ridges of $[2b_0, 2b_0+2]^4$ makes each cell reflection-invariant and strictly contains $\tilde{B}_b^{96}$, so $(p_L^{\text{OS-CELL}})^{|T|}$ would unconditionally bound every subset $T$. Even though a single unconstrained cell rarely goes bad ($P_1^{\text{cell}}(6.0) = 0.02863$ on $L=4$, $0.03334$ on $L=8$), **constraining all $M$ closed cells at once triggers cooperative ridge sharing:** 90–97% of cells place their maximum plaquette defect on a shared 2D ridge (`n_uniq = 0.275–0.341`), letting 3–4 neighboring cells share one single defect. That slashes the effective action cost by ~4x and pushes $p_L^{\text{OS-CELL}}(6.0) \approx 0.244\text{--}0.278$ (`7.3x–8.3x` above $c$, `OBSTRUCTED_AT_BETA6`).

That pinpoints the exact mathematical tradeoff: **site-reflection closed cells (`OS-CELL`) cannot pass the all-block chessboard test via naive $B_b^{\text{cell}}$ reflection alone because of 2D-ridge sharing (`n_uniq ~ 0.3`), whereas the exact 96-plaquette partition (`OS-96`) clears $c = 4573/136080$ cleanly on both $4^4$ and $8^4$ at $\beta = 6.0$** (consistent with `ym-badblock-gb10`'s finding that unconstrained $B_b^{96}$ pairs factorize to $R \approx 1.085$ while $B_b^{\text{cell}}$ pairs inflate by $R \approx 5.72$).

---

## Pure `OM-2` Engine, Exact Normalization & Gate Summary

| Artifact / Check | Scope / Details | MacBook ARM64 | DGX Spark Grace CPU | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| `src/su3_osblock_beta0_exact.om` | Weyl Haar quadrature ($N=128, 256$), `OS-96` & `OS-CELL` cell geometry certifier, full-torus Haar MC | `CLEAN`, `PARITY_0_DIFF` | `CLEAN`, `OSBLOCK_BETA0_EXACT_PASS=1` | `PASS` |
| `src/su3_osblock_ti.om` | Exact detailed-balance OR + Metropolis `UNCON` / `CON_HARD` / `WALL_TI` (`1,048` Spark runs) | `CLEAN`, `PARITY_0_DIFF` | `CLEAN`, `OSBLOCK_SELF_TEST PASS` | `PASS` |
| `src/su3_osblock_analyze.om` | Dual-TI Simpson/quadratic + trapezoidal integrator, exact quadratic SE propagation, ergodicity & crossing verifier | `CLEAN`, `PARITY_0_DIFF` | `CLEAN`, `ANALYZE_SELF_TEST PASS` | `PASS` |
| Integrity (`all_runs_summary.txt`) | `lines=1048`, `M = L^4 / 16` (`16` for $L=4$, `256` for $L=8$) checked on every row | `unit_errs=0`, `viol_errs=0`, `norm_errs=0` | `unit_errs=0`, `viol_errs=0`, `norm_errs=0` | `PASS` |
| Live GB10 GPU Telemetry | Strictly forbidden by `ym-osblock-ti` compute rule to protect cores 10–11 & GB10 VFIO jobs | `NOT_RUN` | `NOT_RUN` (`XID_DELTA=N/A`) | `CPU_ONLY` |
| Continuum / Larger Volume ($L > 8$) / Lean | Beyond periodic $L = 4, 8$ scope (Lean proof is in `ym-badblock-gb10`) | `NOT_RUN` | `NOT_RUN` | `NOT_RUN` |

---

## 1. Exact Cell Geometry & $\beta = 0$ Haar Baseline (`su3_osblock_beta0_exact.om`)

- **Weyl Reduced-Haar Check:** `int_1=1.0000000000`, `int_absTr2=1.0000000000`, grid convergence `q0_N128=0.1395714457` vs `q0_N256=0.1395714458` (`abs_diff=0.0000000001`).
- **Independent Plaquette Reference at $\beta = 0$ ($\delta = 1.25$):**
  - `q0_1p = 0.1395714458`
  - `OS-96`: $p_{\text{indep},96} = 1 - (1 - q_0)^{96} = 0.9999994597 \implies F_0^{\text{indep}}(96) = -0.0000005403$
  - `OS-CELL`: $p_{\text{indep},\text{cell}} = 1 - (1 - q_0)^{216} = 1.0000000000 \implies F_0^{\text{indep}}(\text{cell}) = 0.0000000000$
- **Lattice Geometry Certification ($L = 4$ `M = 16`, $L = 8$ `M = 256`):**
  - `OS-96`: `plaq_per_blk=96` (`int24=24, face=48, ridge=24`), exact disjoint cover `min_blk_cov=1, max_blk_cov=1`, `subset_err=0` ($B_b^{96} \subset B_b^{\text{cell}}$).
  - `OS-CELL`: `plaq_per_blk=216` (`int24=24, face=96, ridge=96`), `min_blk_cov=1, max_blk_cov=4`, exact 4-direction even-plane reflection invariance `refl_err=0`.
- **Full-Torus Exact Haar Monte Carlo ($\beta = 0$):**
  - $L = 4$ (`4,000` configs, `64,000` block samples): `fail_96=0`, `fail_cell=0`, `P_feas_96=1.0000000000`, `mean_maxD_96=1.3744272391`, `mean_maxD_cell=1.3953312998`, `mean_cnt_96=13.3864062500`, `mean_cnt_cell=30.1345781250`.
  - $L = 8$ (`400` configs, `102,400` block samples): `fail_96=0`, `fail_cell=0`, `P_feas_96=1.0000000000`, `mean_maxD_96=1.3742244691`, `mean_maxD_cell=1.3949418069`, `mean_cnt_96=13.4148730469`, `mean_cnt_cell=30.1791894531`.

---

## 2. Dual-Path TI Results at $\beta = 6.0$ ($c = 4573/136080 = 0.033605232$, $F_{\text{tgt}} = -3.393073503$)

Both integration paths enforce exact $M = (L/2)^4 = L^4 / 16$ normalization:
- **Path 1 (`WALL_TI` at $\beta = 6.0$):** 37-point $\lambda$-grid on $[0, 3000]$ (dense in $[0, 300]$, including exact panel boundary $\lambda = 2000$), averaged over `COLD` heating ($0 \to \lambda_{\max}$) and `CON` cooling ($\lambda_{\max} \to 0$) with exact tail $\frac{1}{M}\ln P_{\text{feas}}(\lambda_{\max})$.
- **Path 2 ($\beta$-TI across $[0, 8.5]$):** 33-point $\beta$-grid (`0.125` spacing across $[5.0, 6.5]$), integrating $-\int_0^\beta (\langle s_M\rangle_{\text{con}} - \langle s_M\rangle_{\text{free}})\, d\beta'$ from exact Haar $F_0$ using composite quadratic/Simpson quadrature and exact quadratic-weight SEs.

| $L$ ($M$) | Event | $F_{\text{wall}}$ ($\lambda_{\max}=3000$) | $F_{\text{wall}}$ ($\lambda_{\max}=2000$) | $p_L^{\text{wall}}(6.0)$ | $F_{\beta}$ ($\beta$-TI quad) | $p_L^{\beta}(6.0)$ | $z_{\text{dual}}$ | $p_L^{\text{wall}} / c$ | Verdict at $\beta=6.0$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $4$ ($16$) | `OS-96` | `-3.868767 +/- 0.009613` | `-3.868531 +/- 0.009621` | `0.020884 +/- 0.000201` | `-3.816847 +/- 0.053062` | `0.021997 +/- 0.001167` | `0.963σ` | `0.6215x` | `PASS_AT_BETA6` |
| $8$ ($256$) | `OS-96` | `-3.663484 +/- 0.005113` | `-3.664735 +/- 0.005145` | `0.025643 +/- 0.000131` | `-3.648627 +/- 0.037252` | `0.026027 +/- 0.000970` | `0.395σ` | `0.7631x` | `PASS_AT_BETA6` |
| $4$ ($16$) | `OS-CELL` | `-1.281127 +/- 0.005337` | `-1.281368 +/- 0.005340` | `0.277724 +/- 0.001482` | `-1.280264 +/- 0.056655` | `0.277964 +/- 0.015748` | `0.015σ` | `8.2643x` | `OBSTRUCTED_AT_BETA6` |
| $8$ ($256$) | `OS-CELL` | `-1.411864 +/- 0.003156` | `-1.411852 +/- 0.003157` | `0.243689 +/- 0.000769` | `-1.428019 +/- 0.036441` | `0.239783 +/- 0.008738` | `0.442σ` | `7.2515x` | `OBSTRUCTED_AT_BETA6` |

### `WALL_TI` Convergence & Heating/Cooling Hysteresis at $\beta = 6.0$

| $L$ | Event | $F_{\text{cold}}$ ($0 \to 3000$) | $F_{\text{con}}$ ($3000 \to 0$) | $\max_{\lambda} z_{\text{hyst}}$ | $P_{\text{feas}}(2000)$ | $P_{\text{feas}}(3000)$ | $P_{\text{cell}}(3000)$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $4$ | `OS-96` | `-3.852632 +/- 0.013550` | `-3.884903 +/- 0.013640` | `2.440σ` | `0.860000` | `0.908750` | `0.993750` |
| $8$ | `OS-96` | `-3.659159 +/- 0.007180` | `-3.667809 +/- 0.007283` | `3.783σ` | `0.064583` | `0.202083` | `0.993677` |
| $4$ | `OS-CELL` | `-1.282341 +/- 0.007770` | `-1.279914 +/- 0.007320` | `1.817σ` | `0.983750` | `0.992500` | `0.998359` |
| $8$ | `OS-CELL` | `-1.411762 +/- 0.004432` | `-1.411965 +/- 0.004494` | `3.402σ` | `0.662500` | `0.760417` | `0.997982` |

*(On $L = 8$, only single intermediate $\lambda$ points hit naive `3.4–3.8σ` without $\tau_{\text{int}}$ correction; the integrated $F_{\text{cold}}$ vs $F_{\text{con}}$ endpoints agree to `0.0086` on `OS-96` and `0.00020` on `OS-CELL`!)*

---

## 3. Physical Diagnostics at $\beta = 6.0$: Why `OS-CELL` Obstructs While `OS-96` Clears

| $L$ | Event | Unconstrained $P_1(6.0)$ | Constrained $p_L^{\beta}(6.0)$ | `n_ge` ($D \ge 1.25$ / cell) | `n_uniq` (distinct / cell) | `bdry_max` | `ridge_max` | `bdry_any` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $4$ | `OS-96` | `0.012640 +/- 0.000322` | `0.021997 +/- 0.001167` | `1.023984` | `1.023984` | `0.785000` | `0.293594` | `0.789297` |
| $8$ | `OS-96` | `0.014893 +/- 0.000293` | `0.026027 +/- 0.000970` | `1.032654` | `1.032654` | `0.780701` | `0.283484` | `0.786011` |
| $4$ | `OS-CELL` | `0.028625 +/- 0.000763` | `0.277964 +/- 0.015748` | `1.054219` | `0.274531` | `0.997891` | `0.974375` | `0.999766` |
| $8$ | `OS-CELL` | `0.033341 +/- 0.000723` | `0.239783 +/- 0.008738` | `1.211377` | `0.341479` | `0.991919` | `0.897766` | `0.994397` |

- **Disjoint `OS-96`:** Disjointness prevents cells from sharing plaquettes (`n_uniq == n_ge = 1.024–1.033`). Constrained configurations still favor links sitting on cell boundaries (`~78%` `bdry_max`, `~28–29%` `ridge_max`) because one boundary link enters neighboring cells' plaquettes softly, nudging $p_L^{\text{OS-96}}$ from `P1_96 = 0.0149` up to `0.0256` (`1.72x`), still safely `< c = 0.0336052`.
- **Overlapping `OS-CELL`:** Every cell contains the closed outer 2D ridges ($4$ cells per ridge plaquette). Under the global all-block constraint, `97.4%` ($L=4$) / `89.8%` ($L=8$) of cells place their $\max D_p$ on a shared 2D ridge (`n_uniq = 0.275` on $L=4$, `0.341` on $L=8$), cutting the defect budget by ~$3\text{--}4\times$ and elevating $p_L^{\text{OS-CELL}}$ to `0.244–0.278` (`7.3x–9.7x` above unconstrained `P1_cell`).

---

## 4. Exact $\beta^*$ Crossings & High-$\beta$ ($\beta \ge 7.0$) Metastability Audit

| $L$ | Event | Crossing $\beta^*$ ($\beta$-TI) | $\max z_{01}$ ($\beta \le 6.5$) | $\max z_{01}$ ($\beta > 6.5$) | $\max z_{02}$ ($\beta > 6.5$) | $\beta = 8.5$ Resolution (`F_init0 / F_init1 / F_init2` vs `WALL_TI`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $4$ | `OS-96` | `5.8883 +/- 0.0139` | `2.265σ` | `11.666σ` | `28.412σ` | Erg. up to $6.5$; at $8.5$, `F_wall=-10.094 +/- 0.027` (`hyst_z=10.13σ`) vs `F_beta=-10.412` (`z_dual=4.78σ`) |
| $8$ | `OS-96` | `5.9409 +/- 0.0086` | `3.040σ` (at $\beta=0$) | `9.966σ` | `43.673σ` | Erg. up to $6.5$ (`z01=0.65σ, z02=1.48σ` at $6.0$); crosses `c` strictly inside ergodic regime |
| $4$ | `OS-CELL` | `8.4554 +/- 0.0531` *(artifact)* | `3.432σ` | `11.535σ` | `15.010σ` | **`WALL_TI(8.5)`: `F_wall=-3.3233 +/- 0.0119` (`p=0.03603 > c`)** (`F_cold=-3.273, F_con=-3.374`, `F_init2=-3.179`) -> **stays $> c$** |
| $8$ | `OS-CELL` | `7.7304 +/- 0.0308` *(metastable)* | `2.329σ` | `48.152σ` | `57.092σ` | At $8.5$: `F_init0=-5.172, F_init1=-4.029, F_init2=-3.358` (`> F_tgt`); `WALL_TI` `F_cold=-3.583, F_con=-4.028` (`hyst_z=23.57σ, z_dual=18.54σ`) |

**Key High-$\beta$ Finding:** For `OS-96`, $\beta^* = 5.888$ ($L=4$) and $\beta^* = 5.941$ ($L=8$) occur completely inside the ergodic $\beta \le 6.5$ window where all three starts (`ORDERED_INTERIOR`, `RANDOM_FEAS`, `ORDERED_SHARED`) and $\lambda$-wall TI agree seamlessly. Above $\beta = 7.0$, both ensembles exhibit strong shared-corner metastability (`up to 57.1σ`) because `ORDERED_SHARED` places single corner links across 4 (`OS-96`) or 8 (`OS-CELL`) neighboring blocks, creating a lower-action metastable valley that local `init=0` / `init=1` trajectories tunnel into only partially. On $L=4$, direct $\beta = 8.5$ `WALL_TI` confirms `OS-CELL` never crosses $c = 0.0336052$ even at $\beta = 8.5$ (`p_wall = 0.03603 +/- 0.00043 > c`); on $L = 8$, the $\beta = 8.5$ branch split (`F_init2 = -3.358 > -3.393` vs `F_cold = -3.583` vs `F_con = -4.028`) is reported explicitly without overclaiming a clean `OS-CELL` crossing.

---

## Reproducible Verification

```sh
sh experiments/ym_beta6_badblock_test/os_allblock_ti/verify_all.sh
```

Verifies `omega-inspector scan --strict --json` (`rc=0 CLEAN`) on all 3 pure `OM-2` files, recompiles all 3 binaries, checks exact `0`-byte replay diffs for `beta0_exact`, `osblock_ti self-test`, `analyze self-test`, and full 1,048-run `su3_osblock_analyze` output, asserts MacBook == Spark parity across all 4 outputs, and verifies `SHA256SUMS.txt`.
