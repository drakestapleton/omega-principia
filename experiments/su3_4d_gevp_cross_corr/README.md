# 4D SU(3) Blinded $8 \times 8$ Cross-Correlation GEVP & Two-Spacing Holdout Test

## What This Unlocks

Instead of just picking the cleanest single Wilson loop off a rack (`P05` vs baseline `P03`), **this experiment mixes all 8 spatial scalar ($0^{++}$) loop probes together using their full cross-correlation matrix**, learns the optimal weights strictly on discovery chains, freezes those weights behind a SHA-256 hash, and tests the combined detector on fresh untouched gauge configurations at **two matched-volume lattice spacings** ($\beta = 5.75, L = 10$ and $\beta = 5.85, L = 12$).

Think of adjusting 8 microphones in an echo chamber:
- **Within both lattice spacings:** Omega's blinded `3×3` whitened-Jacobi GEVP suppresses short-distance excited contamination even more sharply than the best individual loop (`z = 8.67` at $\beta = 5.75$ and `z = 10.00` at $\beta = 5.85$ vs baseline `P03`, and `z = 3.58` / `z = 2.01` vs the winning single menu probe), while **all three arms converge cleanly to the exact same outward decay plateau** (`z = 0.23` at $\beta = 5.75$, `z = -0.43` at $\beta = 5.85$). Inside this 8-probe scalar bank, Omega built a cleaner detector for the **same $0^{++}$ state** (`BETTER_DETECTOR_SAME_STATE`), finding zero evidence of a hidden lower-energy branch missed by `P03`.
- **Across spacings (honest scaling boundary):** Holding loop radii fixed in lattice units ($R \in \{1, 2, 3\}$) across $\beta = 5.75 \to 5.85$ causes $a m_{\mathrm{plateau}}$ to rise (`0.598 ± 0.106` to `0.879 ± 0.164`) instead of shrinking monotonically with $a$ (`cross_spacing_physical_scaling_law`), directly diagnosing why fixed-lattice-unit operators inside the $\beta = 5.75$ Wilson-action scalar dip cannot support continuum extrapolation without scaling operator radii with $r_0 / a$.

## Single Reproduction Command

```sh
sh experiments/su3_4d_gevp_cross_corr/verify_all.sh
```

This single command audits both `.om` programs with `omega-inspector scan --strict`, compiles and runs the pure-`OM-2` trainer & 3-arm evaluator, checks `SHA256SUMS.txt` across all archived and Spark chains (`su3_b575_L10`, `su3_b585_L12`, `haar_b0_L8`), verifies all 44 Lean 4 theorems with `#print axioms`, and validates the independent Python $8\times 8$ GEVP and jackknife oracle (`< 2e-5` parity) against `witness.json`.

## Summary Scorecards Across Two Lattice Spacings + Haar Null Control

| Ensemble | Box ($L/r_0$) | GEVP Rank / $\lambda_1$ | Menu Winner | Holdout `step_0->1` ($\Delta m_{\mathrm{B-G}}$) | Holdout `fit_[0..tmax]` ($\Delta m_{\mathrm{B-G}}$) | Outward Plateau `fit_[1..tmax]` ($\Delta m_{\mathrm{B-G}}$) | Arvesen `max|z|` (GEVP) | Objective Verdict |
|---|---|---|---|---:|---:|---:|---:|---|
| **Haar $\beta = 0, L = 8$** (`320` disc) | Null control | `rank=5`, $\lambda_1 = 0.0397 \pm 0.0213$ | `NA` | — | — | — | `1.3938` (`SNR1=1.82`) | **`NO_SIGNAL_REJECTED`** |
| **Coarse $\beta = 5.75, L = 10$** (`800 + 800` cfgs) | `3.039` ($r_0/a = 3.2909$) | `rank=3`, $\lambda_1 = 0.3643 \pm 0.0177$ | `P01` ($R=2, n=6$) | `+0.1298 ± 0.0150` (**`z = 8.67`**) | `+0.0983 ± 0.0234` (**`z = 4.20`**) | `0.6022` vs `0.5983` (**`z = 0.23`**) | `1.2195` ($\chi^2/\mathrm{dof}=0.63$) | **`BETTER_DETECTOR_SAME_STATE`** |
| **Medium $\beta = 5.85, L = 12$** (`640 + 640` cfgs) | `2.955` ($r_0/a = 4.0604$) | `rank=3`, $\lambda_1 = 0.3844 \pm 0.0070$ | `P05` ($R=3, n=10$) | `+0.2197 ± 0.0220` (**`z = 10.00`**) | `+0.1627 ± 0.0178` (**`z = 9.16`**) | `0.8620` vs `0.8791` (**`z = -0.43`**) | `1.4328` ($\chi^2/\mathrm{dof}=0.62$) | **`BETTER_DETECTOR_SAME_STATE`** |

### GEVP Combination vs. Winning Single Menu Probe

- At **$\beta = 5.75, L = 10$**, the frozen 8-probe combination outperforms best single menu probe `P01` on `step_0->1` ($\Delta m = 0.0435 \pm 0.0121$, `z = 3.58`) while landing on the identical plateau (`0.6069` vs `0.5983`, `z = 0.66`).
- At **$\beta = 5.85, L = 12$**, GEVP edges `P05` at `step_0->1` (`z = 2.01`) and gives identical full/outward fits (`z = 0.23` on `[0..4]`, `z = -1.59` on `[1..4]`), demonstrating that `P05` already saturated most of the variational gain within `R <= 3`.

## Provenance & Honest Physical Boundaries

- **Imported (`I-1..I-4`):** Wilson action & finite-box periodic transfer matrix, reflection positivity, Necco–Sommer $r_0/a(\beta)$ scale setting (`3.2909` at `5.75`, `4.0604` at `5.85`), and independent-chain jackknife / Student-$t$ / Arvesen U-stat assumptions.
- **Omega-Established (`O-1..O-6`):** Live 16-chain Spark Grace-CPU generation at $\beta = 5.75, L = 10$ (`unit_err = 0.000000`, `HOT_VS_COLD z = 0.0780`), blinded pure-`OM-2` 8×8 GEVP + SHA-256 freeze, 3-arm untouched holdout parity against Python (`< 2e-5`), honest cross-spacing failure of fixed-$R$ $a m$ monotonicity, and 44 `Init`-only Lean 4 theorems.
- Full math, raw tables, per-chain notes, and imported-vs-established provenance ledger: [`DERIVATION.md`](DERIVATION.md) · Machine-readable summary: [`witness.json`](witness.json).

## Lean 4 Formal Verification Receipt

- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- file: `proofs/Su3GevpVariationalLaw.lean`
- theorem_count: 44
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext]
- negative_controls: 5 broken-model refutations refuted/rejected (`neg_ctrl_nonpositive_weight_beats_ground_state`, `neg_ctrl_rank_collapsed_subspace_misses_ground`, `neg_ctrl_uncentered_vev_mimics_zero_mass`, `neg_ctrl_negative_noise_eig_breaks_pd`, `neg_ctrl_zero_corr_haar_trivial`)

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. Reproduced in full by `sh experiments/su3_4d_gevp_cross_corr/verify_all.sh`.
