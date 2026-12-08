# Mathematical Derivation, Blind Held-Out Design, and Provenance Ledger

## 1. Continuum 4D Massive Abelian ($F_{12}$) Formulation

I study the free massive Euclidean Abelian vector (Proca) field of mass $m = 1$ in continuous $\mathbb{R}^4$, with no spacetime lattice, mesh spacing, or continuum-limit extrapolation. At Euclidean time slice $t \ge 0$, I average the magnetic field component $F_{12}(t, \mathbf{x})$ over a fixed spatial Gaussian profile of width $\sigma = 1$:

$$Y_t = \int_{\mathbb{R}^3} d^3\mathbf{x}\, g_\sigma(\mathbf{x})\, F_{12}(t, \mathbf{x}), \qquad \hat{g}_\sigma(\mathbf{k}) = e^{-\sigma^2 |\mathbf{k}|^2 / 2}, \qquad X_t = \frac{Y_t}{\sqrt{\operatorname{Var}(Y_t)}}.$$

In four-dimensional momentum space $(k_0, \mathbf{k}) \in \mathbb{R} \times \mathbb{R}^3$, the transverse-spatial components of $F_{12} = \partial_1 A_2 - \partial_2 A_1$ contribute weight $k_1^2 + k_2^2$ to the spectral density. Integrating isotropically over $\mathbf{k} \in \mathbb{R}^3$ and closing the $k_0$ contour around the single positive-energy pole $\omega(\mathbf{k}) = \sqrt{|\mathbf{k}|^2 + m^2}$ gives the exact unnormalized two-point correlator at Euclidean time separation $t \ge 0$:

$$G(t) = \int_0^{\infty} dk\, \frac{k^4\, e^{-\sigma^2 k^2}}{\sqrt{k^2 + m^2}}\, e^{-t \sqrt{k^2 + m^2}}, \qquad \rho(t) = \frac{G(t)}{G(0)}.$$

At $m = 1$, $\sigma = 1$, $k_{\max} = 16$ suffices because $k^4 e^{-256} < 10^{-106}$ renders the tail strictly negligible far below IEEE-754 `binary64` precision. Both pure seeded `OM-2` (`omega_proca4d_exact_search.om`) and the independent Python oracle (`verify_continuum_4d.py`) agree to $< 10^{-8}$ (`N=4000` vs `N=8000` Simpson refinement differs by $< 10^{-12}$):

| $t$ | $\rho(t)$ | $t$ | $\rho(t)$ |
|---:|---:|---:|---:|
| $0$ | `1.000000e+0` | $5$ | `5.489518e-4` |
| $1$ | `1.867187e-1` | $8$ | `1.141612e-5` |
| $2$ | `3.895876e-2` | $9$ | `3.309930e-6` |
| $3$ | `8.850638e-3` | $16$ | `8.689655e-10` |
| $4$ | `2.147766e-3` | $17$ | `2.786285e-10` |

## 2. Exact Mehler / Hermite Sector Expansion and Starting Tie

Because $(X_0, X_t)$ is jointly standard Gaussian with covariance $\rho(t) \in (0, 1)$, Mehler's formula diagonalizes the centered Euclidean transfer operator in the probabilist Hermite basis $H_n(x)$:

$$\mathbb{E}[H_n(X_0) H_m(X_t)] = n!\, \rho(t)^n\, \delta_{nm}.$$

Every square-integrable, mean-zero, even-parity observable $f(X) = \sum_{k=1}^{\infty} c_{2k} H_{2k}(X)$ has variance $\sum_{k=1}^{\infty} (2k)!\, c_{2k}^2$ and normalized connected two-point function:

$$C_f(t) = \frac{\mathbb{E}[f(X_0) f(X_t)]}{\operatorname{Var}(f(X_0))} = \frac{\sum_{k=1}^{\infty} w_{2k}\, \rho(t)^{2k}}{\sum_{k=1}^{\infty} w_{2k}}, \qquad w_{2k} = (2k)!\, c_{2k}^2 \ge 0.$$

The starting probe `P0_H4_start` ($H_4(X) = X^4 - 6X^2 + 3$) and target probe `P1_H2_target` ($H_2(X) = X^2 - 1$) are strictly tied at a single instant after unit-variance normalization ($\mathbb{E} = 0$, $\operatorname{Var} = 1$, even symmetry $X \mapsto -X$), yet separate strictly at every positive time separation $t \ge 1$:

$$C_{H_4}(t) = \rho(t)^4 < \rho(t)^2 = C_{H_2}(t), \qquad m_{\mathrm{eff}}^{(H_4)}(t) = -\ln\frac{\rho(t+1)^4}{\rho(t)^4} = 2\, m_{\mathrm{eff}}^{(H_2)}(t).$$

The closed-form non-polynomial even probes included in the 14-probe benchmark use cancellation-free Gaussian moment identities (checked at $t=16$ where $\rho \approx 8.69\times 10^{-10}$):

1. Centered Gaussian probe $f_a(X) = e^{-a X^2} - (1+2a)^{-1/2}$ ($a > 0$, $d = 1 + 2a$, $\varepsilon = 4a^2 r^2$):
   $$\operatorname{Cov}(f_a(X_0), f_a(X_t)) = \frac{1}{\sqrt{d^2 - \varepsilon}} - \frac{1}{d} = \frac{\varepsilon}{d\sqrt{d^2-\varepsilon}\bigl(d + \sqrt{d^2-\varepsilon}\bigr)}.$$
2. Centered cosine probe $g_\omega(X) = \cos(\omega X) - e^{-\omega^2 / 2}$ ($\omega > 0$):
   $$C_{g_\omega}(t) = \frac{\cosh(\omega^2 \rho(t)) - 1}{\cosh(\omega^2) - 1} = \frac{\sinh^2(\omega^2 \rho(t) / 2)}{\sinh^2(\omega^2 / 2)}.$$

In `src/omega_proca4d_exact_search.om`, IEEE-754 `bitcast` binary64 exponent extraction inside `fLog` avoids precision collapse down to $C_{H_4}(16) \approx 5.7\times 10^{-37}$, giving exact agreement with Python: `P0_H4_start` gives `5.457 / 4.952 / 4.550` (asymptotic `4`), while `P1_H2_target` gives `2.728 / 2.476 / 2.275` (asymptotic `2`).

## 3. Reflection-Positivity Spectral Dominance and Blind Discovery Protocol

Because reflection positivity in the free even sector guarantees non-negative Hermite spectral weights $w_{2k} \ge 0$ and $0 < \rho(t) < 1$ implies $\rho(t)^{2k} \le \rho(t)^2$ for every $k \ge 1$, every admissible even probe has normalized correlator bounded above by the slowest rate-2 mode $\rho(t)^2$ (equivalently, its asymptotic effective decay rate is bounded below by the $H_2$ rate), as proven in Lean (`rp_even_spectral_dominance_le` and `rp_even_spectral_dominance_strict`):

$$C_f(t) = \frac{\sum_{k \ge 1} w_{2k} \rho(t)^{2k}}{\sum_{k \ge 1} w_{2k}} \le \rho(t)^2 \implies -\frac{1}{t}\ln C_f(t) \ge -\frac{2}{t}\ln \rho(t).$$

Specifically, `rp_even_spectral_dominance_le` proves that for any reflection-positive non-negative weights $w_2, w_4, w_6 \ge 0$ and $0 < r < 1$:

$$w_2 r^2 + w_4 r^4 + w_6 r^6 \le (w_2 + w_4 + w_6) r^2,$$

with strict inequality (`rp_even_spectral_dominance_strict`) whenever $w_4 > 0$ or $w_6 > 0$. Equivalently, no admissible even probe can decay slower than the $H_2$ sector, whereas if non-positive weights were permitted (`neg_ctrl_nonpositive_weight_beats_spectral_floor`), or if the constant $H_0$ sector were unsubtracted (`neg_ctrl_uncentered_constant_spoils_decay`), the spectral floor would break immediately.

### Blind Noisy-Correlator Discovery Modes (`omega_blind_heldout_discovery.om`)

To test whether Omega recognizes the slower signal without seeing the analytic formula, `omega_blind_heldout_discovery.om` enforces a strict code-level separation between truth generation (which uses `proca_G` / `g_rho` / `g_c*` and adds correlated/uncorrelated Gaussian sampling noise) and the two blind selectors inside `note BLIND SELECTORS ... note EXPERIMENTS & ADVERSARIAL CONTROLS`:

1. **Mode 1 — Blind Discrete 14-Probe Selection:** Receives only 14 noisy training correlators $\hat{C}_i(t)$ on $t \in \{1, 2, 3\}$ with estimated standard errors $\hat{\sigma}_i(t)$. An empirical signal-to-noise positivity gate ($\hat{C}_i(t) > 5 \hat{\sigma}_i(t)$), strict Hankel/convexity gate, and short-distance decay ranking select one frozen index $i^*$ per trial and evaluate $i^*$ on held-out $t \in \{4, 5, 8, 9\}$. Across 200 independent Monte Carlo trials at relative noise `1e-4`, `1e-3`, and `1e-2`, Mode 1 recovers the rate-2 sector in `200/200` trials at every noise tier (`mean_meff4 = 2.728362`, `2.728256`, `2.729290`).
2. **Mode 2 — Blind $3 \times 3$ Generalized Eigenvalue Problem (GEVP):** Receives only noisy $3 \times 3$ correlator matrices $C(0), C(1), C(2)$ measured in a **non-orthogonal basis lacking pure $H_2$**:
   $$B_0 = H_4, \qquad B_1 = X^4 - 4X^2 + 1 = H_4 + 2H_2, \qquad B_2 = \tfrac{1}{6} H_6 + H_4 + \tfrac{1}{2} H_2.$$
   Note that in Lean (`nonorth_basis_poly_diff_is_two_H2` and `nonorth_basis_recovers_H2`), $B_1 - B_0 = 2 H_2$, so $H_2$ lies linearly in $\operatorname{span}(B_0, B_1, B_2)$ even though none of $B_0, B_1, B_2$ equals $H_2$. Using Cholesky whitening of $C(1)$ and $3 \times 3$ symmetric Jacobi diagonalization of $C(1)^{-1/2} C(2) C(1)^{-1/2}$ (`blind_solve_gevp3`), the selector freezes the principal eigenvector $v^*$ from $t \in \{1, 2\}$ alone and scores the fixed Rayleigh probe $(v^*)^\top C(t) v^*$ on held-out $t \in \{4..9\}$, achieving $H_2$-direction alignment `0.999815` (`srel=1e-4`), `0.981659` (`srel=1e-3`), and `0.731455` (`srel=1e-2`).

## 4. Paper 7 Continuation-Equivalence Integration

In Paper 7's multi-distance/continuation-equivalence framework, two field preparations $A$ and $B$ are equivalent under an admissible summary/observation interface (`ContinuationEquiv`) when they match on every summary readout at the initial slice ($t = 0$). Minimal Disentangling Continuation (`MDC`) breaks a false continuation tie using a downstream admissible follow-up measurement at a positive continuation step ($t \ge 1$).

- Normalized `P0_H4_start` ($H_4/\sqrt{24}$) and `P1_H2_target` ($H_2/\sqrt{2}$) match identically at $t = 0$ (mean $0$, variance $1$, $X \mapsto -X$ even parity).
- Evaluating the same observable family at Euclidean separation $t \ge 1$ witnesses $C_{H_4}(t) = \rho(t)^4 < \rho(t)^2 = C_{H_2}(t)$, formalized in Lean by `cont_equiv_refl`, `cont_equiv_symm`, `cont_equiv_trans`, `mdc_refutes_cont_equiv`, `mdc_breaks_summary_tie`, and `proca4d_unit_var_tie_broken_by_time_corr`.

## 5. Provenance Ledger: Imported vs. Omega-Established

### Imported Continuum QFT Premises (`I-1..I-4`)

| Tag | Statement | Role in Experiment |
|---|---|---|
| `I-1` | Continuum 4D massive Proca ($m=1$) two-point function and Gaussian-smeared $F_{12}$ spectral integral $G(t)$ | Defines the lattice-free continuum baseline $\rho(t) = G(t)/G(0)$ |
| `I-2` | Joint Gaussian Mehler identity $\mathbb{E}[H_n(X_0) H_m(X_t)] = n!\,\rho(t)^n \delta_{nm}$ | Maps polynomial and closed-form even probes to exact powers of $\rho(t)$ |
| `I-3` | Reflection positivity of free Euclidean Proca theory | Ensures non-negative spectral weights $w_{2k} \ge 0$ |
| `I-4` | Non-interacting Fock-space factorization of multi-particle sectors | Specific to free Abelian fields; absent in interacting non-Abelian SU(3) |

### Omega-Established Computations & Formal Proofs (`O-1..O-5`)

| Tag | Statement | Verification Evidence |
|---|---|---|
| `O-1` | Pure seeded `OM-2` quadrature (`omega_proca4d_exact_search.om`) matches all 14 continuum probes to $< 10^{-8}$ | `verify_continuum_4d.py` (`4000` vs `8000` Simpson `< 1e-12`) |
| `O-2` | Blind discrete search (`omega_blind_heldout_discovery.om` Mode 1) recovers rate-2 held-out decay across `200/200` trials at `srel = 1e-4, 1e-3, 1e-2` | Live binary execution + `witness.json` check |
| `O-3` | Blind `3x3` GEVP (`Mode 2`) synthesizes the missing $H_2$ direction (`align = 0.999815` at `1e-4`, `0.981659` at `1e-3`) from `{B0, B1, B2}` on $t \in \{1,2\}$ alone | Live binary execution + Jacobi / Cholesky code |
| `O-4` | Information barrier + Controls A–D reject pure noise (`200/200`), stay pinned to `4` in an $H_2$-free basis (`200/200`), defeat additive-noise traps (`200/200` gated vs `92/200` naive failures), and reject non-positive inputs | `audit_blind_barrier` in `verify_continuum_4d.py` + `CTRL_A..CTRL_D` |
| `O-5` | `Init`-only Lean 4 formal proofs (`Ym4dAbelianProbeLaw.lean`, 60 theorems, 5 `neg_ctrl_*` refutations) type-check with zero warnings on Lean `4.32.2` and `4.36.0` | `lean -DwarningAsError=true` + `#print axioms` gate |

## 6. Boundary to Interacting 4D SU(3) Yang–Mills

Why does free 4D Proca $F_{12}$ **not** establish a non-Abelian mass gap, and what must carry over to interacting 4D SU(3)?

1. **No Abelian Gaussian factorization (`I-4` drops out):** In interacting SU(3), smeared field operators mix glueball/Wilson-loop channels non-linearly rather than splitting into exact orthogonal Hermite powers $\rho(t)^{2k}$. However, Mode 2 (`3x3` GEVP) and Reflection-Positivity Spectral Dominance (`O-3`, `O-5`) rely only on Hermitian positive-definite overlap matrices $C(t)$ and exponential transfer eigenvalues $\lambda_\alpha^t$, **not** on Gaussianity.
2. **Exact structural interface to SU(3) (`SU3ContinuumOSMassGapBridge.lean`):** As formalized in [`SU3ContinuumOSMassGapBridge.lean`](../../proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean), turning a candidate probe family into a continuum 4D SU(3) mass-gap witness requires two non-perturbative hypotheses that remain **open** for interacting SU(3):
   - **`hScale`** (uniform positive physical decay scale across continuum extraction): `∀ δ : ℝ, 0 < δ → δ < Δ → ∀ᶠ j in atTop, δ ≤ (-Real.log (q j)) / a j`.
   - **`hWords`** (uniform cluster/exponential decay across a sufficiently rich word/Wilson-loop observable family $w$, ruling out accidental zero-overlap blind spots).
3. Here, Omega proved that an automated blind selector and variational GEVP can discover the slowest true decay channel from finite, noisy correlators and verify its predictions on held-out distances—directly testing the variational probe-discovery layer needed before trusting probe conclusions on interacting SU(3).

## 7. Lean 4 Formal Verification Receipt

- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- file: `proofs/Ym4dAbelianProbeLaw.lean`
- theorem_count: 60
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Classical.choice, Quot.sound]
- negative_controls: 5 broken-model refutations refuted/rejected in Lean kernel (`neg_ctrl_nonpositive_weight_beats_spectral_floor`, `neg_ctrl_h2_free_subspace_cannot_beat_4`, `neg_ctrl_uncentered_constant_spoils_decay`, `neg_ctrl_odd_parity_breaks_even_floor`, `neg_ctrl_zero_corr_collapse`)

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. Every `.om` program, Lean proof, and Python cross-check is reproduced in full by `sh experiments/ym4d_abelian_probe_discovery/verify_all.sh`.
