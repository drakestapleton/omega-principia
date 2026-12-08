# Mathematical Derivation, Two-Spacing Analysis, and Provenance Ledger

## 1. Symmetrized $8 \times 8$ SU(3) Cross-Correlation GEVP Formulation

On every saved 4D $L^4$ SU(3) configuration $U$, the pure seeded `OM-2` engine (`src/su3_multiprobe_time_sep.om`) measures eight strictly spatial ($0^{++} / A_1^{++}$) zero-momentum Wilson-loop operators $O_0(c, t), \dots, O_7(c, t)$ spanning spatial loop sizes $R \in \{1, 2, 3\}$ and APE smearing levels $n_{\mathrm{APE}} \in \{2, 6, 10, 14\}$ at $\alpha = 0.50$. Under Paper 7's data-interface blindness guarantee, `src/su3_gevp_train.om` sees **only** anonymous indices `P00..P07` on discovery chains (`0..7`), with zero access to loop sizes, APE counts, baseline tags, or untouched holdout chains (`8..15`).

From the $K = 8$ discovery chains, I compute the ensemble mean $\mu_i = \frac{1}{K}\sum_{r=0}^{K-1} \bar{O}_{r,i}$ and the symmetrized connected cross-correlation matrices at Euclidean time separation $\tau \in \{0, \dots, L/2\}$:

$$C_{ij}(\tau) = \frac{1}{2}\Bigl(\langle \delta O_i(t)\delta O_j(t+\tau) \rangle + \langle \delta O_j(t)\delta O_i(t+\tau) \rangle\Bigr), \qquad \sigma_i = \sqrt{C_{ii}(0)}, \qquad (C_n)_{ij}(\tau) = \frac{C_{ij}(\tau)}{\sigma_i \sigma_j}.$$

To prevent ill-conditioned zero-eigenmode noise inflation in the generalized eigenvalue problem, `su3_gevp_train.om` executes an $8 \times 8$ symmetric Jacobi eigendecomposition $C_n(t_0) = U \operatorname{diag}(\lambda_k^{(0)}) U^\top$ at the pre-registered reference time $t_0 = 0$, keeps all eigenmodes exceeding the fixed conditioning floor $\lambda_k^{(0)} > 0.01\,\lambda_{\max}^{(0)}$ (bounding condition number $\kappa \le 100$), forms the whitened $m \times m$ matrix

$$W_{ik} = \frac{U_{ik}}{\sqrt{\lambda_k^{(0)}}} \;\;(k \in S), \qquad A = W^\top C_n(t_1) W \;\;(t_1 = 1),$$

diagonalizes $A u_0 = \lambda_1 u_0$, and maps the dominant slow vector back into raw observable weights

$$v_{\mathrm{norm}} = \frac{W u_0}{\sqrt{(W u_0)^\top C_n(0) (W u_0)}}, \qquad w_i = \frac{v_{\mathrm{norm}, i}}{\sigma_i}.$$

These raw weights $w_0, \dots, w_7$ are committed verbatim with SHA-256 (`freeze_sha256.txt`) **before** any evaluation on untouched holdout chains, defining a single frozen composite scalar operator:

$$\tilde{O}(c, t) = \sum_{i=0}^{7} w_i\, O_i(c, t).$$

## 2. Two-Spacing Empirical Results on Untouched Holdout Configurations

I test the frozen GEVP composite operator $\tilde{O}$ head-to-head against **both** the un-tuned $R=1$ baseline (`P03`: $R=1, n_{\mathrm{APE}}=6$) and the discovery single-probe winner (`P01` at $\beta=5.75$; `P05` at $\beta=5.85$) on the exact same untouched holdout gauge configurations using leave-one-chain-out paired jackknife differences $\Delta m = a m_{\mathrm{ref}} - a m_{\mathrm{gevp}}$, Student-$t_7$ 95% confidence intervals, and Arvesen U-statistic independent-pair null controls.

### 2.1 Coarse Lattice ($\beta = 5.75, L = 10$, $r_0/a = 3.2909$, $L/r_0 = 3.039$)

- **Monte Carlo ensemble:** 16 parallel pure `OM-2` chains (`800` discovery + `800` untouched holdout configs, alternating 8 HOT + 8 COLD starts) generated on Spark 20-core Grace CPU; `unit_err = 0.000000` on every chain, holdout `P3_spatial = 0.559307 ± 0.000160`, `HOT_VS_COLD z = 0.0780`. Note: single holdout `chain_14.txt` exhibits an internal split-half autocorrelation fluctuation (`therm_z = 5.6755`); all ensemble error bars rely strictly on independent-chain jackknife (`K=8`).
- **Discovery GEVP (`chain_0..7`):** `rank = 3`, $\kappa = 47.9224$, $\lambda_1 = 0.364347 \pm 0.017667$, `a*m_cosh[0..2] = 0.988595 ± 0.058657` (beating single-probe winner `P01` at `1.041853 ± 0.055416`), `indep_max_z = 0.8035` (`CANDIDATE_FROZEN`).
- **Untouched Holdout (`chain_8..15`, resolved up to $\tau_{\max} = 5$ on all 3 arms):**
  - `BASE (P03) vs GEVP`: `step_0->1` drops from `1.036051` to `0.906260` ($\Delta m = 0.129791 \pm 0.014967$, **$z = 8.6720$**, 95% CI `[0.0944, 0.1652]`); full window `fit_[0..5]` gives $\Delta m = 0.098273 \pm 0.023415$ (**$z = 4.1971$**); outward window `fit_[1..5]` gives **`0.602234 ± 0.109044` vs `0.598293 ± 0.106185`** ($\Delta m = 0.003941 \pm 0.017143$, **$z = 0.2299$**); `fit_[2..5]` gives `0.510894` vs `0.525190` ($z = -0.3753$).
  - `MENU (P01) vs GEVP`: `step_0->1` improves by $\Delta m = 0.043463 \pm 0.012132$ ($z = 3.5827$), while `fit_[1..5]` plateaus identically ($z = 0.6632$).
  - Independent-pair Arvesen U-stat: `BASE = 1.6046`, `MENU = 1.0864`, `GEVP = 1.2195` (`chi2_dof = 0.6325`).
  - **Objective verdict:** `BETTER_DETECTOR_SAME_STATE`.

### 2.2 Medium Lattice ($\beta = 5.85, L = 12$, $r_0/a = 4.0604$, $L/r_0 = 2.955$)

- **Discovery GEVP (`chain_0..7`, 640 configs):** `rank = 3`, $\kappa = 43.1109$, $\lambda_1 = 0.384401 \pm 0.007049$, `a*m_cosh[0..2] = 0.928574 ± 0.026639` (`BEST_MENU_PROBE = P05` at `0.929920`), `indep_max_z = 0.6205` (`CANDIDATE_FROZEN`).
- **Untouched Holdout (`chain_8..15`, 640 configs, resolved up to $\tau_{\max} = 4$ on all 3 arms):**
  - `BASE (P03) vs GEVP`: `step_0->1` drops from `1.191417` to `0.971705` ($\Delta m = 0.219712 \pm 0.021980$, **$z = 9.9958$**); `step_1->2` shows $\Delta m = 0.086749 \pm 0.032924$ ($z = 2.6349$); `fit_[0..4]` gives $\Delta m = 0.162679 \pm 0.017764$ (**$z = 9.1578$**); outward plateau `fit_[1..4]` gives **`0.862006 ± 0.170565` vs `0.879097 ± 0.163547`** ($\Delta m = -0.017091 \pm 0.040181$, **$z = -0.4253$**); `fit_[2..4]` gives `0.544528` vs `0.717832` ($z = -2.0041$).
  - `MENU (P05) vs GEVP`: `step_0->1` gives $z = 2.0074$; `fit_[0..4]` gives $z = 0.2300$; `fit_[1..4]` gives $z = -1.5915$.
  - Independent-pair Arvesen U-stat: `BASE = 1.5740`, `MENU = 1.6524`, `GEVP = 1.4328` (`chi2_dof = 0.6199`).
  - **Objective verdict:** `BETTER_DETECTOR_SAME_STATE`.

### 2.3 Haar Negative Control ($\beta = 0, L = 8$, 320 configs)

All `CN1_EIGS` collapse near zero ($\lambda_1 = 0.039715 \pm 0.021293$, $\mathrm{SNR}(1) = 1.8164$, $\mathrm{SNR}(2) = -0.2789$), and `su3_gevp_train` cleanly outputs `GEVP_VERDICT=NO_SIGNAL_REJECTED`.

## 3. Cross-Spacing Interpretation & Continuum Scaling Boundary

Comparing $\beta = 5.75$ ($a \approx 0.304\,r_0$) to $\beta = 5.85$ ($a \approx 0.246\,r_0$) tests both parts of the mass-gap experimental criterion:

1. **Within every spacing:** The $3 \times 3$ GEVP cleanly answers the detector question — combining all 8 scalar operators suppresses short-time UV excited states far better than baseline `P03` ($z = 8.67$ and $z = 10.00$) and marginally better than any single menu operator at `step_0->1` ($z = 3.58$ and $z = 2.01$), while every arm converges to the same outward plateau ($z = 0.23$ and $z = -0.43$). Thus within the $0^{++}$ spatial Wilson-loop subspace probed here, Omega built a cleaner detector for the **same** state without uncovering a hidden lower-energy branch.
2. **Between spacings ($\beta = 5.75 \to 5.85$):** Holding loop sizes fixed in lattice units ($R \in \{1, 2, 3\}$) yields $a m_{\mathrm{plateau}} = 0.5983 \pm 0.1062$ ($r_0 m = 1.97 \pm 0.35$) at $\beta = 5.75$ versus $a m_{\mathrm{plateau}} = 0.8791 \pm 0.1635$ ($r_0 m = 3.57 \pm 0.66$) at $\beta = 5.85$. Because $a m$ **increases** from coarse to finer lattice, these two fixed-lattice spacings violate the continuum scaling precondition formalized in `cross_spacing_physical_scaling_law` ($a_2 m_2 < a_1 m_1$). Two well-known Wilson-action systematics explain why: $\beta = 5.75$ sits directly in the $0^{++}$ bulk-crossover scalar dip of the fundamental Wilson action, and fixed $R \in \{1, 2, 3\}$ shrinks physically in $r_0$ units as $a \to 0$. Establishing continuum scaling therefore requires physical-unit operator scaling ($R \propto r_0 / a$), larger volumes, and weaker couplings ($\beta \ge 6.0$).

## 4. Provenance Ledger: Imported vs. Omega-Established

### Imported Premises (`I-1..I-4`)

| Tag | Statement | Role in Experiment |
|---|---|---|
| `I-1` | 4D Euclidean SU(3) Wilson plaquette action and periodic finite-box transfer matrix | Defines Monte Carlo target measure and `cosh` correlator model |
| `I-2` | Osterwalder–Schrader reflection positivity of the Wilson gauge action | Guarantees non-negative spectral weights in $C_{ij}(\tau)$ |
| `I-3` | Necco–Sommer (2002) $r_0 / a(\beta)$ parametrization (`3.2909` at `5.75`, `4.0604` at `5.85`) | Converts $L$ and $a m_{\mathrm{lat}}$ into physical $r_0$ units |
| `I-4` | Standard leave-one-chain-out jackknife, Student-$t_7$, and Arvesen U-statistic asymptotics | Quantifies statistical uncertainty across independent chains |

### Omega-Established Artifacts & Proofs (`O-1..O-6`)

| Tag | Statement | Verification Evidence |
|---|---|---|
| `O-1` | 16 parallel pure `OM-2` SU(3) chains generated on Spark Grace CPU (`beta=5.75 L=10`, `unit_err=0.000000`, `HOT_VS_COLD z=0.0780`) | Archived `chain_0..15.txt` + `SHA256SUMS.txt` |
| `O-2` | Blinded `8x8` whitened-Jacobi GEVP trainer (`src/su3_gevp_train.om`, rank 3, $\kappa \le 48$) rejects Haar $\beta=0$ noise and freezes weights with SHA-256 prior to holdout | `omega-inspector --strict` CLEAN + `freeze_sha256.txt` |
| `O-3` | Frozen 3-arm holdout evaluation (`src/su3_gevp_eval.om`) proves UV excited suppression ($z=8.67$, $z=10.00$) + same-plateau convergence ($z=0.23$, $z=-0.43$) | `gevp_holdout_eval.txt` at both spacings |
| `O-4` | Independent Python stdlib oracle (`verify_su3_gevp.py`) matches `OM-2` eigenpairs, weights, jackknife diffs, and Arvesen U-stats within `< 2e-5` | `sh experiments/su3_4d_gevp_cross_corr/verify_all.sh` |
| `O-5` | Honest between-spacing negative finding: fixed $R \in \{1,2,3\}$ fails `cross_spacing_physical_scaling_law` ($a_2 m_2 < a_1 m_1$) between $\beta=5.75$ and $\beta=5.85$ | Reported directly in Section 3 and `witness.json` |
| `O-6` | 44 `Init`-only Lean 4 theorems (`Su3GevpVariationalLaw.lean`) covering $N$-operator Rayleigh bound, strict excited penalty, Same-vs-Missed dichotomy, scaling law, and 5 `neg_ctrl_*` refutations | Lean `4.32.2` & `4.36.0` (`-DwarningAsError=true`, `0` sorry, `[propext]`) |

## 5. Lean 4 Formal Verification Receipt

- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- file: `proofs/Su3GevpVariationalLaw.lean`
- theorem_count: 44
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext]
- negative_controls: 5 broken-model refutations refuted/rejected in Lean kernel (`neg_ctrl_nonpositive_weight_beats_ground_state`, `neg_ctrl_rank_collapsed_subspace_misses_ground`, `neg_ctrl_uncentered_vev_mimics_zero_mass`, `neg_ctrl_negative_noise_eig_breaks_pd`, `neg_ctrl_zero_corr_haar_trivial`)

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. Every `.om` source, Lean 4 proof, SHA-256 log verification, and Python cross-check is reproduced in full by `sh experiments/su3_4d_gevp_cross_corr/verify_all.sh`.
