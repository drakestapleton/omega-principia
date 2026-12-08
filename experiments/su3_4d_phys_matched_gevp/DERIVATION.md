# Mathematical Derivation, Two-Grid Physical Scaling, Cross-Grid Transfer, and Provenance Ledger

## 1. Exact Physical Matching at Scale Ratio $s = a_1 / a_2 = 3/2$

In the prior fixed-lattice-unit experiment (`experiments/su3_4d_gevp_cross_corr`), keeping probe radii $R \in \{1, 2, 3\}$ and APE smearing steps $n_{\mathrm{APE}} \in \{2, 6, 10, 14\}$ fixed in lattice units while refining $\beta = 5.75 \to 5.85$ caused the physical loop size $R a$ and smearing radius $r_{\mathrm{smear}} \propto a\sqrt{n_{\mathrm{APE}}}$ to shrink as $a$ decreased, and placed the coarse ensemble inside the fundamental Wilson-action $0^{++}$ bulk-crossover dip.

To isolate genuine continuum scaling and test whether an $8 \times 8$ GEVP combination transfers cleanly across lattice spacings, I eliminate every lattice-unit mismatch by matching the physical box, spatial Wilson-loop basis, APE diffusion scale, and Euclidean GEVP time window between two fresh 4D $\mathrm{SU}(3)$ Wilson-action ensembles at ratio $s = a_1 / a_2 = 3/2$:

| Physical Quantity | Exact Matching Law | Grid 1 ($\beta_1 = 5.8500$) | Grid 2 ($\beta_2 = 6.0754$) | Physical Value ($r_0$ units) |
|---|---|---|---|---|
| **Necco–Sommer scale $r_0 / a$** | $a_1 / a_2 = (r_0/a_2) / (r_0/a_1) = 3/2$ | `4.0604` ($a_1 = 0.2463\,r_0$) | `6.0909` ($a_2 = 0.1642\,r_0$) | $s = 1.50007$ |
| **Box size $L$** | $L_2 = \frac{3}{2} L_1$ | `12` ($12^4 = 20{,}736$ sites) | `18` ($18^4 = 104{,}976$ sites) | $2.9554\,r_0$ vs $2.9552\,r_0$ |
| **Loop sizes $R$** | $R_2 = \frac{3}{2} R_1$ | $R \in \{2, 4\}$ | $R \in \{3, 6\}$ | $\{0.493\,r_0,\; 0.985\,r_0\}$ |
| **APE smearing ($\alpha = 0.50$)** | $n_{\mathrm{APE},2} = \frac{9}{4} n_{\mathrm{APE},1}$ | $n_{\mathrm{APE}} \in \{4, 8, 12, 16\}$ | $n_{\mathrm{APE}} \in \{9, 18, 27, 36\}$ | Matched $a\sqrt{2\alpha n_{\mathrm{APE}}}$ |
| **Primary GEVP lag $(t_0, t_1)$** | $\tau_2 = \frac{3}{2} \tau_1$ | `(0, 2)` | `(0, 3)` | $0.493\,r_0$ on both grids |
| **Matched fit windows** | `[t1..2*t1]` and `[0..2*t1]` | `[2..4]` and `[0..4]` | `[3..6]` and `[0..6]` | $[0.493, 0.985]\,r_0$ and $[0, 0.985]\,r_0$ |
| **Fresh statistics** | Zero reuse of prior ensembles | `20` chains $\times 200$ (`2,000 + 2,000`) | `20` chains $\times 200$ (`2,000 + 2,000`) | 10 HOT + 10 COLD per grid |

On both grids, the 8 anonymous probe indices seen by the blinded trainer are ordered identically: `P00..P03` cover the smaller loop ($R_1 = 2$ or $R_2 = 3$) across the 4 increasing APE levels, and `P04..P07` cover the larger loop ($R_1 = 4$ or $R_2 = 6$) across the 4 increasing APE levels. The smallest baseline arm on both grids is `BASE = P00`. Every configuration uses `nTherm = 200` heatbath sweeps (`+ 4` Cabibbo–Marinari over-relaxation sweeps per sweep) followed by `nSep = 5` sweeps between measurements.

## 2. Live 48-SM GB10 Zero-CUDA Generation & Thermalization / Madras–Sokal Audit

All 56 gauge chains (`16` Haar $\beta=0, L=12$ negative-control chains $\times 50$ configs + `20` fresh Grid 1 chains $\times 200$ configs + `20` fresh Grid 2 chains $\times 200$ configs = `8,800` 4D $\mathrm{SU}(3)$ configurations) were generated on DGX Spark's 48-SM Blackwell GB10 GPU exclusively by `src/su3_gb10_vfio_phys.om` compiled with `~/canon/omega-mv/seed/out/omc` and driven over Linux `vfio-pci` + ARM SMMUv3 (`/tmp/omega_vfio_kern.shm`), with zero C, zero `.h`, zero `gcc`, zero CUDA, and zero `nvidia.ko`.

Before generating physics chains, I ran `/tmp/su3_gb10_vfio_phys --gpu-selftest` live on GB10 silicon (`raw_logs/gpu_selftest_spark.txt`), obtaining full CPU-vs-GPU bit-level/FP32 parity:
- `staple_diff = 0.0000003995`, `or_diff = 0.0000120523`, `ape12_diff = 0.0000383079`, `loop_diff_max = 0.0000014483`
- `unit_err_max = 0.0000006277`, `ape_gi_max = 0.0000000505`, `time_loc_diff = 0.0000000000`
- $6^4, \beta = 5.85$ plaquette check: `b585_6x4_plaq = 0.5790` (`GPU_SELFTEST_PASS`, scope=FULL_WORKLOAD_GPU_PASS, workload_kind=full_workload, payload_bytes=30233088, XID_DELTA=0).

For every chain, `su3_phys_gevp_train.om` and `su3_phys_gevp_eval.om` compute the Madras–Sokal integrated autocorrelation time $\tau_{\mathrm{int}}(P_3)$ on spatial plaquette $P_3$ (automatic window cutoff $W \ge 6 \tau_{\mathrm{int}}(W)$) and evaluate split-half thermalization drift with autocorrelation correction $z_{\mathrm{drift,corr}} = z_{\mathrm{drift,naive}} / \sqrt{2 \tau_{\mathrm{int}}(P_3)}$, alongside HOT-vs-COLD start parity:

| Ensemble Slice | Configs | $P_{3,\mathrm{spatial}}$ | $\max |z_{\mathrm{drift,corr}}|$ | HOT-vs-COLD $z$ | $\tau_{\mathrm{int}}(P_3)$ Range |
|---|---:|---:|---:|---:|---|
| **Haar control** ($\beta = 0, L = 12$) | `800` (`16 x 50`) | `0.000010` | `2.2750` | — (all HOT) | `[0.500, 0.729]` |
| **Grid 1 discovery** (`chain_00..09`) | `2,000` (`10 x 200`) | `0.575111 +/- 0.000027` | `1.5399` | `-0.8456` | `[0.500, 1.221]` |
| **Grid 1 holdout** (`chain_10..19`) | `2,000` (`10 x 200`) | `0.575161 +/- 0.000028` | `2.4786` | `-0.9301` | `[0.500, 1.087]` |
| **Grid 2 discovery** (`chain_00..09`) | `2,000` (`10 x 200`) | `0.601643 +/- 0.000015` | `1.2522` | `0.4876` | `[0.500, 0.762]` |
| **Grid 2 holdout** (`chain_10..19`) | `2,000` (`10 x 200`) | `0.601657 +/- 0.000010` | `2.5686` | `-0.8958` | `[0.500, 0.660]` |

Every discovery and holdout slice shows $|z_{\mathrm{drift,corr}}| < 2.6$ and $|\text{HOT-vs-COLD } z| < 1.0$, eliminating thermalization drift and starting-state bias. Notice specifically in Grid 1 holdout chain 8: naive i.i.d. drift $z_{\mathrm{naive}} = -3.1450$ becomes $z_{\mathrm{corr}} = -2.4786$ once autocorrelation ($\tau_{\mathrm{int}} = 0.8050$) is accounted for.

## 3. Symmetrized $8 \times 8$ GEVP, Freeze, and Zero-Shot Cross-Grid Weight Transfer

On each grid's discovery chains (`chain_00..09`), `su3_phys_gevp_train.om` constructs the symmetrized connected correlator $C_{ij}(\tau)$ and standardized matrix $(C_n)_{ij}(\tau) = C_{ij}(\tau) / (\sigma_i \sigma_j)$ where $\sigma_i = \sqrt{C_{ii}(0)}$, runs $8\times 8$ Jacobi whitening at $t_0 = 0$ with cutoff $\lambda_k^{(0)} > 0.01\,\lambda_{\max}^{(0)}$, solves the whitened problem at the physically matched lag $t_1 = 2$ (Grid 1) or $t_1 = 3$ (Grid 2), and freezes `FROZEN_V_NORM`, `FROZEN_SIGMAS_DISC`, and `FROZEN_WEIGHTS` with SHA-256 (`raw_logs/freeze_sha256.txt`) prior to opening holdout:

- **Haar $\beta = 0, L = 12$:** `rank = 6`, $\lambda_1 = 0.037861 \pm 0.010688$, **`GEVP_VERDICT=NO_SIGNAL_REJECTED`**.
- **Grid 1 discovery (`L=12, t1=2`):** `rank = 3`, $\kappa = 63.0350$, $\lambda_1 = 0.181967 \pm 0.007117$, `BEST_MENU_PROBE = P05`, **`GEVP_VERDICT=CANDIDATE_FROZEN`**.
  - Notice `CN0_EIGS = [7.265655, 0.558871, 0.115264, 0.045255, ...]` and `FROZEN_V_NORM = [0.0202, 0.0718, 0.0829, 0.0793, 0.2729, 0.2121, 0.1663, 0.1326]`.
- **Grid 2 discovery (`L=18, t1=3`):** `rank = 3`, $\kappa = 60.9856$, $\lambda_1 = 0.135741 \pm 0.007259$, `BEST_MENU_PROBE = P06`, **`GEVP_VERDICT=CANDIDATE_FROZEN`**.
  - Notice the matched standardized spectrum `CN0_EIGS = [7.189203, 0.626719, 0.117884, 0.050534, ...]` closely tracks Grid 1 because all loop radii and smearing scales are matched in $r_0$ units!

To test **zero-leakage cross-grid weight transfer**, `su3_phys_gevp_eval.om` applies the *other* grid's standardized discovery eigenvector $v_{\mathrm{norm}}^{(\mathrm{other})}$ to the target grid's holdout chains via target-grid discovery standard deviations:

$$w_p^{\mathrm{xfer}} = \frac{v_{\mathrm{norm},p}^{(\mathrm{other})}}{\sigma_{p,\mathrm{disc}}^{(\mathrm{target})}}, \qquad \tilde{O}_{\mathrm{xfer}}(c, t) = \sum_{p=0}^7 w_p^{\mathrm{xfer}}\, O_p(c, t).$$

As proved in `cross_grid_standardized_invariance` and `cross_grid_transfer_bilinear_invariance`, when probe operators rescale diagonally across spacings ($C^{(2)} = D_\alpha C^{(1)} D_\alpha$), dividing $v_{\mathrm{norm}}^{(\mathrm{other})}$ by $\sigma_{p,\mathrm{disc}}^{(\mathrm{target})}$ absorbs lattice-spacing operator normalizations while preserving exact excited-state cancellation.

## 4. Untouched Four-Arm Holdout & Continuum Scaling Results

### 4.1 Grid 1 Holdout ($\beta = 5.8500, L = 12$, `2,000` untouched configs)

Resolved $\tau_{\max}$: `BASE (P00) = 4`, `MENU (P05) = 5`, `GEVP_LOCAL = 5`, `GEVP_XFER = 5`. Arvesen U-stat `max|z|`: `1.2309 / 1.4975 / 1.3308 / 1.1770`.

| Comparison | Window | $a m_{\mathrm{ref}}$ | $a m_{\mathrm{test}}$ | $\Delta m = m_{\mathrm{ref}} - m_{\mathrm{test}}$ | $z_{\mathrm{pair}}$ | Verdict |
|---|---|---:|---:|---:|---:|---|
| `BASE (P00) vs GEVP_LOCAL` | `step_0->2` | `1.0248 ± 0.0226` | `0.8790 ± 0.0223` | `+0.1459 ± 0.0164` | **`+8.89`** | Strong UV reduction |
| `BASE (P00) vs GEVP_LOCAL` | `fit_[0..4]` | `1.0422 ± 0.0223` | `0.8910 ± 0.0191` | `+0.1512 ± 0.0159` | **`+9.53`** | Strong UV reduction |
| `BASE (P00) vs GEVP_LOCAL` | `fit_[2..4]` | `0.7611 ± 0.1168` | `0.7933 ± 0.1030` | `-0.0322 ± 0.0606` | `-0.53` | Compatible with common state |
| `MENU (P05) vs GEVP_LOCAL` | `fit_[0..4]` | `0.8995 ± 0.0195` | `0.8910 ± 0.0191` | `+0.0085 ± 0.0015` | **`+5.61`** | Beats best single probe |
| `BASE (P00) vs GEVP_XFER` | `fit_[0..4]` | `1.0422 ± 0.0223` | `0.8978 ± 0.0203` | `+0.1444 ± 0.0181` | **`+8.00`** | Zero-shot transfer wins |
| `GEVP_LOCAL vs GEVP_XFER` | `fit_[2..4]` | `0.7933 ± 0.1030` | `0.7978 ± 0.0994` | `-0.0045 ± 0.0116` | `-0.39` | Compatible on outward window |

### 4.2 Grid 2 Holdout ($\beta = 6.0754, L = 18$, `2,000` untouched configs)

Resolved $\tau_{\max}$: `BASE (P00) = 8`, `MENU (P06) = 8`, `GEVP_LOCAL = 8`, `GEVP_XFER = 7`. Arvesen U-stat `max|z|`: `0.9215 / 1.1543 / 1.0718 / 1.0431`.

| Comparison | Window | $a m_{\mathrm{ref}}$ | $a m_{\mathrm{test}}$ | $\Delta m = m_{\mathrm{ref}} - m_{\mathrm{test}}$ | $z_{\mathrm{pair}}$ | Verdict |
|---|---|---:|---:|---:|---:|---|
| `BASE (P00) vs GEVP_LOCAL` | `step_0->3` | `0.7748 ± 0.0256` | `0.6568 ± 0.0132` | `+0.1180 ± 0.0175` | **`+6.73`** | Strong UV reduction |
| `BASE (P00) vs GEVP_LOCAL` | `fit_[0..6]` | `0.8527 ± 0.0124` | `0.6536 ± 0.0113` | `+0.1992 ± 0.0127` | **`+15.68`** | Strong UV reduction |
| `BASE (P00) vs GEVP_LOCAL` | `fit_[3..6]` | `0.6101 ± 0.0840` | `0.5650 ± 0.0571` | `+0.0451 ± 0.0593` | `+0.76` | Compatible with common state |
| `MENU (P06) vs GEVP_LOCAL` | `fit_[0..6]` | `0.6535 ± 0.0115` | `0.6536 ± 0.0113` | `-0.0001 ± 0.0016` | `-0.06` | Matches single winner `P06` |
| `BASE (P00) vs GEVP_XFER` | `fit_[0..6]` | `0.8527 ± 0.0124` | `0.6560 ± 0.0114` | `+0.1968 ± 0.0115` | **`+17.04`** | Grid 1 weights win zero-shot |
| `GEVP_LOCAL vs GEVP_XFER` | `fit_[0..6]` | `0.6536 ± 0.0113` | `0.6560 ± 0.0114` | `-0.0024 ± 0.0023` | `-1.03` | Matches local GEVP cleanly |
| `GEVP_LOCAL vs GEVP_XFER` | `fit_[3..6]` | `0.5650 ± 0.0571` | `0.5587 ± 0.0594` | `+0.0063 ± 0.0106` | `+0.59` | Identical within uncertainty |

### 4.3 Physical-Unit Continuum Scaling ($r_0 m = (r_0 / a)(a m)$)

Converting untouched holdout masses from lattice units to common $r_0$ units ($r_0/a_1 = 4.0604$, $r_0/a_2 = 6.0909$) cleanly demonstrates **both** monotonic $a_2 m_2 < a_1 m_1$ scaling and physical plateau alignment:

| Physical Window | Arm | Grid 1 $r_0 m_1$ | Grid 2 $r_0 m_2$ | Shift $\Delta(r_0 m)$ | Combined Shift $z$ | Physical Interpretation |
|---|---|---:|---:|---:|---:|---|
| **`[0.493, 0.985] r_0`** (`[2..4]` vs `[3..6]`) | `GEVP_LOCAL` | `3.221 ± 0.418` | `3.441 ± 0.348` | `-0.220 ± 0.544` | **`-0.40`** | **Compatible with common $0^{++}$ state** |
| **`[0.493, 0.985] r_0`** (`[2..4]` vs `[3..6]`) | `GEVP_XFER` | `3.240 ± 0.404` | `3.403 ± 0.362` | `-0.163 ± 0.542` | **`-0.30`** | **Compatible with common $0^{++}$ state** |
| **`[0.493, 0.985] r_0`** (`[2..4]` vs `[3..6]`) | `BASE (P00)` | `3.091 ± 0.474` | `3.716 ± 0.512` | `-0.625 ± 0.698` | `-0.90` | Larger noise; compatible within error |
| **`[0, 0.985] r_0`** (`[0..4]` vs `[0..6]`) | `GEVP_LOCAL` | `3.618 ± 0.078` | `3.981 ± 0.069` | `-0.363 ± 0.104` | **`-3.50`** | Short-distance UV / $O(a^2)$ contact residual |
| **`[0, 0.985] r_0`** (`[0..4]` vs `[0..6]`) | `BASE (P00)` | `4.232 ± 0.090` | `5.194 ± 0.076` | `-0.962 ± 0.118` | **`-8.16`** | Large untuned UV / cutoff bias when $\tau=0$ included |

## 5. Provenance Ledger: Imported vs. Omega-Established

### Imported Premises (`I-1..I-4`)

| Tag | Premise | Role |
|---|---|---|
| `I-1` | 4D Euclidean $\mathrm{SU}(3)$ Wilson gauge action and finite-box periodic transfer matrix | Target Monte Carlo distribution and `cosh` spectral model |
| `I-2` | Osterwalder–Schrader reflection positivity of the Wilson plaquette action | Ensures non-negative spectral weights in $C_{ij}(\tau)$ |
| `I-3` | Necco–Sommer (2002) $r_0/a(\beta)$ parametrization (`4.0604` at `5.85`, `6.0909` at `6.0754`) | Sets $s = a_1/a_2 = 3/2$ matching and physical $r_0 m$ units |
| `I-4` | Madras–Sokal (1988) $\tau_{\mathrm{int}}$ automatic windowing, leave-one-chain-out jackknife, Student-$t$, and Arvesen U-statistics | Drift audit and paired statistical inference across independent chains |

### Omega-Established Evidence (`O-1..O-7`)

| Tag | Result | Verification Artifact |
|---|---|---|
| `O-1` | Pure seeded `OM-2` 48-SM GB10 SM121 SASS generator (`src/su3_gb10_vfio_phys.om`), zero C/CUDA/`nvidia.ko`, `nvdisasm -b SM121` 4,613-line clean audit, and live `--gpu-selftest` PASS | [`nvdisasm_audit.txt`](raw_logs/nvdisasm_audit.txt), [`gpu_selftest_spark.txt`](raw_logs/gpu_selftest_spark.txt) |
| `O-2` | `8,800` fresh live GB10 configurations (`16x50` Haar + `20x200` Grid 1 + `20x200` Grid 2) with zero drift (`|z_drift_corr| <= 2.57`) and HOT-vs-COLD parity (`|z| <= 0.93`), `XID_DELTA=0`, `PID_PRE=PID_POST=201107` | [`gpu_telemetry_receipt.txt`](raw_logs/gpu_telemetry_receipt.txt), [`SHA256SUMS.txt`](raw_logs/SHA256SUMS.txt) |
| `O-3` | Blinded `su3_phys_gevp_train.om` rejects Haar $\beta=0$ (`NO_SIGNAL_REJECTED`), discovers `rank=3` slow directions at matched lags, and freezes weights behind SHA-256 prior to holdout | [`freeze_sha256.txt`](raw_logs/freeze_sha256.txt) |
| `O-4` | Zero-shot cross-grid weight transfer `GEVP_XFER` improves over `BASE` by $z=+8.00$ (Grid 1) and $z=+17.04$ (Grid 2) while matching `GEVP_LOCAL` cleanly across spacings | [`grid1_b585_L12_eval.txt`](raw_logs/grid1_b585_L12_eval.txt), [`grid2_b60754_L18_eval.txt`](raw_logs/grid2_b60754_L18_eval.txt) |
| `O-5` | Monotonic $a_2 m_2 < a_1 m_1$ scaling and outward physical-window alignment ($r_0 m = 3.22 \pm 0.42$ vs $3.44 \pm 0.35$, $z = -0.40$), compatible with a common $0^{++}$ state across spacings | [`witness.json`](witness.json) |
| `O-6` | Bit-exact `OM-2` parity between macOS `omc-macos` and Spark `seed/out/omc`, plus `< 2e-5` parity against independent Python oracle | [`verify_all.sh`](verify_all.sh), [`verify_su3_phys_gevp.py`](verify_su3_phys_gevp.py) |
| `O-7` | 63 `Init`-only Lean 4 theorems covering exact $s=3/2$ scaling, $O(a^2)$ $5/9$ shift factor, cross-grid transfer invariance, Madras–Sokal variance inflation, and 6 `neg_ctrl_*` refutations | [`Su3PhysMatchedGevpLaw.lean`](proofs/Su3PhysMatchedGevpLaw.lean) |

## 6. Lean 4 Formal Verification & GPU Silicon Receipts

### Lean 4 Receipt
- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- file: `proofs/Su3PhysMatchedGevpLaw.lean`
- theorem_count: 63
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext]
- negative_controls: 6 broken-model negative controls refuted/rejected in Lean kernel (`neg_ctrl_1_unmatched_lag_bias`, `neg_ctrl_2_unmatched_ape_diffusion`, `neg_ctrl_3_raw_weight_transfer_breaks_invariance`, `neg_ctrl_4_nonpositive_weight_beats_ground_state`, `neg_ctrl_5_zero_corr_haar_trivial`, `neg_ctrl_6_naive_se_underestimates_autocorr_var`)

### Live GPU Silicon Receipt
- scope: FULL_WORKLOAD_GPU_PASS
- workload_kind: full_workload
- domain: lattice_qcd
- lattice_shape: 18^4x4_links
- payload_bytes: 30233088
- XID_DELTA=0
- nvidia_mods: 0
- post_test_vec_rc: 0
- vfio_daemon_pid_pre_post: 201107

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. Every `.om` file, Lean 4 proof, SHA-256 verification, and Python oracle cross-check is reproduced in full by `sh experiments/su3_4d_phys_matched_gevp/verify_all.sh`.
