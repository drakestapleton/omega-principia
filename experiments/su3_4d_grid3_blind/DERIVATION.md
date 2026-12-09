# Mathematical Derivation, 3-Grid Continuum Extrapolation, and Provenance Ledger

## 1. Exact 3-Grid Physical Matching ($a_1 : a_2 : a_3 = 6 : 4 : 3$)

Using Necco–Sommer (2002) Eq. (2.6),
$$\ln\left(\frac{a}{r_0}\right) = -1.6804 - 1.7331(\beta - 6) + 0.7849(\beta - 6)^2 - 0.4428(\beta - 6)^3,$$
Grid 3 is fixed at $\beta_3 = 6.2662$ ($r_0 / a_3 = 8.121250$), giving exact scale ratios $s_{1\to 3} = a_1 / a_3 = 2.000113$ and $s_{2\to 3} = a_2 / a_3 = 1.333332$ ($4/3$). Squared lattice spacings follow $(a_1/r_0)^2 : (a_2/r_0)^2 : (a_3/r_0)^2 = 36 : 16 : 9$, eliminating $75\%$ of the leading $O(a^2)$ Wilson discretization error relative to Grid 1 and $7/16 = 43.75\%$ relative to Grid 2.

Every physical scale is matched identically across all three ensembles:
- Physical box: $L_k a_k = 2.955\,r_0$ (`12, 18, 24`).
- Spatial Wilson loops: $R_k a_k \in \{0.493, 0.985\}\,r_0$ (`{2,4}`, `{3,6}`, `{4,8}`).
- APE diffusion ($\alpha = 0.50$): $n_{\mathrm{APE},k} a_k^2 = \text{const}$ (`{4,8,12,16}`, `{9,18,27,36}`, `{16,32,48,64}`).
- Primary GEVP lag: $t_{1,k} a_k = 0.493\,r_0$ (`2, 3, 4`), outward fit window `[t1..2*t1]` (`[2..4]`, `[3..6]`, `[4..8]`).

## 2. Live 48-SM GB10 Generation & Thermalization Audit

All 20 fresh Grid 3 chains (`24^4 = 331,776` sites, `95,551,488` bytes of FP32 $\mathrm{SU}(3)$ link matrices per lattice, `nTherm = 200`, `nMeas = 100`, `nSep = 5`, `nOr = 4`) were generated on DGX Spark's 48-SM Blackwell GB10 GPU by `src/su3_gb10_vfio_grid3.om` (`PID_PRE = PID_POST = 201107`, `POST_TEST_VEC_RC = 0`, `NVIDIA_MODS = 0`, `XID_DELTA = 0`, `scope = FULL_WORKLOAD_GPU_PASS`).

- **Grid 3 Discovery (`chain_00..09`, 5 HOT + 5 COLD):** `P3_spatial = 0.619518 +/- 0.000010`, `MAX_ABS_Z_DRIFT_CORR = 1.1477`, `CN0_EIGS = [7.1917, 0.6293, 0.1130, 0.0509, ...]`, `rank = 3`, `kappa = 63.6344`, `lam1 = 0.160987 +/- 0.018216`, `BEST_MENU_PROBE = P06`, `GEVP_VERDICT = CANDIDATE_FROZEN` (`SHA-256: c7505381cec3b39050b59f86aceb6b48292b91b9b6e7d1e2d0fe71154f3d0cb1`).
- **Grid 3 Untouched Holdout (`chain_10..19`, 5 HOT + 5 COLD):** `P3_spatial = 0.619520 +/- 0.000010`, `MAX_ABS_Z_DRIFT_CORR = 1.3219`, `HOT_VS_COLD z = +0.6889`, Arvesen U-stat `max|z| <= 0.6956` across all arms and all $\tau \in [0..12]$.

## 3. Exact 3-Point Symanzik $O(a^2)$ Extrapolation

For $x_k = (a_k/r_0)^2$, $y_k = (r_0/a_k)(a_k m_k)$, $w_k = 1/\sigma_k^2$, `src/su3_continuum_extrap3.om` solves the exact weighted linear least-squares normal equations for $y(x) = c_0 + c_1 x$:
$$\Delta = S_w S_{wxx} - S_{wx}^2 = \sum_{i<j} w_i w_j (x_i - x_j)^2 > 0, \qquad \hat{c}_0 = \frac{S_{wxx} S_{wy} - S_{wx} S_{wxy}}{\Delta}, \qquad \hat{c}_1 = \frac{S_w S_{wxy} - S_{wx} S_{wy}}{\Delta}.$$
For any exact linear $O(a^2)$ curve evaluated at $a_1 : a_2 : a_3 = 6 : 4 : 3$, `proofs/Su3Grid3BlindTransferLaw.lean` proves the exact collinearity identity $7 m_1 - 27 m_2 + 20 m_3 = 0$, strict non-singularity $\Delta > 0$, exact unbiased recovery of $(c_0, c_1)$, and transitive zero-shot bilinear transfer invariance ($G_1 \to G_2 \to G_3$).

## 4. Provenance Ledger: Imported vs. Omega-Established

- **Imported Premises:** 4D Wilson gauge action, Osterwalder–Schrader reflection positivity, Necco–Sommer (2002) $r_0/a(\beta)$, and Madras–Sokal / leave-one-chain-out jackknife / Arvesen U-statistics.
- **Omega-Established Evidence:**
  - `O-1`: Preregistered & SHA-256 frozen `PREREGISTRATION.md` prior to GPU generation.
  - `O-2`: Four pure seeded `OM-2` programs (`omega-inspector scan --strict --json` `CLEAN`), `4,606`-line `nvdisasm -b SM121` audit (`0` invalid opcodes), live `--gpu-selftest` PASS, and `20/20` live $24^4$ GB10 chains (`XID_DELTA=0`, `FULL_WORKLOAD_GPU_PASS`).
  - `O-3`: Blind Grid 3 discovery freeze (`rank=3`, `GEVP_VERDICT=CANDIDATE_FROZEN`) and dual zero-shot holdout transfer (`G1->G3` $z=+12.86$ vs `BASE`, `G2->G3` $z=+12.11$ vs `BASE`, matching `GEVP_LOCAL` on outward `[4..8]` with $z=+0.97$ and $z=-0.13$).
  - `O-4`: Pure `OM-2` 3-point continuum extrapolation (`r_0 m_cont = 3.577 +/- 0.587`, $\chi^2/\mathrm{dof} = 0.010/1$ for `GEVP_LOCAL`; `3.485 +/- 0.587`, $\chi^2/\mathrm{dof} = 0.021/1$ for zero-shot `XFER_G1`), cross-checked to `< 5e-7` by `verify_su3_grid3.py`.
  - `O-5`: 59 `Init`-only Lean 4 theorems (`0 sorry`, `0 native_decide`, standard core axioms only, 7 `neg_ctrl_*` refutations) verified on Lean 4.36.0 with `-DwarningAsError=true`.

## 5. Lean 4 Formal Verification & GPU Silicon Receipts

### Lean 4 Receipt
- lean_version: 4.36.0 (`-DwarningAsError=true`)
- file: `proofs/Su3Grid3BlindTransferLaw.lean`
- theorem_count: 59
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Classical.choice, Quot.sound]
- negative_controls: 7 broken-model negative controls refuted in Lean kernel (`neg_ctrl_1_unmatched_grid3_lag_bias`, `neg_ctrl_2_linear_ape_scaling_fails_diffusion`, `neg_ctrl_3_raw_weight_transfer_g1_to_g3_fails`, `neg_ctrl_4_collinear_a2_extrapolation_singular`, `neg_ctrl_5_o_a4_curvature_breaks_linear_identity`, `neg_ctrl_6_nonpositive_spectral_weight_beats_ground_state`, `neg_ctrl_7_naive_se_underestimates_autocorr_var`)

### Live GPU Silicon Receipt
- scope: FULL_WORKLOAD_GPU_PASS
- workload_kind: full_workload
- domain: lattice_qcd
- lattice_shape: 24^4x4_links
- payload_bytes: 95551488
- XID_DELTA=0
- nvidia_mods: 0
- post_test_vec_rc: 0
- vfio_daemon_pid_pre_post: 201107

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. Reproduced in full by `sh experiments/su3_4d_grid3_blind/verify_all.sh`.
