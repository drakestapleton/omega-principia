# Preregistration: Physically Matched 3-Grid 4D $\mathrm{SU}(3)$ $8\times 8$ GEVP, Zero-Shot Transfer & Continuum Extrapolation

**Author:** M. Drake Stapleton (ORCID 0009-0002-6890-7111)  
**Experiment directory:** `experiments/su3_4d_grid3_blind/`  
**Formal proof:** `proofs/Su3Grid3BlindTransferLaw.lean`  
**Status:** Preregistered and SHA-256 frozen **before** generating any Grid 3 (`L = 24, beta = 6.2662`) gauge configurations.

## 1. Exact Physical Matching Across Three Lattice Spacings

We extend the physically matched 2-grid 4D $\mathrm{SU}(3)$ Wilson-action study (`experiments/su3_4d_phys_matched_gevp/`, Grid 1 at $\beta_1 = 5.8500, L_1 = 12$ and Grid 2 at $\beta_2 = 6.0754, L_2 = 18$) to a third, finer lattice spacing **Grid 3** at exact scale ratio $s_{1\to 3} = a_1 / a_3 = 2$ ($s_{2\to 3} = a_2 / a_3 = 4/3$) using Necco–Sommer (2002) Eq. (2.6):

$$\ln\left(\frac{a}{r_0}\right) = -1.6804 - 1.7331(\beta - 6) + 0.7849(\beta - 6)^2 - 0.4428(\beta - 6)^3.$$

| Quantity | Matching Law | Grid 1 (existing) | Grid 2 (existing) | **Grid 3 (brand-new)** | Physical Value ($r_0$) |
|---|---|---|---|---|---|
| Coupling $\beta$ | Necco–Sommer Eq. 2.6 | `5.8500` | `6.0754` | **`6.2662`** | — |
| $r_0 / a(\beta)$ | $1 : \frac{3}{2} : 2$ | `4.0604` | `6.0909` | **`8.1213`** | $s_{1\to 3} = 2.0001$, $s_{2\to 3} = 1.3333$ |
| $(a/r_0)^2$ | $36 : 16 : 9$ | `0.060655` | `0.026954` | **`0.015162`** | Eliminates $75\%$ of $O(a^2)$ vs Grid 1 |
| Box size $L$ | $L_k a_k = \text{const}$ | `12` ($20{,}736$ sites) | `18` ($104{,}976$ sites) | **`24`** ($331{,}776$ sites) | `2.9554 / 2.9552 / 2.9552` $r_0$ |
| Spatial Wilson loops $R$ | $R_k a_k = \text{const}$ | `{2, 4}` | `{3, 6}` | **`{4, 8}`** | `{0.493, 0.985}` $r_0$ |
| APE steps ($\alpha = 0.50$) | $n_k a_k^2 = \text{const}$ | `{4, 8, 12, 16}` | `{9, 18, 27, 36}` | **`{16, 32, 48, 64}`** | Matched $a\sqrt{2\alpha n_{\mathrm{APE}}}$ |
| Primary GEVP lag $(t_0, t_1)$ | $\tau_k a_k = \text{const}$ | `(0, 2)` | `(0, 3)` | **`(0, 4)`** | `0.493` $r_0$ |
| Matched fit windows | `[t1..2*t1]` / `[0..2*t1]` | `[2..4]` / `[0..4]` | `[3..6]` / `[0..6]` | **`[4..8]` / `[0..8]`** | `[0.493, 0.985] r_0` / `[0, 0.985] r_0` |
| Chains (`Disc + Hold`) | Balanced 5 HOT + 5 COLD per half | `10x200 + 10x200` | `10x200 + 10x200` | **`10x100 + 10x100`** | `3.32e8` site-configs per half ($1.58\times$ Grid 2) |

## 2. Grid 3 Monte Carlo & Blinding Schedule (Frozen Before GPU Run)

- **Generator:** 100% pure seeded `OM-2` SM121 VFIO v6 (`src/su3_gb10_vfio_grid3.om`), zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`.
- **Thermalization & updates:** `nTherm = 200` heatbath sweeps (`+ 4` Cabibbo–Marinari over-relaxation sweeps per sweep), `nSep = 5` sweeps between measurements, `nMeas = 100` measurements per chain.
- **Discovery chains (`chain_00..09`):**
  - Seeds `93001..93010`, alternating `init = HOT (1)` for even indices (`00, 02, 04, 06, 08`) and `init = COLD (0)` for odd indices (`01, 03, 05, 07, 09`).
- **Untouched holdout chains (`chain_10..19`):**
  - Seeds `93011..93020`, alternating `init = HOT (1)` for even indices (`10, 12, 14, 16, 18`) and `init = COLD (0)` for odd indices (`11, 13, 15, 17, 19`).
- **Blinding discipline:**
  1. Grid 3 `su3_grid3_gevp_train.om` sees ONLY `chain_00..09` (8 anonymous probes `P00..P07`, no physical labels) and freezes `FROZEN_V_NORM`, `FROZEN_SIGMAS_DISC`, `FROZEN_WEIGHTS`, and `BEST_MENU_PROBE` behind SHA-256 (`raw_logs/freeze_sha256.txt`) before holdout evaluation.
  2. **Zero-shot cross-grid transfer onto untouched Grid 3 holdout (`chain_10..19`):**
     - **Arm `XFER_G1`:** Frozen Grid 1 standardized eigenvector $v_{\mathrm{norm}}^{(1)}$ (`experiments/su3_4d_phys_matched_gevp/raw_logs/grid1_b585_L12_train.txt`, SHA-256 `e933632a...`) rescaled by Grid 3 discovery $\sigma_{p,\mathrm{disc}}^{(3)}$ (`w_p = v_norm_p^{(1)} / sigma_p^{(3)}`).
     - **Arm `XFER_G2`:** Frozen Grid 2 standardized eigenvector $v_{\mathrm{norm}}^{(2)}$ (`experiments/su3_4d_phys_matched_gevp/raw_logs/grid2_b60754_L18_train.txt`, SHA-256 `56fb9a55...`) rescaled by Grid 3 discovery $\sigma_{p,\mathrm{disc}}^{(3)}$ (`w_p = v_norm_p^{(2)} / sigma_p^{(3)}`).
     - **Arm `LOCAL`:** Grid 3's own blindly trained GEVP weights.
     - **Arms `BASE` (`P00`) & `MENU`:** Smallest-probe baseline and Grid 3 discovery single-probe winner.

## 3. Primary Endpoints & 3-Point Continuum Extrapolation

1. **Drift & independence gates:** Madras–Sokal autocorrelation-corrected split-half drift (`max|z_drift_corr|`), HOT-vs-COLD spatial plaquette parity, and Arvesen U-statistic independent-pair null control across all $\tau \in [0..12]$.
2. **Zero-shot transfer test on Grid 3 holdout:** Paired leave-one-chain-out jackknife comparisons (`df = 9`, $t_{0.975,9} = 2.262$) of `BASE vs LOCAL`, `BASE vs XFER_G1`, `BASE vs XFER_G2`, `LOCAL vs XFER_G1`, and `LOCAL vs XFER_G2` on matched windows `[0..8]` ($[0, 0.985]\,r_0$) and `[4..8]` ($[0.493, 0.985]\,r_0$).
3. **3-point continuum extrapolation (`src/su3_continuum_extrap3.om`):** Weighted linear least-squares fit $r_0 m(a) = c_0 + c_1 (a/r_0)^2$ across Grid 1 ($x_1 = 0.060655$), Grid 2 ($x_2 = 0.026954$), and Grid 3 ($x_3 = 0.015162$) for:
   - Outward matched window `[0.493, 0.985] r_0` (`GEVP_LOCAL` and `XFER_G1` zero-shot across all 3 grids), reporting $c_0 \pm \sigma_{c_0}$, slope $c_1 \pm \sigma_{c_1}$, $\chi^2 / \mathrm{dof}$ ($\mathrm{dof} = 1$), and constant-fit $\chi^2_{\mathrm{const}} / 2$.
   - Short-distance window `[0, 0.985] r_0` (explicitly tracking the $O(a^2)$ contact residual observed in the 2-grid run and testing whether Grid 3 lies on the same linear $a^2$ trajectory).
4. **Honesty commitment:** Every shift, residual, drift statistic, and $\chi^2$ will be reported verbatim without post-hoc window tuning or chain cherry-picking.
