# Omega Inspector & Dual-Node Verification Receipt — `su3_balaban_fft_cov_quartic_rg16` (Wave 34, Phase 3 Track 3 Momentum-Space 4D-FFT Nonlocal Balaban Gaussian Covariance $C_k^{-1}(p)$ & Quartic Remainder Across $16^4 \to 8^4 \to 4^4 \to 2^4$)

- **Paper:** Exact Momentum-Space Nonlocal Balaban Gaussian Covariance $C_k^{-1}(p)$ via 4D Radix-2 FFT, Simultaneous $54\times$--$134\times$ Annihilation of All Finite-Range $O(1)$ Plateaus ($1\times 1$--$2\times 3$), and Exponential Combes--Thomas Decay Across Three 4D $\mathrm{SU}(3)$ RG Steps ($16^4\to 2^4$)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_HITS=0`)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`, `XID_DELTA=N/A`; DGX Spark Grace AArch64 CPU, zero GPU touch; MacBook Apple Silicon AArch64 CPU; Raspberry Pi 5 `hub` AArch64 CPU; zero C, zero `gcc`, zero Python, zero Wolfram)

## 1. Dual-Node Zero-Mathlib Lean 4 Verification (`proofs/SU3BalabanFFTCovQuarticLaw.lean`)
- **Declarations:** `22/22` (`10` positive theorems `thm_01..thm_10` proving exact 4D discrete midpoint-phase Ward & transverse-longitudinal projector algebra, exact orthonormal Gell-Mann color Parseval identity $\sum_a (A^a)^2 = 2\operatorname{Tr}(H^2)$, pure-Wilson inverse-FFT zero-tail locality $C_0^{-1}(0)=8\beta, C_0^{-1}(1)=-\beta, C_0^{-1}(r\ge 2)=0$, exact 1-loop 4D $SU(3)$ plaquette equipartition $\langle e_{1\times 1}\rangle = (2/\beta)(V-1)/V$, gauge-invariant rectangle form factor $Q_{R,T}$ & infinite-range quadratic subtraction, exact Abelian negative quartic sign & $\frac{1}{4} < \frac{17}{64}$ Lemma `#18/#20` bound, mode-wise chi-squared Gaussianity `12` vs `24` normalization, 4D Manhattan torus shells `1/8/32/88/192 = 321` & Lemma `#22` Combes--Thomas $9^4 = 6{,}561$ summability, 5-contour 4D coordinations `21+87+65+133+179=485` & 3-step `hypHK` locality $R_{\mathrm{cum}}^{(3)} = 7 a_0 = \frac{7}{8} a_3 < 1 a_3$, and center-free universality across $G_2, F_4, E_8$ + `12` broken-model negative controls `neg_ctrl_01..neg_ctrl_12`)
- **Hygiene:** `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `broken_model_controls: 12/12 PASS`
- **Axioms:** `axioms: [propext, Quot.sound]` (`13/22` zero-axiom `[]`, `3/22` `[propext]`, `6/22` `[propext, Quot.sound]`, zero `Classical.choice`)
- **Dual-Node Exact Axiom Parity (`MacBook Lean 4.32.2 nice -n 15 lean -j 1` == `DGX Spark Lean 4.36.0`, Spark Peak RSS `385.5 MiB <= 1.5 GiB`, `1.21s`):**
  - Axiom stdout SHA-256: `5764584fb10e93c31357df721d442588a5ec9c6de6cde1977cd676a62b121805`

## 2. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)
- `src/su3_balaban_fft_cov_quartic_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=256, edges=660, max_regs=15, reg_over=0, spill_regs=0, param_over6=0, eager_bounds=0, call_cycles=0`; 2-node bit-exact `6/6` machine-precision self-test PASS `MacBook == Spark`, SHA-256 `a8e4610273f0979776c7b04fa69b040793dc9038fabf341aef368a7035c6c0ba`; `T1` Gell-Mann Parseval `8.88e-16`, 4D FFT round-trip `1.11e-15`, FFT Parseval `1.42e-14`; `T2` minimal Landau `thetaLG=5.46e-18`, midpoint-phase Ward `D_L/D_T=1.52e-14`; `T3` analytic Wilson inverse-FFT `c0_err=2.84e-14, c1_err=3.55e-15, cge2=3.55e-15, e11_err=1.54e-14`; `T4` 5-contour Parseval `8.13e-20`, Abelian quartic cancel `1.50e-05`; `T5` 3-step cold `0.00e+00`, random gauge invariance `1.11e-16`; `T6` distance-4 locality `hyp=0.00e+00` vs `ape2=1.31e-04`)
- `src/su3_balaban_fft_cov_quartic_rg16_fit.om`: `rc=0 scan_status=CLEAN` (`functions=13, edges=15, max_regs=6, reg_warn=0, spill_regs=0`; 3-node bit-exact `MacBook == Spark == Pi 5 hub` stdout SHA-256 `b0183f4768f60e8279dea2a7ae779310d0e6a896843d36e7c4890a750b7dc877`, `PASS checks=7/7 ensembles=9 configs=162 links=45297792`)
- `src/omsci_su3_balaban_fft_cov_quartic_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=30, edges=53, max_regs=11, reg_warn=0, spill_regs=0`; 3-node bit-exact witness stdout SHA-256 `ace65c7d1acb0ef824db934e03b528a6d7a55fbdf49e34d8a3cae767ad8eb040`)
- `src/omsci_su3_balaban_fft_cov_quartic_rg16_publish.om`: `rc=0 scan_status=CLEAN` (`functions=18, edges=30, max_regs=11, reg_warn=0, spill_regs=0`)

## 3. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule & Tamper Guards
- **Capsule:** `paper/su3_balaban_fft_cov_quartic_rg16.omp` (`672` bytes)
  - `omh08_x0`: `0xcb9d081043566071`
  - `root_digest`: `0xda74e02c4ef7130c`
  - **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark Grace aarch64` == `Raspberry Pi 5 hub aarch64`):**
    - SHA-256: `3b1ee77f1a00ff53184ba2a310ddc818d655be728463295a40e132e20c681f2e`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`
- **Internal Witness Guards (`6/6`):** `rc=61..66 PASS`
- **External 1-Bit Tamper (`seek=192` witness-payload flip into publisher across all 3 nodes):** MacBook `rc=61 / 0 B`, Spark `rc=61 / 0 B`, Pi 5 `hub` `rc=61 / 0 B` (`FAIL_CLOSED PASS`)

## 4. 3-Node Exact Publisher Parity, JSON, Solo-Author, URL & PDF Checks
- **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark aarch64` == `Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_fft_cov_quartic_rg16.tex`: `58560d5d60bbc749524fece232d8af8c6c2b75f975fbc76de296f15c1935b1c4`
  - `paper/su3_balaban_fft_cov_quartic_rg16.zenodo.json`: `2b24d90f6308c97a3a51a5a614789e3d1e419cb1b9bb5a8aeeccd66bdeda800e` (`jq empty` PASS)
  - `paper/su3_balaban_fft_cov_quartic_rg16.cff`: `90b9eeecae0cfa31d81edf283fa009a2ac36d731297b258ae6727434e24c9c75`
- **Solo-Author Check:** `PLURAL_HITS=0` (zero editorial first-person plural pronouns), `WITHDRAWN_0743=0`
- **URL Check (`receipt-lint-cli.js urls`):** `HTTP 200` on ALL `10/10` cited live Zenodo DOIs:
  - https://doi.org/10.5281/zenodo.24900135 (`#461`, Wave 29 3-Step Capstone)
  - https://doi.org/10.5281/zenodo.24904247 (`#467`, Wave 31 3-Op SD)
  - https://doi.org/10.5281/zenodo.24905673 (`#469`, Lemma `#20`)
  - https://doi.org/10.5281/zenodo.24906509 (`#472`, Wave 32 Full 6-Link LW)
  - https://doi.org/10.5281/zenodo.24907974 (`#474`, Wave 33 Nonlocal 6/7-Op Covariance — `continues`)
  - https://doi.org/10.5281/zenodo.24908016 (`#475`, Lemma `#21`)
  - https://doi.org/10.5281/zenodo.24908286 (`#476`, Paper K Live GB10 Stochastic `hypHK_rec15`)
  - https://doi.org/10.5281/zenodo.24908339 (`#477`, Lemma `#22` Nonlocal Combes--Thomas & Saddle Mayer — `isSupplementTo`)
  - https://doi.org/10.5281/zenodo.24908703 (`#478`, Milestone 6 RP Makeenko--Migdal & Louvre)
  - https://doi.org/10.5281/zenodo.24908870 (`#479`, Lemma `#23` Polymer-Localized SF+LF Cluster)
- **PDF Compile (`nice -n 15 tectonic`):** `rc=0`, **`OVERFULL_HBOX=0`**, `140,029` bytes

## 5. Headline Live DGX Spark Grace $16^4 \to 8^4 \to 4^4 \to 2^4$ Summary (`9` Ensembles `6.00..320.0`, `nTh=24, nConf=18, nSep=2`, `162` 4-Level Configs under `hypHK_rec15` = `45,297,792` Landau-Fixed $SU(3)$ Links, `362,382,336` Scalar 4D-FFT Sites)
- **Pure-Wilson `L_0 (16^4)` Null Control (`beta_0 = 320`):** `C_0 = 2551.0`, `C_1 = -318.78 ~ -beta_0`, `C_2 = 0.279` (`C_1/C_2 = 1,144x`, `gam12 = 7.043`), `M_CT(0.25, r<=4) = 1.015`, `psiNL_weighted = 0.1965 < 1` (`147.4x` collapse from `28.95` at `beta_0=6`, `< 1` for all `beta_0 >= 80`).
- **Simultaneous `54x–134x` Annihilation of ALL 5 Finite-Range `O(1)` Plateaus (`1x1..2x3`) Across ALL 3 RG Levels (`beta_0 = 320`):**
  - `L_1 (8^4)`: `1x1` `6.77% -> 0.125%` (`54.2x`), `1x2` `14.49% -> 0.130%` (`111.1x`), `2x2` `20.82% -> 0.273%` (`76.3x`), `1x3` `17.32% -> 0.190%` (`91.4x`), 10-link `2x3` `22.87% -> 0.409%` (`56.0x`).
  - `L_2 (4^4)`: `1x1` `7.64% -> 0.074%` (`103.8x`), `1x2` `16.62% -> 0.232%` (`71.8x`), `2x2` `24.38% -> 0.182%` (`133.8x`), `1x3` `18.77% -> 0.371%` (`50.6x`), 10-link `2x3` `24.70% -> 0.401%` (`61.6x`).
  - `L_3 (2^4)`: `1x1` `56.2x`, `1x2` `39.4x`, `1x3` `23.8x`; wrapping `2x2` exact `e2 = eGauss = 0`, pure non-Abelian commutator collapses `1,301x` (`0.878 -> 0.000675`).
- **Exact `O(1/beta_0)` Quartic Collapse & Lemma `#18/#20` `17/64` Bound:** Direct `dNL = e(U) - e^(2)(A)` is systematically negative (`e(U) < e^(2)(A)`), halves cleanly at every doubling of `beta_0` (`170.4x` total collapse on 10-link `2x3`: `1.330 -> 0.00781`), stays strictly below `(17/64) e_1x1` across all `7/7` UV couplings (`beta_0 = 8..320`), and shows `sqrt(2)` cubic BCH scaling in `etaRms`.
- **Exponential Combes--Thomas Decay Calibrating Mathlib Lemma `#22` (`#477`) & `0.35%` Scale-Invariant Quartic KP Collapse:**
  - `L_1`: `C_1..C_4 = 146.36 -> 35.29 -> 5.319 -> 1.016` (`gam12=1.422, gam23=1.892, gam34=1.655`, `> 5.6x` faster than `0.25`; `M_CT(0.25, r<=4) = 1.571`, `> 4,000x` below `6,561`; `G_gauss = 1.010`).
  - `L_2`: `C_1..C_4 = 119.01 -> 35.16 -> 10.75 -> 2.957` (`gam12=1.219, gam23=1.185, gam34=1.291`; `M_CT(0.25, r<=4) = 1.627`; `G_gauss = 0.992`).
  - `L_3`: `gam12=0.318, gam23=0.354, gam34=0.277` (all `> 0.25`; `M_CT(0.25, r<=4) = 1.278`).
  - Scale-invariant quartic KP collapse: `L_1` `184.11 -> 1.4256` (`129.1x`, `psiQ17_64 = 1.113`) vs `L_2` `275.95 -> 1.4305` (`192.9x`, `0.35%` RG scale invariance `L_2/L_1 = 1.0035`, zero `O(1)` floor).
- **Honest Open Boundaries:** `psiNL = 1.43 > 1` at `beta_0 = 320` (crosses `< 1` near `beta_0 ~ 460`); at `beta_0 = 6.00`, `Z_UV_IR(L_0) = 3.119 > 1` exposes infrared gluon suppression and small-field fraction collapses `r_lt1 = 0.775 -> 0.551 -> 0.026`; finite-volume `16^4 -> 2^4` MC, unconditional multi-block `k -> inf` RG, middle canyon `(1.007, 93)`, and the Clay Millennium `a -> 0` mass gap remain OPEN; center-independence across `G_2, F_4, E_8` is explicitly preserved.
- **Persistent Spark Log SHA-256 Manifest (`~/su3_vortex_night_logs/w34/fft_*.log`):**
  `b6p00=8d834c3b...`, `b6p50=01efe123...`, `b8p00=df6536e2...`, `b12p0=a2b8bea3...`, `b20p0=0e329b1f...`, `b40p0=ec7d8267...`, `b80p0=5d6cf2d7...`, `b160p0=6f7b6266...`, `b320p0=2be9d301...`.

## 6. Artifact SHA-256 Manifest (`10` Verified Deliverables)
| File | SHA-256 |
| --- | --- |
| `proofs/SU3BalabanFFTCovQuarticLaw.lean` | `cc2688a56e179358193b4b5619b9aa6990afe59316c516d47ba4ac9410d49ca1` |
| `src/su3_balaban_fft_cov_quartic_rg16.om` | `25cd1bc7169c27b3a6ef2d5328d1c1f20a0541ec1b539a6cecc298b599fb63d7` |
| `src/su3_balaban_fft_cov_quartic_rg16_fit.om` | `98e4cfb8d219f0e4445218936ed3ce31fdc54c044d6b40d7119105fb927946f6` |
| `src/omsci_su3_balaban_fft_cov_quartic_rg16.om` | `137855110fd613edce527e2bb22eee721b90e59fd2f634b94739baf92eec34b7` |
| `src/omsci_su3_balaban_fft_cov_quartic_rg16_publish.om` | `0946ba935517d7dafe5cc5778d16df93eddfab9b5e0eafefcd488f7e53c92b5c` |
| `paper/su3_balaban_fft_cov_quartic_rg16.omp` | `3b1ee77f1a00ff53184ba2a310ddc818d655be728463295a40e132e20c681f2e` |
| `paper/su3_balaban_fft_cov_quartic_rg16.tex` | `58560d5d60bbc749524fece232d8af8c6c2b75f975fbc76de296f15c1935b1c4` |
| `paper/su3_balaban_fft_cov_quartic_rg16.zenodo.json` | `2b24d90f6308c97a3a51a5a614789e3d1e419cb1b9bb5a8aeeccd66bdeda800e` |
| `paper/su3_balaban_fft_cov_quartic_rg16.cff` | `90b9eeecae0cfa31d81edf283fa009a2ac36d731297b258ae6727434e24c9c75` |
| `paper/su3_balaban_fft_cov_quartic_rg16.pdf` | `86066533a723de245af2873235c5439fe43cb47f9c7e11d5e51ef3cd29231d33` |
