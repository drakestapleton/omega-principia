# Omega Inspector & Dual-Node Verification Receipt — `su3_balaban_fft_quartic_cross_rg16` (Wave 35, Phase 3 Track 3 First Live All-4-Level Simultaneous Nonlocal-FFT Quartic Mayer Crossing $\Psi_{\mathrm{NL}}^{(\mathrm{nw})} < 1$ & Live 4D Chromatic Chessboard Peierls Calibration of Lemma `#24` Across $16^4 \to 8^4 \to 4^4 \to 2^4$)

- **Paper:** First Live All-Four-Level Simultaneous Nonlocal-FFT Quartic Mayer Crossing ($\Psi_{\mathrm{NL}}<1$) and 4D Chromatic Chessboard Large-Field Peierls Calibration of Lemma `#24` Across $16^4\to 8^4\to 4^4\to 2^4$
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_HITS=0`)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`, `XID_DELTA=N/A`; DGX Spark Grace AArch64 CPU, zero GPU touch; MacBook Apple Silicon AArch64 CPU; Raspberry Pi 5 `hub` AArch64 CPU; zero C, zero `gcc`, zero Python, zero Wolfram)

## 1. Dual-Node Zero-Mathlib Lean 4 Verification (`proofs/SU3BalabanFFTQuarticCrossLaw.lean`)
- **Declarations:** `24/24` (`12` positive theorems `thm_01..thm_12` proving exact all-5 non-wrapping contour criterion on $L_0=16, L_1=8, L_2=4$ vs single non-wrapping $1\times 1$ plaquette on $L_3=2$, exact $O(\beta_0^{-1})$ quartic Mayer crossing & strict monotonicity, simultaneous all-4-level crossing preserving $L_1/L_2$ RG scale invariance, exact 6-plane orthogonal 4-axis partition $(\mu,\nu;\rho_1,\rho_2)$, exact vertex- and link-disjointness of chromatic triples $(x, x+\hat e_{\rho_1}, x+\hat e_{\rho_2})$ on all even tori $(2M)^4$ ($M \ge 1$, including $L_3=2$) vs adjacent link sharing along $+\hat e_\mu$, chessboard Peierls factorization bounds for $R_2^{\mathrm{chr}}, R_3^{\mathrm{chr}}$, exact 1-loop $SU(3)$ $\chi^2_8$ Erlang-4 polynomial $P_3(u) = 6 + 6u + 3u^2 + u^3$ identity $7 P_3(u+1) + (2 + 9u + 15u^2 + 12u^3) = 19 P_3(u)$ proving strict exponential decay for all $u \ge 0$ & asymptotic step bound $2 P_3(u+1) < 3 P_3(u)$ for $u \ge 12$, exact $T^4$ periodic winding BFS lower bound matching $T_7$ anchors `81` vs `40`, and center-free compact Lie-group universality across $G_2, F_4, E_8$ + `12` broken-model negative controls `neg_ctrl_01..neg_ctrl_12`)
- **Hygiene:** `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `broken_model_controls: 12/12 PASS`
- **Axioms:** `axioms: [propext, Quot.sound]` (`6/24` zero-axiom `[]`, `4/24` `[propext]`, `14/24` `[propext, Quot.sound]`, zero `Classical.choice`)
- **Dual-Node Exact Axiom Parity (`MacBook Lean 4.32.2 nice -n 15 lean -j 1` == `DGX Spark Lean 4.36.0`, Spark Peak RSS `402.1 MiB <= 1.5 GiB`, `0.92s`):**
  - Axiom stdout SHA-256: `9203e21acf109e9d87d9e23653270aab7ab7ca557855fec5d1a0a57e773b7bad`

## 2. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)
- `src/su3_balaban_fft_quartic_cross_rg16.om` (`4,870` L): `rc=0 scan_status=CLEAN` (`functions=256, edges=605, max_regs=15, reg_over=0, spill_regs=0, param_over6=0, eager_bounds=0, call_cycles=0`; 2-node bit-exact `7/7` machine-precision self-test PASS `MacBook == Spark`, SHA-256 `13c993669596e280fa1276403d114f95da8513e5fd5b6bfda19a8bbd789236b9`; `T1` Gell-Mann Parseval `1.33e-15`, 4D FFT round-trip `1.11e-15`, FFT Parseval `1.42e-14`; `T2` minimal Landau `thetaLG=9.69e-19`, midpoint-phase Ward `D_L/D_T=1.15e-15`; `T3` analytic Wilson inverse-FFT `c0_err=2.84e-14, c1_err=3.55e-15, cge2=3.55e-15, e11_err=1.54e-14`; `T4` 5-contour Parseval `4.40e-20`, Abelian quartic cancel `1.56e-05`; `T5` 3-step cold `0.00e+00`, random gauge invariance `1.11e-16`; `T6` distance-4 locality `hyp=0.00e+00` vs `ape2=1.31e-04`; `T7` $\chi^2_8$ survival `5.55e-17`, 8-site wrapping ring `bfs_ring_sw=81.000000`, contractible 2x2 block `blk_sw=40.000000`, chromatic-vs-adjacent pair/triple count error `0.00e+00`)
- `src/su3_balaban_fft_quartic_cross_rg16_fit.om` (`372` L): `rc=0 scan_status=CLEAN` (`functions=13, edges=15, max_regs=6, reg_warn=0, spill_regs=0`; 3-node bit-exact `MacBook == Spark == Pi 5 hub` stdout SHA-256 `18c7593547f4da4962a7a730c716f619f47b85a4f61c23d713c297a36f31b7ff`, `PASS checks=7/7 ensembles=8 configs=144 links=40264704 peierls=241588224`)
- `src/omsci_su3_balaban_fft_quartic_cross_rg16.om` (`646` L): `rc=0 scan_status=CLEAN` (`functions=30, edges=53, max_regs=11, reg_warn=0, spill_regs=0`; 3-node bit-exact witness stdout SHA-256 `35f6177bd1dc6e1814a0ad93f25c2e463900957983b6afd11bc22857bc63fb7a`)
- `src/omsci_su3_balaban_fft_quartic_cross_rg16_publish.om` (`381` L): `rc=0 scan_status=CLEAN` (`functions=18, edges=30, max_regs=11, reg_warn=0, spill_regs=0`)

## 3. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule & Tamper Guards
- **Capsule:** `paper/su3_balaban_fft_quartic_cross_rg16.omp` (`672` bytes)
  - `omh08_x0`: `0x1397ec0155179351`
  - `root_digest`: `0x08e8484a814df96b`
  - **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark Grace aarch64` == `Raspberry Pi 5 hub aarch64`):**
    - SHA-256: `894d64fce62ea03bd542f64f0371169c4f7a22e0769b2bd7c397a12338b5cbb1`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`
- **Internal Witness Guards (`6/6`):** `rc=61..66 PASS`
- **External 1-Bit Tamper (`seek=192` witness-payload flip into publisher across all 3 nodes):** MacBook `rc=61 / 0 B`, Spark `rc=61 / 0 B`, Pi 5 `hub` `rc=61 / 0 B` (`FAIL_CLOSED PASS`)

## 4. 3-Node Exact Publisher Parity, JSON, Solo-Author, URL & PDF Checks
- **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark aarch64` == `Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_fft_quartic_cross_rg16.tex`: `484b45aa7f064b9160676cd4e3f4ffea1210ebaa17b925ff79bc01d6f187cb6e`
  - `paper/su3_balaban_fft_quartic_cross_rg16.zenodo.json`: `4234155cc156d54185d0c30d7be0f8d035a08fe368600325acdcefad63b06d83` (`jq empty` PASS)
  - `paper/su3_balaban_fft_quartic_cross_rg16.cff`: `517b32fb0b6eb9832ada146fe86c014a4eb59caca5bddb35cc1a242773496bfa`
- **Solo-Author Check:** `PLURAL_HITS=0` (zero editorial first-person plural pronouns), `WITHDRAWN_CITATIONS=0` (zero citations to withdrawn Zenodo records)
- **URL Check (`receipt-lint-cli.js urls`):** `HTTP 200` on ALL `11/11` cited live Zenodo DOIs:
  - https://doi.org/10.5281/zenodo.24905673 (`#469`, Lemma `#20`)
  - https://doi.org/10.5281/zenodo.24906509 (`#472`, Wave 32 Full 6-Link LW)
  - https://doi.org/10.5281/zenodo.24907974 (`#474`, Wave 33 Nonlocal 6/7-Op Covariance)
  - https://doi.org/10.5281/zenodo.24908016 (`#475`, Lemma `#21`)
  - https://doi.org/10.5281/zenodo.24908286 (`#476`, Paper K Live GB10 Stochastic `hypHK_rec15`)
  - https://doi.org/10.5281/zenodo.24908339 (`#477`, Lemma `#22` Nonlocal Combes--Thomas & Saddle Mayer)
  - https://doi.org/10.5281/zenodo.24908703 (`#478`, Milestone 6 RP Makeenko--Migdal & Louvre)
  - https://doi.org/10.5281/zenodo.24908870 (`#479`, Lemma `#23` Polymer-Localized SF+LF Cluster)
  - https://doi.org/10.5281/zenodo.24909120 (`#480`, Wave 34 4D-FFT Nonlocal Covariance `C_k^{-1}(p)` — `continues`)
  - https://doi.org/10.5281/zenodo.24909412 (`#481`, Uniform 4-Link Plaquette Gap v2 `[0, 1.0350]`)
  - https://doi.org/10.5281/zenodo.24909603 (`#483`, Lemma `#24` Unconditional 4D Osterwalder--Seiler Chromatic Chessboard Peierls — `isSupplementTo`)
- **PDF Compile (`nice -n 15 tectonic`):** `rc=0`, **`OVERFULL_HBOX=0`**, `140,599` bytes

## 5. Headline Live DGX Spark Grace $16^4 \to 8^4 \to 4^4 \to 2^4$ Summary (`8` Ensembles `{6, 20, 80, 160, 320, 480, 640, 960}`, `nTh=24, nConf=18, nSep=2`, `144` 4-Level Configs under `hypHK_rec15` = `40,264,704` Landau-Fixed $SU(3)$ Links, `322,117,632` Scalar 4D-FFT Sites, `241,588,224` Thresholded Peierls Plaquette Evaluations)
- **First Live All-4-Level Simultaneous Nonlocal-FFT Quartic Mayer Crossing (`Psi_NL^(nw) < 1` and `< 0.50`):**
  - `beta_0 = 320` (Wave 34 subcritical benchmark): `L_0=0.2020`, `L_1=1.5002`, `L_2=1.4775` (`1.51%` RG invariance), `L_3^(nw)=0.1548`.
  - `beta_0 = 480` (**FIRST simultaneous all-4-level crossing `< 1.0`**): `L_0=0.1269`, `L_1=0.9422`, `L_2=0.4875`, `L_3^(nw)=0.3964` (all 4 `< 1.0`).
  - `beta_0 = 640` (**BOTH `Psi_NL^(nw) < 1` AND analytic `Psi_Q17^(nw) < 1` on ALL 4 levels**): `Psi_NL = 0.0998 / 0.7432 / 0.5906 / 0.1593`; `Psi_Q17 = 0.1012 / 0.5774 / 0.7718 / 0.0756`.
  - `beta_0 = 960` (**DEEP SUB-HALF `< 0.50` across ALL 4 levels on BOTH norms**): `Psi_NL = 0.0662 / 0.4697 / 0.3889 / 0.1447`; `Psi_Q17 = 0.0673 / 0.3712 / 0.4992 / 0.0523`; exact `L_1` halving `480 -> 960 = 2.0059x` (within `0.30%` of exact `O(beta_0^-1)`), `372.3x` total `L_1` collapse (`174.89 -> 0.470`), `790.8x` `L_2` collapse (`307.51 -> 0.389`), `177x` (`L_1`) and `394x` (`L_2`) `1x1` plateau annihilation, `496.6x` 10-link `2x3` collapse (`1.285 -> 0.00259`), and preserved Combes--Thomas decay (`gam12 = 1.381 / 1.183 / 0.449 > 0.25`) and mode Gaussianity (`G_1 = 1.0026`).
- **Live 4D Chromatic Chessboard Large-Field Peierls & $T^4$ Winding Percolation Calibration (Lemma `#24` `#483`):**
  - Link-disjoint chromatic vs adjacent link-sharing gap: at `beta_0 = 80, d = 0.05, L_1`: `R2chr = 1.0160` vs `R2adj = 1.2327` (`14.5x` excess-correlation gap); at `beta_0 = 20, d = 0.165, L_2`: `R2chr = 0.9765 < 1.0 < 1.1314 = R2adj`; at `beta_0 = 160, d = 0.05, L_0`: `R2chr = 0.0000` across `7.08M` plaquettes while `R2adj = 17.6643`.
  - Exact 1-loop $SU(3)$ $\chi^2_8$ survival tail match across 4 orders of magnitude: `beta_0 = 80, d = 0.05, L_0` (`4.356e-2` vs `4.234e-2`, `2.87%`); `beta_0 = 80, d = 0.10, L_0` (`8.957e-5` vs `9.293e-5`, `3.61%`); `beta_0 = 160, d = 0.05, L_0` (`8.943e-5` vs `9.380e-5`, `4.65%`).
  - Sharp $T^4$ de-percolation transition & total weak-coupling Peierls extinction: `beta_0 = 6` fully percolated (`PwrapLF = 1.0`, `SmaxLF = V_k`); `beta_0 = 20` (`d = 0.165 -> 0.25`) collapses `SmaxLF` `2,138x` on `L_0` (`33,493 -> 15.7`, `PwrapLF: 1 -> 0`), `295x` on `L_1`, `38x` on `L_2`; `beta_0 >= 320` achieves **0 LF defects across `30,198,528` plaquettes** (all 4 thresholds, all 4 RG levels).
- **Honest Open Boundaries:** On `L_3 = 2^4`, period-2 wrapping `2x2`/`2x3` Polyakov commutators keep full 5-contour `Psi_NL^(5c) = 31.67 > 1` (`218.9x` above non-wrapping `1x1` `0.1447`); on `L_2 = 4^4` (`256` sites), finite-sample variance in `dNL` dips `Psi_NL^(nw)` below `L_1` at `beta_0 = 480..960` while low-variance `Psi_Q17^(nw)` tracks exact `O(beta_0^-1)` (`1.437 -> 0.499`); `beta_0 = 6.0` sits in the percolated middle canyon (`PwrapLF = 1.0`, `Z_UV_IR(L_0) = 2.585`, `r_lt1 = 0.038` on `L_3`); finite-volume `16^4 -> 2^4` MC, unconditional multi-block `k -> inf` RG, middle canyon `(1.0350, 93)`, and the Clay Millennium `a -> 0` mass gap remain OPEN; center-independence across `G_2, F_4, E_8` is explicitly preserved.
- **Persistent Spark Log SHA-256 Manifest (`~/su3_vortex_night_logs/w35/fft_pei_*.log`):**
  `b6=91b1b76f...`, `b20=2a979441...`, `b80=0838f976...`, `b160=d1d8f5e9...`, `b320=9948c6f5...`, `b480=28a655ff...`, `b640=deb8f162...`, `b960=9c015345...`.

## 6. Artifact SHA-256 Manifest (`10` Verified Deliverables)
| File | SHA-256 |
| --- | --- |
| `proofs/SU3BalabanFFTQuarticCrossLaw.lean` | `1746e7323cc4e1768d98b347abc8bc4fb840471b8589801b448f750f627619a0` |
| `src/su3_balaban_fft_quartic_cross_rg16.om` | `89c7f13f51c432726f8057a16d15ae9f4939fd7b046b3a594eb0e93b89e16679` |
| `src/su3_balaban_fft_quartic_cross_rg16_fit.om` | `6ecf55ff5ffc2c1076c9a890c8ae1da499296b769cf5f06e5d78ad0d0ff758f9` |
| `src/omsci_su3_balaban_fft_quartic_cross_rg16.om` | `3ba88501db6038493821e04e4b2d7873a64cfc10195e243d6068de712172961b` |
| `src/omsci_su3_balaban_fft_quartic_cross_rg16_publish.om` | `6297b45cd2ac7615441c7cd0c2af8da102b3292406525f77aa0d6f791b579660` |
| `paper/su3_balaban_fft_quartic_cross_rg16.omp` | `894d64fce62ea03bd542f64f0371169c4f7a22e0769b2bd7c397a12338b5cbb1` |
| `paper/su3_balaban_fft_quartic_cross_rg16.tex` | `484b45aa7f064b9160676cd4e3f4ffea1210ebaa17b925ff79bc01d6f187cb6e` |
| `paper/su3_balaban_fft_quartic_cross_rg16.zenodo.json` | `4234155cc156d54185d0c30d7be0f8d035a08fe368600325acdcefad63b06d83` |
| `paper/su3_balaban_fft_quartic_cross_rg16.cff` | `517b32fb0b6eb9832ada146fe86c014a4eb59caca5bddb35cc1a242773496bfa` |
| `paper/su3_balaban_fft_quartic_cross_rg16.pdf` | `36314c2a0f07980ec177f17e9768a249374e1944f2e776366d9fa5ea80c6e526` |
