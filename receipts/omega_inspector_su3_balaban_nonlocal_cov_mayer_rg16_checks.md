# Omega Inspector & Dual-Node Verification Receipt — `su3_balaban_nonlocal_cov_mayer_rg16` (Wave 33, Phase 3 Track 3 Nonlocal 6-Op/7-Op Gaussian Covariance $C_k^{-1}$ & 10-Link $2\times 3$ Mayer RG)

- **Paper:** Nonlocal Six-Operator Gaussian Covariance $C_k^{-1}$ Absorption, First Simultaneous $L_1\& L_2$ Universal Link-Budget Kotecký--Preiss Crossing ($\Phi_{\mathrm{link}}^{(5\mathrm{red})}=0.644/0.700<1$), and $118.7\times$ Exponential Perimeter Decay ($P=4\to 10$) in 4D $\mathrm{SU}(3)$ Balaban RG
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_HITS=0`)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`, `XID_DELTA=N/A`; DGX Spark Grace AArch64 CPU, zero GPU touch; MacBook Apple Silicon AArch64 CPU; Raspberry Pi 5 `hub` AArch64 CPU; zero C, zero `gcc`, zero Python, zero Wolfram)

## 1. Dual-Node Zero-Mathlib Lean 4 Verification (`proofs/SU3BalabanNonlocalCovMayerLaw.lean`)
- **Declarations:** `22/22` (`10` positive theorems `thm_01..thm_10` incl. exact 4D closed link-overlap coordinations `C_plaq=21`, `C_rect=87`, `C_chair=348`, `C_pgam=118`, `C_2x2=65`, `C_1x3=133` [`185-52`], `C_2x3=179` [`291-112`], exact KP thresholds `1/(133e) in (0.002766, 0.002767)` & `1/(179e) in (0.002055, 0.002056)`, universal 7-species link-budget KP soundness across perimeters `4,6,8,10`, 7x7 SD Gram PSD, canonical `v_LW`-reduced 5-op equivalence, simultaneous `L_1 & L_2` `Phi_link^(5red) < 1`, full 6-op `Phi_link^(6op) < 1`, `118.7x` exponential perimeter decay `P=4->10`, and honest 10-link `2x3` audit + `12` broken-model negative controls `neg_ctrl_01..neg_ctrl_12`)
- **Hygiene:** `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `broken_model_controls: 12/12 PASS`
- **Axioms:** `axioms: [propext, Quot.sound]` (`20/22` zero-axiom `[]`, `1/22` `[propext]`, `1/22` `[propext, Quot.sound]`, zero `Classical.choice`)
- **Dual-Node Exact Axiom Parity (`MacBook Lean 4.32.2 nice -n 15 lean -j 1` == `DGX Spark Lean 4.36.0`, Spark Peak RSS `351.6 MiB <= 1.5 GiB`, `1.01s`):**
  - Axiom stdout SHA-256: `6e798f601247acfded1c24553e4cd63cf4d4115f6dfd0c477c8763adf3ecaaa8`

## 2. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)
- `src/su3_balaban_nonlocal_cov_mayer_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=253, edges=667, max_regs=14, reg_over=0, spill_regs=0, param_over6=0, eager_bounds=0, call_cycles=0`; 2-node bit-exact `6/6` zero-error self-test PASS, SHA-256 `2b282b9a46fea20c977e1b36d8917be42526f50ac3045c1cfdad5d1c01fa9a23`; `T1` all-7-op loop/staple consistency `0.000000000`, `T2` cold 2-step 7-op zero `0.000000000`, `T3` 2-step 7-op SD & Mayer gauge invariance `0.000000000`, `T4` all `180` higher staples covariance `0.000000000`, `T5` exact 4D coordinations `plaq=21, rect=87, chair=348, pgam=118, sq22=65, r13=133, r23=179`, `T6` `res6=0.000000000, res7=0.000000000, res5r=0.000000000, loc_hyp=0.000000000, ape2=0.000113456`)
- `src/su3_balaban_nonlocal_cov_mayer_rg16_fit.om`: `rc=0 scan_status=CLEAN` (`functions=12, max_regs=5, reg_warn=0, spill_regs=0`; 3-node bit-exact `MacBook == Spark == Pi 5 hub` stdout SHA-256 `09b42978e8aaa25af64d842b5a20b6abc534c17033b189e5077d8b77a3e072a1`, `PASS checks=7/7 ensembles=9 r13_23=11280384 l0links=14155776`)
- `src/omsci_su3_balaban_nonlocal_cov_mayer_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=30, max_regs=11, reg_warn=0, spill_regs=0`; 3-node bit-exact witness stdout SHA-256 `5fdf81b00c9566f08e5042518741f6cf7ea0240616b3eacfd7e92fa7ec98801a`)
- `src/omsci_su3_balaban_nonlocal_cov_mayer_rg16_publish.om`: `rc=0 scan_status=CLEAN` (`functions=18, edges=30, max_regs=11, reg_warn=0, spill_regs=0`)

## 3. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule & Tamper Guards
- **Capsule:** `paper/su3_balaban_nonlocal_cov_mayer_rg16.omp` (`672` bytes)
  - `omh08_x0`: `0xf7bf918a300d7298`
  - `root_digest`: `0x5e16da3a068450b9`
  - **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark Grace aarch64` == `Raspberry Pi 5 hub aarch64`):**
    - SHA-256: `5d31f70950c0b5a5e740b545eb516da786b9f9aa8106d4308d3b0eaa037c890c`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`
- **Internal Witness Guards (`6/6`):** `rc=61..66 PASS`
- **External 1-Bit Tamper (`seek=192` witness-payload flip into publisher across all 3 nodes):** MacBook `rc=61 / 0 B`, Spark `rc=61 / 0 B`, Pi 5 `hub` `rc=61 / 0 B` (`FAIL_CLOSED PASS`)

## 4. 3-Node Exact Publisher Parity, JSON, Solo-Author, URL & PDF Checks
- **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark aarch64` == `Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_nonlocal_cov_mayer_rg16.tex`: `ba3d695c4ef01dba5e67f092bb0790a3ffcecdc2f0261fcbfb38c5d78a4dde9d`
  - `paper/su3_balaban_nonlocal_cov_mayer_rg16.zenodo.json`: `b8b19e25c92dd6805b50758fa194c1a27fd8be4d9ccf1d736c3bd75f078c55dc` (`jq empty` PASS)
  - `paper/su3_balaban_nonlocal_cov_mayer_rg16.cff`: `0cebb0b3d97f2aecc5a807802e7fa37ea3a049cab7925b75ff046dd3a99e805f`
- **Solo-Author Check:** `PLURAL_HITS=0` (`we|We|our|Our|us|Us`), `WITHDRAWN_0743=0`
- **URL Check (`receipt-lint-cli.js urls`):** `HTTP 200` on ALL `10/10` cited live Zenodo DOIs (`24898587`, `24899462`, `24900038`, `24900135`, `24902458`, `24902867`, `24904247`, `24905673`, `24906509`, `24906936`)
- **PDF Compile (`nice -n 15 tectonic`):** `rc=0`, **`OVERFULL_HBOX=0`**, `3` pages, `126,606` bytes

## 5. Headline Live DGX Spark Grace $16^4 \to 8^4 \to 4^4$ Summary (`9` Ensembles `6.00..320.0`, `216` Configs under `hypHK_rec15` = `3,760,128` Coarse Edges, `5,640,192` Plaqs & `2x2` Squares, `11,280,384` `1x2`/`1x3`/`2x3` Rects, `45,121,536` Chairs, `15,040,512` `pgam`s, + `14,155,776` `L_0` Links)
- **Exact 7-Op 4D Coordinations (`21 / 87 / 348 / 118 / 65 / 133 / 179`) & `9/9` Zero-Bias `L_0` Calibration:** Live `8^4` enumeration verifies `C_1x3 = 185 - 52 = 133` (`1/(133e) in (0.002766, 0.002767)`) and `C_2x3 = 291 - 112 = 179` (`1/(179e) in (0.002055, 0.002056)`); all `9/9` pure-Wilson `L_0` ensembles calibrate `|cRect6| < 1050 ppm`, `|c22| < 950 ppm`, `|c13| < 600 ppm`, `|c23| < 750 ppm`.
- **First Simultaneous `L_1` & `L_2` Universal Link-Budget KP Crossing (`< 1.0`):** Eliminating the redundant `O(A^2)` `348`-coord chair via `S_chair^(2) = 8*S_plaq^(2) + S_pgam^(2)` yields the non-redundant 5-op perimeter `<= 8` basis `{1x1, 1x2, pgam, 2x2, 1x3}`, preserving `bEff6` to `99.91%` (`467.39 vs 467.82 L_1`, `464.01 vs 464.45 L_2`) while slashing `L_2` noise `20x` (`bPg5r = 24.66 +- 0.14 L_1` vs `24.82 +- 0.56 L_2`) and driving BOTH `L_1 = 8^4` (`sum5r = 0.5006, phi5r = 0.6436 < 1.0`) AND `L_2 = 4^4` (`sum5r = 0.5432, phi5r = 0.6996 < 1.0`, `2.31x` sharper than 6-op) strictly below unity at `beta_0 = 320`. Even with the `348`-coord chair kept explicitly, full 6-op crosses `sum6op = 0.7599 < 1.0` and `phi6op = 0.9686 < 1.0` on `L_1` (`sum7q = 0.8240 < 1.0`).
- **Over-`100x` 8-Link Collapses & `118.7x` Exponential Perimeter Decay (`P=4->10`):** Absorbing `2x2` and `1x3` annihilates Wave 32's `2x2` plateau by `106.1x (L_1) / 104.5x (L_2)` (`5.932 -> 0.0559 L_1`) and collapses `1x3` by `116.1x (L_1) / 113.0x (L_2)` (`4.351 -> 0.0375 L_1`). Nonlocal couplings decay by `> 4x` per `+2` perimeter links: `|bP5r| = 141.45 (P=4) -> 22.19 (P=6) -> 5.54 / 2.21 (P=8) -> 1.19 (P=10)` (`118.7x` total attenuation, directly calibrating Mathlib Lemma `#21`).
- **Honest Open Boundaries:** Leaving the 10-link `2x3` outside `S_ref^(6op)` locks `kp179_23lin` onto a flat `O(1)` plateau `5.02..5.81 > 1` (`phi5r_23lin = 9.44, phi6_23lin = 9.79 > 1`), collapsing `81.3x` to `0.0641 < 1` once absorbed (`sum5r + kp179_23q = 0.5647 < 1`); infinite-range `C_k^(-1)` multi-step `k -> inf` Mathlib Lemma `#21+`, infinite-volume `L -> inf` Mayer convergence, and the Clay Millennium `a -> 0` mass gap remain OPEN; center-independence across `G_2, F_4, E_8` is explicitly preserved.

## 6. Artifact SHA-256 Manifest (`10` Verified Deliverables)
| File | SHA-256 |
| --- | --- |
| `proofs/SU3BalabanNonlocalCovMayerLaw.lean` | `61669d4b7e896f1e75b7184ec8386eb9d5b80edd7d7c91d0529d91fe00ddd50c` |
| `src/su3_balaban_nonlocal_cov_mayer_rg16.om` | `9ca805006607f51074cd9a86358fec24383ebfc07d9e907a8b1738eac47ab8b6` |
| `src/su3_balaban_nonlocal_cov_mayer_rg16_fit.om` | `076f6b27f8b5df21c4bfd55058adcabed158b66441114a1cf31d2ed258121614` |
| `src/omsci_su3_balaban_nonlocal_cov_mayer_rg16.om` | `8b95aa9c40cd41c668d6b08d1a82c8d48c8d4a2429f305a3d41af6a5fa3b979c` |
| `src/omsci_su3_balaban_nonlocal_cov_mayer_rg16_publish.om` | `93f1ecf055f790ca8676606a90f483ade6600f41d8d5dd90eefbddf17ba538ea` |
| `paper/su3_balaban_nonlocal_cov_mayer_rg16.omp` | `5d31f70950c0b5a5e740b545eb516da786b9f9aa8106d4308d3b0eaa037c890c` |
| `paper/su3_balaban_nonlocal_cov_mayer_rg16.tex` | `ba3d695c4ef01dba5e67f092bb0790a3ffcecdc2f0261fcbfb38c5d78a4dde9d` |
| `paper/su3_balaban_nonlocal_cov_mayer_rg16.zenodo.json` | `b8b19e25c92dd6805b50758fa194c1a27fd8be4d9ccf1d736c3bd75f078c55dc` |
| `paper/su3_balaban_nonlocal_cov_mayer_rg16.cff` | `0cebb0b3d97f2aecc5a807802e7fa37ea3a049cab7925b75ff046dd3a99e805f` |
| `paper/su3_balaban_nonlocal_cov_mayer_rg16.pdf` | `2152c91eacf27301a9c9dedcd0878f44966f05c21956eeebf18b7ccccab35c57` |
