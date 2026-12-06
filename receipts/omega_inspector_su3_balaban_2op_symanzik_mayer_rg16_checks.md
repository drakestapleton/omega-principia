# Omega Inspector & Dual-Node Verification Receipt — `su3_balaban_2op_symanzik_mayer_rg16` (Wave 31, Phase 3 Track 3 3-Op Schwinger–Dyson & 2-Op Symanzik Mayer Absorption)

- **Paper:** Exact Three-Operator 4D $\mathrm{SU}(3)$ Schwinger--Dyson Decomposition (Plaquette, $1\times 2$ Rectangle, and $1\times 1\times 1$ Chair), Two-Operator Symanzik Absorption ($49\times$ Rectangle KP Collapse), and Chair Dominance in Balaban Block-Spin RG on $16^4 \to 8^4 \to 4^4$
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_HITS=0`)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`, `XID_DELTA=N/A`; DGX Spark Grace AArch64 CPU, zero GPU touch; MacBook Apple Silicon AArch64 CPU; Raspberry Pi 5 `hub` AArch64 CPU; zero C, zero `gcc`, zero Python, zero Wolfram)

## 1. Dual-Node Zero-Mathlib Lean 4 Verification (`proofs/SU3Balaban2OpSymanzikMayerLaw.lean`)
- **Declarations:** `22/22` (`10` positive theorems `thm_01..thm_10` incl. exact 4D closed link-overlap coordinations `C_plaq=21`, `C_rect=87`, `C_chair=348` [`427-79`], exact KP threshold `1/(348e) in (0.001057, 0.001058)`, Lüscher–Weisz continuum weights `c0+8*c1+16*c2=1`, exact 2-op Symanzik quartic suppression `25.3x` at `beta_0=40` & `49x` at `beta_0=80`, `kp21P_c + kp87Q_c < 1` at `beta_0=80`, `hypHK_rec15` vs `hypHK_polar` `19.1x` link-budget dominance, chair linear bottleneck `> 94x` gap for Balaban Lemma `#19` + `12` broken-model negative controls `neg_ctrl_01..neg_ctrl_12`)
- **Hygiene:** `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `broken_model_controls: 12/12 PASS`
- **Axioms:** `axioms: [propext]` (`20/22` zero-axiom `[]`, `2/22` `[propext]`, zero `Classical.choice`, zero `Quot.sound`)
- **Dual-Node Exact Axiom Parity (`MacBook Lean 4.32.2 nice -n 15 lean -j 1` == `DGX Spark Lean 4.36.0`, Spark Peak RSS `403.0 MiB <= 1.5 GiB`, `0.88s`):**
  - Axiom stdout SHA-256: `8fb98200747fbc0ed30b4fcb84632994e2d748c02d1b9c449db6d74aab46d99b`

## 2. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)
- `src/su3_balaban_2op_symanzik_mayer_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=211, edges=550, max_regs=12, reg_over=0, spill_regs=0, param_over6=0, eager_bounds=0, call_cycles=0`; 2-node bit-exact `6/6` zero-error self-test PASS, SHA-256 `5474851b46f6841e093353021dfeb0bc2182524f72744e8b5ab5549d8c31bbbb`; `T1` `W12`/`Wchair` consistency `0.000000000`, `T2` cold 2-step 3-op zero `0.000000000`, `T3` 2-step 3-op SD & Mayer gauge invariance `0.000000000`, `T4` exact 18-rectangle + 72-chair staple gauge covariance `0.000000000`, `T5` exact 4D closed link-overlap coordinations `plaq=21, rect=87, chair_L1=348, chair_L2=348`, `T6` 3x3 Cramer residual `0.000000000` & distance-4 locality `hyp=0.000000000` vs `ape2=0.000108280`)
- `src/su3_balaban_2op_symanzik_mayer_rg16_fit.om`: `rc=0 scan_status=CLEAN` (`functions=12, max_regs=5, reg_warn=0, spill_regs=0`; 3-node bit-exact `MacBook == Spark == Pi 5 hub` stdout SHA-256 `cb00becbe43f224dd69e5365df454ba493d2778fca2c4b24b569d3d1a04886ef`, `PASS checks=7/7 ensembles=7 chairs=70189056`)
- `src/omsci_su3_balaban_2op_symanzik_mayer_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=30, max_regs=11, reg_warn=0, spill_regs=0`; 3-node bit-exact witness stdout SHA-256 `35e72eebcea1be560e7891c5534b5b6b3ea007006bae6942e53b094379178419`)
- `src/omsci_su3_balaban_2op_symanzik_mayer_rg16_publish.om`: `rc=0 scan_status=CLEAN` (`functions=18, edges=30, max_regs=11, reg_warn=0, spill_regs=0`)

## 3. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule & Tamper Guards
- **Capsule:** `paper/su3_balaban_2op_symanzik_mayer_rg16.omp` (`672` bytes)
  - `omh08_x0`: `0xd99fbfb52f2623a9`
  - `root_digest`: `0x2674c0b8195b0f0d`
  - **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark Grace aarch64` == `Raspberry Pi 5 hub aarch64`):**
    - SHA-256: `2236b5aeedc3133fda9037c9bcc468b031aece354868274c50acbdf226170646`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`
- **Internal Witness Guards (`6/6`):** `rc=61..66 PASS`
- **External 1-Bit Tamper (`seek=192` witness-payload flip into publisher across all 3 nodes):** MacBook `rc=61 / 0 B`, Spark `rc=61 / 0 B`, Pi 5 `hub` `rc=61 / 0 B` (`FAIL_CLOSED PASS`)

## 4. 3-Node Exact Publisher Parity, JSON, Solo-Author, URL & PDF Checks
- **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark aarch64` == `Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_2op_symanzik_mayer_rg16.tex`: `e4e5803eff4bd29488013cc97fff9a0e07547d45a83a96e4db90c845828ba92c`
  - `paper/su3_balaban_2op_symanzik_mayer_rg16.zenodo.json`: `342fc4a401b5f2d164177274ba6295d80ec896da51c2a9e19323f38e6bac8216` (`jq empty` PASS)
  - `paper/su3_balaban_2op_symanzik_mayer_rg16.cff`: `5c9404eaf1e0534190ea0db7a8a25776546559f68bde1788e2406bf7a7a86036`
- **Solo-Author Check:** `PLURAL_HITS=0` (`we|We|our|Our|us|Us`), `WITHDRAWN_0743=0`
- **URL Check (`receipt-lint-cli.js urls`):** `HTTP 200` on ALL `10/10` cited live Zenodo DOIs (`24893527`, `24896501`, `24898587`, `24898711`, `24899391`, `24899462`, `24900038`, `24900135`, `24902458`, `24902867`)
- **PDF Compile (`nice -n 15 tectonic`):** `rc=0`, **`OVERFULL_HBOX=0`**, `3` pages, `130,610` bytes

## 5. Headline Live DGX Spark Grace $16^4 \to 8^4 \to 4^4$ Summary (`7` Ensembles `6.00..80.0`, `168` Configs = `5,849,088` Coarse Edges, `8,773,632` Plaquettes, `17,547,264` Rectangles, `70,189,056` Chairs)
- **7/7 Zero-Bias 3-Op SD `L_0` Calibration & Exact 4D Coordinations (`21 / 87 / 348`):** All `7/7` pure-Wilson `16^4` ensembles (`1,572,864` links per `beta_0`) recover `bPlaq3 = beta_0`, `|cRect3| < 600 ppm` (`4..570 ppm`), and `|cChair3| < 400 ppm` (`13..387 ppm`); exact closed link-overlap enumeration gives `C_plaq=21`, `C_rect=87`, and `C_chair=348` (`427 - 79`, `1/(348e) in (0.001057, 0.001058)`) identically on `L_1 = 8^4` and `L_2 = 4^4`.
- **49x Rectangle KP Collapse & Simultaneous 2-Op Quartic Crossing (`hypHK_rec15`):** Absorbing `c_rect` into `S_ref^(2op) = beta_plaq*S_1x1 + beta_rect*S_1x2` drops plaquette KP `21*e*zP_cen < 1` already at `beta_0 = 12.0` (`0.2554 L_1 / 0.4137 L_2`, `6.7x` lower coupling than Wave 30) down to `0.0694 L_1 / 0.1555 L_2` at `beta_0 = 80.0`; absorbed rectangle quartic KP `87*e*zRq_cen` drops below `1.0` already at `beta_0 = 40.0 L_1` (`0.9090`, `25.3x` reduction vs unabsorbed `22.96`) and collapses `49x` at `beta_0 = 80.0` (`0.4702 L_1 / 0.5251 L_2` vs unabsorbed `23.05 / 24.67`), yielding combined 2-op quartic sum `kp21P_c + kp87Q_c = 0.5396 (L_1) / 0.6806 (L_2) < 1.0`.
- **Positive Chair Dominance vs `hypHK_polar` Runaway:** In `hypHK_rec15`, positive `bChair3` grows monotonically `+0.376 -> +5.869 (L_1)` and `+0.369 -> +6.127 (L_2)`, surpassing `bRect3` (`+4.992 -> +5.289`) and supplying `16*bChair3 = 93.9 > 74%` of `bEff3 = 126.06 > 0` (`14/14` positive) while smoothly driving `bPlaq3` negative above `beta_0 ~ 18` (`+2.36 -> -7.78`). By contrast, `hypHK_polar` drives negative `bRect3 = -269.6..-911.7` and `bChair3 = -188.8..-530.0`, forcing `bEff3 = -879..-3,323 < 0` on `14/14` pairs and `6.8x (L_1) / 19.1x (L_2)` worse universal link-budget KP `Phi_link^cen` at `beta_0 = 80.0`.
- **Honest Open Boundaries:** Even with 2-op quartic KP `< 1`, the unabsorbed chair linear activity `zCh_cen ~ 0.087..0.095` keeps `348*e*zCh_cen ~ 82.5..90.0` (`sumExactCen = 83.03 L_1 / 90.68 L_2`, `phiCen = 103.07 L_1 / 112.57 L_2 > 1`), empirically calibrating why Balaban's rigorous small-field Gaussian reference `C_k^(-1)` (Foundational Lemma `#19`, `#463`) must absorb all 6-link operators (`> 94x` suppression to `O((17/64)*e_c^2)`); Mathlib Lemma `#20` nonlinear edge factor, infinite-volume `L, k -> inf` RG/Mayer convergence, and the Clay Millennium `a -> 0` mass gap remain OPEN; center-independence across `G_2, F_4, E_8` is explicitly preserved.

## 6. Artifact SHA-256 Manifest (`10` Verified Deliverables)
| File | SHA-256 |
| --- | --- |
| `proofs/SU3Balaban2OpSymanzikMayerLaw.lean` | `b257eb130537d21495d8b088e13a21dee23a1e7e56a3c3211e96a06a7d3be398` |
| `src/su3_balaban_2op_symanzik_mayer_rg16.om` | `1ce673260c865eaab379e436ec3654f1d768d6022a6eaf72fa4dd52cf776b5a9` |
| `src/su3_balaban_2op_symanzik_mayer_rg16_fit.om` | `aa63ac0d37e20d1209f2247b5c9db440560a296020e2836d926588addb3a8468` |
| `src/omsci_su3_balaban_2op_symanzik_mayer_rg16.om` | `62c34305d64dd389eab441cf3eb8b3eda1381468c310da1e43c85601958d6a5b` |
| `src/omsci_su3_balaban_2op_symanzik_mayer_rg16_publish.om` | `b8d8bdbcd8c3ffa626bdec69e9568555318bd1f27554ea6f3f80f2967e60e21f` |
| `paper/su3_balaban_2op_symanzik_mayer_rg16.omp` | `2236b5aeedc3133fda9037c9bcc468b031aece354868274c50acbdf226170646` |
| `paper/su3_balaban_2op_symanzik_mayer_rg16.tex` | `e4e5803eff4bd29488013cc97fff9a0e07547d45a83a96e4db90c845828ba92c` |
| `paper/su3_balaban_2op_symanzik_mayer_rg16.zenodo.json` | `342fc4a401b5f2d164177274ba6295d80ec896da51c2a9e19323f38e6bac8216` |
| `paper/su3_balaban_2op_symanzik_mayer_rg16.cff` | `5c9404eaf1e0534190ea0db7a8a25776546559f68bde1788e2406bf7a7a86036` |
| `paper/su3_balaban_2op_symanzik_mayer_rg16.pdf` | `75f412e565d80612fe560d9237e4e515b48d1404d2dd46075d07eadcb0e7db76` |
