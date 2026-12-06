# Omega Inspector & Dual-Node Verification Receipt — `su3_balaban_3op_lw_mayer_rg16` (Wave 32, Phase 3 Track 3 Full 6-Link Lüscher–Weisz Absorption & 8-Link $2\times 2$ Scaling)

- **Paper:** Full Six-Link Lüscher--Weisz Absorption ($164.7\times$ Chair Collapse, $\Phi_{\mathrm{link}}^{(6\mathrm{link})}=0.786<1$), Exact All-Momentum Quadratic Null Identity, and $O(1)$ vs.\ $O(1/\beta_0)$ Eight-Link $2\times 2$ Scaling in 4D $\mathrm{SU}(3)$ Balaban RG on $16^4 \to 8^4 \to 4^4$
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_HITS=0`)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`, `XID_DELTA=N/A`; DGX Spark Grace AArch64 CPU, zero GPU touch; MacBook Apple Silicon AArch64 CPU; Raspberry Pi 5 `hub` AArch64 CPU; zero C, zero `gcc`, zero Python, zero Wolfram)

## 1. Dual-Node Zero-Mathlib Lean 4 Verification (`proofs/SU3Balaban3OpLWMayerLaw.lean`)
- **Declarations:** `22/22` (`10` positive theorems `thm_01..thm_10` incl. exact 4D closed link-overlap coordinations `C_plaq=21`, `C_rect=87`, `C_chair=348`, `C_pgam=118` [`139-21`], `C_2x2=65` [`89-24`], exact KP thresholds `1/(118e) in (0.003117, 0.003118)` & `1/(65e) in (0.005659, 0.005660)`, universal 5-species link-budget KP soundness across perimeters `4,6,8`, exact all-momentum discrete Lüscher–Weisz quadratic null identity `8*S_plaq^(2) - S_chair^(2) + S_pgam^(2) = 0`, 5x5 SD Gram PSD, `O(1)` linear plateau vs `O(1/beta_0)` quartic collapse law, and 9-ensemble live results + `12` broken-model negative controls `neg_ctrl_01..neg_ctrl_12`)
- **Hygiene:** `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `broken_model_controls: 12/12 PASS`
- **Axioms:** `axioms: [propext, Quot.sound]` (`18/22` zero-axiom `[]`, `3/22` `[propext]`, `1/22` `[propext, Quot.sound]`, zero `Classical.choice`)
- **Dual-Node Exact Axiom Parity (`MacBook Lean 4.32.2 nice -n 15 lean -j 1` == `DGX Spark Lean 4.36.0`, Spark Peak RSS `383.4 MiB <= 1.5 GiB`, `1.13s`):**
  - Axiom stdout SHA-256: `a83467c82c0763eb1bd68a83736e9409b264cb47ea3f221ec8c622562e595b93`

## 2. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)
- `src/su3_balaban_3op_lw_mayer_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=235, edges=619, max_regs=12, reg_over=0, spill_regs=0, param_over6=0, eager_bounds=0, call_cycles=0`; 2-node bit-exact `6/6` zero-error self-test PASS, SHA-256 `c89f80056d56c102374bb1f941da49ec85d9bd4a4cc7576ad67e401cceb352a5`; `T1` all-5-op loop/staple consistency `0.000000000`, `T2` cold 2-step 5-op zero `0.000000000`, `T3` 2-step 5-op SD & Mayer gauge invariance `0.000000000`, `T4` all `126` higher staples [`18` rect + `72` chair + `24` pgam + `12` sq22] covariance `0.000000000`, `T5` exact 4D coordinations `plaq=21, rect=87, chair=348, pgam_L1=118, pgam_L2=118, sq22_L1=65`, `T6` `lin4_res=0.000000000, lin5_res=0.000000000, loc_hyp=0.000000000, ape2=0.000123727`)
- `src/su3_balaban_3op_lw_mayer_rg16_fit.om`: `rc=0 scan_status=CLEAN` (`functions=12, max_regs=5, reg_warn=0, spill_regs=0`; 3-node bit-exact `MacBook == Spark == Pi 5 hub` stdout SHA-256 `02080e74d894b0d1fa071e64e9dd23957c30024add9661a0ec696b3d446570f5`, `PASS checks=7/7 ensembles=9 chairs=90243072 pgams=30081024`)
- `src/omsci_su3_balaban_3op_lw_mayer_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=30, max_regs=11, reg_warn=0, spill_regs=0`; 3-node bit-exact witness stdout SHA-256 `cdfd65af1bf6802740371c54b5ef9dd3cb0183504b41d66c594bb3ed02cc38eb`)
- `src/omsci_su3_balaban_3op_lw_mayer_rg16_publish.om`: `rc=0 scan_status=CLEAN` (`functions=18, edges=30, max_regs=11, reg_warn=0, spill_regs=0`)

## 3. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule & Tamper Guards
- **Capsule:** `paper/su3_balaban_3op_lw_mayer_rg16.omp` (`672` bytes)
  - `omh08_x0`: `0x3bf76bb4adaffa40`
  - `root_digest`: `0x9f09f3e5ff1c459f`
  - **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark Grace aarch64` == `Raspberry Pi 5 hub aarch64`):**
    - SHA-256: `d80ab90774c7f04366a3f59e322052ba66ad2c107595c513e6fd94ac0bb92c0a`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`
- **Internal Witness Guards (`6/6`):** `rc=61..66 PASS`
- **External 1-Bit Tamper (`seek=192` witness-payload flip into publisher across all 3 nodes):** MacBook `rc=61 / 0 B`, Spark `rc=61 / 0 B`, Pi 5 `hub` `rc=61 / 0 B` (`FAIL_CLOSED PASS`)

## 4. 3-Node Exact Publisher Parity, JSON, Solo-Author, URL & PDF Checks
- **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark aarch64` == `Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_3op_lw_mayer_rg16.tex`: `9ddb0621a0d8126012d42bf46b517fcf6ebdcaa66c72238ac4109d1b3587a33c`
  - `paper/su3_balaban_3op_lw_mayer_rg16.zenodo.json`: `1e209ede73ce3fa44ac0c9c21577c14382aa91b4cb306d1610bfdc0fe6d3182d` (`jq empty` PASS)
  - `paper/su3_balaban_3op_lw_mayer_rg16.cff`: `e7c3b3d06f6f3247a2bb5bac4e1a49a58a3b4269c01d04513efe6ccbe1b50632`
- **Solo-Author Check:** `PLURAL_HITS=0` (`we|We|our|Our|us|Us`), `WITHDRAWN_0743=0`
- **URL Check (`receipt-lint-cli.js urls`):** `HTTP 200` on ALL `10/10` cited live Zenodo DOIs (`24893527`, `24898587`, `24899391`, `24899462`, `24900038`, `24900135`, `24902458`, `24902867`, `24904247`, `24905673`)
- **PDF Compile (`nice -n 15 tectonic`):** `rc=0`, **`OVERFULL_HBOX=0`**, `3` pages, `129,439` bytes

## 5. Headline Live DGX Spark Grace $16^4 \to 8^4 \to 4^4$ Summary (`9` Ensembles `6.00..320.0`, `216` Configs = `7,520,256` Coarse Edges, `11,280,384` Plaquettes & `2x2` Squares, `22,560,768` Rectangles, `90,243,072` Chairs, `30,081,024` 3D Parallelograms, plus `14,155,776` `L_0` Links)
- **Exact 5-Op 4D Coordinations (`21 / 87 / 348 / 118 / 65`) & All-Momentum Quadratic Null Identity:** Live lattice enumeration confirms `C_pgam = 139 - 21 = 118` (`1/(118e) in (0.003117, 0.003118)`) and `C_2x2 = 89 - 24 = 65` (`1/(65e) in (0.005659, 0.005660)`). Live `4x4` SD collinearity (`Delta beta ~ (+8, 0, -1, +1)`) uncovers—and Lean 4 proves algebraically—the exact discrete identity `8*S_plaq^(2) - S_chair^(2) + S_pgam^(2) = 0` at all lattice momenta, preserving `bEff4` and `bChair4 + bPgam4` across `L_1` & `L_2` (`5.893/5.900 -> 11.88/11.92 -> 23.22/22.80`).
- **164.7x Chair KP Collapse & First Live Full 6-Link KP Crossing (`Phi_link^(6link) < 1`):** Absorbing all 4 6-link operators into `S_ref^(6link)` collapses `hypHK_rec15` chair KP strictly linearly in `beta_0` (`6.68x -> 10.84x -> 21.12x -> 41.65x -> 82.64x -> 164.69x` at `beta_0 = 320 L_1`, `161.72x` on `L_2`, far surpassing Wave 31's `94x` target). All 4 individual 6-link KP bounds cross `< 1.0` at `beta_0 = 160 L_1` (`0.055, 0.239, 0.685, 0.146`) and `beta_0 = 320` (`L_1` & `L_2`), and at `beta_0 = 320 L_1` BOTH combined `sum6_c = 0.6345 < 1.0` (`130.9x` below Wave 31's `83.03`) and full universal 4-species link-budget `phi6_c = 0.7856 < 1.0` cross strictly below unity.
- **Exact `O(1)` Unabsorbed `2x2` Plateau vs `106x` Absorbed Quartic Collapse & `hypHK_polar` Contrast:** Left unabsorbed outside `S_ref^(6link)`, the 8-link `2x2` square locks onto a flat `O(1)` plateau `kp65_22lin = 6.82 -> 6.23 -> 6.52 -> 6.73 > 1` across `beta_0 = 40..320 L_1` (keeping `phi6_22_c = 10.76 > 1`), whereas absorbing `2x2` collapses `kp65_22q` by `106.1x` to `0.0634 L_1` (`0.0470 L_2`, 5-op absorbed sum `0.6978 < 1.0`)—calibrating why Balaban's rigorous nonlocal Gaussian covariance `C_k^(-1)` (Mathlib Lemmas `#19-#20`, `#463, #469`) absorbs all perimeter scales simultaneously. Deterministic `hypHK_polar` fails with `bEff4, bEff5 < 0` on `18/18` pairs (down to `-14,023 / -6,758`) and `119x` worse `phi6_22_c` at `beta_0 = 320 L_2`.
- **Honest Open Boundaries:** Finite-volume `16^4 -> 4^4` MC; unabsorbed 8-link `2x2` keeps full `phi6_22_c > 1`; nonlocal `C_k^(-1)` multi-step `k -> inf` Mathlib Lemma `#21+`, infinite-volume `L -> inf` Mayer convergence, and the Clay Millennium `a -> 0` mass gap remain OPEN; center-independence across `G_2, F_4, E_8` is explicitly preserved.

## 6. Artifact SHA-256 Manifest (`10` Verified Deliverables)
| File | SHA-256 |
| --- | --- |
| `proofs/SU3Balaban3OpLWMayerLaw.lean` | `b85d5d1a7f6485f96213e7736cbec429bd0d666d56132a0e8bdb01f7fb4154b9` |
| `src/su3_balaban_3op_lw_mayer_rg16.om` | `f9fc009d6ca6fd568c6e7c9926798d00a7c8104a02a7c90ac31c8090e3e5c9cf` |
| `src/su3_balaban_3op_lw_mayer_rg16_fit.om` | `41a7c3a883745180b9ae7782c245930d5ef4436c4113d133c550bad1d91269e5` |
| `src/omsci_su3_balaban_3op_lw_mayer_rg16.om` | `ea76644e45fce063bb8f8a581ed10eefecb16bd802a5a2f4760ad707a4066128` |
| `src/omsci_su3_balaban_3op_lw_mayer_rg16_publish.om` | `cf586d5e15009f3a3d03cf73115fba3dd915da3c8f521c50b6b3764bdd09d00f` |
| `paper/su3_balaban_3op_lw_mayer_rg16.omp` | `d80ab90774c7f04366a3f59e322052ba66ad2c107595c513e6fd94ac0bb92c0a` |
| `paper/su3_balaban_3op_lw_mayer_rg16.tex` | `9ddb0621a0d8126012d42bf46b517fcf6ebdcaa66c72238ac4109d1b3587a33c` |
| `paper/su3_balaban_3op_lw_mayer_rg16.zenodo.json` | `1e209ede73ce3fa44ac0c9c21577c14382aa91b4cb306d1610bfdc0fe6d3182d` |
| `paper/su3_balaban_3op_lw_mayer_rg16.cff` | `e7c3b3d06f6f3247a2bb5bac4e1a49a58a3b4269c01d04513efe6ccbe1b50632` |
| `paper/su3_balaban_3op_lw_mayer_rg16.pdf` | `dbc8387db9c33638eab7dab9df855ee1954e83ecd2d8e46f2781405d4f85763a` |
