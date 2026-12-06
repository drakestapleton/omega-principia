# Omega Inspector & Dual-Node Verification Receipt — `su3_balaban_mayer_polymer_activity_rg16` (Wave 30, Phase 3 Track 3 Mayer Polymer Activity & 2-Op Schwinger–Dyson)

- **Paper:** Live 4D $\mathrm{SU}(3)$ Balaban Mayer Polymer Activity ($21\,e\,z_M<1$), Exact Two-Operator Schwinger--Dyson Symanzik Decomposition, and Ultra-Local Connected Plaquette Decay on $16^4 \to 8^4 \to 4^4$ in Pure Seeded Omega
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_HITS=0`)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`, `XID_DELTA=N/A`; DGX Spark Grace AArch64 CPU `310 MiB` RSS/job, zero GPU touch; MacBook Apple Silicon AArch64 CPU; Raspberry Pi 5 `hub` AArch64 CPU; zero C, zero `gcc`, zero Python, zero Wolfram)

## 1. Dual-Node Zero-Mathlib Lean 4 Verification (`proofs/SU3BalabanMayerPolymerActivityLaw.lean`)
- **Declarations:** `22/22` (`10` positive theorems `thm_01..thm_10` incl. exact 4D coordination `21/87`, KP brackets `1/(21e)` & `1/(87e)`, exact 4D `SU(3)` $\chi^2_8$ equipartition `85/(64*beta)` & `beta_KP = (1785/64)*e in (75.814, 75.815)`, exact Lagrange proof of 2x2 SD Gram positivity `G11*G22 >= G12^2`, Wick shift invariance, and live 9-ensemble results + `12` broken-model negative controls `neg_ctrl_01..neg_ctrl_12`)
- **Hygiene:** `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `broken_model_controls: 12/12 PASS`
- **Axioms:** `axioms: [propext, Quot.sound]` (`17/22` zero-axiom `[]`, `2/22` `[propext]`, `3/22` `[propext, Quot.sound]`, zero `Classical.choice`)
- **Dual-Node Exact Axiom Parity (`MacBook Lean 4.32.2 nice -n 15 lean -j 1` == `DGX Spark Lean 4.36.0`, Spark Peak RSS `430.4 MiB <= 1.5 GiB`):**
  - Axiom stdout SHA-256: `e1550dcd3ded15d3a842c46fd6067fe6b5bbf80e08c7158087996713d1693e61`

## 2. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)
- `src/su3_balaban_mayer_polymer_activity_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=209, edges=526, max_regs=17, reg_over=0, param_over6=0, eager_bounds=0, call_cycles=0`; 2-node bit-exact `6/6` zero-error self-test PASS, SHA-256 `f9876c6bdf96a585c1e5fe1e19f462ce8a88d8bbfe2c0adb4498058287364d77`; `T1` `matAntiHermDot == matAntiHermTrSq` & `W12` consistency `0.000000000`, `T2` cold zero-activity `0.000000000`, `T3` 2-step gauge invariance of `(bPlaq, bRect, zM, C_pt)` `0.000000000`, `T4` exact 18-staple `1x2` rectangular gauge covariance `0.000000000`, `T5` exact 4D coordination `plaq_L1=21, plaq_L2=21, rect_L1=87`, `T6` distance-4 locality `hyp=0.000000000` vs. `ape2_leak=0.000134568`)
- `src/su3_balaban_mayer_polymer_activity_rg16_fit.om`: `rc=0 scan_status=CLEAN` (`functions=12, max_regs=5, reg_warn=0, spill_regs=0`; 3-node bit-exact `MacBook == Spark == Pi 5 hub` stdout SHA-256 `5863b3b05d27f1d72cac3a2b8fd098139e6b3607d963253716ca8bcebce40924`)
- `src/omsci_su3_balaban_mayer_polymer_activity_rg16.om`: `rc=0 scan_status=CLEAN` (`functions=30, max_regs=11, reg_warn=0, spill_regs=0`; 3-node bit-exact witness stdout SHA-256 `5071c7055d49bbdd83fc73bc023e484f88473c8934e2a8a39f82e5a3732c02a0`)
- `src/omsci_su3_balaban_mayer_polymer_activity_rg16_publish.om`: `rc=0 scan_status=CLEAN` (`functions=18, max_regs=11, reg_warn=0, spill_regs=0`)

## 3. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule & Tamper Guards
- **Capsule:** `paper/su3_balaban_mayer_polymer_activity_rg16.omp` (`672` bytes)
  - `omh08_x0`: `0xdb61cd75434b971d`
  - `root_digest`: `0xa2ff07b17b0a9055`
  - **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark Grace aarch64` == `Raspberry Pi 5 hub aarch64`):**
    - SHA-256: `1e1d137364c7d25bdf1798b70da25aeea3b093f8d26ab053f7c99a695e680aa5`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`
- **Internal Witness Guards (`6/6`):** `rc=61..66 PASS`
- **External 1-Bit Tamper (`seek=192` witness-payload flip into publisher):** `rc=61`, `0` output bytes (`FAIL_CLOSED PASS`)

## 4. 3-Node Exact Publisher Parity, JSON, Solo-Author, URL & PDF Checks
- **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark aarch64` == `Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_mayer_polymer_activity_rg16.tex`: `a028e5c5f5b09bd2290ce65c85825af03a35ee6abd029ca23dd180afc953553a`
  - `paper/su3_balaban_mayer_polymer_activity_rg16.zenodo.json`: `116230e9e7380ac81252bbf91dfccca43ecd878b221a91139f920b4526f29715` (`jq empty` PASS)
  - `paper/su3_balaban_mayer_polymer_activity_rg16.cff`: `875050cf9e76b431bbb852d5163e2125517e27d13735f8600506fafba2abfc09`
- **Solo-Author Check:** `PLURAL_HITS=0` (`we|We|our|Our|us|Us`), `WITHDRAWN_0743=0`
- **URL Check (`receipt-lint-cli.js urls`):** `HTTP 200` on ALL `10/10` cited live Zenodo DOIs (`24891290`, `24893527`, `24895103`, `24896501`, `24898587`, `24898711`, `24899391`, `24899462`, `24900038`, `24900135`)
- **PDF Compile (`nice -n 15 tectonic`):** `rc=0`, **`OVERFULL_HBOX=0`**, `133,472` bytes

## 5. Headline Live DGX Spark Grace $16^4 \to 8^4 \to 4^4$ Summary (`9` Ensembles `5.75..80.0`, `216` Configs × `3` Schemes = `11,280,384` Coarse Edges & `16,920,576` Coarse Plaquettes)
- **9/9 Zero-Bias 2-Op SD Calibration & Exact 4D $\chi^2_8$ Equipartition:** All `9/9` pure-Wilson `L_0` ensembles recover `bPlaq = beta_0` within `0.12%` and `|c_rect| < 0.0002` (`11..173 ppm`), matching exact weak-coupling `<delta_p^(L18)> = 85/(64*beta)` to `2.9%` at `beta_0 = 40` (`0.034183` vs `0.033203`) and `1.46%` at `beta_0 = 80` (`0.016845` vs `0.016601`), directly confirming the critical coupling `beta_KP = (1785/64)*e in (75.814, 75.815)`.
- **Symanzik Dichotomy (`hypHK_polar` vs `hypHK_rec15`):** Deterministic `hypHK_polar` creates runaway negative `c_rect ~ -0.16..-0.174` (`1 + 8*c_rect < 0`, `bEff2 < 0` on `16/16` pairs, `zRect_cen = 13,062` at `beta_0 = 80 L_2`); zero-parameter recursive `hypHK_rec15` cancels this overshoot to pure-Wilson `c_rect = +0.0062` (`zRect_cen = 0.0172`) at `beta_0 = 6.00 L_2`, maintains `bEff2 > 0` everywhere, and caps `zRect_cen <= 0.1020` (`128,866x` smaller than `polar` and `2.21x` smaller than `bal8_2step` at `beta_0 = 80 L_2`).
- **Simultaneous Live `21*e*z_M^(L18) < 1` Crossings & Ultra-Local Decay (`xi_01 ~ 0.25 a_k`):** While `hypHK_polar` crosses `21*e*z_M < 1` at `beta_0 = 20..80` at the cost of runaway `z_rect`, `hypHK_rec15` simultaneously achieves `18/18` positive 2-step RG flows (`5.75..80.0`), `100%` small-field plaquettes (`pSF_p = 1.0000`), and strict `21*e*z_M^(L18) < 1` on both `L_1` (`0.9262` raw / `0.6565` cen) and `L_2` (`0.9644` raw / `0.6767` cen) at `beta_0 = 80 > 75.815`, with scale-invariant `xi_01 in [0.227, 0.266] a_k`, transverse link-disjoint `xiT01 = 0.167..0.171 a_k` (`4.54x` shorter than `bal8_2step`), and `8,950x` cleaner `d=2` decorrelation.
- **Honest Open Boundaries:** Under a bare single-plaquette reference, `87*e*zRect_cen ~ 24 > 1` (pinpointing a 2-operator Symanzik reference for Balaban Lemma `#19`); Mathlib Lemma `#19`, infinite-volume `L, k -> inf` Mayer convergence, and the Clay Millennium `a -> 0` mass gap remain OPEN; center-independence across `G_2, F_4, E_8` is explicitly preserved.

## 6. Artifact SHA-256 Manifest (`10` Verified Deliverables)
| File | SHA-256 |
| --- | --- |
| `proofs/SU3BalabanMayerPolymerActivityLaw.lean` | `2a2cbbc3f0158ce6ac5d8e9103882f309c747fd5731670657ac003c24baab37c` |
| `src/su3_balaban_mayer_polymer_activity_rg16.om` | `cef1c518fdc4c2fec4d6c909757449fcb2b9072a19912ad60ce823e7b546e3d1` |
| `src/su3_balaban_mayer_polymer_activity_rg16_fit.om` | `a4137406cf6aede3de6046b7df069f9d84736edc92a68fea547e18604b797a9d` |
| `src/omsci_su3_balaban_mayer_polymer_activity_rg16.om` | `c1491091a35f7ceae95e4a9ce528c574b172f581b192505c3fbf05b5256f134a` |
| `src/omsci_su3_balaban_mayer_polymer_activity_rg16_publish.om` | `c8a8121a6426525506ddc9346e6660f57b610d1ead3bfdd98aef61df5043414a` |
| `paper/su3_balaban_mayer_polymer_activity_rg16.omp` | `1e1d137364c7d25bdf1798b70da25aeea3b093f8d26ab053f7c99a695e680aa5` |
| `paper/su3_balaban_mayer_polymer_activity_rg16.tex` | `a028e5c5f5b09bd2290ce65c85825af03a35ee6abd029ca23dd180afc953553a` |
| `paper/su3_balaban_mayer_polymer_activity_rg16.zenodo.json` | `116230e9e7380ac81252bbf91dfccca43ecd878b221a91139f920b4526f29715` |
| `paper/su3_balaban_mayer_polymer_activity_rg16.cff` | `875050cf9e76b431bbb852d5163e2125517e27d13735f8600506fafba2abfc09` |
| `paper/su3_balaban_mayer_polymer_activity_rg16.pdf` | `53fd867cf524d5697653b97ae8fcb3d9f086dc22146da7cc36a3a36cfa45838f` |
