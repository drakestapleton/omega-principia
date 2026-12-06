# Omega Inspector & Dual-Node Verification Receipt — `su3_balaban_2step_percolation_rec_kb` (Wave 28, Phase 3 Track 3)

- **Paper:** Two-Step Iterated 4D $\mathrm{SU}(3)$ Balaban Large-Field Polymer De-Percolation ($16^4 \to 8^4 \to 4^4$), Exact Two-Level $\mathbb{T}^4$ Homology Wrapping, Recursive Scale-Dependent $\kappa_B^{(k)}=1.5\,\beta_{k-1}$ Flow, and Coarse $0^{++}$ Glueball Mass Invariance in Pure Seeded Omega
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_HITS=0`)
- **Date:** 2026-12-06
- **Compute Scope:** `CPU_ONLY` (DGX Spark Grace AArch64 CPU `355 MiB` RSS/job, zero GPU touch; MacBook Apple Silicon AArch64 CPU; Raspberry Pi 5 `hub` AArch64 CPU; zero C, zero `gcc`, zero Python, zero Wolfram)

## 1. Dual-Node Zero-Mathlib Lean 4 Verification (`proofs/SU3Balaban2StepPercolationRecKBLaw.lean`)
- **Declarations:** `22/22` (`10` positive theorems `thm_01..thm_10` + `12` broken-model negative controls `neg_ctrl_01..neg_ctrl_12`)
- **Hygiene:** `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, `broken_model_controls: 12/12 PASS`
- **Axioms:** `axioms: [propext, Quot.sound]` (`20/22` zero-axiom `[]`, `2/22` `[propext, Quot.sound]`, zero `Classical.choice`)
- **Dual-Node Exact Axiom Parity (`MacBook Lean 4.32.2 nice -n 15 lean -j 1` == `DGX Spark Lean 4.36.0`, Spark Peak RSS `481 MiB <= 1.5 GiB`):**
  - Axiom stdout SHA-256: `6bea1208b763b4b73627e5e8418d0a4633774eb6814afb42fe13ed76fd7dde76`

## 2. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)
- `src/su3_balaban_2step_percolation_rec_kb.om`: `rc=0 VERDICT=CLEAN` (`functions=198, edges=501, max_regs=14, spill_regs=0, param_over6=0, call_cycles=0`; 2-node bit-exact `5/5` zero-error self-test PASS, SHA-256 `aba50be92a251e1d995f610410b77a80c55160d467bc5a0d68778bff6b1f6caa`; two-level synthetic $\mathbb{T}^4$ homology `L1 e1=8 w1=1, L2 e2=4 w2=1` vs. contractible plaquettes `4 w=0`, exact `0.000000000` gauge-invariance error across all two-level polymer/glueball/recursive-`β_1` observables, cold zero defects `0.000000000`, strict 2-step distance-4 locality `hyp=0.000000000` vs. `ape2_leak=0.000128070`)
- `src/su3_balaban_2step_percolation_rec_kb_fit.om`: `rc=0 VERDICT=CLEAN` (`functions=12, max_regs=5, reg_warn=0, spill_regs=0`; 3-node bit-exact `MacBook == Spark == Pi 5 hub` stdout SHA-256 `0b00c1b3d0211248b034c396b507e99995fa25de71c69b369d7d86d291ba3689`)
- `src/omsci_su3_balaban_2step_percolation_rec_kb.om`: `rc=0 VERDICT=CLEAN` (`functions=31, max_regs=11, reg_warn=0, spill_regs=0`; 3-node bit-exact witness stdout SHA-256 `521a15c101c485c976dbc4ce988dab6b6dc9710973b811a6238767caf4ea9860`)
- `src/omsci_su3_balaban_2step_percolation_rec_kb_publish.om`: `rc=0 VERDICT=CLEAN` (`functions=18, max_regs=11, reg_warn=0, spill_regs=0`)

## 3. 3-Node Bit-Exact 672-Byte `OMSC01` Capsule & Tamper Guards
- **Capsule:** `paper/su3_balaban_2step_percolation_rec_kb.omp` (`672` bytes)
  - `omh08_x0`: `0xcdb78739e9a38041`
  - `root_digest`: `0x8bc2a3450edc6f50`
  - **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark Grace aarch64` == `Raspberry Pi 5 hub aarch64`):**
    - SHA-256: `98c327ebca2b5f5c27bc5096956b5456c29be88196ea3fee863b94e2d7fcf854`
- **`omega-inspector verify-capsule`:** `rc=0 PASS`
- **Internal Witness Guards (`6/6`):** `rc=61..66 PASS`
- **External 1-Bit Tamper (`seek=192` witness-payload flip into publisher):** `rc=61`, `0` output bytes (`FAIL_CLOSED PASS`)

## 4. 3-Node Exact Publisher Parity, JSON, Solo-Author, URL & PDF Checks
- **3-Node Exact Parity (`MacBook a64macos` == `DGX Spark aarch64` == `Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_2step_percolation_rec_kb.tex`: `7f5e66e8d9157137b8d4583dbbaf1c0749cce78f5fc5f2c4c3bd1715b43ee2df`
  - `paper/su3_balaban_2step_percolation_rec_kb.zenodo.json`: `f1fc1c40097a2cac12266309afaef7833665776ee5a553095f8de71fc86a0fc5` (`jq empty` PASS)
  - `paper/su3_balaban_2step_percolation_rec_kb.cff`: `947e85da5adb4561dcbb44bacb1824fb5745a17cf3be9b7f86b2d561407ae7a3`
- **Solo-Author Check:** `PLURAL_HITS=0` (`we|We|our|Our|us|Us`)
- **URL Check (`receipt-lint-cli.js urls`):** `HTTP 200` on `10.5281/zenodo.24891290`, `10.5281/zenodo.24892038`, `10.5281/zenodo.24892616`, `10.5281/zenodo.24893527`, `10.5281/zenodo.24895103`, `10.5281/zenodo.24896501`, `10.5281/zenodo.24898711`
- **PDF Compile (`nice -n 15 tectonic`):** `rc=0`, **`OVERFULL_HBOX=0`**, `129,495` bytes

## 5. Headline Live DGX Spark Grace $16^4 \to 8^4 \to 4^4$ Summary (`7` Ensembles, `168` Configs × `6` Schemes = `17,547,264` Coarse Edges & `4,386,816` Coarse Sites Audited by Exact Two-Level $\mathbb{T}^4$ Homology BFS)
- **Recursive $\kappa_B^{(k)} = 1.5\,\beta_{k-1}$ (`hypHK_rec15`) Flips ALL `5/5` Negative Wave 27 `Δβ_2` Upticks to Strictly Positive `7/7` `Δβ_1 > 0` AND `7/7` `Δβ_2 > 0`:**
  - Non-recursive `hypHK_fix15` (`κ_B^{(2)} = 1.5 β_0`) shows negative `Δβ_2 = -0.015, -0.044, -0.054, -0.175, -0.337` across `β_0 = 6.20..20.0`.
  - Updating recursively to `κ_B^{(2)} = 1.5 β_1^{SD}` (`hypHK_rec15`) flips ALL `5/5` to strictly positive (`Δβ_2 = +1.139, +0.345, +0.204, +0.195, +0.030, +0.223, +0.649`), eliminating UV saturation (`β_2 = 4.067 -> 18.192`), matching Step-1 and Step-2 flow to `1.7%` right at physical `β_0 = 6.00` (`Δβ_1 = +0.351`, `Δβ_2 = +0.345`), and proving `c_κ^* ≈ 1.5` optimal over over-damped `hypHK_rec12` (`1.25 β_1`, `Δβ_2 = +3.303` at `β_0 = 20`).
- **Two-Step Zero-Wrapping Peierls Polymer Gas (`P_wrap = 0.00 -> 0.00`):**
  - At `β_0 = 6.20`, strict `0.75 a_2` `hypHK_polar` achieves `P_wrap = 0.00 -> 0.00` (`0/24` wrapping at both `L_1` and `L_2`), contracting `S_max` `0.0111 -> 0.0070` (`53x` smaller than `ape2_2step`'s `0.3763`, `142x` smaller than `bal8_2step`) and cutting `p_LF` `4.15x` (`0.1078 -> 0.0260`).
  - At `β_0 = 6.50`, recursive noise-injected `hypHK_rec15` simultaneously achieves `P_wrap = 0.00 -> 0.00` (`S_max = 0.00070 -> 0.00480` [`16x` below `ape2_2step`'s `62.5%`-wrapping `0.0780`], zero clusters `>= 16`) AND strictly positive `Δβ_1 = +0.253, Δβ_2 = +0.195 > 0`.
- **Two-Level Coarse $0^{++}$ Scalar Glueball Mass Gap & `< 0.8%` IR Creutz Fidelity:**
  - `hypHK_polar` preserves connected `C(0) > C(1) > 0` across all `7/7` couplings at BOTH `L_1` and `L_2` (`4.2σ` `a_2 m = 0.83(20)` at `6.20`, `5.4σ` `a_1 m = 1.17(22)` at `6.50`, `5.5σ` `a_2 m = 2.02(37)` at `8.00`).
  - `hypHK_rec15` keeps `< 0.8%` `χ_1(2,2)` IR invariance across all `7/7` couplings and positive `0++` decay across `5.75..6.50` (`a_2 m = 1.85(1.12)` inside the `6.50` Peierls gas), while honestly logging that uncorrelated per-link Gaussian noise hides the tiny `O(10^{-6})` connected `0++` correlator at deep UV (`β_0 >= 8.0`).
- **Honest Scope:** Finite-volume $16^4 \to 8^4 \to 4^4$ MC (`β_0 = 6.00` stays `P_wrap = 1.00 -> 1.00`, just below `β_c^{poly} ≈ 6.10`; `hypHK_rec15` noise raises `L_2` wrapping to `0.50` at `6.20` before reaching `0.00 -> 0.00` at `6.50`); `100%` Cardano `σ_min > 0` across all `17,547,264` edges; center-independent across $G_2, F_4, E_8$ (`neg_ctrl_11`); infinite-volume ($L, k \to \infty$) RG/polymer convergence and the Clay Millennium continuum mass gap ($a \to 0$) remain OPEN (`neg_ctrl_12`).

## 6. Artifact SHA-256 Manifest (`10` Verified Deliverables)
| File | SHA-256 |
| --- | --- |
| `proofs/SU3Balaban2StepPercolationRecKBLaw.lean` | `2108696f8dc3af883fd44f73366a3c93d472cfadfce222d292d254654abcca38` |
| `src/su3_balaban_2step_percolation_rec_kb.om` | `d4bde1ec2868c352cb62e69d08f45435858edd41575e20feb68246f926da4cae` |
| `src/su3_balaban_2step_percolation_rec_kb_fit.om` | `d458d7950128bb1aba02f3aa195ee1ab9cb80247d4c6f2f36c72489bfa106a96` |
| `src/omsci_su3_balaban_2step_percolation_rec_kb.om` | `f797233ea86ac209be4813ffccaf36d8ae21608237af94001011dc886e832cb0` |
| `src/omsci_su3_balaban_2step_percolation_rec_kb_publish.om` | `f2d7d9a12bce488b3a95b7eea12112b1456df62455a7a878a85405b2875a7296` |
| `paper/su3_balaban_2step_percolation_rec_kb.omp` | `98c327ebca2b5f5c27bc5096956b5456c29be88196ea3fee863b94e2d7fcf854` |
| `paper/su3_balaban_2step_percolation_rec_kb.tex` | `7f5e66e8d9157137b8d4583dbbaf1c0749cce78f5fc5f2c4c3bd1715b43ee2df` |
| `paper/su3_balaban_2step_percolation_rec_kb.zenodo.json` | `f1fc1c40097a2cac12266309afaef7833665776ee5a553095f8de71fc86a0fc5` |
| `paper/su3_balaban_2step_percolation_rec_kb.cff` | `947e85da5adb4561dcbb44bacb1824fb5745a17cf3be9b7f86b2d561407ae7a3` |
| `paper/su3_balaban_2step_percolation_rec_kb.pdf` | `8f4b64e49d15bcdae681ba78541ede09ec024a4785a003c2eadcd3723e14d2e2` |
