# Audit Receipt — Foundational Balaban Lemma #25 (`yang_mills_su3_balaban_saddle_det_boundary_mayer`, Historic Module #50)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `d5047722adf43758d9c4a93fe31c85bfe5d0ba1b` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_REPO_HTTP=200`, `GITHUB_HTTP=200`; Historic Module #50; cumulative suite **`50` modules**, **`155,309` lines**, **`977/977` `#print axioms`**)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Historic Module #50 (`proofs/yang_su3_mathlib/SU3BalabanSaddleDetBoundaryMayer.lean`):**
  - SHA-256: `e655911e35d2ac046a3560486c923b9cb290e55c94f34c7d83fc9bd91876c793` (`2,103` lines, `128,771` bytes)
  - Spark `lake build SU3BalabanSaddleDetBoundaryMayer`: `Build completed successfully (8705 jobs). BUILD_RC=0` (`10s` module / `0:17.12` wall, `4.57 GiB` peak RSS, `0` swaps, `.olean` = `4,345,240` bytes), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanSaddleDetBoundaryMayerCompanion.lean`):**
  - SHA-256: `bb6e078deba3fa948d7d88d1b596f5530311df03c5a9051809773bc04696446c` (`161` lines, `8,205` bytes)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`0.83s`, `346.0 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `99b01ac8f5e2f20aa30decba72655077c59458b9738a6f47880ea5f13e7378e2`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `12/16 []`, `1/16 [propext]`, `3/16 [propext, Quot.sound]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_unit_norm_kernel_det_vanishes`, `neg_ctrl_02_naive_one_step_su3_hessian_ratio_exceeds_one`, `neg_ctrl_03_dropped_boundary_det_ratio_exponential_volume_distortion`, `neg_ctrl_04_unsubtracted_boundary_plaquette_breaks_kp_at_beta_93`, `neg_ctrl_05_supercritical_boundary_activity_breaks_kp_threshold`, `neg_ctrl_06_canyon_open_at_beta_6_for_lemma25` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_saddle_det_boundary_mayer.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `2ac54dbcd79b7f4a3e41ef06449c718cd53e6257d7fe9e4774ac807f3e1f22fa` (`566` lines, `12,875` bytes)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_saddle_det_boundary_mayer_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `ee46b20e4822e06c4330128d25cccddd517076a31a58ff780a72d1e2e600fbe1` (`330` lines, `26,211` bytes)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_saddle_det_boundary_mayer.omp` (`672` bytes): SHA-256 `c7ca9f067c3164db360cfb4923aea0c83c0bf23c3f2b792c8c395c82f8531413`
  - `omh08_x0`: `0x00a66610a078c696`
  - `root_digest`: `0xfa37caaace11d716`
  - Witness stdout SHA-256 (3-node identical): `d996025136ea76911d471601bbba8f3cff896859322436641d57e26043050d1f`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_saddle_det_boundary_mayer.tex` (`55` lines, `11,998` bytes): SHA-256 `f3ab178b284df411eb26e6b056b842f47b3c2e55040b2f20d9659e432cc63bfb`
  - `paper/yang_mills_su3_balaban_saddle_det_boundary_mayer.zenodo.json` (`37` lines, `6,231` bytes): SHA-256 `6f0939b4950f7c7752e5be14eef36bba0c8d9356ea5720127e099a106ab1ed9b` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_saddle_det_boundary_mayer.cff` (`13` lines, `659` bytes): SHA-256 `99cca8de227802c05dbe3fb5e6f0d905bff5ad4d9f237073edb6b85da88b3563`
  - `paper/yang_mills_su3_balaban_saddle_det_boundary_mayer.pdf` (`3` pages, `95,569` bytes): SHA-256 `6935bf6eb6e6d97e89571bf09ff2faa2850c2a5e9a56319058fffbc06f978ea7`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #483 (Lemma #24 100% Unconditional 4D Osterwalder–Seiler Indicator Chessboard, Chromatic Overlapping-Collar Peierls Decay & Zero-Hypothesis Wiring into Lemma #23, `continues`): https://zenodo.org/records/24909603
- Paper #481 (Uniform 4-Link `SU(3)` Plaquette Gap v2 `[0, 1.0350]`, `gamma_P > 5/6`, `> 8.518x` Holley–Stroock): https://zenodo.org/records/24909412
- Paper #480 (Wave 34 4D-FFT Nonlocal Balaban Gaussian Covariance `C_k^{-1}(p)`, `54x–134x` All-Plateau Annihilation, `0.35%` RG Scale Invariance & Combes–Thomas Calibration of Lemma #22): https://zenodo.org/records/24909120
- Paper #479 (Lemma #23 Volume-Uniform Polymer-Localized SF+LF Cluster Expansion & Stochastic `hypHK_rec15` Gaussian Heat-Kernel Positivity Bridge): https://zenodo.org/records/24908870
- Paper #477 (Lemma #22 Nonlocal Covariance Combes–Thomas Decay, Infinite-Range Quadratic Subtraction & Hybrid Multi-Block SF+LF Saddle-Point Mayer Clustering): https://zenodo.org/records/24908339
- Paper #476 (Paper K Live 48-SM GB10 `v6` Stochastic `hypHK_rec15` `18/18` Positive Flip, Simultaneous `L_1`/`L_2` KP `< 1.0`, `34/34 []` Lean 4): https://zenodo.org/records/24908286
- Paper #475 (Lemma #21 Exact 4D Torus Lüscher–Weisz Null Identity, Universal Link-Budget KP & `k`-Step Zero-Hyp `iterSoftBlockedWilsonLaw` Clustering): https://zenodo.org/records/24908016
- Paper #474 (Wave 33 Nonlocal `6`-Op/`7`-Op Gaussian Covariance `C_k^{-1}`, First Simultaneous `L_1`/`L_2` Universal KP Crossing & `118.7x` Perimeter Decay): https://zenodo.org/records/24907974
- Paper #473 (Paper J Live 48-SM GB10 `v6` `1,644x` Hysteresis Closure & `20/20` `c_rect < -1/8` Silicon Proof): https://zenodo.org/records/24906936
- Paper #472 (Wave 32 Full 6-Link Lüscher–Weisz Absorption, `164.7x` Chair Collapse, `sum6_c = 0.6345 < 1`, `phi6_c = 0.7856 < 1`, Exact Null Identity): https://zenodo.org/records/24906509
- Paper #470 (Uniform All-Non-Abelian 4-Link `SU(3)` Plaquette Gap `[0, 0.8600]`, `7.078x` Holley–Stroock): https://zenodo.org/records/24906376
- Paper #469 (Lemma #20 Exact `O(r^3)` Soft-Kernel Cancellation, Pointwise Nonlinear Coarse-Edge Mayer Discharge & Zero-Hyp `wilsonLaw`/`softBlockedWilsonLaw` Clustering): https://zenodo.org/records/24905673
- Paper #468 (Challenge D Closed at `beta = 1.0000`, `m_FP >= 0.0279`, `beta_KP = 1.0060`, `beta_FP = 1.0070`): https://zenodo.org/records/24904974
- Paper #467 (Wave 31 Exact 3-Op 4D `SU(3)` Schwinger–Dyson `21/87/348` & `49x` 2-Op Symanzik Collapse): https://zenodo.org/records/24904247
- Paper #463 (Lemma #19 Volume-Uniform `M >= 2` Coupled-Integral Mayer Cluster Re-Expansion & Sub-Critical KP `(1/2)^D` Decay): https://zenodo.org/records/24902867
- Paper #460 (Lemma #18 Unconditional `SmallFieldClusterBridge` Discharge): https://zenodo.org/records/24900038
- Paper #457 (Lemma #17 Soft-Blocked 4D `SU(3)` Measure & `7`-Species Radon–Nikodym Bridge): https://zenodo.org/records/24899391
- Paper #452 (Lemma #16 Sub-100 All-M UV Collapse): https://zenodo.org/records/24898587
- Paper #456 (Module #41 Operator-Gap, Knabe & Lieb–Robinson/Hastings–Koma Bridge): https://zenodo.org/records/24898856
- Paper #442 (Module #39 True-Joint `0.4670` Mathlib Block-DS): https://zenodo.org/records/24893764
- Paper #447 (Pure-Wilson `0.8345` OS-RP Cluster World Record): https://zenodo.org/records/24896372

## 4. Honest Mathematical Scope & Open Boundaries
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`wilsonLaw`, `balDampedHessianOp`, `balBlkHessMat`, `balBdryHessMat`, `balFullHessMat`, `singleBlockDampedHessMat`, `homotopyHessian`, `homotopyStepKernel`, `blockBdryPlaqs`, `bdryPlaqBlockSupp`, `blockBdryWeight`, `blockIntProductPrior`, `blockWilsonPrior`, `mayerPolymerModel`, `SubcriticalWeightedKP`), ALL even finite torus sides `2M` (`M : ℕ+`), and ALL `β >= 0` (exact saddle determinant homotopy & Gaussian integral) / `β >= 93` (unified boundary + SF + LF cluster clearance). Proves three first-principles Mathlib pillars across Historic Module #50: (1) Exact SPD block-plus-boundary determinant factorization & `2x2` SPD Schur complement (`matrix_spd_block_boundary_det_factorization_and_schur`), first-principles finite-dimensional multivariate Gaussian integral `(2π)^{|n|/2} / √(det A)` + exact `8`-color `su(3)` partition ratio `(Z_full / Z_blk)^8 = 1 / det(1 + H_blk^{-1} Δ_bdry)^4` (`multivariate_gaussian_integral_eq_inv_sqrt_det`), exact convergent matrix Mercator `HasSum` series `Tr log(1 + K)` for `||K||_op <= r < 1` with `L`-term truncation remainder (`matrix_log_det_trace_series_and_combes_thomas_loop_decay`), exact `N`-step telescoping SPD determinant homotopy (`telescoping_spd_det_homotopy_step_norm_lt_one`), and direct instantiation on the concrete `17 M^4 x 17 M^4` `SU(3)` Haar-damped Balaban Hessian `balDampedHessianOp M β` with **`N = 154`** (100% independent of `M : ℕ+` AND `β >= 0`!), proving `0 <= λ_i(K_s) < 153 / 308 < 1 / 2` at every step `s < 154`, exact `det(H_blk) = det(singleBlockDampedHessMat β)^{M^4}`, exact 8-color `det^{-4}`, and `M`- and `β`-uniform per-block log-det density `<= 17 * (153 / 2)` (`su3_balDampedHessian_exact_block_boundary_split_and_det_ratio`); (2) Exact inter-block boundary plaquette geometry directly on `blockBdryPlaqs M` (`|blockBdryPlaqs M| = 72 M^4`, `|supp| <= 3`, per-block incidence `<= 168`, **`M`-independent overlap degree `D_bdry <= 504 < 1,536`**, `su3_blockBdryPlaqs_block_support_and_overlap_le_504`), small-field exponential activity, unconditional `B_bdry = 1` LF bound, and exact multiplicative SF+LF x boundary polymer composition (`su3_small_field_boundary_activity_and_multiplicative_composition`), zero-hypothesis unified cluster wiring on `blockWilsonPrior M β` (`su3_unified_bdry_sf_lf_zero_hyp_cluster_wiring`) and `blockIntProductPrior M β` (`su3_blockIntProductPrior_boundary_plaquette_cluster_wiring`), explicit UV unified budget discharge at `β >= 93` (`D = 1, θ = 1/2`), `β >= 2,400` (`D_bdry = 504, 1/β^2`), `β >= 5,500` (`D_bdry = 1,536, 1/β^2`), and `β >= 5,530,000` (`1/β`, `su3_lemma25_uv_unified_budget_discharge`), and unified full-torus `PublicWilson.wilsonLaw` factorization + saddle det + unconditional chessboard Peierls (`su3_wilsonLaw_saddle_det_and_unconditional_peierls_bridge`); (3) Center-Free Compact Simple Universality (`G_2, F_4, E_8`, `su3_center_free_saddle_det_and_boundary_mayer_universality`), Canyon Boundary (`su3_lemma25_canyon_status_and_honest_boundary`), Grand Master Theorem (`su3_lemma25_grand_master_theorem`), and `6` Mathlib + `8` companion broken-model negative controls (`neg_ctrl_01..06` / `neg_ctrl_01..08`).
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; direct non-Gaussian quartic subtraction of `blockBdryWeight` inside full coupled `PublicWilson.wilsonLaw` at `β ∈ [93, 2400)`, closing the intermediate crossover canyon `(0.4670/1.0070, 93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
