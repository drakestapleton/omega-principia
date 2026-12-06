# Audit Receipt — Foundational Balaban Lemma #24 (`yang_mills_su3_balaban_unconditional_chromatic_peierls`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `3839c98d7a610061ebf225efc6b018edcfd48cb3` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_REPO_HTTP=200`, `GITHUB_HTTP=200`; Module #49; cumulative suite `49` modules, `153,206` lines, `957/957` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #49 (`proofs/yang_su3_mathlib/SU3BalabanUnconditionalChromaticPeierls.lean`):**
  - SHA-256: `0dcc6ff31f5333c7e9cfd496d14feeb6a10de91cc9f4edd6f65f994550830a39` (`2,464` lines, `162,438` bytes)
  - Spark `lake build SU3BalabanUnconditionalChromaticPeierls`: `Build completed successfully (8704 jobs). BUILD_RC=0` (`16s` module / `0:20.41` wall, `4.76 GiB` peak RSS, `0` swaps, `.olean` = `4,293,328` bytes), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]` (`neg_ctrl_01` is `[propext, Quot.sound]`, zero `Classical.choice`)
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanUnconditionalChromaticPeierlsCompanion.lean`):**
  - SHA-256: `b31c3a58cf143bedca08b0d051ffffb9b3fbca5df8840191dc8115691427c778` (`159` lines, `8,367` bytes)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`0.65s`, `345.6 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `6297f2aa0a96ffa28ab6f934c2ad3517383309bd754aea7bc58ade3edb7044e2`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `13/16 []`, `1/16 [propext]`, `2/16 [propext, Quot.sound]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_odd_torus_3_lacks_rp_bisection`, `neg_ctrl_02_negative_beta_reverses_rp_peierls_suppression`, `neg_ctrl_03_zero_threshold_homAllPlaqProb_eq_one`, `neg_ctrl_04_unbounded_collar_degree_destroys_chromatic_decay`, `neg_ctrl_05_large_lf_amplitude_breaks_kp_threshold`, `neg_ctrl_06_canyon_open_at_beta_6_for_lemma24` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_unconditional_chromatic_peierls.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `a18b04dcb42dbe39032b942f64fc1db8771ff0578141870c44102c2ab8cd0595` (`554` lines, `12,625` bytes)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_unconditional_chromatic_peierls_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `1aefd60b347cbdff334cdee11fea806177bfd4096ea77a3a9f792367c075f841` (`330` lines, `26,174` bytes)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_unconditional_chromatic_peierls.omp` (`672` bytes): SHA-256 `1b6e529b3b2989afc796421ce499cb0b99cb0a266ba3a6a258eb108725fd461f`
  - `omh08_x0`: `0x77ad9b120fba4f2d`
  - `root_digest`: `0x6ac04fdd94e7ad2e`
  - Witness stdout SHA-256 (3-node identical): `9bace4c129318bb7188ae6741dbafb26d05a3716ad9ccfa98e99d1782f782d60`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_unconditional_chromatic_peierls.tex` (`66` lines, `12,581` bytes): SHA-256 `c7557dfd6f02d02b2259cf099311b204fa3fd547d056173c1fccc612980d1a70`
  - `paper/yang_mills_su3_balaban_unconditional_chromatic_peierls.zenodo.json` (`35` lines, `5,637` bytes): SHA-256 `250c428287a3baa5595b2c3b2695030d45e20d3fdd1d73721da9639a42c430c0` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_unconditional_chromatic_peierls.cff` (`13` lines, `620` bytes): SHA-256 `60e1e44a141c47a0353cd703487bfe7e5af9651b123336603bab474ad82f368d`
  - `paper/yang_mills_su3_balaban_unconditional_chromatic_peierls.pdf` (`3` pages, `95,973` bytes): SHA-256 `53482841d97073198f496f50dd427a4a9560a1859ef4fac0b9d38d833fa44812`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #479 (Lemma #23 Volume-Uniform Polymer-Localized SF+LF Cluster Expansion & Stochastic `hypHK_rec15` Gaussian Heat-Kernel Positivity Bridge, `continues`): https://zenodo.org/records/24908870
- Paper #480 (Wave 34 4D-FFT Nonlocal Balaban Gaussian Covariance `C_k^{-1}(p)`, `54x–134x` All-Plateau Annihilation, `0.35%` RG Scale Invariance & Combes–Thomas Calibration of Lemma #22): https://zenodo.org/records/24909120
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
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`wilsonLaw`, `plaqLFInd`, `homAllPlaqProb`, `homPeierlsRoot`, `collarLFSet`, `blockAllDirLFSet`, `iterFinePlaqCollar`, `iterSoftBlockedWilsonLaw`, `blockWilsonPrior`, `singleBlockIntWilsonLaw`, `blockIntProductPrior`, `blockBdryWeight`, `mayerPolymerModel`, `SubcriticalWeightedKP`), ALL even finite torus sides `2M` (`M : ℕ+`), ALL RG iteration depths `k : ℕ`, and ALL `kappa_B >= 0`. Proves four first-principles Mathlib pillars eliminating Lemma #23's external `hPeierls` hypothesis: (1) Normalized 4D Osterwalder–Seiler Chessboard (`su3_4d_os_chessboard_expectation_continuous`), **Exact Sharp-Indicator 4D Osterwalder–Seiler Chessboard Inequality** via monotone ramp approximation and Dominated Convergence (`su3_4d_os_chessboard_indicator_exact`, valid for every `β >= 0` and heterogeneous `δ_x > 0`), Volume-Independent All-Plaquette Homogeneous Peierls Upper Bounds from both pure Haar-ball and axial-tree Jensen `Z_SF` lower bounds (`su3_homogeneous_all_plaquette_peierls_upper_bound`), and explicit UV discharge `homPeierlsRoot < 469/(8 * 10^9) < 1/(1000 e)` at `β >= 93` (`δ = 5/4`) and `β >= 120` (`δ = 1`, `su3_homPeierlsRoot_sub1000e_uv_discharge`); (2) **100% Unconditional Overlapping-Collar Chromatic Peierls Subset Theorem** (`su3_unconditional_chromatic_peierls_overlapping_collars`, both all-6-dir and fixed-dir with zero `1/6` loss), sharp all-6-orientation disjoint `2^4`-block Peierls decay across all `k : ℕ, M : ℕ+` (`<= (3/5)^|T|` at `β >= 93`, `<= (1/(1000 e))^|T|` at `β >= 140`, `su3_unconditional_all6_block_peierls_sub100_and_uv_sub1000e`), and `k`-step `iterFinePlaqCollar` lifts through `iterSoftBlockedWilsonLaw` (`su3_k_step_iterFineCollar_unconditional_chromatic_peierls`); (3) **100% ZERO-HYPOTHESIS Wiring into Lemma #23** via unconditional Peierls discharge on the genuine `SU(3)` independent-block Wilson product prior `blockWilsonPrior M β` (`p_blk <= 5628 / 10^9 < 1/(1000 e)` at `β >= 93` with zero `1/6` loss, `su3_block_product_wilson_unconditional_peierls_discharge`, `su3_zero_hyp_polymer_localized_sf_lf_cluster_expansion_sub100`, ZERO `hPeierls`, ZERO `O(M^4)` growth, automatic `θ = 1/2` exponential clustering at `β >= 93`), PLUS the **Exact Block-Interior / Inter-Block Boundary Action Split, Boltzmann Product Factorization & Measure Reweighting Identity** on full coupled `PublicWilson.wilsonLaw (evenSide M) β` (`su3_wilsonLaw_exact_block_interior_boundary_factorization`) and direct unconditional SF+LF subset-expansion defect bounds inside `PublicWilson.wilsonLaw` (`su3_wilsonLaw_direct_unconditional_sf_lf_subset_bound`); (4) Center-Free Compact Simple Universality (`G_2, F_4, E_8`, `su3_center_free_chessboard_and_chromatic_peierls_universality`), Canyon Boundary (`su3_lemma24_canyon_status_and_honest_boundary`), Grand Master Theorem (`su3_lemma24_grand_master_theorem`), and `6` Mathlib + `8` companion broken-model negative controls (`neg_ctrl_01..06` / `neg_ctrl_01..08`).
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; expressing the weak-coupling (`β >= 93`) inter-block boundary Boltzmann factor `blockBdryWeight` itself as a small-activity perturbation `1 + f_SF` against `blockIntProductPrior` via nonlocal Balaban covariance `C_k^{-1}` saddle-point determinant factorization, closing the intermediate crossover canyon `(0.4670/1.0070, 93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
