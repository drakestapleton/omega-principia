# Audit Receipt — Foundational Balaban Lemma #20 (`yang_mills_su3_balaban_nonlinear_edge_mayer_factor`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `69cb243784f744e4697bd9c6c3e45d4c79ba7e79` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_REPO_HTTP=200`, `GITHUB_HTTP=200`; Module #45; cumulative suite `45` modules, `145,144` lines, `877/877` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #45 (`proofs/yang_su3_mathlib/SU3BalabanNonlinearEdgeMayerFactor.lean`):**
  - SHA-256: `7a5e8c6ebe38696bdfe0643f02c2789c563879184bfa06fc4778227ec241b12c` (`3,223` lines)
  - Spark `lake build SU3BalabanNonlinearEdgeMayerFactor`: `Build completed successfully (8700 jobs). BUILD_RC=0` (`72s` module / `1:23.94` wall, `5.24 GiB` peak RSS, `0` swaps), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanNonlinearEdgeMayerFactorCompanion.lean`):**
  - SHA-256: `cdaf54207f79ac204b6191f8c02e8290ffae7c9d47562b68e433adbfab1d3bff` (`131` lines)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`1.07s`, `388.8 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `8688605d18a6f2004100bf2c33124e27f12aaa45e11e80cb7cea67a829792f94`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `15/16 []`, `1/16 [propext]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_non_skew_matrix_breaks_r3_cancellation`, `neg_ctrl_02_oversized_edge_factor_exceeds_1_over_1024e`, `neg_ctrl_03_uncentered_wilson_loses_25pct_margin`, `neg_ctrl_04_unfixed_gauge_breaks_d1_disjointness`, `neg_ctrl_05_large_field_r1_breaks_small_field_mayer`, `neg_ctrl_06_canyon_open_at_beta_6_for_lemma20` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_nonlinear_edge_mayer_factor.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `1a173a8637e848593d42a6aba51262db0e8685eafac759578d56bbf553cd4f3b` (`534` lines)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_nonlinear_edge_mayer_factor_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `6907507dfe34d076f7ec071a421edb135f520cbd466b3435f76a0fde4ace9b54` (`328` lines)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_nonlinear_edge_mayer_factor.omp` (`672` bytes): SHA-256 `cc706c85559f84023b0006986a93e3ec631fc854c6ec4a696500ed3dd0769f01`
  - `omh08_x0`: `0x7120b5f464f9d403`
  - `root_digest`: `0xe9cbc9a2a39344d8`
  - Witness stdout SHA-256 (3-node identical): `a67c4665e13a2b72168ddf7218097b4e99bfa9eefe656b23ec64e3b3136233ff`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_nonlinear_edge_mayer_factor.tex` (`72` lines): SHA-256 `faed2df1f9b8d514ee94fbd76e29227c48fca2029603c8d96cc2af8c52d8c891`
  - `paper/yang_mills_su3_balaban_nonlinear_edge_mayer_factor.zenodo.json` (`26` lines): SHA-256 `7ecebb5ca6de9e2ca753f30fb68baa277b86130cc5e9499b8014064982e1fe4f` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_nonlinear_edge_mayer_factor.cff` (`13` lines): SHA-256 `bdf6d4874534efc784985486b8b9e4e2b62b41dda9b30428c07d1781382c5bf1`
  - `paper/yang_mills_su3_balaban_nonlinear_edge_mayer_factor.pdf` (`102,275` bytes): SHA-256 `098e2813cae44a3c2f47fa6176a66eaf47bb1f2e088c065b23a457fa85cf8f90`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #463 (Lemma #19 Volume-Uniform `M >= 2` Coupled-Integral Mayer Cluster Re-Expansion & Sub-Critical KP `(1/2)^D` Decay, `continues`): https://zenodo.org/records/24902867
- Paper #468 (Challenge D Closed at `beta = 1.0000`, `m_FP >= 0.0279`, `beta_KP = 1.0060`, `beta_FP = 1.0070`): https://zenodo.org/records/24904974
- Paper #467 (Wave 31 Exact 3-Op 4D `SU(3)` Schwinger–Dyson `21/87/348`, `49x` 2-Op Symanzik Rectangle KP Collapse & Chair Dominance): https://zenodo.org/records/24904247
- Paper #462 (Wave 30 Live 4D `SU(3)` Balaban Mayer Polymer Activity `21*e*z_M < 1` at `beta_0 = 80` & 2-Op SD Symanzik Stabilization): https://zenodo.org/records/24902458
- Paper #460 (Lemma #18 Unconditional `SmallFieldClusterBridge` Discharge): https://zenodo.org/records/24900038
- Paper #457 (Lemma #17 Soft-Blocked 4D `SU(3)` Measure & `7`-Species Radon–Nikodym Bridge): https://zenodo.org/records/24899391
- Paper #452 (Lemma #16 Sub-100 All-M UV Collapse): https://zenodo.org/records/24898587
- Paper #456 (Module #41 Operator-Gap, Knabe & Lieb–Robinson/Hastings–Koma Bridge): https://zenodo.org/records/24898856
- Paper #442 (Module #39 True-Joint `0.4670` Mathlib Block-DS): https://zenodo.org/records/24893764
- Paper #447 (Pure-Wilson `0.8345` OS-RP Cluster World Record): https://zenodo.org/records/24896372

## 4. Honest Mathematical Scope & Open Boundaries
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`su3Exp`, `su3LieAlgebra`, `balabanAvgMat`, `blockAxialFix`, `balabanEdgeNorm`, `PublicWilson.wilsonLaw`, `softBlockedWilsonLaw`, `mayerPolymerModel`, `SubcriticalWeightedKP`), ALL finite coarse lattice sizes `M : ℕ+` (`M = 1, 2, 3, ...`), and ALL `kappa_B >= 0`. Directly attacks the exact remaining bridge hypothesis isolated by Lemma #19 via four first-principles Mathlib pillars: (1) exact skew-Hermitian vs. Hermitian Frobenius Pythagorean orthogonality eliminating the `O(r^3)` soft-kernel remainder to pure `(22/9) r^4` even for non-commuting `Y, X_tau in su3LieAlgebra` (`su3_balabanAvgMat_soft_kernel_exact_r4_cancellation`), exact polar-decomposition shift identity bounded by `<= 5 kappa_B r^4` (`su3_balabanEdgeNorm_polar_shift_identity_and_r4_bound`), and exact axial-gauge `D = 1` pairwise edge disjointness under `blockAxialFix` (`su3_axial_two_link_balabanPath_bch_and_disjoint_support`); (2) pointwise nonlinear coarse-edge Mayer factor discharge `|f_e| <= theta / (1024 e) <= 1 / (1024 e)` wired directly into Lemma #19 (`su3_nonlinear_edge_mayer_factor_discharge_general`), explicit `beta >= beta_20` thresholds (`su3_nonlinear_edge_mayer_explicit_beta20_thresholds`: axial-gauge `D = 1` directly at Lemma #16's sub-`100` `beta >= 93` with `theta = 1/2` at `kappa_B = beta` and `theta = 1` at `kappa_B = 1.5 beta`; unfixed `D = 16` at `beta >= 10,220` for `r = 1/sqrt(beta)` and `beta >= 225,000` for growing UV `r = beta^(-7/16)` with BOTH `beta r^2 >= 4` AND `|f_e| <= 1/(1024 e)`; combined `6 beta r^4` at `beta >= 25,100` / `750,000`), and exact 2-operator Symanzik (`1x1` plaquette + `1x2` rectangle) absorptive reduction (`su3_2op_symanzik_coarse_plaquette_mayer_reduction`); (3) exact 4D plaquette-link overlap coordination `D <= 21` (`card_plaqLinks_overlap_le_21`), volume-uniform coupled Mayer two-point exponential connected-correlation decay `O(theta^dist)` (`mayer_coupled_cluster_exponential_correlation_decay`), a 100% zero-hypothesis volume-uniform expectation & exponential-clustering theorem directly on `PublicWilson.wilsonLaw` for ALL `L : ℕ+` and `(3969/2) e beta <= theta <= 1` (`wilsonLaw_zero_hyp_volume_uniform_mayer_and_exp_clustering`), exact bulk-kernel cancellation & exact connected-covariance reduction `Cov_softBlocked(F, G) = Cov_wilsonLaw(2M)(F~, G~)` plus 100% zero-hypothesis volume-uniform `M >= 2` expectation shift directly on `softBlockedWilsonLaw` (`softBlockedWilsonLaw_exact_fubini_cov_and_zero_hyp_mayer`), and the Grand Master Theorem (`su3_lemma20_master_nonlinear_mayer_bridge`); plus `6` Mathlib + `8` companion broken-model controls.
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; constructing the full multi-block UV small-field saddle-point fluctuation expansion directly on `softBlockedWilsonLaw` for `M >= 2` at `beta >= 93` (absorbing 6-link/chair terms via multi-operator Gaussian covariance, cf. Paper #467), closing the intermediate crossover canyon `(0.4670/1.0070, 93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
