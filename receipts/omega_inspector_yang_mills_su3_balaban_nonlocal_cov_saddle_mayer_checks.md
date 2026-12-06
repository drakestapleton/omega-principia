# Audit Receipt — Foundational Balaban Lemma #22 (`yang_mills_su3_balaban_nonlocal_cov_saddle_mayer`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `3a4773f626e2ea507739d5f857b62dfb85dd7f72` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_REPO_HTTP=200`, `GITHUB_HTTP=200`; Module #47; cumulative suite `47` modules, `148,089` lines, `917/917` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #47 (`proofs/yang_su3_mathlib/SU3BalabanNonlocalCovSaddleMayer.lean`):**
  - SHA-256: `5107a8c117f5cd5f0a3f25793aede59ab9e4211c1d8be3feb87f0144ab12c6f4` (`1,203` lines)
  - Spark `lake build SU3BalabanNonlocalCovSaddleMayer`: `Build completed successfully (8702 jobs). BUILD_RC=0` (`29s` module / `0:48.39` wall, `4.53 GiB` peak RSS, `0` swaps), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanNonlocalCovSaddleMayerCompanion.lean`):**
  - SHA-256: `e272a3c479ef45dcc4114a3bc7442bcb6d5f4c2885f0f3047ba920e815419a9e` (`168` lines)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`0.72s`, `339.8 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `d608bf2cfec7de2bd1b3127df09705d6de10fe54b3456829abeadcc0a0b81956`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `12/16 []`, `4/16 [propext, Quot.sound]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_zero_mass_gap_breaks_combes_thomas_exp_decay`, `neg_ctrl_02_finite_range_omitted_tail_locks_O1_plateau_all_beta`, `neg_ctrl_03_zero_decay_rate_diverges_with_torus_volume_M4`, `neg_ctrl_04_unabsorbed_10link_2x3_plateau_exceeds_universal_kp`, `neg_ctrl_05_unbounded_lf_tail_breaks_hybrid_clustering`, `neg_ctrl_06_canyon_open_at_beta_6_for_lemma22` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_nonlocal_cov_saddle_mayer.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `6a42b09ca3fb72b2b8de5eeca179dad76478ebfcc6d1dbd0f6c6505dd662cab5` (`560` lines)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_nonlocal_cov_saddle_mayer_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `ab9e7a4ba6c4158a874295631fafb23f31e3d1053c4c388b80da2eed348e942c` (`330` lines)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_nonlocal_cov_saddle_mayer.omp` (`672` bytes): SHA-256 `7a0b16fe99c898ed61e3398ee0b896a9ddb5c9a29e8a2ae8abd12a0e0cdd19ae`
  - `omh08_x0`: `0x4b77b8963e6486db`
  - `root_digest`: `0x32f67000ec8073ab`
  - Witness stdout SHA-256 (3-node identical): `d79b9ccf34773b2de25038c35804868ef65d5a649732b15003b99d251115cea2`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_nonlocal_cov_saddle_mayer.tex` (`73` lines): SHA-256 `4a6d609b133f1971228262a787c99c63514336430f2d74349818e43383a63b0d`
  - `paper/yang_mills_su3_balaban_nonlocal_cov_saddle_mayer.zenodo.json` (`31` lines): SHA-256 `ab256fdcdf1b4d310625f512c172edc0e5bdea9459e2538385e2bd821a93019b` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_nonlocal_cov_saddle_mayer.cff` (`13` lines): SHA-256 `396461f9addbd8ab0fcf45b3ee1239cd4b2ba41a6afdffd3108d2c0270fc5230`
  - `paper/yang_mills_su3_balaban_nonlocal_cov_saddle_mayer.pdf` (`95,685` bytes): SHA-256 `a7af3464869dffde45167bc2432938b91b325404406fb9a3d0cba9e70c3a50c1`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #475 (Lemma #21 Exact 4D Torus Lüscher–Weisz Null Identity, Universal Link-Budget KP & `k`-Step Zero-Hyp `iterSoftBlockedWilsonLaw` Clustering, `continues`): https://zenodo.org/records/24908016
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
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`dampedHessianOp`, `dampedHessianEquiv`, `torusDist1`, `nonlocalPairPolymerModel`, `SubcriticalWeightedKP`, `iterSoftBlockedWilsonLaw`, `iterSoftBlockedSFExpect`, `iterSoftBlockedLFExpect`, `globalSFSet`, `orientedLFSet`, `mayerPolymerModel`, `sevenSpeciesState`, `su3RLambdaExact`), ALL finite torus sides `M : ℕ+`, ALL RG iteration depths `k : ℕ`, and ALL `kappa_B >= 0`. Proves four first-principles Mathlib pillars: (1) general center-free 4D torus Combes–Thomas exponential Green's-function decay and Haar-damped Schur-complement off-diagonal attenuation `exp(-(1/4) torusDist1 M y y') / (beta/40 + 1/2)` (`nonlocal_cov_combes_thomas_exp_decay_and_schur_bridge`), the exact Infinite-Range Quadratic Subtraction Theorem showing every omitted finite-range quadratic tail locks onto a `beta`-independent `O(1)` plateau `(c^2/2) Q_tail v v` while exact nonlocal `S_quad(C_k^{-1})` subtraction kills every quadratic tail (`Delta Q = 0`) and reduces quartic remainders to `O(beta^{-1}) -> 0` with automatic Mayer sub-criticality (`su3_infinite_range_quadratic_subtraction_kills_all_linear_plateaus`), Wave 33's exact non-redundant `5`-operator basis reduction (`{1x1, 1x2, pgam, 2x2, 1x3}`) + all `7` exact 4D coordinations (`21/87/348/118/65/133/179`) + simultaneous `L_1`/`L_2` universal link-budget KP crossing (`2 * 0.6436 / e < 0.48`, `2 * 0.6996 / e < 0.52`, full 6-op `2 * 0.9686 / e < 0.72`, `> 106x / > 116x / > 118x` collapses, `su3_wave33_nonredundant_5op_lw_reduction_and_7op_coordinations`), volume-uniform 4D torus exponential kernel summability `<= ((e^gamma + 1)/(e^gamma - 1))^4` (`<= 6,561` at `gamma = 1/4`, `nonlocal_exponential_kernel_mayer_summability`), and nonlocal all-pairs 4D torus `SubcriticalWeightedKP` & `Z != 0` uniformly in `M : ℕ+` (`nonlocal_pair_polymer_link_budget_kp_bridge`); (2) direct `k`-step additive SF + LF Peierls indicator split inside `iterSoftBlockedWilsonLaw (k + 1) M beta kappa_B` (`|LF| <= B_F * 6 * 16^k * M^4 * (938/10^9)` at `beta >= 93` and volume-/`k`-independent single-block LF `<= 938/10^9`, `iterSoftBlockedWilsonLaw_k_step_sf_lf_peierls_split`), hybrid Multi-Block SF+LF Saddle-Point Mayer Expectation & Exponential Clustering Theorem (`wilsonLaw_multiblock_uv_saddle_mayer_bridge_sub100`), direct sub-`100` axial (`beta >= 93`), unfixed (`beta >= 10,220`), and growing-window (`beta >= 225,000`) discharge (`su3_sub100_axial_multiblock_saddle_mayer_discharge_at_93`), and unified multi-scale `k`-step Combes–Thomas / axial Mayer / 2-loop `R_Lambda^exact` / Peierls bridge (`su3_k_step_nonlocal_cov_to_iterSoftBlocked_unified_bridge`); (3) infinite-perimeter geometric summability `<= B_0 / (1 - rho)` (`su3_exponential_perimeter_decay_and_infinite_loop_summability`), explicit `beta >= 93` 4D row-sum bound `<= 6561 / (beta/40 + 1/2) < 262440 / beta` (`su3_dampedHessian_uniform_4d_row_sum_at_beta_93`), exact canyon status (`su3_saddle_mayer_uv_canyon_bridge_status`), center-free universality (`G_2, F_4, E_8`, `su3_center_free_nonlocal_cov_universality`), and Grand Master Theorem (`su3_lemma22_master_nonlocal_cov_saddle_mayer_bridge`); plus `6` Mathlib + `8` companion broken-model controls.
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; replacing the volume-growing `P_LF` error inside an unconditioned multi-block UV saddle-point identity on `M >= 2` at `beta >= 93` with a volume-uniform polymer-localized LF cluster expansion, closing the intermediate crossover canyon `(0.4670/1.0070, 93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
