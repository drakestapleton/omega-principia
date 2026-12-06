# Audit Receipt — Foundational Balaban Lemma #23 (`yang_mills_su3_balaban_polymer_localized_lf_cluster`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `7db46b3243d53ba8755c02db0abde6984889c300` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_REPO_HTTP=200`, `GITHUB_HTTP=200`; Module #48; cumulative suite `48` modules, `150,742` lines, `937/937` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #48 (`proofs/yang_su3_mathlib/SU3BalabanPolymerLocalizedLFCluster.lean`):**
  - SHA-256: `0c9f1771beff264218c5405b70ec9134b0dc5c2dd33a0b92b703c4412e87861b` (`2,653` lines, `188,430` bytes)
  - Spark `lake build SU3BalabanPolymerLocalizedLFCluster`: `Build completed successfully (8703 jobs). BUILD_RC=0` (`83s` module / `1:36.52` wall, `4.81 GiB` peak RSS, `0` swaps, `.olean` = `5,942,360` bytes), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanPolymerLocalizedLFClusterCompanion.lean`):**
  - SHA-256: `6257fa1919b75f4912c4578843b00b16c6cafd86014de436af14aad74ac5afe8` (`139` lines, `7,259` bytes)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`1.00s`, `342.9 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `8a15f171ea030ae0dd9921083fa9b2ead9e2786e94f610d1c3dd8ad5b406011d`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `14/16 []`, `2/16 [propext, Quot.sound]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_global_union_bound_lf_diverges_with_M4_and_16k`, `neg_ctrl_02_non_decaying_lf_subset_prob_breaks_binomial_kp`, `neg_ctrl_03_unbounded_degree_collapses_chromatic_exponent`, `neg_ctrl_04_deterministic_polar_overshoot_flips_beff_negative`, `neg_ctrl_05_oversized_kappa_fails_polar_overshoot_cure`, `neg_ctrl_06_canyon_open_at_beta_6_for_lemma23` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_polymer_localized_lf_cluster.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `16d0fce920cb026a50d62078e976ceabfc7969ca572c8e225d14e42bb99b45e6` (`553` lines, `13,035` bytes)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_polymer_localized_lf_cluster_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `351c6294bf1dd1b1388a4ea3760e7975836dc706c220bbfb6b09ad602329b33d` (`330` lines, `26,997` bytes)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_polymer_localized_lf_cluster.omp` (`672` bytes): SHA-256 `0045005261aea0528eaa674cefc6aa505f096dfc4cdb6e350f7902d2804888b2`
  - `omh08_x0`: `0xca3be19afaec9db8`
  - `root_digest`: `0x076eb4c6087c52f5`
  - Witness stdout SHA-256 (3-node identical): `4641a9f82ae35076089336957c1cb0b9fc3d0465553a2ce0ce2869a5c3f4ccc9`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_polymer_localized_lf_cluster.tex` (`68` lines, `13,385` bytes): SHA-256 `1569ce6ec7b7c7933f3daec16a1813aec67069f76e32467d40be58b48b8b0170`
  - `paper/yang_mills_su3_balaban_polymer_localized_lf_cluster.zenodo.json` (`33` lines, `5,653` bytes): SHA-256 `489d6a5bb471a215ac20b54dce88ba52cd7ac0cfbe7f93d156dc14f98f0cbc58` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_polymer_localized_lf_cluster.cff` (`13` lines, `625` bytes): SHA-256 `f58c775b597342a15a2dd7f5aa6839efa9ca68c6ceeeef5211f8c097f593b451`
  - `paper/yang_mills_su3_balaban_polymer_localized_lf_cluster.pdf` (`3` pages, `95,176` bytes): SHA-256 `70f6d5b1d019258c9032543b90f1bf737d5f67b0e0150db84bffbc189c8f59d4`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #477 (Lemma #22 Nonlocal Covariance Combes–Thomas Decay, Infinite-Range Quadratic Subtraction & Hybrid Multi-Block SF+LF Saddle-Point Mayer Clustering, `continues`): https://zenodo.org/records/24908339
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
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`wilsonLaw`, `iterSoftBlockPush`, `iterSoftBlockedWilsonLaw`, `globalSFSet`, `orientedLFSet`, `balabanKernel`, `lw4ContinuumCoupling`, `mayerPolymerModel`, `SubcriticalWeightedKP`, `sevenSpeciesState`, `su3RLambdaExact`), ALL finite torus sides `M : ℕ+`, ALL RG iteration depths `k : ℕ`, and ALL `kappa_B >= 0`. Proves four first-principles Mathlib pillars: (1) Exact Polymer-Localized SF+LF Indicator Re-Centering and Finset Binomial Cluster Bound (`indicator_sf_lf_product_recentering_and_binomial_cluster_bound`), keeping `1 = ∏_i (χ_{S_SF i} + χ_{S_SF iᶜ})` inside the cluster product and proving `∫ ∏_{i ∈ C} |h_SF i + h_LF i| dμ_π ≤ (ε_SF + p_LF)^|C|` with ZERO pointwise smallness on `h_LF` and ZERO `O(16^k M^4)` global volume prefactor; (2) Greedy Independent-Subset Chromatic Peierls Lifting (`greedy_independent_subset_and_chromatic_peierls_lifting`) and Sub-100 Multi-Orientation 4D `SU(3)` `k`-Step Peierls Subset Factor (`su3_k_step_peierls_multi_orientation_subset_bound_sub100`), lifting disjoint-block Peierls decay to arbitrary overlapping `k`-step fine collars (`6` directions, `<= 16^k` fine links per coarse link, `(1/6)` pigeonhole factor); (3) Bounded-Measurable Cluster-Mayer Re-Expansion (`measurable_cluster_mayer_reexpansion_and_exp_clustering`, removing `Continuous` so indicator-split activities qualify directly), Volume-Uniform Polymer-Localized SF+LF Cluster Expansion (`polymer_localized_sf_lf_cluster_expansion_volume_uniform`), `k`-Step `iterSoftBlockPush` Volume-Uniform Lift (`iterSoftBlockPush_k_step_polymer_localized_sf_lf_volume_uniform`), and Sub-100 Axial (`beta >= 93`, `(ε_SF + p_LF) * 238 < 1/2`) and Unfixed (`beta >= 10,500`, `< 1`) Coupled SF+LF KP Discharge (`su3_sub100_axial_and_unfixed_coupled_sf_lf_kp_discharge`); (4) Stochastic Heat-Kernel Convolution Polar-Overshoot Cure (`stochastic_heat_kernel_convolution_variance_and_spectral_cap`), Exact `4`-Op Lüscher–Weisz Continuum Coupling Null-Shift Invariance (`lw4ContinuumCoupling bp br bc bpg = bp + 8 * br + 16 * bc + 8 * bpg`, invariant under `(bp + 8 λ, br, bc - λ, bpg + λ)`) and Paper K `hypHK_rec15` Positive-Flip Bridge (`su3_lw4_positivity_and_stochastic_hypHK_rec15_bridge`), Balaban Soft-Kernel Strict Variance Floor (`balaban_kernel_stochastic_smoothing_strict_variance_floor`), Master `k`-Step + Two-Loop Bridge (`su3_k_step_polymer_localized_sf_lf_and_twoloop_master_bridge`), Center-Free Compact Simple Group Universality (`G_2, F_4, E_8`, `su3_center_free_polymer_localized_sf_lf_universality`), Canyon Status (`su3_lemma23_canyon_status_and_honest_boundary`), and Grand Master Theorem (`su3_lemma23_grand_master_theorem`); plus `6` Mathlib + `8` companion broken-model controls.
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; discharging the non-perturbative multi-block chromatic Peierls subset factor `p_LF(S) <= p_LF^|S|` unconditionally for arbitrary overlapping `k`-step `SU(3)` coarse-block collars directly from the unconditioned `wilsonLaw` measure without an external `hPeierls` factor hypothesis, closing the intermediate crossover canyon `(0.4670/1.0070, 93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
