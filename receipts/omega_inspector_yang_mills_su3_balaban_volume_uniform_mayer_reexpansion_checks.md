# Audit Receipt — Foundational Balaban Lemma #19 (`yang_mills_su3_balaban_volume_uniform_mayer_reexpansion`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `f9ef6fe4269b30eaf9788264883f66a1e03d7547` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_HTTP=200`, `GITHUB_HTTP=200`; Module #44; cumulative suite `44` modules, `141,921` lines, `857/857` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #44 (`proofs/yang_su3_mathlib/SU3BalabanVolumeUniformMayerReexpansion.lean`):**
  - SHA-256: `289a5a27f9c5a8b2b168ed9475688bc0cd6fe3b259970c9cc0c58ac52577b89d` (`3,303` lines)
  - Spark `lake build SU3BalabanVolumeUniformMayerReexpansion`: `Build completed successfully (8699 jobs). BUILD_RC=0` (`65s` module / `1:16.87` wall, `5.37 GiB` peak RSS, `0` swaps), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanVolumeUniformMayerReexpansionCompanion.lean`):**
  - SHA-256: `0d46a5322ce44c94ac61f6f199a6cf047eb139ea44ed8b9a14de17bf7f23ca99` (`138` lines)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`3.06s`, `395.8 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `40208be30f4d516e012aab3d0a3b242a2ef6102f8ce9b2530fbee9dd338bfc27`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `13/16 []`, `3/16 [propext, Quot.sound]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_oversized_activity_violates_kp_and_zeros_partition`, `neg_ctrl_02_critical_kp_theta_one_loses_exp_decay`, `neg_ctrl_03_naive_global_bound_diverges_vs_local_mayer_uniform`, `neg_ctrl_04_supercritical_mayer_activity_breaks_cluster_sum`, `neg_ctrl_05_zero_distance_correlation_not_suppressed`, `neg_ctrl_06_canyon_open_at_beta_6_for_mayer_reexpansion` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_volume_uniform_mayer_reexpansion.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `52335cbe99f164822fac793a7f717ec4a1a22944258f18058ada916793855e09` (`531` lines)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_volume_uniform_mayer_reexpansion_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `aee9a72fd79cf282102453748ae4ad0bb4d409a1dc5f63180c8ea9bb90462cb3` (`328` lines)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_volume_uniform_mayer_reexpansion.omp` (`672` bytes): SHA-256 `f088c6824503f162194eb856d0040521131af3e8811c3e3d42bb31b03172e8ee`
  - `omh08_x0`: `0xdc911c0032481d32`
  - `root_digest`: `0x940403362edc5601`
  - Witness stdout SHA-256 (3-node identical): `3b1da35f3af0bd99f6ad59560e8f194e74d461016b0cf71449e5bb28c63ef438`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_volume_uniform_mayer_reexpansion.tex` (`70` lines): SHA-256 `d53ea3545d645f0707580a04bafc7e0971a36cf2434ff83a97963948df8d8d41`
  - `paper/yang_mills_su3_balaban_volume_uniform_mayer_reexpansion.zenodo.json` (`25` lines): SHA-256 `0ed51fc856cd2430ea393e5bba576b1b9ce17a0ff8eabc7d052662dc2c5780c0` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_volume_uniform_mayer_reexpansion.cff` (`13` lines): SHA-256 `12e359d57ef5f76a55ccfd8a3b956d2a0cf7d0ca68e46aaf87a836aa76a05d3c`
  - `paper/yang_mills_su3_balaban_volume_uniform_mayer_reexpansion.pdf` (`98,486` bytes): SHA-256 `792d5b36a56a5d9e8d0d45989b4f0634561ceaf45705d7caf1c08a1033659b09`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #460 (Lemma #18 Unconditional `SmallFieldClusterBridge` Discharge, `continues`): https://zenodo.org/records/24900038
- Paper #462 (Wave 30 Live 4D `SU(3)` Balaban Mayer Polymer Activity `21*e*z_M < 1` at `beta_0 = 80` & 2-Op SD Symanzik Stabilization): https://zenodo.org/records/24902458
- Paper #461 (Wave 29 3-Step Recursive `kappa_B = 1.5*beta_{k-1}` RG Flow): https://zenodo.org/records/24900135
- Paper #457 (Lemma #17 Soft-Blocked 4D `SU(3)` Measure & `7`-Species Radon–Nikodym Bridge): https://zenodo.org/records/24899391
- Paper #452 (Lemma #16 Sub-100 All-M UV Collapse): https://zenodo.org/records/24898587
- Paper #456 (Module #41 Operator-Gap, Knabe & Lieb–Robinson/Hastings–Koma Bridge): https://zenodo.org/records/24898856
- Paper #459 (Paper H Live 48-SM GB10 `v6` 3-Step Strict-HYP Balaban RG & Ozaki-3 `B_{2x2x2}` DS): https://zenodo.org/records/24899566
- Paper #442 (Module #39 True-Joint `0.4670` Mathlib Block-DS): https://zenodo.org/records/24893764
- Paper #447 (Pure-Wilson `0.8345` OS-RP Cluster World Record): https://zenodo.org/records/24896372

## 4. Honest Mathematical Scope & Open Boundaries
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`PolymerModel`, `SubcriticalWeightedKP`, `Measure.pi`, `coarseHaarPrior`, `sevenSpeciesKPModel`, `coarseEdgeSupp`, `softBlockedWilsonLaw`, `sevenSpeciesWilsonLaw`), ALL finite coarse lattice sizes `M : ℕ+` (`M = 1, 2, 3, ...`), ALL `beta >= 93` (`delta = 5/4`) and `beta >= 120` (`delta = 1`), and ALL `kappa_B >= 0`. Completely eliminates Lemma #18 `neg_ctrl_03`'s `O(M^4)` naive global minimax volume-growth barrier across every `M : ℕ+` via four first-principles Mathlib pillars: (1) exact bulk-partition cancellation (`polymer_local_expectation_exact_and_volume_uniform`: shift `<= 2 B_f exp(sum_S q)(exp(sum_S q) - 1)` independent of `|Lambda|`), linear ratio-sensitivity recursion (`polymer_ratio_exp_decay_of_subcritical_kp`), and volume-uniform exponential connected-correlation decay `O(theta^D)` (`polymer_volume_uniform_exponential_correlation_decay`); (2) exact algebraic Mayer `(3/2) eps` bound on `[0, 1/2]`, `Measure.pi` disjoint-support factorization, continuous block-local expectation shift `B_F (exp(2 |S_F| eps) - 1)` on `coarseHaarPrior M`, first-principles connected-cluster DFS Euler-walk counting `<= D^{2(k-1)}` (`connected_cluster_dfs_walk_card_le`), and full coupled multi-block Mayer cluster re-expansion (`mayer_coupled_cluster_reexpansion_volume_uniform`: under `4 D^2 eps e <= theta <= 1`, exact partition identity, `SubcriticalWeightedKP`, strict positivity `0 < integral prod (1 + f_i) dmu`, and volume-uniform local shift `<= 2 B_F exp(|I_F| theta)(exp(|I_F| theta) - 1)` with ZERO `|I|` / `M^4` blowup); (3) direct sub-`100` `SU(3)` wiring assigning species-dependent weights `a_SF = 1/2, a_LF = 2` (`exp_half_and_exp_two_bounds`) to prove unconditionally across ALL `M : ℕ+` at Lemma #16's sub-`100` budgets (`277,977/10^7`, `938/10^9`) that the `7`-species `(N_9, 6 x N_33)` polymer model satisfies `SubcriticalWeightedKP` with `theta = 1/2` and `(1/2)^D` exponential clustering (`su3_sevenSpecies_subcritical_kp_and_exp_clustering_sub100`), exact coarse-edge overlap degree `D <= 16` (`card_coarseEdgeSupp_overlap_le_16`) instantiating coupled Mayer on `4 M^4` coarse edges (`1024 eps e <= theta <= 1`, `su3_sub100_coarse_edge_mayer_volume_uniform_bridge`), localized SF Mayer + LF Fubini–Peierls hybrid bridge (`su3_sub100_hybrid_local_sf_mayer_plus_lf_bridge`), and Grand Master Theorem (`su3_lemma19_master_volume_uniform_mayer_bridge`); plus `6` Mathlib + `8` companion broken-model controls.
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; directly proving the pointwise coupled `SU(3)` coarse-edge perturbation factor `|f_e| <= 1/(1024 e)` from the full nonlinear `softBlockedWilsonLaw` integral kernel beyond single-block `M = 1`, the remaining intermediate crossover canyon `(0.4670/0.8345, 93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
