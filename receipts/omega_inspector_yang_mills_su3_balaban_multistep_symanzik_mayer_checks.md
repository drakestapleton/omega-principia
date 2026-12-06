# Audit Receipt — Foundational Balaban Lemma #21 (`yang_mills_su3_balaban_multistep_symanzik_mayer`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `3f22981eb16478aaa666e3c4b350fcdae7eec2c6` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_REPO_HTTP=200`, `GITHUB_HTTP=200`; Module #46; cumulative suite `46` modules, `146,886` lines, `897/897` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #46 (`proofs/yang_su3_mathlib/SU3BalabanMultiStepSymanzikMayer.lean`):**
  - SHA-256: `892ca8e7fd9bc5cb88863e70e98bb034a8601f8d74a6f14ad76bf732281ce8e6` (`1,742` lines)
  - Spark `lake build SU3BalabanMultiStepSymanzikMayer`: `Build completed successfully (8701 jobs). BUILD_RC=0` (`19s` module / `0:26.43` wall, `4.67 GiB` peak RSS, `0` swaps), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanMultiStepSymanzikMayerCompanion.lean`):**
  - SHA-256: `644f316ab92eef6915bc681c7a86863c41b9899b6d85da690ff19656742f6ec7` (`185` lines)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`4.60s`, `375.5 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `e30196ab80e7dd3b4081535339df823c817473c6334c11095a03e41821161f65`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `11/16 []`, `2/16 [propext]`, `3/16 [propext, Quot.sound]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_wrong_lw_null_coeff_breaks_4d_torus_identity`, `neg_ctrl_02_unabsorbed_2x2_linear_plateau_exceeds_kp_all_beta`, `neg_ctrl_03_adjacent_coarse_edges_break_k_step_collar_disjointness`, `neg_ctrl_04_supercritical_link_budget_violates_universal_kp`, `neg_ctrl_05_det_polar_crect_below_neg_eighth_flips_beff2_negative`, `neg_ctrl_06_canyon_open_at_beta_6_for_lemma21` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_multistep_symanzik_mayer.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `f7050208bcaa34b46137b5c5cb55387ceacbf39bbb8168fa794a0e35fea6a173` (`541` lines)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_multistep_symanzik_mayer_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `a10326bb0c0f5ac341e7bc9e9f8d8777bc283fcff93aac1dc8e56f75d62f417f` (`330` lines)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_multistep_symanzik_mayer.omp` (`672` bytes): SHA-256 `3d799d65fc510249f40e7f9d18e5478c0de9dbcab01d3471ba06f168038c0726`
  - `omh08_x0`: `0xa37b162b82cefc28`
  - `root_digest`: `0x79ad542d2bb8995d`
  - Witness stdout SHA-256 (3-node identical): `e3c272b5962708f6a7df4129bd3adb93d5acff2bec1f33da0ff3ad37b2ca23af`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_multistep_symanzik_mayer.tex` (`74` lines): SHA-256 `3da303606b9b6195c854cbdf25e27d610c4d9bbbcb74cc8867bdff19b166c376`
  - `paper/yang_mills_su3_balaban_multistep_symanzik_mayer.zenodo.json` (`29` lines): SHA-256 `3980237f3ba29213b5ce3f7da4d69446b02581ee7c9c83c99830b72c490caf4a` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_multistep_symanzik_mayer.cff` (`13` lines): SHA-256 `aef7daf6f646c6c70169953f66ce032e615749c3a31f1c30656ffb6cda3c3bea`
  - `paper/yang_mills_su3_balaban_multistep_symanzik_mayer.pdf` (`97,772` bytes): SHA-256 `c5b8068ce89e701d8a795889ba496df874d4f1040697ec1999c3144f0dff2e65`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #469 (Lemma #20 Exact `O(r^3)` Soft-Kernel Cancellation, Pointwise Nonlinear Coarse-Edge Mayer Discharge & Zero-Hyp `wilsonLaw`/`softBlockedWilsonLaw` Clustering, `continues`): https://zenodo.org/records/24905673
- Paper #472 (Wave 32 Full 6-Link Lüscher–Weisz Absorption, `164.7x` Chair Collapse, `sum6_c = 0.6345 < 1`, `phi6_c = 0.7856 < 1`, Exact Null Identity): https://zenodo.org/records/24906509
- Paper #473 (Paper J Live 48-SM GB10 `v6` `1,644x` Hysteresis Closure & `20/20` `c_rect < -1/8` Silicon Proof): https://zenodo.org/records/24906936
- Paper #470 (Uniform All-Non-Abelian 4-Link `SU(3)` Plaquette Gap `[0, 0.8600]`, `7.078x` Holley–Stroock): https://zenodo.org/records/24906376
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
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`linCurv`, `rect12Hol`, `chairHol`, `pgamHol`, `su3LoopDefect`, `PolymerModel`, `SubcriticalWeightedKP`, `iterFineCollar`, `iterSoftSmearObs`, `iterSoftBlockPush`, `iterSoftBlockedWilsonLaw`, `sevenSpeciesState`, `su3RLambdaExact`), ALL finite torus sides `L : ℕ+`, ALL coarse lattice sizes `M : ℕ+`, ALL RG iteration depths `k : ℕ`, and ALL `kappa_B >= 0`. Proves four first-principles Mathlib pillars: (1) exact all-momentum finite-volume 4D torus Lüscher–Weisz quadratic null identity `8 S_plaq^(2)(A) - S_chair^(2)(A) + S_pgam^(2)(A) = 0` (`su3_4d_cube_bianchi_and_lw_null_identity`), polymorphic gauge-covariant nonlinear 6-link holonomies (`rect12Hol`, `chairHol`, `pgamHol`) with exact `SU(3)` defect `1 - ReTr(H)/3 = ||H - I||^2 / 6` and `O(r^3)` small-field linearization (`su3_6link_wilson_loops_gauge_invariant_and_linearization`), full 4-operator 6-link absorptive reference split (`su3_6link_lw_absorptive_reference_reduction`), and the zero-perimeter-cap Universal Multi-Species Link-Budget Kotecký–Preiss Theorem (`polymer_universal_link_budget_subcritical_kp`: `Phi_link <= theta <= 1` implies `SubcriticalWeightedKP M U 1 (2 theta / e)` with strict decay `< 3/4` even at `theta = 1` and `< 0.58` at Wave 32's `phi6_c = 0.7856`) alongside 4D 5-operator coordinations `21/87/348/118/65` (`su3_four_dim_five_op_coordinations_and_lw_weights`); (2) volume-independent `k`-step fine-collar bound `|(iterFineCollar k M E)| <= 128^k |E|` and backward disjointness (`card_blockFineLinks_le_64_and_iterFineCollar_le`), exact `k`-step bulk-kernel cancellation & regularity (`iterSoftBlockPush_exact_k_step_fubini_and_regularity`), exact `k`-step connected-covariance reduction (`iterSoftBlockPush_exact_k_step_covariance_reduction`), and 100% zero-hypothesis `k`-step volume-uniform expectation shift and `O(theta^dist)` exponential clustering directly on `iterSoftBlockedWilsonLaw k M beta kappa_B` (`iterSoftBlockedWilsonLaw_zero_hyp_k_step_mayer_and_exp_clustering`); (3) Balaban linear `O(1)` plateau vs. `(17/64) e` quartic collapse (`> 94x` at `e <= 0.04`, `> 160x` at `e <= 0.0235`, `su3_balaban_6link_lw_linear_plateau_vs_quartic_collapse`), multi-scale `k`-step axial (`beta >= 93`) & unfixed (`beta >= 10,220` / `225,000`) nonlinear soft-kernel Mayer + 2-loop `R_Lambda^exact` invariance within `exp(+- 1/46)` (`su3_k_step_axial_sub100_and_unfixed_nonlinear_mayer_bridge`), multi-scale `7`-species `(1/2)^D` clustering across all `j <= k` and `M : ℕ+` (`su3_k_step_sevenSpecies_multiscale_clustering`), exact `det`-polar threshold `b_p (1 + 8 c_rect) < 0 <=> c_rect < -1/8` (`su3_det_polar_crect_sign_flip_and_canyon_status`), and the Grand Master Theorem (`su3_lemma21_master_multistep_symanzik_mayer_bridge`); plus `6` Mathlib + `8` companion broken-model controls.
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; constructing the full multi-block UV small-field saddle-point fluctuation expansion directly on `iterSoftBlockedWilsonLaw` for `M >= 2` at `beta >= 93`, closing the intermediate crossover canyon `(0.4670/1.0070, 93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
