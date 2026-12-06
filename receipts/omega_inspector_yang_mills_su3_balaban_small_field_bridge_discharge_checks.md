# Audit Receipt — Foundational Balaban Lemma #18 (`yang_mills_su3_balaban_small_field_bridge_discharge`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `5a6ca51cc5f50911786faf80f72c84c1392e1024` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_HTTP=200`, `GITHUB_HTTP=200`; Module #43; cumulative suite `43` modules, `138,618` lines, `837/837` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #43 (`proofs/yang_su3_mathlib/SU3BalabanSmallFieldBridgeDischarge.lean`):**
  - SHA-256: `92904cac65885f8db66501e96388f6d71c1f681dd48e0d49a0e0671230cacc36` (`1,867` lines)
  - Spark `lake build SU3BalabanSmallFieldBridgeDischarge`: `Build completed successfully (8698 jobs). BUILD_RC=0` (`47s` module / `1:01.21` wall, `5.54 GiB` peak RSS, `0` swaps), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`20/20` = `14` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanSmallFieldBridgeDischargeCompanion.lean`):**
  - SHA-256: `4c799997826a989a47a7fa2738787380eef533224162c873a335c053aec9fc99` (`130` lines)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`0.50s`, `465.9 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `273ba22355dae1d16709c6798f8698e73fb829e3547241ae66a9c27bf30a8fe2`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `14/16 []`, `2/16 [propext]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `36` `#print axioms` declarations (`22` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_d2_d3_d5_break_4d_conformal_invariance`, `neg_ctrl_02_su3Exp_fails_injectivity_at_conjugate_locus`, `neg_ctrl_03_naive_global_minimax_eta_grows_with_M4`, `neg_ctrl_04_suboptimal_cM_strictly_inflates_eta`, `neg_ctrl_05_noncommuting_bch_breaks_exact_abelian_additivity`, `neg_ctrl_06_canyon_open_at_beta_6_for_sf_bridge` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_small_field_bridge_discharge.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `da8a8c64d81349b08f6da29461fd1c40d2a06f539528f9f121985c452ca7e51c` (`566` lines)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_small_field_bridge_discharge_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `643655a9e86863ba0fb6d18ccefb04bc4abf8a55aed9c7e30bc4292c755a0c38` (`328` lines)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_small_field_bridge_discharge.omp` (`672` bytes): SHA-256 `663f71ecd5126625a7c2b7815c0bb83cb8b19da51061bd8923866c75947e3019`
  - `omh08_x0`: `0xde991e294acea600`
  - `root_digest`: `0xaae03dafeb0d5b00`
  - Witness stdout SHA-256 (3-node identical): `23e464d76900ddf1b04845dd296e53973ea64b465d701f7fdf20908b476568fe`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_small_field_bridge_discharge.tex` (`69` lines): SHA-256 `a73bc71e63913f57867beecc7df6e5a8d4654e68f52581e2e3445a03de474369`
  - `paper/yang_mills_su3_balaban_small_field_bridge_discharge.zenodo.json` (`24` lines): SHA-256 `437359f776e66cb6544803dff8eec17b55ce9bc816229e3ad3c28b9456e9d602` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_small_field_bridge_discharge.cff` (`13` lines): SHA-256 `95c4566457a2f2301d4ee31dfd547c9a97292f5cb56472219cfce83135b830a3`
  - `paper/yang_mills_su3_balaban_small_field_bridge_discharge.pdf` (`98,485` bytes): SHA-256 `a1ba963805bc285f9511fa773f27734cb9b7ada6a90a92624e3e9d3acc4267e7`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #457 (Lemma #17 Soft-Blocked 4D `SU(3)` Measure & `7`-Species Radon–Nikodym Bridge, `continues`): https://zenodo.org/records/24899391
- Paper #452 (Lemma #16 Sub-100 All-M UV Collapse): https://zenodo.org/records/24898587
- Paper #456 (Module #41 Operator-Gap, Knabe & Lieb–Robinson/Hastings–Koma Bridge): https://zenodo.org/records/24898856
- Paper #458 (Wave 28 2-Step Recursive `kappa_B` Balaban RG): https://zenodo.org/records/24899462
- Paper #459 (Paper H Live 48-SM GB10 `v6` 3-Step Strict-HYP Balaban RG & Ozaki-3 `B_{2x2x2}` DS): https://zenodo.org/records/24899566
- Paper #442 (Module #39 True-Joint `0.4670` Mathlib Block-DS): https://zenodo.org/records/24893764
- Paper #447 (Pure-Wilson `0.8345` OS-RP Cluster World Record): https://zenodo.org/records/24896372
- Paper #399 (Lemma #6 8-Path Averaged Block-Spin & Soft Gaussian Kernel): https://zenodo.org/records/24884703

## 4. Honest Mathematical Scope & Open Boundaries
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`su3Exp`, `su3LieAlgebra`, `balabanAvgMat`, `softBlockedWilsonLaw`, `sevenSpeciesWilsonLaw`, `SmallFieldClusterBridge`), ALL finite lattice sizes `M : ℕ+`, ALL `beta >= 0`, and ALL `kappa_B >= 0`. Proves exact `SU(3)` exponential Taylor bounds (`O(r^1..r^4)` and `||su3SkewPart(e^X) - X||_F <= (1/6)||X||_F^3`); Duhamel FTC bi-Lipschitz sandwich `(1 - R)||X - Y||_F <= ||e^X - e^Y||_F <= ||X - Y||_F` and unconditional injectivity of `su3Exp` on `||X||_F < 1`; BCH Lie-algebra plaquette remainder `<= (4/3) r^3 + (811/72) r^4` (commuting `O(r^4)`); `8`-path `balabanAvgMat` soft-kernel quadratic remainder `<= 4 r^3 + r^4`; exact 4D conformal `16 * (1/4)^2 = 1` classical background scale invariance and `(17/2304)||F_c||_F^4` nonlinear Wilson match; `49`-link per-block Haar-Jacobian log-ratio `-(441/1024) r^4`; unconditional Hybrid SF+LF Expectation Bridge requiring `|Delta_nl| <= eta_SF` only on `S_SF` plus explicit LF mass `<= 2 B_obs (1 + exp(2 eta_SF)) P_LF`; continuous coarse `SU(3)` gauge-invariant `7`-species coarse-plaquette polymers inside Lemma #16's FP ball; minimax geometric-mean optimality `c_M = sqrt(r_min * r_max)`; 100% zero-hypothesis unconditional discharge of `SmallFieldClusterBridge` and Lemma #17's expectation bridge; exact `M = 1` single-block zero-remainder absorption (`sevenSpeciesPolyWeight 1 wSF 0 V = 1 + wSF V 0`, `eta_SF = 0`); localized sub-`100` Hybrid SF+LF bridge wired directly to Lemma #17's Fubini-Peierls (`<= 6 M^4 * (938/10^9)`); and Grand Master Discharge Theorem.
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; `neg_ctrl_03_naive_global_minimax_eta_grows_with_M4` explicitly proves that naive global minimax `eta = O(M^4)` grows with volume `M^4`, so volume-uniform `M >= 2` coupled-integral Mayer cluster re-expansion on `Omega_SF^{coarse}` remains explicitly OPEN. The remaining intermediate crossover canyon `(0.4670/0.8345, 93)` and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
