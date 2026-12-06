# Audit Receipt — Foundational Balaban Lemma #17 (`yang_mills_su3_balaban_blocked_measure_link`)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Lean 4 Mathlib & Zero-Mathlib Dual-Node Verification; Zero C, Zero Python, Zero Wolfram)
- **Upstream `yang` Commit:** `3ac7b44e3ac83a9b2a936979472ec5cc2b2f2182` (4-way `HEAD == spark/main == origin/main == github/main`; `INTERPLANE_HTTP=200`, `GITHUB_HTTP=200`; Module #42; cumulative suite `42` modules, `136,751` lines, `817/817` `#print axioms`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Standard Core Axioms Only)
- **Mathlib Lean 4.32.0 Module #42 (`proofs/yang_su3_mathlib/SU3BalabanBlockedMeasureLink.lean`):**
  - SHA-256: `dbb6eb1725bc386c66a887fcc5c900e50a88ab00a84a1cce20a8cdf38daf286b` (`2,037` lines)
  - Spark `lake build SU3BalabanBlockedMeasureLink`: `Build completed successfully (8697 jobs). BUILD_RC=0` (`22s` module / `32.36s` wall, `6.81 GiB` peak RSS, `0` swaps), `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0` (local 8 GB MacBook Mathlib rebuild `NOT_RUN` per `1.5 GiB` MacBook RAM safety guard)
  - `#print axioms` (`18/18` = `12` positive + `6` `neg_ctrl_01..06`): strictly `axioms: [propext, Classical.choice, Quot.sound]`
- **Zero-Mathlib Dual-Node Companion (`proofs/SU3BalabanBlockedMeasureLinkCompanion.lean`):**
  - SHA-256: `768079cdeae1576e441540b7ac8ec50ff477af90ece83c7078b26c5837760c19` (`198` lines)
  - Verified byte-identically on BOTH MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`) AND Spark Lean `4.36.0` (`0.57s`, `490.2 MiB` peak RSS `<= 1.5 GiB`, `0` swaps; axiom output SHA-256 `aae25c4c1fce513876e7d6d90ebee7b7008019ef549ba6ea4c38a2013e963963`)
  - `#print axioms` (`16/16` = `8` positive + `8` `neg_ctrl_01..08`, ZERO `Classical.choice`: `9/16 []`, `6/16 [propext]`, `1/16 [propext, Quot.sound]`, `sorry_count: 0`, `native_decide_count: 0`)
- **Combined Formal Counts:** `34` `#print axioms` declarations (`20` positive + `14` negative controls).
- broken_model_controls: 14 (`neg_ctrl_01_unnormalized_kernel_loses_probability_mass`, `neg_ctrl_02_untransported_kernel_breaks_coarse_gauge`, `neg_ctrl_03_negative_kappa_reverses_block_spin_weighting`, `neg_ctrl_04_nonzero_delta_nl_shifts_expectation`, `neg_ctrl_05_dropping_lf_tail_loses_probability_mass`, `neg_ctrl_06_canyon_open_at_beta_6_for_measure_link` in Mathlib + `neg_ctrl_01..08` in companion, all refuted in Lean 4 kernel).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_blocked_measure_link.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `4605426e3cd17b53839e81e8a6edddd86c860dc730d4c82649fba03a8e496cb4` (`551` lines)
- `omega-inspector scan --strict src/omsci_yang_mills_su3_balaban_blocked_measure_link_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`, `reg_warn=0`, `spill_regs=0`, `param_over6=0`), SHA-256 `f1516ec8b6748a5b7d8b4129cee9321c88d3192e1808b1c52620a7abbee21a69` (`328` lines)
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/yang_mills_su3_balaban_blocked_measure_link.omp` (`672` bytes): SHA-256 `29ef70ae236b81bc0606a72b77b817d6cf5e72760f177d6aeeeff8a79e920397`
  - `omh08_x0`: `0x1380a20c43b628ba`
  - `root_digest`: `0xadbf87d0bbc11c14`
  - Witness stdout SHA-256 (3-node identical): `f659b42d5e55c88d7753c4d2882e740a4692c209c6397af300657d9502cd3d62`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit publisher tamper (`byte 192 ^= 1`) `rc=61`, `0` bytes emitted on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/yang_mills_su3_balaban_blocked_measure_link.tex` (`68` lines): SHA-256 `071075b3348a4a892ac6e6311e1282fbcb17a2f967363e6bd74a1b3f21928fdf`
  - `paper/yang_mills_su3_balaban_blocked_measure_link.zenodo.json` (`24` lines): SHA-256 `76922ea89d18b6e0a1cd533475b57ec1219d4b599c1e12b7e3b20a2248a005bf` (`JQ_EMPTY=PASS`)
  - `paper/yang_mills_su3_balaban_blocked_measure_link.cff` (`13` lines): SHA-256 `06f3a112ef6b853dcf23b6acaa6a8992884ec7b5bf37dd8c6afd440971101c63`
  - `paper/yang_mills_su3_balaban_blocked_measure_link.pdf` (`96,126` bytes): SHA-256 `249ca715475e8589cec6d86534fd22b74d160d1103de3b79314688465e605162`, Spark `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #452 (Lemma #16 Sub-100 All-M UV Collapse, `continues`): https://zenodo.org/records/24898587
- Paper #456 (Module #41 Operator-Gap, Knabe & Lieb–Robinson/Hastings–Koma Bridge): https://zenodo.org/records/24898856
- Paper #453 (Wave 27 3-Step Scale-`kappa_B` Balaban RG): https://zenodo.org/records/24898711
- Paper #442 (Module #39 True-Joint `0.4670` Mathlib Block-DS): https://zenodo.org/records/24893764
- Paper #447 (Pure-Wilson `0.8345` OS-RP Cluster World Record): https://zenodo.org/records/24896372
- Paper #435 (Lemma #15 Sub-250 UV Collapse): https://zenodo.org/records/24891986
- Paper #399 (Lemma #6 8-Path Averaged Block-Spin & Soft Gaussian Kernel): https://zenodo.org/records/24884703
- Paper #393 (Lemma #3 Multi-Step `k`-Step Blocking & Banach Polymer Induction): https://zenodo.org/records/24882974

## 4. Honest Mathematical Scope & Open Boundaries
- **Verified Scope:** Fixed lattice spacing `a > 0`, 4D `SU(3)` Wilson lattice gauge theory (`PublicWilson.wilsonLaw su3GaugeGroup`, `balabanKernel`, `blockAxialFix`, `SU3BalabanSub100UVCollapse`), ALL finite lattice sizes `M : ℕ+`, ALL step counts `k : ℕ`, and ALL blocking stiffnesses `kappa_B >= 0`. Proves joint continuity and uniform two-sided exponential bounds `exp(-48 kappa_B M^4) <= K_B(U, V) <= exp(+48 kappa_B M^4)`; unit coarse-Haar marginal, `IsProbabilityMeasure`, exact Fubini-adjoint expectation, all-`M` coarse `SU(3)` gauge invariance, `blockAxialFix` reduction, `k`-step semigroup law, Markov `L^1`/TV contractivity, and exact additive `k`-step TV telescoping; exact pointwise SF / `6 M^4`-species oriented LF inclusion–exclusion decomposition inside `softBlockedDensity`, separate coarse `SU(3)` gauge invariance of SF and LF, and unconditional Fubini-Peierls suppression `<= (938/10^9)^|S|` and coarse `L^1` LF mass `<= 6 M^4 * (938/10^9)` across all `M : ℕ+`, `kappa_B >= 0` at `beta >= 93` (`delta = 5/4`) and `beta >= 120` (`delta = 1`); exact everywhere-strictly-positive Radon–Nikodym `withDensity` factorization against coarse `wilsonLaw M (su3TwoLoopNextBeta beta)`; first-principles IVT proof via Lemma #16's `su3_seven_species_fp_nonvanishing` that `sevenSpeciesPolyWeight V > 0` strictly everywhere (making `sevenSpeciesWilsonLaw` a bona fide probability measure); and certified `B_obs (exp(2 eta) - 1)` expectation deviation bounds whenever the explicit `SmallFieldClusterBridge` log-remainder bound `|Delta_nl(V)| <= eta` holds.
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; the pointwise nonlinear-Wilson-to-Gaussian small-field Radon–Nikodym log-remainder bound `|Delta_nl(V)| <= eta` is explicitly isolated as the `SmallFieldClusterBridge` hypothesis (NOT proved unconditionally in this module). The remaining intermediate crossover canyon `(0.4670/0.8345, 93)` and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
