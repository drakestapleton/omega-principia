# Audit Receipt — 4D SU(3) Balaban UV Floor Collapse Wave 1 (`su3_balaban_bipartite_kp_haar_uv_collapse`, Paper #487)

- **Date:** 2026-12-06
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Compute Scope:** `CPU_ONLY` (`Accelerator: NOT_RUN`; Pure Seeded OM-2 + Dual-Node Lean 4 Zero-`Classical.choice` Verification + DGX Spark 20-Core Grace CPU + Omega NG 128-Bit NEON `Vd.2D`; Zero C, Zero GCC, Zero Python, Zero Wolfram)
- **Upstream `yang` Baseline:** `d4b386228a3687ed2d48743ad2a7c724baeea683` (Modules `#50-#52`, Foundational Balaban Lemmas `#25-#27`)

## 1. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Zero `Classical.choice`)
- **Standalone Dual-Node Proof (`proofs/SU3BalabanBipartiteKPHaarUVCollapseLaw.lean`):**
  - SHA-256: `71ab1fd5ec1e7b4ca105cfe1a0c400d8284e6816d1aab46c27e86b846c36fcf2` (`357` lines, `19,700` bytes)
  - Verified byte-identically on BOTH DGX Spark Lean `4.36.0` (`1.34s`, `367.1 MiB` peak RSS `<= 1.5 GiB`, `0` swaps) AND MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`): `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0`
  - Byte-identical `#print axioms` output SHA-256 (Spark == MacBook): `f4e00ec7a89b884fb4e9dbf271e2078ec9be7e423a493b90c035004a4354ec91`
  - `#print axioms` (`20/20` = `10` positive + `10` `neg_ctrl_01..10`): **`17/20 []`**, `2/20 [propext]`, `1/20 [propext, Quot.sound]` (strictly standard core axioms: `axioms: [propext, Quot.sound]`, ZERO `Classical.choice`)
- broken_model_controls: 10 (`neg_ctrl_01_old_euler_504sq_fails_2370_and_58`, `neg_ctrl_02_drop_72_corners_falsely_admits_beta28`, `neg_ctrl_03_supercritical_beta6_beta10_fail_bipartite_kp`, `neg_ctrl_04_missing_cosh_parity_fails_58_93_500`, `neg_ctrl_05_old_axial_4e_fails_92_and_15`, `neg_ctrl_06_old_d8star_31000_fails_beta70`, `neg_ctrl_07_drop_haar_damping_inflates_sf_at_48`, `neg_ctrl_08_lw_perturbed_coeff3_breaks_null_identity`, `neg_ctrl_09_honest_beta6_canyon_strictly_open`, `neg_ctrl_10_fixed_lf_beta12_not_unconditional_joint_floor`, all refuted in Lean 4 kernel and paired with `9/9` executed pure-`OM-2` controls).

## 2. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-Byte `OMSC01` Capsule Parity
- **All `6/6` Pure-`OM-2` Source Files Pass `omega-inspector scan --strict --json` (`rc=0 CLEAN`, `reg_over=0, spill_regs=0, param_over6=0, unbounded_while=0, call_cycles=0`):**
  - `src/omsci_su3_balaban_bipartite_kp_haar_uv_collapse.om`: `rc=0 CLEAN` (`functions=28`, `max_regs=10`), SHA-256 `95cd3e64e18b6e6246680ec5f89d9b083a2ac876655420e3107c11afc3d26ed7`
  - `src/omsci_su3_balaban_bipartite_kp_haar_uv_collapse_publish.om`: `rc=0 CLEAN` (`functions=16`, `max_regs=9`), SHA-256 `429b0d96b12e6682e65327edab5935e01a8f06fd8b3491e2f0e6a9a3169f3487`
  - `src/su3_uv_floor_bipartite_kp.om`: `rc=0 CLEAN` (`max_regs=14`), SHA-256 `921609077e02...` → MacBook == Spark bit-exact `.out` SHA-256 `6cf18c815227308816923399079b1df28de1373a4e3c495fe39d3d4c39c247e9`
  - `src/su3_uv_floor_sub93_certs.om`: `rc=0 CLEAN` (`max_regs=15`), SHA-256 `54691288336f...` → MacBook == Spark bit-exact `.out` SHA-256 `e2b3daa3ee2c4c5b3547ddccc10037fede4f890e8ea93abf813f5eec6268a504`
  - `src/su3_uv_floor_grace20_torus.om`: `rc=0 CLEAN` (`max_regs=12`), Spark 20-core Grace `W1_vs_W20_diff=0`, `4.97x` speedup, 3x static ELF `99d0bb56108f0729541845158965e2d722ee66f2b222ce5e25199d39eaad1fd7`
  - `src/su3_uv_floor_emit_ng_ir.om`: `rc=0 CLEAN` (`max_regs=11`), Spark `@ng a64` 128-bit NEON `Vd.2D` static ELF `f9b0437544bebdb7608128539a5107ef8b2fcd51087ca38236fcb651f97b8b6f`, `15` NEON insns, `230.4M` exact ops, `parity_diff=0`
- **3-Node Bit-Exact `.omp` Capsule (`MacBook a64macos == DGX Spark aarch64 == Raspberry Pi 5 hub aarch64`):**
  - `paper/su3_balaban_bipartite_kp_haar_uv_collapse.omp` (`672` bytes): SHA-256 `6cb33b30816d564f434aa07bd152480e9b7f869196fb522bf276728fe0eb2686`
  - `omh08_x0`: `0x74272e05e8282c87`
  - `root_digest`: `0x24dc6e6ec58630b9`
  - Witness stdout SHA-256 (3-node identical): `b6c9ad2207e60a2ac93e33dce01c4e6c1805392fe69da0c645e372a21d9346f3`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; `6/6` internal tamper guards (`rc=61..66`); external 1-bit tamper (`byte 192 ^= 1`) `rc=61 FAIL`, publisher emits `0` bytes on BOTH MacBook and Spark.
- **2-Node Bit-Exact Fail-Closed Publisher (`MacBook == Spark`) & PDF Gate:**
  - `paper/su3_balaban_bipartite_kp_haar_uv_collapse.tex` (`50` lines, `11,261` bytes): SHA-256 `57693d59776e07bdffaa75cc8b9b0dae4f554b70a66c99401edd4b4751ea715d`
  - `paper/su3_balaban_bipartite_kp_haar_uv_collapse.zenodo.json` (`22` lines, `3,683` bytes): SHA-256 `e5fcae21770141126df2cb933ee9711932cdf4bd21032b9c92a31833f6b5b066` (`JQ_EMPTY=PASS`)
  - `paper/su3_balaban_bipartite_kp_haar_uv_collapse.cff` (`13` lines, `599` bytes): SHA-256 `924bbea45b6c080c46351b265b55537d5e4bd559d08ae1ee0e83dac171082b99`
  - `paper/su3_balaban_bipartite_kp_haar_uv_collapse.pdf` (`82801` bytes): SHA-256 `0cc510258876dc7f6433df08bbcf67f1e0e09f27ead706219a569c83a19ffe08`, `tectonic rc=0`, `OVERFULL_HBOX=0`, `PLURAL_HITS=0`.

## 3. Cross-Cited Preprints (Canonical Live Zenodo URLs, Verified `HTTP 200`)
- Paper #486 (Lemma #26 Haar-Jacobian Counterterm, 4-Link BCH Quartic & 4-Channel Cluster Bridge, `continues`): https://zenodo.org/records/24910628
- Paper #485 (Lemma #25 Finite-Volume 4D Torus Saddle-Point Gaussian Determinant Factorization & `D_bdry <= 504` Boundary Mayer): https://zenodo.org/records/24910188
- Paper #484 (Wave 35 First Live All-4-Level Simultaneous Nonlocal-FFT Quartic Mayer Crossing): https://zenodo.org/records/24910151
- Paper #483 (Lemma #24 Unconditional 4D Osterwalder–Seiler Indicator Chessboard & Chromatic Peierls): https://zenodo.org/records/24909603
- Paper #481 (Uniform 4-Link `SU(3)` Plaquette Gap v2 `[0, 1.0350]`): https://zenodo.org/records/24909412
- Paper #479 (Lemma #23 Volume-Uniform Polymer-Localized SF+LF Cluster Expansion): https://zenodo.org/records/24908870

## 4. Honest Mathematical Scope & Open Boundaries
- **Verified Scope:** Fixed lattice spacing `a > 0`; exact outward-rounded rational certificates (`SCALE = 10^12`) and dual-node zero-`Classical.choice` Lean 4 verification for: (1) Target A `Bdry+NG` full inter-block `D_bdry = 504` (`72 M^4 = 48 face + 24 corner`, `inc = 168`, `D_face = 312`, `D_corner = 456`) collapsing `β >= 2,400` to `β >= 55` (`θ = 1/2`, `43.6x`), `β >= 43` (`θ = 1`, `55.8x`), `β >= 33` (2-species FP, `72.7x`), plus fixed-`LF` `β >= 58` (`SF` gated separately; `LF` proved at `β >= 70`); (2) Target B2 `exp`-chart `SU(3)` Haar ball (`Vol_F(SU(3)) = 16 sqrt(3) pi^5`, `384 sqrt(3) pi < 2089.515`, `3,444x` sharper/link) collapsing Peierls `93 -> 70` (`δ = 5/4`) and `120 -> 91` (`δ = 1`) at unchanged `BUD_SF = 0.027798` (`69/89` at `p_LF = 1/3000`, shifting `BUD_SF -> 0.0265`); (3) Target B1 fixed-`LF` axial `D = 1` KP algebra (`15/12`, unconditional joint floor gated by `SF`/`LF`); Target B3 Haar-damped `+(1/2)I` SF `M = 1` (`β >= 90`) & finite-`M` `M = 8, 16` 4D torus (`β >= 88`, 20-core Grace `4.97x` speedup, `All-M` block-diagonal did not clear); `512x512` 2D Weyl intervals over `β in [6, 24]`; exact 8-path (`var = 1/8`) and 5-op/6-link Lüscher–Weisz null identity (`0`, perturbed `-224 != 0`).
- **Open Boundaries (NOT Proved):** Fixed `a > 0`; physical `β = 6.0` remains strictly unclosed by UV perturbation theory (`M=1` SF `2.4955`, `M=16` SF `2.6677 >> 0.0278`); lifting the bipartite spanning-arborescence injection into Mathlib `yang`, closing the intermediate crossover canyon `(0.4670/1.0350, 70/88/93)`, and the Clay Millennium continuum limit (`a -> 0`) remain explicitly OPEN.
- **Voice & Provenance:** Solo human author M. Drake Stapleton (`I`/`my`/`me`, `PLURAL_HITS=0`); AI tooling disclosed transparently in provenance section.
