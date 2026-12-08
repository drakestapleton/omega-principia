---
audit_metadata:
  stem: hyperbolic_geometry_gauss_bonnet
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/HyperbolicGeometryGaussBonnetLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 127
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_01_non_unimodular_det_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_02_neg_det_leaves_upper_half_plane
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_03_singular_matrix_collapses_im
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_04_lower_half_plane_leaves_disk
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_05_real_axis_hits_disk_boundary
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_06_not_in_fund_domain_norm
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_07_not_in_fund_domain_strip
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_08_indefinite_qform_not_posdef
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_09_non_unimodular_breaks_qform_disc
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_10_off_hyperboloid_violates_reversed_cs
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_11_lower_sheet_violates_reversed_cs
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_12_euclidean_pythagoras_fails_on_H2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_13_euclidean_pythagoras_fails_on_S2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_14_tiling_6_3_not_hyperbolic
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_15_tiling_5_4_not_spherical
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_16_no_sixth_platonic_solid
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_17_no_hyperbolic_triangle_below_pi_over_42
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_18_non_isometric_stretch_breaks_egregium
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_19_non_lorentz_scale_leaves_hyperboloid
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: HyperbolicGeometryGaussBonnetLaw.neg_ctrl_20_non_orthogonal_scale_leaves_sphere
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `hyperbolic_geometry_gauss_bonnet` (Paper #544)

- **Title:** Exact Zero-Float Non-Euclidean Geometry and Curvature: Tri-Model Hyperbolic Isometries, PSL(2,Z) Modular Reduction, Constant-Curvature Trigonometry, Hurwitz's 84(g-1) Bound, Discrete Theorema Egregium, and 127-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Smooth Riemannian-manifold Gauss-Bonnet integration on general variable-curvature surfaces and the continuous Uniformization Theorem for arbitrary Riemann surfaces remain **strictly outside** this exact zero-float constant-curvature and discrete-polyhedral scope. All tri-model hyperbolic isometry theorems (`H^2 <-> D <-> H^2 c R^{1,2}`), `PSL(2,Z)` fundamental-domain and positive-definite binary quadratic form reductions, constant-curvature hyperbolic and spherical trigonometric laws, `{p,q}` tiling and Schwarz/Coxeter classifications, discrete Theorema Egregium hinge-bending invariants, Platonic Gauss-Bonnet laws, and universal Hurwitz `(2,3,7)` / `84(g-1)` bounds are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_hyperbolic_geometry_gauss_bonnet.om` | `CLEAN` | `0` | `120` | `11` | `0` | `0` | `0` | `0` | `PASS` (`72692` B) | `84df83a339505846f83044864d76195dc26e52e74029ffb7b369fa440886ecb6` |
| `src/omsci_hyperbolic_geometry_gauss_bonnet_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`31536` B) | `8b0dc0efd4b8e8247b34d6bc5a199224b3c2271f10246f53d812b094639d492e` |
| `experiments/hyperbolic_geometry_gauss_bonnet/hyperbolic_geom_cert.om` | `CLEAN` | `0` | `79` | `11` | `0` | `0` | `0` | `0` | `PASS` (`55928` B) | `9b22fc54fc4afeaa6b7bc8c03ceaf11987c01dd43b9ad5a4506c78e9ae38ce49` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/hyperbolic_geometry_gauss_bonnet.omp` (`672` bytes, SHA-256 `a0b9350c4cd99a67178f3be4bba6908b1d2be49779f08da688634e51464d2a78`)
- **`omh08_x0`:** `0x4795a49ecc3cb6ec`
- **`root_digest`:** `0xac3a980e4c830b3c`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x4795a49ecc3cb6ec` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_hyperbolic_geometry_gauss_bonnet.om` (12-limb base-`10^8` signed BigInt):**
  - **Pillar 1 (Poincare `H^2` & Cayley `D`):** `384/384` exact `SL(2,Z)`/`SL(2,Q)` Mobius isometry checks (`32` matrices x `12` pairs, `drift=0`) and `12/12` exact Cayley disk equivalences (`|w|^2 < 1`, `delta_D == delta_H`).
  - **Pillar 2 (`PSL(2,Z)` Modular Domain & Binary Quadratic Forms):** `18/18` deep Farey rational points reduced into `F` (`78` total `S`/`T` steps, `17/17` consecutive pair isometries) and `12/12` positive-definite binary quadratic forms (`a > 0, D = b^2 - 4ac < 0`) reduced to `|b| <= a <= c` with exact `SL(2,Z)` matrix congruence.
  - **Pillar 3 (Hyperboloid `H^2 c R^{1,2}`, Constant-Curvature Trig & Tilings):** `78/78` hyperboloid pairs (Reversed Cauchy-Schwarz `<u,v>_M >= 1` and `SO+(1,2)` boost invariance), `18/18` hyperbolic triangles (`12` right + `6` oblique) and `18/18` spherical `S^2` triangles (`12` right + `6` oblique) obeying exact Laws of Cosines & Pythagoras under live `SO+(1,2)`/`SO(3)` actions, and `16/16` regular `{p,q}` tilings (`5` spherical, `3` Euclidean, `8` hyperbolic).
  - **Pillar 4 (Discrete Theorema Egregium, Platonic Gauss-Bonnet, Coxeter & Hurwitz):** `6/6` extrinsic 3D Pythagorean hinge bends (6 distinct extrinsic distances `22 + 12c/h` with identically invariant intrinsic edge squares, Gram determinants `{36,64,144,81}`, and Gaussian-integer angle product `+9360+0i` certifying exact angle sum `2*pi`), `5/5` Platonic Gauss-Bonnet identities (`4*pi`), `12/12` Coxeter/Schwarz triangles across `K in {+1, 0, -1}`, and exhaustive search over all `166,545` hyperbolic triples `2 <= p <= q <= r <= 100` certifying Hurwitz's unique minimum `1/42` at `(2,3,7)`.
  - **Pillar 5 (Negative Controls & Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`, `RECEIPT_HASH_MOD=221227335`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/hyperbolic_geometry_gauss_bonnet/verify_hyperbolic_exact.py` (SHA-256 `e7a91cbb72fbf834ec27794491eab4503fdc1d1fd4a17e989ed1f4ec088d00a4`): `PYTHON_EXACT_FRACTION_ORACLE=PASS`, `RECEIPT_HASH_MOD=221227335` (`100%` exact parity across all 5 pillars).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/HyperbolicGeometryGaussBonnetLaw.lean` (SHA-256 `a90c8b2352ca9da696f045216db6ed5a1fa96b16059d1675044bbb7105342bf9`)
- **Command:** `lean -DwarningAsError=true proofs/HyperbolicGeometryGaussBonnetLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `127/127` verified theorems (`107` universal/structural/certificate theorems + `20` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`, `0` recursive `def`s.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`127/127` theorems, standard core axioms only: `33` completely axiom-free `[]`, `3` `[propext]`, `7` `[propext, Quot.sound]`, `84` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/hyperbolic_geometry_gauss_bonnet.omp` | `672` B, `verify-capsule rc=0` | `a0b9350c4cd99a67178f3be4bba6908b1d2be49779f08da688634e51464d2a78` |
| `paper/hyperbolic_geometry_gauss_bonnet.tex` | `PLURAL_PRONOUN_COUNT=0` | `a006e99e6d688ee38be0997474144e836abd712733719d26b4def33f51f86762` |
| `paper/hyperbolic_geometry_gauss_bonnet.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `c699ced7c1a3ed191fe87c87c614f916793b84509d59f0e2ba2f3af722cc616e` |
| `paper/hyperbolic_geometry_gauss_bonnet.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `091f62b001a43ea632af8ba27b85c36a73f4d8a8137c5fc764eb12dc093f3dff` |
| `paper/hyperbolic_geometry_gauss_bonnet.cff` | `PLURAL_PRONOUN_COUNT=0` | `bfe12150f347f1d1c92e221bbfbc2c9dbe5d9ec9df83aa66936f1ef564db7045` |
