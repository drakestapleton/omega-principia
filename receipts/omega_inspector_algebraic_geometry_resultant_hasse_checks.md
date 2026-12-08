---
audit_metadata:
  stem: algebraic_geometry_resultant_hasse
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/AlgebraicGeometryResultantHasseLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 118
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_coprime_res_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_common_root_not_coprime
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_bezout_tamper
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_cusp_singular
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_node_singular
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_wrong_disc_sign
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_pappus_perturbed_lineA
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_pappus_perturbed_lineB
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_desargues_non_perspective
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_pascal_off_conic_v6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_pascal_off_conic_v3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_hasse_violated_p5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_hasse_violated_p17
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_supersingular_fails_E1_p5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_supersingular_fails_E1_p13
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_supersingular_fails_E2_p7
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_supersingular_fails_E2_p13
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: AlgebraicGeometryResultantHasseLaw.neg_ctrl_off_curve_point_F17
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `algebraic_geometry_resultant_hasse` (Paper #548)

- **Title:** Exact Zero-Float Algebraic and Projective Geometry: Sylvester Resultants, Universal Pappus, Desargues, and Pascal Theorems, Supersingular Elliptic Curves, Hasse-Weil Bounds, and 118-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Hasse's general endomorphism-ring proof of `|N_p - (p+1)| <= 2*sqrt(p)` for arbitrary non-supersingular curves over arbitrary primes (verified here across `150` concrete good-reduction curve-prime pairs: `19` on `E1`, `19` on `E2`, and `112` across `12` general curves, plus `8` bad-reduction detections), the general Deligne Weil Conjectures for higher-genus varieties, and the Clay Birch and Swinnerton-Dyer Conjecture remain **strictly outside** this exact algebraic scope. All universal resultant/Bezout identities, universal ring-valid Pappus/Desargues/Pascal theorems, Fermat's Little Theorem, universal supersingular theorems for all primes `p = 3 (mod 4)` (`y^2 = x^3 + Ax`) and `p = 2 (mod 3)` (`y^2 = x^3 + B`), universal Weierstrass chord-tangent closure/commutativity, concrete curve-prime counts, and `42,392` exhaustive associativity triples are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_algebraic_geometry_resultant_hasse.om` | `CLEAN` | `0` | `144` | `11` | `0` | `0` | `0` | `0` | `PASS` (`58976` B) | `08d51ddc0fa12e0d157025611bd1ec2159fe1ae75635ad7c5ed3ad8c287feec7` |
| `src/omsci_algebraic_geometry_resultant_hasse_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`29864` B) | `33d713f44be98db0b0d8d6c7ea36ab4bd96b63ef3aefca8b883b4e34a61eb64d` |
| `experiments/algebraic_geometry_resultant_hasse/alg_geom_hasse_cert.om` | `CLEAN` | `0` | `103` | `11` | `0` | `0` | `0` | `0` | `PASS` (`44204` B) | `ba500785ea2e8442dc86d02e558306e3185989fa74bf90b291ad7a772f70810a` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/algebraic_geometry_resultant_hasse.omp` (`672` bytes, SHA-256 `8d2cc076d354eef0278cf094498a7a789487d3f7cd1432d144d4d0280646c03a`)
- **`omh08_x0`:** `0xb818a1c71a9fa5bf`
- **`root_digest`:** `0x86f3b1a17a06ceff`
- **`CERT_HASH_MOD`:** `100585058`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xb818a1c71a9fa5bf` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `ZENO` and `TEX1`.
- **Runtime suites verified inside `src/omsci_algebraic_geometry_resultant_hasse.om`:**
  - **Pillar 1 (Resultants & Discriminants):** `18/18` Bareiss fraction-free Sylvester resultants across degrees `(2,2)`, `(3,2)`, `(3,3)`, `(4,2)` with exact Cramer Bezout cofactors certifying `u*f + v*g = Res(f,g)`, plus `14/14` Weierstrass cubic discriminants `Res(x^3+px+q, 3x^2+p) = 4p^3 + 27q^2` (`12` smooth curves + cuspidal `(0,0)` and nodal `(-3,2)` singular controls).
  - **Pillar 2 (Projective Geometry in `P^2(Q)`):** `10/10` Pappus hexagons (3 line families including ideal points at `z=0`), `8/8` Desargues perspective triangle pairs (2 bases), and `8/8` Pascal inscribed Pythagorean hexagons on `x^2+y^2=z^2` (convex and star permutations), all non-degenerate with exact `det3 = 0`.
  - **Pillar 3 (Hasse-Weil, Supersingular/CM & Elliptic Group Law):**
    - `E1: y^2 = x^3 + x` (`j=1728`) across all `19` primes in `[5, 73]`: `10` supersingular (`p = 3 mod 4 => N_p = p+1`) and `9` Gauss-CM (`(a_p/2)^2 + b^2 = p`), all satisfying `a_p^2 <= 4p`.
    - `E2: y^2 = x^3 + 1` (`j=0`) across all `19` primes in `[5, 73]`: `10` supersingular (`p = 2 mod 3 => N_p = p+1`) and `9` Eisenstein-CM (`a_p^2 + 3*b^2 = 4p`), all satisfying `a_p^2 <= 4p`.
    - `12` general Weierstrass curves (including Cremona `11a1`, `37a1`, `389a1`, `secp7`, and 8 non-CM curves) x `10` primes in `[5, 37]`: `112` good-reduction Hasse-Weil checks PASS + `8` bad-reduction primes cleanly detected.
    - Exhaustive chord-tangent group law on `4` curves over `F_17` and `F_23` (`E(2,3)/F_17` `N=22`, `E(1,0)/F_17` `N=16`, `E(2,3)/F_23` `N=24`, `E(0,7)/F_23` `N=24`): closure, commutativity, `42,392` exhaustive associativity triples (`22^3 + 16^3 + 24^3 + 24^3`), and Lagrange `N*P = O` PASS.
  - **Pillar 4 (Controls & Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/algebraic_geometry_resultant_hasse/verify_alg_geom_exact.py` (SHA-256 `b9f1a99e79c78c4e9d92e458e6f7c643daaf1f3ed91792f3e8f46022f7f48df1`): `PYTHON_EXACT_ORACLE_VERDICT=PASS`, `BIT_EXACT_OM2_PARITY=PASS hash=100585058 assoc_triples=42392 general_good=112 neg_ctrl=16/16`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/AlgebraicGeometryResultantHasseLaw.lean` (SHA-256 `35e313eb8e3e8d84e2184aa3a1299f87160b3f653db66f9eb5a7982825918b95`)
- **Command:** `lean -DwarningAsError=true proofs/AlgebraicGeometryResultantHasseLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `118/118` verified theorems (`100` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`, `0` recursive `unfold`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`118/118` theorems, standard core axioms only: `38` completely axiom-free `[]`, `3` `[propext]`, `14` `[propext, Quot.sound]`, `63` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/algebraic_geometry_resultant_hasse.omp` | `672` B, `verify-capsule rc=0` | `8d2cc076d354eef0278cf094498a7a789487d3f7cd1432d144d4d0280646c03a` |
| `paper/algebraic_geometry_resultant_hasse.tex` | `PLURAL_PRONOUN_COUNT=0` | `9f71772ff7af58f54c82213c0e932fb6fb06730fdf2779f6e20f4bf746f06867` |
| `paper/algebraic_geometry_resultant_hasse.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `26806a4ee60a90fe5abc1893c8cf4d6624c21ba1500dcb2ca1d4b42f4bde98e9` |
| `paper/algebraic_geometry_resultant_hasse.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `d3426b4bcb46f68eeefb3de8a2312d0b6cc5858778b5901ba1a73147ada556aa` |
| `paper/algebraic_geometry_resultant_hasse.cff` | `PLURAL_PRONOUN_COUNT=0` | `7fbf81a182562c2aa137eb6dac63ab00d457397ab63b1b3c222c7202dad9b8b3` |
