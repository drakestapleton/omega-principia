---
audit_metadata:
  stem: topology_euler_homology
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/TopologyEulerHomologyLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 81
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: TopologyEulerHomologyLaw.neg_ctrl_01_platonic_4_4_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_02_platonic_3_6_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_03_platonic_6_3_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_04_platonic_5_4_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_05_all_hexagon_fullerene_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_06_fullerene_11_pentagons_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_07_fullerene_13_pentagons_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_08_c60_wrong_vertices_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_09_s2_flipped_sign_breaks_d1_d2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_10_s3_flipped_sign_breaks_d2_d3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_11_rp2_no_orienting_2cycle
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_12_klein_no_orienting_2cycle
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_13_rp2_torsion_not_boundary
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_14_klein_torsion_not_boundary
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_15_s2_cannot_have_genus_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_16_torus_no_positive_defect
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_17_punctured_s2_no_2cycle
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: TopologyEulerHomologyLaw.neg_ctrl_18_s2_wrong_betti_violates_euler_poincare
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `topology_euler_homology` (Paper #535)

- **Title:** Exact Algebraic and Geometric Topology: Universal Chain-Complex Euler-Poincare, Smith Normal Form Torsion, Platonic Solids, Discrete Gauss-Bonnet, Fullerene C60, and 81-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** The smooth 4D Poincare conjecture and the general classification of smooth 4-manifolds remain **OPEN** problems in mathematics and are **strictly outside** this finite simplicial-complex homology, discrete Gauss-Bonnet, and polyhedral classification scope. All finite chain-complex Euler-Poincare laws, Platonic solid classification, polygonal and triangulated Descartes/Gauss-Bonnet laws, Fullerene `F5=12` (`F5=6*chi`) theorems, exact SNF torsion certificates, and 10-complex boundary/homology verifications are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_topology_euler_homology.om` | `CLEAN` | `0` | `121` | `11` | `0` | `0` | `0` | `0` | `PASS` (`51592` B) | `02938ebab45d7bb356b2db7cc911e0385fad003601f3ee2b51d0ee703715585a` |
| `src/omsci_topology_euler_homology_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`29448` B) | `e65b675fdb66bedc0af8120bcf9faa2ca178ebca4f6997db5dd98f7eee079cd8` |
| `experiments/topology_euler_homology/topology_homology_cert.om` | `CLEAN` | `0` | `81` | `11` | `0` | `0` | `0` | `0` | `PASS` (`40964` B) | `db21c50de42bac1399a0eba724f6227d74d3bda8bed4f8fd55c57a6e6fede903` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/topology_euler_homology.omp` (`672` bytes, SHA-256 `8066d23c5334e111bf3629d9f82103dcf3d196234a5c30db309eb98da8fee5dc`)
- **`omh08_x0`:** `0x5ee638b62b7740af`
- **`root_digest`:** `0x2f4256ac9cc0d254`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x5ee638b62b7740af` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_topology_euler_homology.om`:**
  - 10 canonical simplicial complexes (`d_{k-1} * d_k = 0`, exact `F_2` RREF Betti, exact integer SNF Betti + torsion with `max|SNF| <= 2`, Euler-Poincare over `Z` and `F_2`, discrete Gauss-Bonnet `gb6 = 6*chi` on all 7 closed triangulated surfaces):
    - `S2_tetrahedron` (`V=4, E=6, F=4, chi=2, Z=(1,0,1,0), F2=(1,0,1,0), gb6=12`)
    - `S2_octahedron` (`V=6, E=12, F=8, chi=2, Z=(1,0,1,0), F2=(1,0,1,0), gb6=12`)
    - `S2_icosahedron` (`V=12, E=30, F=20, chi=2, Z=(1,0,1,0), F2=(1,0,1,0), gb6=12`)
    - `T2_torus_7v` (`V=7, E=21, F=14, chi=0, Z=(1,2,1,0), F2=(1,2,1,0), gb6=0`)
    - `RP2_proj_6v` (`V=6, E=15, F=10, chi=1, Z=(1,0,0,0), tor1=2 (Z/2Z), F2=(1,1,1,0), gb6=6`)
    - `Klein_8v_min` (`V=8, E=24, F=16, chi=0, Z=(1,1,0,0), tor1=2 (Z/2Z), F2=(1,2,1,0), gb6=0`)
    - `Sigma2_10v_min` (`V=10, E=36, F=24, chi=-2, Z=(1,4,1,0), F2=(1,4,1,0), gb6=-12`)
    - `S3_3sphere_5v` (`V=5, E=10, F=10, T=5, chi=0, Z=(1,0,0,1), F2=(1,0,0,1), d1*d2=0, d2*d3=0`)
    - `Mobius_strip_6v` (`V=6, E=12, F=6, chi=0, Z=(1,1,0,0), F2=(1,1,0,0)`)
    - `Dunce_hat_9v` (`V=9, E=27, F=19, chi=1, Z=(1,0,0,0), F2=(1,0,0,0), min_edeg=2` non-collapsible)
  - All 5 Platonic solids (`(3,3), (4,3), (3,4), (5,3), (3,5)`, exact Descartes angular defect `def60=240 = 4*pi`, exhaustive Schlafli count `= 5`) and Fullerene `C60` (`F5=12, F6=20, V=60, E=90, F=32, def60=240`).
  - `16/16` runtime negative controls PASS (`nc_mask = 65535`).
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/topology_euler_homology/verify_topology_exact.py` (SHA-256 `6cd4ecdf094e1f6e9aa350718d7a827bf485c6fedb9e20e81b30058a2b9be734`): `PYTHON_ORACLE_PARITY_PASS complexes=10/10 neg_controls=16/16 exact_match=100%`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/TopologyEulerHomologyLaw.lean` (SHA-256 `c0c2c88bbc3153215ef6eb6b7a84c0c0637dbea54b6c95b62084284add8bc015`)
- **Command:** `lean -DwarningAsError=true proofs/TopologyEulerHomologyLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `81/81` verified theorems (`63` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`81/81` theorems, standard core axioms only: `15` completely axiom-free `[]`, `38` `[propext, Quot.sound]`, `28` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/topology_euler_homology.omp` | `672` B, `verify-capsule rc=0` | `8066d23c5334e111bf3629d9f82103dcf3d196234a5c30db309eb98da8fee5dc` |
| `paper/topology_euler_homology.tex` | `PLURAL_PRONOUN_COUNT=0` | `4a1cc0c2003d6dd6a906d5b32e5684ef3a5de4961da5883f6ece1c023c6e9e75` |
| `paper/topology_euler_homology.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `886f50daeb0c1f261e5bb195134463dd190e1181125954f535948ac91282d0d0` |
| `paper/topology_euler_homology.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `66e6ee989a27a7380dc2924d614af1e82be078997aeef5fc3ed2d1d8c6070377` |
| `paper/topology_euler_homology.cff` | `PLURAL_PRONOUN_COUNT=0` | `81299b1268630d88300cc0fd2ee386a509be05d8a23d49b13a124350835947ee` |
