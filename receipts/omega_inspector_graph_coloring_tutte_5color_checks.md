---
audit_metadata:
  stem: graph_coloring_tutte_5color
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/GraphColoringTutteFiveColorLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 107
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_k5_not_4colorable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_k5_fails_euler_planar
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_k33_fails_bipartite_planar
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_c5_not_2colorable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_petersen_not_2colorable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_petersen_no_4flow
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_grotzsch_not_3colorable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_grotzsch_clamped_3col_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_disconnected_kirchhoff_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_wrong_sign_del_contract_k3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_kempe_connected_swap_fails_free_color
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_ico_branch2_blind_swap_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_k4_no_3flow
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_w5_not_3colorable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_bridge_kills_all_flows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_deleted_petersen_breaks_t22
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_potts_tampered_breaks_parity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GraphColoringTutteFiveColorLaw.neg_ctrl_planar_min_deg_6_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `graph_coloring_tutte_5color` (Paper #537)

- **Title:** Exact Algebraic Graph Theory: Deletion-Contraction Tutte and Chromatic Polynomials, Fortuin-Kasteleyn Potts Equivalence, Kirchhoff Matrix-Tree, Nowhere-Zero Flows, Kempe-Chain Planar Five-Coloring, and 107-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + stock default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** The Four-Color Theorem (`633` reducible configurations), Tutte's general 5-Flow Conjecture (still open for arbitrary bridgeless graphs), and a continuous Jordan Curve topological proof (abstracted cleanly as an explicit `jordan_sep` / `hJordan` hypothesis in `PlanarEmbedded`) remain **strictly outside** this paper's scope. All planar Euler/girth/handshaking bounds, the inductive Kempe-chain Five-Color Theorem over `PlanarEmbedded`, universal chromatic deletion-contraction and Fortuin-Kasteleyn Potts laws, Kirchhoff Matrix-Tree parity, 13 flagship graphs, Grötzsch 4-chromatic certification, 5 planar triangulations, and 16 runtime + 18 Lean 4 negative controls are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_graph_coloring_tutte_5color.om` | `CLEAN` | `0` | `134` | `11` | `0` | `0` | `0` | `0` | `PASS` (`52660` B) | `8aa330c35e1be921b87ad4c47d94bf9baf8bc3a964184ba644488ed430e2221c` |
| `src/omsci_graph_coloring_tutte_5color_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`28288` B) | `5c5e58605599199c65e13a77b5e4a5721239cf8b339fda795c99c20d0e8cee04` |
| `experiments/graph_coloring_tutte_5color/tutte_chromatic_cert.om` | `CLEAN` | `0` | `96` | `11` | `0` | `0` | `0` | `0` | `PASS` (`41644` B) | `fd6929b1b6f6aab40cf764f57033881aff88d8edd8f89aebb5ce01f121e21749` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/graph_coloring_tutte_5color.omp` (`672` bytes, SHA-256 `0f4fdf883cf0988d13596c77d7c60a31f32f060eace2d99c97864ee79dd14485`)
- **`omh08_x0`:** `0x96ddc0c362da1a25`
- **`root_digest`:** `0x7561438d26c8b8ac`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x96ddc0c362da1a25` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_graph_coloring_tutte_5color.om`:**
  - 13 flagship graphs (exact Tutte deletion-contraction, fraction-free Bareiss Kirchhoff parity `T(1,1) == det(L_red)` with `bareiss_exact=1`, `T(2,2) == 2^E`, acyclic orientations `T(2,0)`, chromatic backtracking parity `P(2), P(3), P(4)`, nowhere-zero flows `F(3), F(4), F(5)`, and Fortuin-Kasteleyn Potts spin parity for `(q,v) in {(2,1),(2,2),(3,1),(3,2)}`):
    - `K_3` (`V=3, E=3, T11=3, T22=8, T20=6, P3=6, F3=2, Z32=141`)
    - `K_4` (`V=4, E=6, T11=16, T22=64, T20=24, P3=0, P4=24, F3=0, F4=6, Z32=3105`)
    - `K_5` (`V=5, E=10, T11=125, T22=1024, T20=120, P4=0, F3=24, F4=279, F5=1816, Z32=206307`)
    - `C_4` (`V=4, E=4, T11=4, T22=16, T20=14, P2=2, P3=18, F3=2, Z32=657`)
    - `C_5` (`V=5, E=5, T11=5, T22=32, T20=30, P2=0, P3=30, F3=2, Z32=3189`)
    - `C_6` (`V=6, E=6, T11=6, T22=64, T20=62, P2=2, P3=66, F3=2, Z32=15753`)
    - `W_4` (`V=5, E=8, T11=45, T22=256, T20=78, P3=6, F3=2, F4=18, Z32=30291`)
    - `W_5` (`V=6, E=10, T11=121, T22=1024, T20=240, P3=0, P4=120, F3=0, F4=30, Z32=300825`)
    - `Q_3` (`V=8, E=12, T11=384, T22=4096, T20=1862, P2=2, P3=114, F3=2, F4=24, Z32=4657857`)
    - `K_3_3` (`V=6, E=9, T11=81, T22=512, T20=230, P2=2, P3=42, F3=2, F4=12, Z32=117087`)
    - `Petersen` (`V=10, E=15, T11=2000, T22=32768, T20=16680, P2=0, P3=120, F3=0, F4=0, F5=240, Z32=181077375`)
    - `Octahedron` (`V=6, E=12, T11=384, T22=4096, T20=426, P3=6, F3=38, F4=663, F5=5932, Z32=1941657`)
    - `Prism_3` (`V=6, E=9, T11=75, T22=512, T20=204, P2=0, P3=12, F3=0, F4=6, F5=48, Z32=121215`)
  - Grötzsch graph (`V=11, E=20, triangles=0, P(3)=0, valid4=1, conflicts4=0`).
  - 5 planar triangulations (`Tetrahedron 4v/6e/4f`, `Octahedron 6v/12e/8f`, `Icosahedron 12v/30e/20f`, `Triangulation_16v 16v/42e/28f`, `Triangulation_24v 24v/66e/44f`; `euler=2`, `total_conflicts=0`) + dual-branch Icosahedron live Kempe-chain swap witnesses (`branch1_ok=1`, `branch2_jordan_ok=1`).
  - `16/16` runtime negative controls PASS (`nc_mask = 65535`).
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/graph_coloring_tutte_5color/verify_tutte_exact.py` (SHA-256 `a6993e69d298a96f09b3d07998759b0e0607eb67877468a0be97a7c384608957`): `ORACLE CROSS-CHECK PASS: 13/13 flagship graphs + Grotzsch + 5 planar triangulations + 16/16 negative controls bit-exact!`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/GraphColoringTutteFiveColorLaw.lean` (SHA-256 `95c2317f9dc59076b5546b660272322324a7842f76170b2136a9571f997147e2`)
- **Command:** `lean -DwarningAsError=true proofs/GraphColoringTutteFiveColorLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `107/107` verified theorems (`89` universal/structural/concrete theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` `if_pos`/`if_neg`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`107/107` theorems, standard core axioms only: `14` completely axiom-free `[]`, `24` `[propext]`, `57` `[propext, Quot.sound]`, `12` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/graph_coloring_tutte_5color.omp` | `672` B, `verify-capsule rc=0` | `0f4fdf883cf0988d13596c77d7c60a31f32f060eace2d99c97864ee79dd14485` |
| `paper/graph_coloring_tutte_5color.tex` | `PLURAL_PRONOUN_COUNT=0` | `52c4d5f734b3a4255a0c93054b10450251a69605af5cd1356cccba11e58b3a40` |
| `paper/graph_coloring_tutte_5color.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `39252c4d4fcd6432a9e2548033326a6b47654f995073b0ee8a6f26038fc3d16e` |
| `paper/graph_coloring_tutte_5color.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `a860caef5d300378fe8f9153ed53774717f9c6cc12e50fadfcbae79e539c5a2a` |
| `paper/graph_coloring_tutte_5color.cff` | `PLURAL_PRONOUN_COUNT=0` | `d378612d9fb1dc2a74673155ac22baafc35ddc16e911174bb7e36fd219efcaf6` |
