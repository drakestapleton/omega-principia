---
audit_metadata:
  paper_id: paper525_knot_jones_kauffman_invariants
  stem: knot_jones_kauffman_invariants
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/KnotJonesKauffmanLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 161
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_wrong_d_plus1_breaks_R2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_wrong_d_sign_breaks_R2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_missing_writhe_breaks_R1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_wrong_writhe_sign_breaks_R1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_flip_one_crossing_unknots_3_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_chiral_3_1_refutes_amphicheirality
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_nonalternating_8_19_refutes_span_eq_c
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_perturbed_V_breaks_evalAtOne
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_perturbed_V_keeps_V1_breaks_Vprime1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_det_alone_fails_4_1_vs_5_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_det_and_arf_fail_3_1_vs_8_19
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_granny_vs_square_same_det
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_off_by_one_torus_formula_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_hopf_link_not_div4_knot
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_15_fake_poly_breaks_real_V_at_i
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_16_additive_connected_sum_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #525 — `knot_jones_kauffman_invariants`

- **Title:** Pure-OM-2 Exact Zero-Float Kauffman-Bracket and Jones-Polynomial State-Sum Engine, Bareiss Goeritz Determinants, Universal T(2,2m+1) Torus-Knot Closed-Form Family, and 161-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims; zero C/GCC/libc/CUDA/Wolfram/floats). Explicitly notes that the **Jones unknot detection conjecture** ($V_K(t) = 1 \implies K = 0_1$ for all knots) remains **OPEN** and is not claimed — this paper certifies universal algebraic Reidemeister I/II/III invariance and connected-sum multiplicativity, the infinite $T(2,2m+1)$ torus-knot family for all $m \ge 1$, and `31` concrete Planar Diagram (PD) codes (`2,697` exact state-sum evaluations) with exact Bareiss Goeritz determinants ($|\det G| = |V_K(-1)|$), $\mathbb{Z}[i]$ Arf invariants, and Vassiliev $v_2$ parity.

## 1. Formal Lean 4 Verification (`proofs/KnotJonesKauffmanLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/KnotJonesKauffmanLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `161/161` theorems verified (`84` Part A exact Laurent polynomial ring & evaluation homomorphism lemmas + `13` Part B universal algebraic Reidemeister I/II/III invariance & connected-sum theorems + `17` Part C universal $T(2,2m+1)$ infinite-family closed-form theorems for all $m \ge 1$ + `31` Part D kernel-verified PD state-sum & prime knot table certificates + `16/16` Part E broken-model `neg_ctrl_01..16` refutations), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` only (zero custom axioms; concrete PD certificates depend on `[propext]` alone; universal Reidemeister and torus-invariant theorems depend on `[propext, Quot.sound]`).
- **SHA-256 (`proofs/KnotJonesKauffmanLaw.lean`):** `0d97f55adc5607504863b7dd9efbcf0d0412d895fba971936cbd9462e1536a95` (byte-identical copy of `experiments/knot_jones_kauffman_invariants/KnotJonesKauffmanLaw.lean`).

```text
'KnotJonesKauffman.reidemeister_I_pos_writhe_invariance' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.reidemeister_I_neg_writhe_invariance' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.reidemeister_II_universal_invariance' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.reidemeister_III_skein_invariance' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.connected_sum_multiplicativity' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.torus2_jones_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'KnotJonesKauffman.torus2_determinant' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.torus2_exact_span' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.torus2_chiral' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.torus2_pairwise_distinct' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.pd_8_19_jones' depends on axioms: [propext]
'KnotJonesKauffman.knot_8_19_nonalternating_span_drop' depends on axioms: [propext]
'KnotJonesKauffman.neg_ctrl_01_wrong_d_plus1_breaks_R2' depends on axioms: [propext, Quot.sound]
'KnotJonesKauffman.neg_ctrl_12_granny_vs_square_same_det' depends on axioms: [propext]
'KnotJonesKauffman.neg_ctrl_16_additive_connected_sum_refuted' depends on axioms: [propext]
```

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":160,"edges":316,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_knot_jones_kauffman_invariants.om` — Linux AArch64 default `omc` compile `rc=0` PASS; macOS `a64macos` compile & run PASS)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_knot_jones_kauffman_invariants_publish.om` — Linux AArch64 default `omc` compile `rc=0` PASS)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x711973b1fdee03b5","root_digest":"0xd844cdeaf676b1d5"}
```
(`paper/knot_jones_kauffman_invariants.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_knot_jones_kauffman_invariants < /dev/null`)

```text
OMSC01_KNOT_JONES_KAUFFMAN_INVARIANTS_WITNESS
  pillar1_flagship22 PASS knots_links=22/22(0_1..8_19) amphi=7 nonalt_8_19_span=5(<8) goeritz_det_eq_Vneg1=22/22 arf_v2_v1_vp1=21/21
  pillar2_reidemeister7 PASS r1_pos_neg_0_1=PASS r2_bulge_0_1_3_1=PASS r1_3_1=PASS r3_slide_A_B=PASS exact_pd=7/7
  pillar3_csum_torus PASS granny_3_1#3_1=PASS(chiral,det=9) square_3_1#3_1m=PASS(amphi,det=9) torus_T2_2m1_m1_to_5=PASS
  pillar4_controls_lean4 PASS pd_total=31 runtime_nc=16/16 guards=6/6 lean4=161/161(16_NC,0_sorry,0_native_decide)
  sealed_capsule PASS bytes=672 omh08_x0=0x711973b1fdee03b5 root_digest=0xd844cdeaf676b1d5
OMSC01_KNOT_JONES_KAUFFMAN_INVARIANTS_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Scope Boundaries

- `proofs/KnotJonesKauffmanLaw.lean`: `0d97f55adc5607504863b7dd9efbcf0d0412d895fba971936cbd9462e1536a95`
- `src/omsci_knot_jones_kauffman_invariants.om`: `8387354c7238a762ff1213ca7dc15162fa75280c1f6bdf3c4c4b5dcb670fcdb4`
- `src/omsci_knot_jones_kauffman_invariants_publish.om`: `045a6b14fcf996e29475af25445e8b53dcf6e2a826ef98636f8d64c2a7b75f33`
- `paper/knot_jones_kauffman_invariants.omp` (`672` bytes): `83a9b6ca4cef3a2dc639a0b2687c5d7d05913cd872b0c911e91289f7539985d7` (`CAPS` stdout SHA-256 identical)
- `paper/knot_jones_kauffman_invariants.tex`: `df66eb6a78d3f77c2a9cb0002006672be2f4cff17c735cca21f46e11444aa544`
- `paper/knot_jones_kauffman_invariants.pdf`: `edfe9689f9027c3ca2d5416373ff2c771556892f7eec4cf2840a35c6c8a89814` (`tectonic`, `OVERFULL_HBOX=0`, `4` pages)
- `paper/knot_jones_kauffman_invariants.zenodo.json`: `3068b8a303e82e2bbb746486a2c43434eb444a218c2f93b58af1805ebfac8477` (`jq .` valid; `ZENO` and `ZEN1` bit-identical)
- `paper/knot_jones_kauffman_invariants.cff`: `01cfefbdbec11c7be86bdeee9ab6451e6f637c782a8e1753a3906afcd00be762`
- **Source & Independent Cross-Check Oracles (`experiments/knot_jones_kauffman_invariants/`):**
  - `knot_jones_cert.om`: `0a70a8df76dc2e5c7eed58141860721ddf8339eaf2886a8ca96038a1566efe20` (`omega-inspector --strict CLEAN`, `126` functions, `max_regs=11`, `spill_regs=0`)
  - `verify_knots_exact.py`: `98aa16db9e7eea8c9c881bdf4a0c166452e883ba96196d85365c6550a6ce9efd` (`22` flagship + `7` Reidemeister + `2` connected sums + `16/16` runtime negative controls, `ALL_PASS=1`, `0` discrepancies)
- **Honest Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims); the Jones unknot detection conjecture ($V_K(t) = 1 \implies K = 0_1$ for all knots) remains **OPEN** and is explicitly not claimed — this bundle certifies universal algebraic Reidemeister I/II/III invariance and connected-sum multiplicativity, the universal infinite $T(2,2m+1)$ torus-knot family for all $m \ge 1$, and `31` concrete PD diagrams up to `8` crossings (`2,697` state-sum evaluations) with exact Bareiss Goeritz determinants, $\mathbb{Z}[i]$ Arf invariants, and Vassiliev $v_2$ parity.
