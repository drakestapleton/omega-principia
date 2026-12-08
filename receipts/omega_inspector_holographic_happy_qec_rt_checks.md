---
audit_metadata:
  paper_id: paper520_holographic_happy_qec_rt
  stem: holographic_happy_qec_rt
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/HolographicHappyCodeLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 56
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_p5_all_10_three_erasures_fail
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_noncommuting_stabilizer_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_ghz6_fails_perfect_isometry
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_ghz4_violates_mmi
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_rank_deficient_generators
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_fake_undercut_violates_rt
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_non_monotone_wedge_breaks_nesting
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_l1e_weight3_erasure_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_l1e_bulk_zero_violates_mmi
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_l1e_bulk_zero_rt_undershoot
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_six_pentagons_cannot_have_15_bdy
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_broken_ssa_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_l1e_weight6_breaks_central_bulk
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_l1c_two_interval_greedy_overshoot
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #520 — `holographic_happy_qec_rt`

- **Title:** Exact GF(2) Symplectic Verification of {5,4} HaPPY Holographic Quantum Error-Correcting Codes: Ryu-Takayanagi Identities, FLM Corrections, Loop-Closure Radial Protection, Monogamy of Mutual Information, and 56-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims; `PHYSICAL_QPU_NOT_RUN`, zero C/GCC/libc/CUDA/Wolfram/floats). Certifies exact finite-patch discrete `{5,4}` stabilizer HaPPY holography (flat Rényi spectrum), NOT continuum gravitational AdS/CFT dynamics.

## 1. Formal Lean 4 Verification (`proofs/HolographicHappyCodeLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/HolographicHappyCodeLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `56/56` theorems verified (`3` algebraic helper theorems + `3` executable contraction/projection/FLM bridge theorems + `36` core HaPPY/RT/FLM/phase-transition/MMI/nesting theorems + `14/14` broken-model `neg_ctrl_01..14` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Quot.sound]` only (zero `Classical.choice`, zero custom axioms; `3` theorems completely axiom-free `[]`).
- **SHA-256 (`proofs/HolographicHappyCodeLaw.lean`):** `c1e5b19eb1e8d8a489de688c435c178f902ada46fde69ebc40fdb7ce14a8921d` (byte-identical copy of `experiments/holographic_happy_qec/HolographicHappyCodeLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":109,"edges":263,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":43,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_holographic_happy_qec_rt.om` — Linux AArch64 default `omc` compile `rc=0` PASS)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_holographic_happy_qec_rt_publish.om` — Linux AArch64 default `omc` compile `rc=0` PASS)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xfe541d0600a19009","root_digest":"0xabab08bb3681bdf8"}
```
(`paper/holographic_happy_qec_rt.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_holographic_happy_qec_rt < /dev/null`)

```text
OMSC01_HOLOGRAPHIC_HAPPY_QEC_RT_WITNESS
  pillar1_p5_ame62_and_l0 PASS rank=6 wt4=45 wt6=18 iso3=20/20 d=3 l0_rt=20/20 mmi_tri=9(I3=-2..0)
  pillar2_l1_edge_flm_dc6 PASS [[20,6,3]] dc=6(w5_fail=0/15504) flm=(2,1,2) rt=380/380 pt=2->5 tri=5814
  pillar3_l1_closed_l2_edge PASS [[25,11,3]] dc=4 radial=40%(10/25) gap2=11<13 [[55,21,3]] rt_tot=3970/3970
  pillar4_mmi_lean4_controls PASS tri_tot=24373(ssa=0,mmi=0) proj_ghz=+1 lean4=56/56(14_NC) nc_rt=14/14 guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0xfe541d0600a19009 root_digest=0xabab08bb3681bdf8
OMSC01_HOLOGRAPHIC_HAPPY_QEC_RT_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Scope Boundaries

- `proofs/HolographicHappyCodeLaw.lean`: `c1e5b19eb1e8d8a489de688c435c178f902ada46fde69ebc40fdb7ce14a8921d`
- `src/omsci_holographic_happy_qec_rt.om`: `e09d6878c7b3328d15332c97cb6fbdd053db873295e79150257be845fe9b671b`
- `src/omsci_holographic_happy_qec_rt_publish.om`: `e7b5c75c6bf0f2806f63b1c5c35880b95cd0eac720d1294e068a0a480194499b`
- `paper/holographic_happy_qec_rt.omp` (`672` bytes): `ef832165c71277eef5c653af1075977a53f67a8b30a210050f1a4fa39bd99201` (`CAPS` stdout SHA-256 identical)
- `paper/holographic_happy_qec_rt.tex`: `03c5f223e1c096125e1221d2c66c2b5d8cf7e6cd5e1d38790f43f7257d747764`
- `paper/holographic_happy_qec_rt.pdf`: `ddf91aca92d79cf3cfb556d34cf8cde12ab1356f25caf408bfcc83ab6153a220` (`tectonic`, `OVERFULL_HBOX=0`, `3` pages)
- `paper/holographic_happy_qec_rt.zenodo.json`: `98abf0e1fb03bb8a42ee727e3e2503913cbe27d8c2926a92f4c4eb3d30312e77` (`jq .` valid; `ZENO` and `ZEN1` bit-identical)
- `paper/holographic_happy_qec_rt.cff`: `c51055d045754040a51a87a6eee1cdfabe60f3c2ecd98f9731f7464aaed6c4a4`
- **Source & Independent Cross-Check Oracles (`experiments/holographic_happy_qec/`):**
  - `happy_holographic_verifier.om`: `7228fc926c7174db5766d3939b24cb8d0001ea93b3b32398c3d4c963b5df1403` (`omega-inspector --strict CLEAN`, `83` functions, `max_regs=11`, `spill_regs=0`)
  - `verify_happy_exact.py`: `34809a88dd5a48e47dd08f825fffc58bf65816819ec0f2c08678b3c82638c22d` (`100%` bit-exact stdout parity with pure-`OM-2` across all 4 patches and all `14/14` negative controls)
  - Honest scope: `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims); physical quantum hardware execution is `NOT_RUN`; L2-edge arbitrary-erasure central-bulk combinatorial sweep is `NOT_RUN`; certifies exact finite-patch discrete `{5,4}` stabilizer HaPPY holography (flat Rényi spectrum), NOT continuum gravitational AdS/CFT dynamics.
