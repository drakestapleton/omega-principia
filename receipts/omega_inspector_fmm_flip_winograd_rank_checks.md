---
audit_metadata:
  paper_id: paper524_fmm_flip_winograd_rank
  stem: fmm_flip_winograd_rank
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/FmmFlipRankLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 87
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_zt_222_tamper_u0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_zt_223_tamper_u0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_zt_233_tamper_u0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_zt_333_tamper_u0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_f2_234_tamper_u0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_f2_333_tamper_u0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_f2_335_tamper_u0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_zt_222_drop_term0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_zt_333_drop_term0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_f2_335_drop_term0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_wrong_sign_flip_breaks_tensor
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_unaligned_flip_breaks_tensor
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_wrong_sign_shear_breaks_brent
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_rank6_2x2x2_impossible_f2_and_z
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #524 — `fmm_flip_winograd_rank`

- **Title:** Zero-External-Input Pure-OM-2 Kauers-Moosbauer Flip-Graph and GL-Shear Fast Matrix Multiplication Collider, Exact Zero-Search Winograd R(<2,2,2>)=7 Proof, and 87-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims; zero C/GCC/libc/CUDA/Wolfram/floats). Explicitly claims **no tensor rank strictly below published literature records** — delivers a zero-external-input pure-`OM-2` Kauers-Moosbauer flip-graph + GL-shear sparsification engine matching frontier ranks (incl. `<3,3,5>:36` over $\mathbb{F}_2$, `<2,3,4>:20` over $\mathbb{F}_2$, `<3,3,3>:23` `CSE=71` over $\mathbb{Z}_T$ and `88` naive / `61` CSE over $\mathbb{F}_2$, `<2,2,2>:7` `18` adds, `<4,4,4>:49`), certifying all `27/27` schemes and `42,433` exact Brent equations (`bad=0`, `27/27` tampers caught), alongside a complete zero-search algebraic Lean 4 proof of Winograd's $R_{\mathbb{F}_2}(\langle 2,2,2\rangle) = R_{\mathbb{Z}}(\langle 2,2,2\rangle) = 7$ theorem and kernel-checked Brent proofs of 7 discovered schemes.

## 1. Formal Lean 4 Verification (`proofs/FmmFlipRankLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/FmmFlipRankLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `87/87` theorems verified (`23` commutative-ring & finite-sum lemmas + `3` Brent equivalence theorems + `11` flip/plus/reduction theorems + `4` Kronecker/symmetry/GL-shear theorems + `22` Winograd zero-search algebraic lower-bound theorems + `10` kernel-checked concrete scheme/rank certificates covering `4,591` Brent equations across 7 schemes + `14/14` broken-model `neg_ctrl_01..14` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` only (zero custom axioms; flip/plus/reduce/scheme-certificate theorems depend on `[propext]` only; `shear_left_preserves_brent` depends on `[propext, Quot.sound]`).
- **SHA-256 (`proofs/FmmFlipRankLaw.lean`):** `15414aed5c29d163d61d9ea6529496b50597a1f7812daf78ec221eed2e24b044` (byte-identical copy of `experiments/fmm_tensor_rank_frontier/FmmFlipRankLaw.lean`).

```text
'FmmFlipRankLaw.brent_iff_exact_matmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'FmmFlipRankLaw.flip_v_preserves_pair' depends on axioms: [propext]
'FmmFlipRankLaw.plus_transition_preserves_pair' depends on axioms: [propext]
'FmmFlipRankLaw.reduce_pair_preserves_tensor' depends on axioms: [propext]
'FmmFlipRankLaw.kronecker_preserves_brent' depends on axioms: [propext, Classical.choice, Quot.sound]
'FmmFlipRankLaw.shear_left_preserves_brent' depends on axioms: [propext, Quot.sound]
'FmmFlipRankLaw.winograd_2x2x2_exact_rank_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'FmmFlipRankLaw.cert_zt_333_r23' depends on axioms: [propext]
'FmmFlipRankLaw.cert_f2_335_r36' depends on axioms: [propext]
'FmmFlipRankLaw.neg_ctrl_14_rank6_2x2x2_impossible_f2_and_z' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":128,"edges":251,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_fmm_flip_winograd_rank.om` — Linux AArch64 default `omc` compile `rc=0` PASS; macOS `a64macos` runtime `0.06s` user)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_fmm_flip_winograd_rank_publish.om` — Linux AArch64 default `omc` compile `rc=0` PASS)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xc3f08f997087a66f","root_digest":"0x4bf53362ef762be3"}
```
(`paper/fmm_flip_winograd_rank.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_fmm_flip_winograd_rank < /dev/null`)

```text
OMSC01_FMM_FLIP_WINOGRAD_RANK_WITNESS
  pillar1_live_flip_shear_kron PASS zt_222=7(18a) zt_223=11(20a) kron_444=49(4096eq) f2_222=7 f3_222=7(zlift=0) nc=5/5
  pillar2_all27_brent_42433 PASS schemes=27/27(12_ZT,11_F2,4_F3) brent_eqs=42433 bad=0 tampers=27/27 nc=3/3
  pillar3_frontier_and_ops PASS zt_333=23(cse71) f2_333=23(88a,cse61) f2_335=36(2025eq) f2_234=20 shear_flip_nc=PASS nc=6/6
  pillar4_winograd_gl2_lean4 PASS gl2_f2=6(orth>=2) winograd_lb=7 lean4=87/87(14_NC,4591eq) nc_rt=16/16 guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0xc3f08f997087a66f root_digest=0x4bf53362ef762be3
OMSC01_FMM_FLIP_WINOGRAD_RANK_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Scope Boundaries

- `proofs/FmmFlipRankLaw.lean`: `15414aed5c29d163d61d9ea6529496b50597a1f7812daf78ec221eed2e24b044`
- `src/omsci_fmm_flip_winograd_rank.om`: `3b669489d2906f36efe8facae2f68532d5eef0a6d04f1208eeeca2584d087011`
- `src/omsci_fmm_flip_winograd_rank_publish.om`: `6a066b3ea5e3dfe58c06567fe784166bbb581a0b0d8674f364bd4ec799e12f14`
- `paper/fmm_flip_winograd_rank.omp` (`672` bytes): `c946ed062d0245b2d8c535136f929c68e1660c605730c9e8922a9424c3d17ab7` (`CAPS` stdout SHA-256 identical)
- `paper/fmm_flip_winograd_rank.tex`: `ccff9f9019fbafa2b7a15684d74bdb67bff00e1cb6d8abe5c70be2743019fde0`
- `paper/fmm_flip_winograd_rank.pdf`: `3052dd5c17273b7f2575a14c8852086a9353182f855b462866e4121f60aebd70` (`tectonic`, `OVERFULL_HBOX=0`, `3` pages)
- `paper/fmm_flip_winograd_rank.zenodo.json`: `25169e5d21c73e59d74182e4d8a43963f656d92416825b31560fd4ebd849a57b` (`jq .` valid; `ZENO` and `ZEN1` bit-identical)
- `paper/fmm_flip_winograd_rank.cff`: `0257c2f8ed61e0eff5332974d0ed9d27530c30a8d403082699bcb2dca36b877f`
- **Source & Independent Cross-Check Oracles (`experiments/fmm_tensor_rank_frontier/`):**
  - `fmm_flip_collider.om`: `46c2275d8abb6ca7ee02c2ec0349f5428ef747018cef1ff7d0e4d184b5ace044` (`omega-inspector --strict CLEAN`, `102` functions, `max_regs=11`, `spill_regs=0`)
  - `verify_fmm_schemes.py`: `540db7ff2c889e8969c9ff1557661724a62ef0d9ef7faa0d6b3711f5fb92e54c` (`27/27` schemes, `42,433/42,433` exact Brent equations `ALL_OK=True`, `27/27` tampers caught, `0` discrepancies)
  - `discovered_schemes.txt`: `b7692a551c9fb0b84b6f69139990aca02a163a3c645acc30f68bfa8fd2bce598`
- **Honest Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims); no tensor rank strictly below published literature records is claimed; `<3,3,4>:30`, `<3,4,4>:40`, `<3,4,5>:51` over $\mathbb{F}_2$ and `<2,4,4>:27` over $\mathbb{Z}_T$ lie `1..4` ranks above known records, and `<4,4,4>` remains at Kronecker Strassen² (`49`) within the single-core MacBook budget; disjoint from `omega-fmm` large-shape (`m,n,p >= 7`) and `n=6` ternary atlases.
