---
audit_metadata:
  paper_id: paper510_butson_bh130_bh182_tsplib_exact
  stem: butson_bh130_bh182_tsplib_exact
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/ButsonBH130BH182Law.lean
  lean_version: "4.32.2 / 4.36.0"
  lean_theorems: 60
  lean_theorems_total_with_private: 65
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_1_bh130_a_flip_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2_bh130_b_flip_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_3_bh182_a_flip_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_4_bh182_b_flip_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_5_wrong_generator_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_6_bh130_wrong_sign_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #510 — `butson_bh130_bh182_tsplib_exact`

- **Title:** Explicit Non-Kronecker 2-Circulant Butson Hadamard Matrices BH(130,6) and BH(182,6), Exact MITM BH(86,6) Coverage, and Public TSPLIB95 Exact ATSP (8/10 Optimality)
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos` + DGX Spark 20-core Grace `aarch64`; zero GPU claims, zero C/GCC/libc/Python/CUDA/Wolfram).

## 1. Formal Lean 4 Verification (`proofs/ButsonBH130BH182Law.lean`)

- **Command:** `lean -DwarningAsError=true proofs/ButsonBH130BH182Law.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (verified on MacBook Lean `4.32.2` and MacBook/Spark Lean `4.36.0` with `0` byte diffs across all `17` `#print axioms` declarations).
- **Counts:** `60/60` public theorems verified (`65` total including `5` `private theorem` helpers), `6/6` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.
- **SHA-256 (`proofs/ButsonBH130BH182Law.lean`):** `21d9bba6c1ae03470c7a0c9346e9d11b8909ae4e7387ea63d3c6419ff2142966`

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":51,"edges":84,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":4,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_butson_bh130_bh182_tsplib_exact.om`)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_butson_bh130_bh182_tsplib_exact_publish.om`)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x1dc06790d9c7434a","root_digest":"0xfea82188fdf4ce18"}
```
(`paper/butson_bh130_bh182_tsplib_exact.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_butson_bh130_bh182_tsplib_exact < /dev/null`)

```text
OMSC01_BUTSON_BH130_BH182_TSPLIB_EXACT_WITNESS
  pillar1_bh130_bh182_full_gram PASS bh130_16900=0_err bh182_33124=0_err h6_h12_orb=PASS
  pillar2_mitm_bh86_open_frontiers PASS m43_h3_orbits=15 cand=9565938 found=0 open_bh86_bh94_lp9=HONEST
  pillar3_tsplib95_exact_atsp PASS solved=8/10(7@50M+ft53@500M) neg_ctrl=24/24 ftv35_48.3x ftv44_43.1x
  pillar4_lean4_and_controls PASS lean4=60/60(6_NC) nc_runtime=16/16 capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x1dc06790d9c7434a root_digest=0xfea82188fdf4ce18
OMSC01_BUTSON_BH130_BH182_TSPLIB_EXACT_WITNESS: PASS
```

## 4. Artifact SHA-256 & Typesetting Checks

- `paper/butson_bh130_bh182_tsplib_exact.omp` (`672` bytes): `18a3951d4b8a7378e4511d393cbbdfd97e87386c7602fb88649fd5728d0c012f` (`CAPS` stdout SHA-256 identical)
- `paper/butson_bh130_bh182_tsplib_exact.tex`: `e8c361ba558d2a08ed61abbdd53abe8b571c6146ebc77e70ea9f7fccecfb595e`
- `paper/butson_bh130_bh182_tsplib_exact.pdf`: `33d0383154b7ac5c0ace0cd5978569ec63755e39567ea1fd5ce0727b20722aae` (`tectonic`, `OVERFULL_HBOX=0`)
- `paper/butson_bh130_bh182_tsplib_exact.zenodo.json`: `6d86dc4cb8fd6e3318629c21069106a4e03cb1305e97ddc572ecb2b93312edff` (`jq .` valid)
- `paper/butson_bh130_bh182_tsplib_exact.cff`: `a321522698936f552eb53664c5529a0638acec36fbab991ca4a21b25fe23b62e`
- **Cross-Host Empirical Receipts (`experiments/open_designs_atsp_push/RECEIPT.md`):**
  - `verify_bh130_bh182_mac.txt` == `verify_bh130_bh182_spark.txt`: `a18d37a1197450d0e946992f3fe1b97b56d8d9b72a2bd4a75c409286dd596df1`
  - `tsplib_pure_om_mac.txt` == `tsplib_pure_om_spark.txt`: `e9b54eb6edce89d2ed980c4d3f9ae7d27ab3497b84f28571a61ae51f1ef8e5c1`
  - Honest scope: Kronecker `BH(10,6) x BH(13,6)` and `BH(14,6) x BH(13,6)` exist in prior literature (these are new explicit non-Kronecker 2-circulant constructions); `BH(86,6)`, `BH(94,6)`, 9 open Legendre lengths `< 200`, `p43`, and `ry48p` remain honestly OPEN / `BUDGET_EXHAUSTED`; `ftv64` and `ft70` are `OUT_OF_RANGE_N_GT_64`.
