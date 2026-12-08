---
audit_metadata:
  paper_id: paper514_qecc_new_bb_qldpc_7codes
  stem: qecc_new_bb_qldpc_7codes
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/NewBBQLdpcLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 39
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_nonabelian_breaks_commutation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_single_bit_hx_tamper_breaks_css
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_single_bit_logical_tamper_breaks_ker
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_disconnected_copy_inflation_caught
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_weight7_violates_hw_cap
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_four_cycle_collision_detected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_overlapping_biplanar_layers_fail
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_odd_k_impossible_for_bb
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_singleton_violation_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_dropping_independent_check_changes_k
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_commuting_pair_fails_symplectic
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_duplicate_monomial_cancels_mod2
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #514 — `qecc_new_bb_qldpc_7codes`

- **Title:** Seven New Weight-6 Girth-6 2D Bivariate Bicycle qLDPC Codes, Exhaustive n=144 Pareto Optimality, Exact MITM d>=7 Lower Bounds, and 39-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims; `PHYSICAL_QPU_NOT_RUN`, `EXHAUSTIVE_D_GE_8_NOT_RUN`, zero C/GCC/libc/CUDA/Wolfram).

## 1. Formal Lean 4 Verification (`proofs/NewBBQLdpcLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/NewBBQLdpcLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `39/39` theorems verified (`7` universal algebraic/structural laws + `7` concrete axiom-free champion certificates `cert_champion_1_bb18x7`..`cert_champion_7_bb9x7` + `12/12` broken-model `neg_ctrl_01..12` refuted + `13` supporting lemmas), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (all `7/7` champion certificates and `univ_bb_weight6_and_biplanar_t2`, `neg_ctrl_02`, `neg_ctrl_12` depend on `[]` — zero axioms).
- **SHA-256 (`proofs/NewBBQLdpcLaw.lean`):** `7a0c17b39976c7a38d2f9240c3ffcf0700ac47a4101ef64dcddf789015480de1` (byte-identical copy of `experiments/qecc_new_qldpc_codes/NewBBQLdpcLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":79,"edges":140,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":14,"unbounded_while":0,"witt_xor_guard":5,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_qecc_new_bb_qldpc_7codes.om`)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_qecc_new_bb_qldpc_7codes_publish.om`)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xc32d76c3503591c3","root_digest":"0x7ffb990ace46ac12"}
```
(`paper/qecc_new_bb_qldpc_7codes.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_qecc_new_bb_qldpc_7codes < /dev/null`)

```text
OMSC01_QECC_NEW_BB_QLDPC_7CODES_WITNESS
  pillar1_7champions_exact_gf2 PASS css_bad=0 rw=cw=6 ranks=EXACT girth=6(c4=0) comp=1 toric_27x3=1 nc=7/7
  pillar2_efficiency_and_witnesses PASS bb18x7=12.19>12.00 bb20x6=10.80 bb27x3=9.68 ker_symp=PASS nc=4/4
  pillar3_mitm_d7_and_n144_nogo PASS bb6x6_ctrl=PASS n144_pairs=36261_nogo qd_rounds=175000 nc=3/3
  pillar4_biplanar_lean4_controls PASS t2_disjoint=PASS lean4=39/39(12_NC) nc_runtime=16/16 guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0xc32d76c3503591c3 root_digest=0x7ffb990ace46ac12
OMSC01_QECC_NEW_BB_QLDPC_7CODES_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Scope Boundaries

- `paper/qecc_new_bb_qldpc_7codes.omp` (`672` bytes): `37e68cdfcdf47760d716c49bffc76123d3b01d53c350f3c6b12ffef98f9109a1` (`CAPS` stdout SHA-256 identical)
- `paper/qecc_new_bb_qldpc_7codes.tex`: `1c2da9dd1976c7c7f940c9b786eef65d2d45e590856f43462e58c84db480a3a5`
- `paper/qecc_new_bb_qldpc_7codes.pdf`: `a43329c7a8377dbb673e77f7a480d2162f547cd434d24b45d7d8a82991fe1b86` (`tectonic`, `OVERFULL_HBOX=0`)
- `paper/qecc_new_bb_qldpc_7codes.zenodo.json`: `c927b6348c1c0d19523066ce01a0455f4491aeadbc74b86f02d9dcd4b9342b95` (`jq .` valid)
- `paper/qecc_new_bb_qldpc_7codes.cff`: `49aee8dbd4a63e2365264bb46b62b051070115101c2f5cfc91ac0acb2324a1dc`
- **Source & Experiment Receipts (`experiments/qecc_new_qldpc_codes/RECEIPT.md`):**
  - `bb_qldpc_collider.om`: `6980acb6914d19fab65831226558d7a20a990f95b9fe5979d18768c8146a40b9` (`omega-inspector --strict CLEAN`, `117` functions, `max_regs=12`, `spill_regs=0`)
  - `verify_new_qldpc.py`: `002a856efbfa75791e5d797e8ab2f1d953e52a0361fbb5119bc7e9c973b59ee8` (`7/7` champions PASS, `35/35` independent negative controls caught)
  - Honest scope: All 7 champion distances carry an exact exhaustive pure-`OM-2` MITM lower bound $d \ge 7$ (positive control `BB(6x6) [[72,12,6]]` returns `exh_min_wt=6`) and a Lean 4 kernel-certified upper bound $d \le d_{\mathrm{wit}}$ surviving `25,000` `QDistRnd` rounds per code (`175,000` total); exhaustive search for weights $7 \le w < d_{\mathrm{wit}}$ is `NOT_RUN`, and physical quantum hardware execution is `NOT_RUN`.
