---
audit_metadata:
  paper_id: paper517_quantum_bell_tsirelson_sos
  stem: quantum_bell_tsirelson_sos
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/QuantumBellSosLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 119
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_pr_box_violates_chsh_tsirelson
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_pr_box_npa_l1_not_psd
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_commuting_chsh_cannot_exceed_2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_commuting_tilted_cannot_reach_quantum
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_non_involutory_breaks_tsirelson
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_non_commuting_ab_breaks_sos_identity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_tilt_gt2_collapses_below_sqrt_formula
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_mabk_n3_classical_refutes_ghz
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_mabk_n4_tsirelson_refutes_superquantum
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_chained_I3_sub_tsirelson_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_chained_I4_sub_tsirelson_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_chained_I5_sub_tsirelson_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_chained_I6_sub_tsirelson_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_chained_I3_pr_box_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #517 — `quantum_bell_tsirelson_sos`

- **Title:** Exact Non-Commutative Sum-of-Squares Proofs of Tilted-CHSH Self-Testing Rigidity, N-Party MABK Exponential Separation, Chained-Bell Bareiss-Chebyshev Bounds, and 9x9 NPA Level-(1+AB) Positivity
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims; `PHYSICAL_QPU_NOT_RUN`; zero C/GCC/libc/CUDA/Wolfram).

## 1. Formal Lean 4 Verification (`proofs/QuantumBellSosLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/QuantumBellSosLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `119/119` proved theorems including `14/14` broken-model negative controls (`neg_ctrl_01`..`neg_ctrl_14`, all `14/14` refuted by Lean 4), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (`concrete_quantum_chsh_violation` depends only on `[propext]`; `sos_rat_upper_bound` depends only on `[propext, Quot.sound]`).
- **SHA-256 (`proofs/QuantumBellSosLaw.lean`):** `d4e7d9e458e71cffec07f092c75e01739c721373817bcf91ed29fd5caf8e8715` (byte-identical copy of `experiments/quantum_foundations_bell_npa/QuantumBellSosLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":78,"edges":118,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_quantum_bell_tsirelson_sos.om`)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_quantum_bell_tsirelson_sos_publish.om`)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x74a578054e7e3f13","root_digest":"0xdcb7723f34652505"}
```
(`paper/quantum_bell_tsirelson_sos.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_quantum_bell_tsirelson_sos < /dev/null`)

```text
OMSC01_QUANTUM_BELL_TSIRELSON_SOS_WITNESS
  pillar1_tilted_chsh_4x4_sos PASS tilts=7/7 polytope_16v=EXACT pyth_2_7=400 collapse_2=EXACT chsh=82/29>2
  pillar2_mabk_exp_separation PASS N=2..12 sweeps_2_8=65536v ghz_Z_i=EXACT N12_Q2_C2=2048
  pillar3_chained_npa9_ldlt PASS I2..I6_bareiss=POS delta6=28348091038 npa9_rank4_ldlt=EXACT chsh=2378/841
  pillar4_lean4_and_controls PASS lean4=119/119(14_NC) nc_runtime=16/16 capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x74a578054e7e3f13 root_digest=0xdcb7723f34652505
OMSC01_QUANTUM_BELL_TSIRELSON_SOS_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Scope Boundaries

- `proofs/QuantumBellSosLaw.lean`: `d4e7d9e458e71cffec07f092c75e01739c721373817bcf91ed29fd5caf8e8715`
- `src/omsci_quantum_bell_tsirelson_sos.om`: `fc84e1bb0a8bc445f31e259c517418fc9f7706bf907e5891160fd3b4ba9b83b6`
- `src/omsci_quantum_bell_tsirelson_sos_publish.om`: `f52f29614163f8986220cf62d0fe41919375a5fea555f47355fd1d408681bfce`
- `paper/quantum_bell_tsirelson_sos.omp` (`672` bytes): `167fa16e7961d0b9f8627182043a548011e6afc590e8f7067c1b6cd0ea584133` (`CAPS` stdout and `argv[1]` bit-exact)
- `paper/quantum_bell_tsirelson_sos.tex`: `9e4e3f7a3468c19a45915f4bb9031c8d8b839cfa7fa058a22d868708df43e9b8` (`PLURAL_PRONOUN_COUNT=0`)
- `paper/quantum_bell_tsirelson_sos.pdf`: `3d7022fafd1da8372bdf560216e6e545416f771506550a46977eafbe0f95c8a1` (`tectonic`, 3 pages, `OVERFULL_HBOX=0`)
- `paper/quantum_bell_tsirelson_sos.zenodo.json`: `e4e03cef73da4af5d904b5bf2d40c6b797b8c736fa7a357e4057e348ae263bd1` (`jq .` valid, `ZENO`/`ZEN1` identical, `PLURAL_PRONOUN_COUNT=0`)
- `paper/quantum_bell_tsirelson_sos.cff`: `0cde84226e4c4dbcbf60ea04c55dedda14ad420fa8ad88adffc49379ba4d524b` (`PLURAL_PRONOUN_COUNT=0`)
- **Upstream Experiment Receipts (`experiments/quantum_foundations_bell_npa/RECEIPT.md`):**
  - `bell_sos_certifier.om`: `93d041fa9acf886fa97e7549e8f0e5de9151e2547fff91474dd0536267a94b92`
  - `verify_bell_sos.py`: `03d2775ebcdb6b0ee4fbd3c466c96db9bb68c999643bae88f04beeff14c2e8c7` (`ALL INDEPENDENT EXACT-RATIONAL PYTHON CHECKS PASSED`, zero floats)
- **Honest Scope Boundaries:** All computations are `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims); physical quantum hardware runs are `NOT_RUN`. This bundle certifies algebraic non-commutative SOS Tsirelson bounds, self-testing rigidity, universal $N$-party MABK exponential separation for all $N \ge 1$, Chained-Bell $I_3 \dots I_6$ Bareiss--Chebyshev `LDL^T` certificates, and $9 \times 9$ NPA Level-(1+AB) exact rational `LDL^T` positivity; the general infinite-dimensional Tsirelson problem ($\mathcal{C}_{qc}$ vs. $\mathcal{C}_{qa}$) and `MIP* = RE` undecidability remain strictly outside this finite algebraic SOS scope.
