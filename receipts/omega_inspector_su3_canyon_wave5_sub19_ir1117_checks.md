---
audit_metadata:
  paper_id: paper541_su3_canyon_wave5_sub19_ir1117
  stem: su3_canyon_wave5_sub19_ir1117
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/SU3CanyonWave5UnifiedLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 33
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_01_uv_beta6_open
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_02_uv_beta11_and_beta14_fail
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_03_uv_beta18_theta_half_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_04_uv_beta19_L4_theta_half_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_05_uv_tracelessness_required
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_06_dim15_and_plancherel_450_sharp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_07_cofactor_bound_tight_at_center
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_08_uv_2sp_fp_beta20_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_09_ir_invalid_Z2p_prior_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_10_ir_invalid_V33p_prior_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_11_ir_omitting_2G_le_3smax_breaks_monotonicity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_12_ir_deg14_pair_fails_on_R2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_13_ir_honest_control_11400_below_5_6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_14_ir_missing_rung_breaks_cover
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_15_ir_tampered_m1_c0L_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_16_ir_v3_rank1_endpoint_required
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_17_ir_l2_orthogonality_strictly_tighter
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave5UnifiedLaw.neg_ctrl_18_open_canyon_beta6_strictly_inside_gap
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #541 — `su3_canyon_wave5_sub19_ir1117`

- **Title:** 4D SU(3) Lattice Yang-Mills Wave 5 Dual-Side Canyon Compression: Unconditional Sub-19 UV Closure (`beta >= 18`), Per-Box Cholesky Anti-Chimera IR Mass Gap to `[0, 1.1170]` and Degree-14 `[0, 0.6650]`, and 33-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes)
- **Hardware / Execution Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook ARM64 `a64macos`), `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A` (zero GPU claims, zero SSH, zero C/GCC/libc/Python/CUDA/Wolfram/Monte Carlo).
- **Upstream Certificate Cross-Reference:** `experiments/ym_canyon_wave5/CANYON_WAVE5_CERTIFICATES.md` (SHA-256 `e035b77350e67c37cd21f6276e04b1752a7ad1476f09cb42a808362f7d5f6675`).
- **Honest Claim Boundary:** Fixed-spacing ($a > 0$) 4D $SU(3)$ Wilson lattice unconditional canyon compressed to **`[1.1170, 18 / 19 / 23 ALL-M]`** (`16.11x` at $\theta = 1$, `17.01x` at $\theta = 1/2$, `20.59x` ALL-$M \ge 1$) plus temporal-gauge Degree-14 2-link Knabe pair gap on `[0, 0.6650]` (`14*r01 <= 0.990598 < 1`). Physical coupling **`beta = 6.0`**, the remaining intermediate canyon `(1.1170, 18)` (`16.11x` ratio), and the Clay Millennium continuum limit $a \to 0$ remain **EXPLICITLY OPEN** and are **NOT claimed solved**.

## 1. Unified Standalone Lean 4 Verification (`proofs/SU3CanyonWave5UnifiedLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/SU3CanyonWave5UnifiedLaw.lean`
- **Exit Code:** `0` (`0` errors, `0` warnings)
- **Counts:** `33/33` audited declarations verified (`7` UV theorems `uv_thm_01..07`, `7` IR theorems `ir_thm_01..07`, `1` unified canyon closure `canyon_wave5_unified_closure`, and `18/18` broken-model `neg_ctrl_01..18` refuted), `sorry_count: 0`, `native_decide_count: 0`.
- **Axioms (`#print axioms` across all 33 audited declarations):** `#print axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only: `22 []`, `6 [propext, Quot.sound]`, `5 [propext, Classical.choice, Quot.sound]`; **zero `Classical.choice` across all IR `QPos`, unified canyon, and negative-control theorems**), axiom printout SHA-256 `97f04a1f5deb8a670e5cb6f8e16bd115e183975c682d498b35c5b08b94a8402d`.

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

### `omega-inspector scan --strict --json src/omsci_su3_canyon_wave5_sub19_ir1117.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":55,"edges":96,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### `omega-inspector scan --strict --json src/omsci_su3_canyon_wave5_sub19_ir1117_publish.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Cross-Target `omc` Compilation
- Stock default Linux AArch64 (`omc < src/omsci_su3_canyon_wave5_sub19_ir1117.om > /dev/null`): `PASS` (`rc=0`)
- Stock default Linux AArch64 (`omc < src/omsci_su3_canyon_wave5_sub19_ir1117_publish.om > /dev/null`): `PASS` (`rc=0`)
- Apple Silicon macOS (`target a64macos` + ad-hoc `codesign`): `PASS` (`rc=0`)

### Live Witness Engine Output (`./build/omsci_su3_canyon_wave5_sub19_ir1117 < /dev/null`)
```text
OMSC01_SU3_CANYON_WAVE5_SUB19_IR1117_WITNESS
  pillar1_uv_wave5_closures PASS b18_t1=1 b19_t05=1 allM_b23=1 vort22_23_29=1 d504_33_35=1 pei25_30=1 low8=8 div1000=1
  pillar2_ir_wave5_gaps PASS deg14_06650=1 plaq4_11170=1 rungs=11/11 planch450=1 ctrl114_below56=1
  pillar3_dual_canyon_parity PASS ratios=16.11x/17.01x/20.59x_allM boxes=9694068 uv_ir_sha_locked=1
  pillar4_lean4_and_controls PASS lean4=33/33(18_NC) beta6_open=1 nc_runtime=18/18 capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x9b74fd3b1a07e833 root_digest=0x36ab4f019115ac11
OMSC01_SU3_CANYON_WAVE5_SUB19_IR1117_WITNESS: PASS
```

### `omega-inspector verify-capsule` & 1-Bit Tamper Refusal
- Clean capsule (`paper/su3_canyon_wave5_sub19_ir1117.omp`, `672` bytes, `argv[1] == CAPS` bit-exact):
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x9b74fd3b1a07e833","root_digest":"0x36ab4f019115ac11"}
```
- Witness `VERI` check: `VERI_PASS omh08_x0=0x9b74fd3b1a07e833` (`rc=0`).
- Publisher `ZENO` vs `ZEN1` bit-exact parity: `ZENO_ZEN1_PARITY=BIT_EXACT`.
- 1-bit tamper at byte offset 64:
  - `omega-inspector verify-capsule --json`: `rc=61`, `verdict=FAIL`.
  - Witness `VERI` check: `VERI_FAIL rc=61` (`rc=61`).
  - Publisher `TEX1` & `ZENO` fail-closed checks: `rc=61`, `0` bytes emitted.

## 3. Typesetting, Solo Voice, Metadata & Artifact SHA-256 Digest Table

- **Typesetting (`tectonic -X compile paper/su3_canyon_wave5_sub19_ir1117.tex --outdir paper`):** `TECTONIC_RC=0`, `Pages=3`, `OVERFULL_HBOX=0`, `MISSING_CHAR=0` (`paper/su3_canyon_wave5_sub19_ir1117.pdf`, `122,148` bytes).
- **Solo-Author Voice Check (`we|our|us|ourselves`):** `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`.
- **Zenodo Metadata JSON (`jq . paper/su3_canyon_wave5_sub19_ir1117.zenodo.json`):** `JQ_OK=1`.
- **Upstream Wave 5 Verified Transcripts (`experiments/ym_canyon_wave5/CANYON_WAVE5_CERTIFICATES.md`):**
  - UV (`experiments/ym_canyon_wave5/su3_uv_floor_wave5.txt`): `d4f2ce0cc20c19644dfcb1ef63a14c5294d8ffaad61aa6526b412cf8141cd04a` (`ALL_WAVE5_UV_GATES_PASS=1`, `6/6` `NEG_CTRL_W5_1..6` PASS)
  - IR (`experiments/ym_canyon_wave5/su3_ir_gap_plaq4_v5.txt`): `ef7a0ccbc6cb80a367f33e27baef8cd7206163a9002c85143dcb6d8001bdd538` (`SU3_PLAQ4_UNIF_LB_V5_STATUS=PASS`, `11/11` rungs `> 5/6`, `2/2` Deg-14 rungs `< 1`, `4/4` `[S3]` controls PASS)

| File | SHA-256 |
|---|---|
| `proofs/SU3CanyonWave5UnifiedLaw.lean` | `f3fc7a0aab6448547e40d0d2f1d86d0b55b67e81b2cbed526f87809d118d5d8f` |
| `src/omsci_su3_canyon_wave5_sub19_ir1117.om` | `1ab60c786d17e295e75bcc92a95931be02572e998b574c0fdc7c0ad5aef4bed5` |
| `src/omsci_su3_canyon_wave5_sub19_ir1117_publish.om` | `74b29ac08b23f860a4ff003a0006435610a04bb05075f1c6f6d8dc6fe296fd99` |
| `paper/su3_canyon_wave5_sub19_ir1117.omp` | `3ba01564fb8f1b9ddfdf99df7c06b131a53abb2ce80f7c05715f21931bc4d2be` |
| `paper/su3_canyon_wave5_sub19_ir1117.tex` | `a7daeabfc90f45e75feb31f51e0ba7ef6a0820b41e6bd2fb18657feeb49692c2` |
| `paper/su3_canyon_wave5_sub19_ir1117.pdf` | `93b5114c88cfe21d16cc1c63b77bba5f4a4c2efb9646a428ef06b6a20793a5a6` |
| `paper/su3_canyon_wave5_sub19_ir1117.zenodo.json` | `52b7de52032d9e135ab87de1567fa0ced312959f9f8c7eb26843529ec812b581` |
| `paper/su3_canyon_wave5_sub19_ir1117.cff` | `23454faa33a51818f11a268696bd11ab4675a3d9192dd315b825a826f1830de0` |
