---
audit_metadata:
  paper_id: paper508_su3_canyon_wave4_sub20_ir1096
  stem: su3_canyon_wave4_sub20_ir1096
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/SU3CanyonWave4UnifiedLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 65
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: SU3UVFloorWave4.neg_ctrl_01_physical_beta6_strictly_open
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3UVFloorWave4.neg_ctrl_02_low_beta_12_and_supercritical_plf_fail
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3UVFloorWave4.neg_ctrl_03_dropping_traceless_breaks_su3_identities
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3UVFloorWave4.neg_ctrl_04_weyl_dim_30_and_dropped_low_irreps_fail
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3UVFloorWave4.neg_ctrl_05_r0_four_breaks_parallelogram_positivity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3UVFloorWave4.neg_ctrl_06_supercritical_2sp_fp_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_01_trace_floor_tight
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_02_v8_concave_constant_sharp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_03_v6_concave_constants_sharp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_04_v3_rank1_endpoint_required
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_05_invalid_Z2p_prior_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_06_invalid_V33p_prior_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_07_omitting_2G_le_3smax_breaks_monotonicity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_08_deg14_pair_fails_on_R2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_09_honest_control_11300_below_5_6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_10_missing_rung_breaks_cover
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_11_tampered_m1_c0L_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_12_l2_orthogonality_strictly_tighter_than_cs
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_13_plancherel_floor_200_sharp
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3IRGapPlaq4V4.neg_ctrl_14_open_canyon_beta6_outside_ir_cert
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: SU3CanyonWave4Bridge.neg_ctrl_15_unified_open_canyon_beta6_strictly_inside
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #508 — `su3_canyon_wave4_sub20_ir1096`

- **Title:** 4D SU(3) Yang-Mills Unconditional Canyon Wave 4 Dual-Side Assault: Sub-20 Coupled UV Floors (`beta >= 19 / 20 / 25 ALL-M`) and Full-Hilbert-Space IR Spectral Gaps (`[0, 0.6500]` Deg-14 & `[0, 1.0960]` 4-Link Plaquette) in Pure Seeded Omega and Standalone Lean 4
- **Author:** M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes)
- **Hardware / Execution Scope:** `CPU_ONLY` (Apple Silicon MacBook `a64macos` + DGX Spark 20-core Grace `aarch64`), `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A` (zero GPU claims, zero C/GCC/libc/Python/CUDA/Wolfram/Monte Carlo).
- **Honest Claim Boundary:** Fixed-spacing ($a > 0$) 4D $SU(3)$ Wilson lattice canyon narrowed to **`[1.0960, 19 / 20 / 25 ALL-M]`** (`17.34x` at $\theta = 1$, `18.25x` at $\theta = 1/2$, `22.81x` ALL-$M \ge 1$) plus temporal-gauge Degree-14 2-link Knabe pair gap on `[0, 0.6500]`. Physical coupling **`beta = 6.0`**, the finite crossover canyon `(1.0960, 19 / 20 / 25 ALL-M)`, and the Clay Millennium continuum limit $a \to 0$ remain **EXPLICITLY OPEN**.

## 1. Unified Standalone Lean 4 Verification (`proofs/SU3CanyonWave4UnifiedLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/SU3CanyonWave4UnifiedLaw.lean`
- **Exit Code:** `0` (`0` errors, `0` warnings)
- **Counts:** `65/65` theorems verified (`23` in `SU3UVFloorWave4`, `39` in `SU3IRGapPlaq4V4` with zero `Classical.choice`, `3` in `SU3CanyonWave4Bridge` with zero `Classical.choice`), `21/21` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`.
- **Axioms (`#print axioms` across all 65 theorems):** `#print axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only: `30 []`, `1 [propext]`, `26 [propext, Quot.sound]`, `8 [propext, Classical.choice, Quot.sound]`), axiom printout SHA-256 `e5b2bd845dc8f3fb2a6bcbfe9eb8a8f88e77e2268a33bbbe04a956fb1d2c4a75`.

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

### `omega-inspector scan --strict --json src/omsci_su3_canyon_wave4_sub20_ir1096.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":51,"edges":88,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### `omega-inspector scan --strict --json src/omsci_su3_canyon_wave4_sub20_ir1096_publish.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Live Witness Engine Output (`./build/omsci_su3_canyon_wave4_sub20_ir1096 < /dev/null`)
```text
OMSC01_SU3_CANYON_WAVE4_SUB20_IR1096_WITNESS
  pillar1_uv_wave4_closures PASS allM_b25=1 L4_b21=1 Linf_b20=1 sub20_b19=1 d504_fp_b33=1 weyl_lt10=6
  pillar2_ir_wave4_gaps PASS deg14_06500=1 plaq4_10960=1 rungs=9/9 l2orth=1 planch200=1 ctrl113_below56=1
  pillar3_dual_canyon_parity PASS ratios=17.34x/18.25x/22.81x_allM boxes=3698280 uv_ir_parity=BIT_EXACT
  pillar4_lean4_and_controls PASS lean4=65/65(21_NC) beta6_open=1 nc_runtime=16/16 capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x2f120dc89a776647 root_digest=0x6b63b0138332dc7e
OMSC01_SU3_CANYON_WAVE4_SUB20_IR1096_WITNESS: PASS
```

### `omega-inspector verify-capsule` & 1-Bit Tamper Refusal
- Clean capsule (`paper/su3_canyon_wave4_sub20_ir1096.omp`, `672` bytes):
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x2f120dc89a776647","root_digest":"0x6b63b0138332dc7e"}
```
- Witness `VERI` check: `VERI_PASS omh08_x0=0x2f120dc89a776647` (`rc=0`).
- 1-bit tamper at byte offset 64:
  - `omega-inspector verify-capsule --json`: `rc=61`, `verdict=FAIL`.
  - Publisher `TEX1` fail-closed check: `rc=61`, `0` bytes emitted.

## 3. Typesetting, Solo Voice, Metadata & Artifact SHA-256 Digest Table

- **Typesetting (`tectonic -X compile paper/su3_canyon_wave4_sub20_ir1096.tex`):** `TECTONIC_RC=0`, `OVERFULL_HBOX=0` (`paper/su3_canyon_wave4_sub20_ir1096.pdf`, `123,754` bytes).
- **Solo-Author Voice Check (`we|our|us|ourselves`):** `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`.
- **Zenodo Metadata JSON (`jq . paper/su3_canyon_wave4_sub20_ir1096.zenodo.json`):** `JQ_OK=1`.
- **Upstream Wave 4 Bit-Exact `.out` Parity (`experiments/ym_canyon_wave4/CANYON_WAVE4_CERTIFICATES.md`):**
  - UV (`su3_uv_floor_wave4_joint_closure.txt`, MacBook `a64macos` == Spark `aarch64`): `e435437a763772ab29f9c908b6563194683f5a0ed88c2ea7b91056b1031d9e1c`
  - IR (`su3_ir_gap_plaq4_v4_spark20.txt`, MacBook `W=1` == Spark 20-core Grace `W=20`): `fb8cbd8d422ed8901c5a526c7892d749a5b468f59f3d878398cafc2f491323b6`

| File | SHA-256 |
|---|---|
| `proofs/SU3CanyonWave4UnifiedLaw.lean` | `aa0aa9fb0d0a27ef9220fac504555d8d559728bd389fc2a64c650e896acf3660` |
| `src/omsci_su3_canyon_wave4_sub20_ir1096.om` | `66029e91051086a9c8588a9c3fbecb564b2cfecb7c2e33c0c47175c7da358679` |
| `src/omsci_su3_canyon_wave4_sub20_ir1096_publish.om` | `c53c7d8787fb31c3f02d305e5adebc130317bac384a4063f790a375b0927decd` |
| `paper/su3_canyon_wave4_sub20_ir1096.omp` | `9fbd826271e453f8c35286736f9bdab223622f711e636396b43bacca67e48cc2` |
| `paper/su3_canyon_wave4_sub20_ir1096.tex` | `f2bfa4a1aa88963c7810bc28397e4a905bfeab19e330b6272aaa895a2acb31c6` |
| `paper/su3_canyon_wave4_sub20_ir1096.pdf` | `808eeac78d26a21446b2f4ae495fe34501162dc7a6a16b7c578e451e4cbfc236` |
| `paper/su3_canyon_wave4_sub20_ir1096.zenodo.json` | `c214ea1da4ebab2e0494b346c544530a72d285363b0fc11f442e9774173373ca` |
| `paper/su3_canyon_wave4_sub20_ir1096.cff` | `1ee73348590e2d65e290e75a7f37a24336db79de6ee9acf57395d338e7080b9f` |
