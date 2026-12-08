---
audit_metadata:
  paper_id: paper529_general_relativity_blackholes
  stem: general_relativity_blackholes
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/GeneralRelativityBlackHoleLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 78
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_superextremal_naked_singularity
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_schwarzschild_r5_unstable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_schwarzschild_r25_no_circular_orbit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_photon_sphere_not_at_4M
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_photon_sphere_not_stable
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_shadow_not_5M
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_schw_efficiency_below_6pct
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_ibco_not_at_5M
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_kretschmann_horizon_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_newton_bending_not_gr
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_penrose_30pct_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_christodoulou_below_half_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_extremal_prograde_isco_not_2M
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_extremal_retrograde_isco_not_6M
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_15_extremal_prograde_not_le_7x_schw
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_16_kerr_photon_extremal_not_3M
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #529 — `general_relativity_blackholes`

- **Title:** Exact Zero-Float General Relativity Black Hole Certification: Schwarzschild and Kerr Horizons, Bardeen-Press-Teukolsky ISCO Quartic, Equatorial Photon-Orbit Cubic, Penrose Extraction Bound, and 78-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos` plus default Linux AArch64 stock-`omc` cross-compilation PASS; zero GPU claims; zero C/GCC/libc/CUDA/Wolfram).

## 1. Formal Lean 4 Verification (`proofs/GeneralRelativityBlackHoleLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/GeneralRelativityBlackHoleLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `78/78` theorems verified (`62` universal & exact-bracket General Relativity theorems + `16/16` formal broken-model `neg_ctrl_01..16` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (`24/78` theorems depend on `[]` — zero axioms).
- **SHA-256 (`proofs/GeneralRelativityBlackHoleLaw.lean`):** `ae37a6af238fcfcda5d2aafe2532c36fd37a1d8575fcfb07a3d2e02f94db1e17` (byte-identical copy of `experiments/general_relativity_blackholes/GeneralRelativityBlackHoleLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":76,"edges":162,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_general_relativity_blackholes.om`, default Linux AArch64 `omc` compile PASS)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":21,"edges":31,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_general_relativity_blackholes_publish.om`, default Linux AArch64 `omc` compile PASS)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x14407195d00c8b42","root_digest":"0x66d6d7146cd06142"}
```
(`paper/general_relativity_blackholes.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_general_relativity_blackholes < /dev/null`)

```text
OMSC01_GENERAL_RELATIVITY_BLACKHOLES_WITNESS
  pillar1_schwarzschild_weakfield PASS r_ph=3M b_c=5.19615242..43 r_isco=6M eta=5.719095..96% r_ibco=4M K2M=3/4M^4 merc=42.9806..07 bend=1.751190..91
  pillar2_kerr_horizons_bpt_isco PASS pyth=8 irrat=4 ergo=PASS ext_pro=1M(42.264973..74%>7.39x) ext_ret=9M(3.774955..56%) bpt_spins=10/10 thorne_0998=32.099416..17%
  pillar3_photon_cubic_penrose PASS ext_ph=1M,4M ph_spins=10/10 penrose_max=29.289321..22% pyth_penrose=6/6
  pillar4_neg_controls_lean4_guards PASS lean4=78/78(16_NC) nc_runtime=16/16 checks=59/59 guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x14407195d00c8b42 root_digest=0x66d6d7146cd06142
OMSC01_GENERAL_RELATIVITY_BLACKHOLES_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Scope Boundaries

- `proofs/GeneralRelativityBlackHoleLaw.lean`: `ae37a6af238fcfcda5d2aafe2532c36fd37a1d8575fcfb07a3d2e02f94db1e17`
- `src/omsci_general_relativity_blackholes.om`: `27d3df0c446a610062e01811f0e4ce173a8af056f67734a00dadeea40f0b73f9`
- `src/omsci_general_relativity_blackholes_publish.om`: `da4c5a4199ea53ddc04764202594856e1b16acd2ac958d1fbcc751206d80edaf`
- `paper/general_relativity_blackholes.omp` (`672` bytes): `0d218a73b4bfbab633f619ea2d83e066ed39e3d008ce15052777e9a42abb5ccf` (`CAPS` stdout SHA-256 identical)
- `paper/general_relativity_blackholes.tex`: `a3e2a35d1b0d524e093f14de103af7397233706f2327ee749878cfc0c07d273f`
- `paper/general_relativity_blackholes.pdf`: `4df19b648633d061cad9f35cc770205a4d61249bcfc10ce23a5a5afcc83bceff` (`tectonic`, 3 pages, `OVERFULL_HBOX=0`)
- `paper/general_relativity_blackholes.zenodo.json`: `15b0a3c041f220aa3e414ca3f55c73f28b29704482d851151bf46a1568c77527` (`jq .` valid, `ZENO` and `ZEN1` identical)
- `paper/general_relativity_blackholes.cff`: `5c2a0fcf72c21cdfa23bb392dab5c6e21764a6e4960d41d3806bb36736da85a3`
- **Source & Experiment Parity (`experiments/general_relativity_blackholes/`):**
  - `gr_blackhole_cert.om`: `94c690b470c882c17c5cf38ae88f368add0257ad4a777375a501c5d2713fee33` (`omega-inspector --strict CLEAN`, `53` functions, `max_regs=11`, `reg_warn=0`, `spill_regs=0`, `59/59` PASS)
  - `verify_gr_exact.py`: `fed788cc7f9ce59356f6896a08887e856d65390839d81eb75fd9204d853fbecd` (`CROSS_CHECK_PASS pass_lines=59 neg_ctrls=16 fail_lines=0`)
- **Honest Claim-to-Proof Scope:** `CPU_HOST_VERIFIED` (zero GPU claims). Nonlinear black-hole stability (Dafermos–Holzegel–Rodnianski–Taylor / Klainerman–Szeftel), weak cosmic censorship in full Einstein–matter PDE dynamics, and quantum Hawking evaporation remain outside this exact algebraic stationary-spacetime geodesic and mechanics certification.
