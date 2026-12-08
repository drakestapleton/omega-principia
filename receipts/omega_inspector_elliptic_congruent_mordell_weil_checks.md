---
audit_metadata:
  paper_id: paper523_elliptic_congruent_mordell_weil
  stem: elliptic_congruent_mordell_weil
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/EllipticCongruentLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 83
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_broken_pythagoras_fails_curve
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wrong_area_fails_curve
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_zagier_157_c_tamper
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_zagier_157_d_tamper
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2torsion_origin_degenerate
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2torsion_pos_n_degenerate
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2torsion_neg_n_degenerate
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_off_curve_point_n5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_tampered_doubling_y2_n5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_degenerate_z0_fails_curve
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_tunnell_zero_not_unconditional_bsd
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2torsion_collapses_reverse_triangle
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_isosceles_right_triangle_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_area1_fermat_and_tunnell_agree
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_area2_fermat_and_tunnell_agree
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #523 — `elliptic_congruent_mordell_weil`

- **Title:** Congruent Numbers, Mordell-Weil Point Doubling on E_n, Zagier's 48-Digit n=157 Witness, Exhaustive Tunnell Counts (n <= 200), and 83-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos` execution + default Linux AArch64 `omc` compilation PASS; zero GPU claims; zero C/GCC/libc/CUDA/Wolfram).

## 1. Formal Lean 4 Verification (`proofs/EllipticCongruentLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/EllipticCongruentLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `83/83` public theorems verified (`+2` private helper lemmas `int_natAbs_mul_self`, `nat_pow4_eq` = `85` total declarations): `9` elementary number theory & Pythagorean parametrization theorems + `5` self-contained Fermat infinite descent theorems (`x^4+y^4!=z^2`, FLT exponent 4, `x^4-y^4!=z^2`, `¬IsCongruent 1`, `¬IsCongruent 2`) + `10` universal elliptic curve $E_n$, projective doubling closure, 2-torsion classification, and non-order-3 / non-order-4 theorems + `27` concrete congruent number certificates (`25` square-free values `5..78` + `congruent_157_zagier` + `congruent_157_elliptic_and_doubling`) + `17` exact kernel-checked Tunnell ternary quadratic form counts + `15/15` broken-model `neg_ctrl_*` refuted.
- **Hygiene:** `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (`21` theorems depend on `[]` — zero axioms, including `congruent_157_zagier`, all `17` Tunnell counts, `neg_ctrl_zagier_157_c_tamper`, `neg_ctrl_zagier_157_d_tamper`, and `neg_ctrl_tunnell_zero_not_unconditional_bsd`).
- **SHA-256 (`proofs/EllipticCongruentLaw.lean`):** `fe3435f3700ca65a13c5799347069f5d28669239688fc739d08c03d8964c1b17` (byte-identical copy of `experiments/elliptic_congruent_mordell_weil/EllipticCongruentLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":86,"edges":173,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_elliptic_congruent_mordell_weil.om` — Linux AArch64 default `omc` compile PASS)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":24,"edges":38,"max_regs":8,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_elliptic_congruent_mordell_weil_publish.om` — Linux AArch64 default `omc` compile PASS)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xa39d4ad251ac708b","root_digest":"0x3f1c9f714a4d80d7"}
```
(`paper/elliptic_congruent_mordell_weil.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_elliptic_congruent_mordell_weil < /dev/null`)

```text
OMSC01_ELLIPTIC_CONGRUENT_MORDELL_WEIL_WITNESS
  pillar1_26_congruent_bijection_2P PASS count=26 zagier157=48d peak_limbs=317(2534d/2816d) hash=860046084
  pillar2_exhaustive_tunnell_200 PASS sqf=122 tunnell_zero=73 uncond_noncong=49 sum_AC=712 sum_BD=1404 hash=515469637
  pillar3_runtime_neg_controls PASS nc_runtime=14/14 mask=0x3fff tunnell_agree_26=PASS
  pillar4_lean4_and_capsule_guards PASS lean4=83/83(15_NC,0_sorry,0_native_decide) guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0xa39d4ad251ac708b root_digest=0x3f1c9f714a4d80d7
OMSC01_ELLIPTIC_CONGRUENT_MORDELL_WEIL_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Claim-to-Proof Boundaries

- `proofs/EllipticCongruentLaw.lean`: `fe3435f3700ca65a13c5799347069f5d28669239688fc739d08c03d8964c1b17`
- `src/omsci_elliptic_congruent_mordell_weil.om`: `6b4a9e8c4ff3096123e45f12976b1a2e21707c76bf8db5f929a8a86a84cbee88`
- `src/omsci_elliptic_congruent_mordell_weil_publish.om`: `d20089b9aed205b061c3e5a2de6130f4346175b69d0ee775ffa91f7a2c9554fa`
- `paper/elliptic_congruent_mordell_weil.omp` (`672` bytes): `5d0accaba239105647fefeb2eda9c1a5cf9ff01b372661eda058a1ccc2f35a9b` (`CAPS` stdout SHA-256 identical)
- `paper/elliptic_congruent_mordell_weil.tex`: `4e56a388f56aade529dd1739dcffa476e48eb9520922cc8791fa425b45d10b18`
- `paper/elliptic_congruent_mordell_weil.pdf`: `a5fb29e336336662c2741e7d43b5363fe308f1b8550d461cf032faa39b2740ba` (`tectonic`, `OVERFULL_HBOX=0`)
- `paper/elliptic_congruent_mordell_weil.zenodo.json`: `56f834a5f7969673f986902a4cb7c9cfddb8342ee100abe0579c8cced3e8716d` (`jq .` valid)
- `paper/elliptic_congruent_mordell_weil.cff`: `832c1ad6db54ba7f0c3857dddd93fd283744a3cc1effbb8e143372da5d33502c`
- **Source & Experiment Cross-Check (`experiments/elliptic_congruent_mordell_weil/`):**
  - `elliptic_congruent_cert.om`: `5fd49a04199a635b09bc538f99c7a723a9e7f774cc39bd5cc6e37bd96ad2bfbc` (`OM2_VERDICT=PASS`, `witness_hash_mod=860046084`, `tunnell_hash_mod=515469637`, `14/14` NCs)
  - `verify_elliptic_congruent.py`: `9dfdf999ee367a015e1f6998953c4ddc8e5aba60c1f3bbd7b46249b94802eb7e` (`PYTHON_ORACLE_VERDICT=PASS`, exact parity on all 26 witnesses, all 122 Tunnell counts, and `14/14` NCs)
- **Honest Claim-to-Proof Boundary:** All computations are `CPU_HOST_VERIFIED` (zero GPU claims). Fermat's infinite descent for `n=1` and `n=2`, all 26 explicit square-free congruent number witnesses (including Zagier's 48-digit `n=157`), exact projective point doubling `2P ∈ E_n` (peaking at `317` Base-$10^8$ limbs / `2,534` exact decimal digits / `2,536`-digit limb span inside the `2,816`-digit register file), and Tunnell's forward non-congruence theorem (`2A_n != B_n` or `2C_n != D_n`, proving `49` square-free integers $\le 200$ unconditionally non-congruent) are **100% unconditional**. The converse of Tunnell's theorem (Tunnell-zero $\implies$ congruent) depends on the weak Birch and Swinnerton-Dyer (BSD) conjecture, which remains **OPEN** and is explicitly represented as an unassumed boundary via `neg_ctrl_tunnell_zero_not_unconditional_bsd`.
