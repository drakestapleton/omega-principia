---
audit_metadata:
  paper_id: paper522_spectral_ramanujan_expanders
  stem: spectral_ramanujan_expanders
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/SpectralRamanujanLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 90
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_disconnected_2K4_fails_ramanujan
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_disconnected_2K4_fails_cheeger
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_K33_bipartite_trivial_neg_eig
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_cycles_C6_C8_boundary
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_broken_srg_feasibility
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_broken_srg_integrality
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_tampered_petersen_breaks_srg
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_petersen_sub_ramanujan_eml_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_hoffman_singleton_sub_ramanujan_eml_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_connected_dumb12_fails_ramanujan
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_alon_boppana_forbids_super_expander
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_paley_q1_fails_ramanujan_threshold
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_degenerate_pg2_q0_zero_margin
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_shrikhande_not_triangle_free
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #522 — `spectral_ramanujan_expanders`

- **Title:** Exact Algebraic Ramanujan Expanders, Universal Expander Mixing & Discrete Cheeger Laws, Alon-Boppana Closed-Walk Trace Bounds, and 90-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; Linux AArch64 ELF cross-compile verified via default `omc`; zero GPU claims; zero C/GCC/libc/CUDA/Wolfram).
- **Honest Claim-to-Proof Boundary:** Certifies finite algebraic SRGs (Petersen, Clebsch, Shrikhande, Schlafli, Hoffman-Singleton, Higman-Sims), the infinite Paley family $P(q)$ ($q=4t+1\ge 5$, explicitly matrix-verified for $q\in\{5,13,17,29,37,41,53,61\}$), bipartite projective-plane incidence graphs $PG(2,q)$ ($q\ge 2$, matrix-verified for $q\in\{2,3,4\}$), and universal exact-integer Expander Mixing Lemma, Discrete Cheeger, and Alon-Boppana closed-walk trace inequalities; does **NOT** establish general non-bipartite $d$-regular Ramanujan graph existence for arbitrary composite $d-1$ (which remains open).

## 1. Formal Lean 4 Verification (`proofs/SpectralRamanujanLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/SpectralRamanujanLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `90/90` public theorems (`+ 2` private helper lemmas = `92` total theorem declarations, including `14/14` broken-model `neg_ctrl_01..14` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Quot.sound]` only (`28/90` public theorems depend on `[]` — zero axioms).
- **SHA-256 (`proofs/SpectralRamanujanLaw.lean`):** `fb34996d4139d061ac0bf1c792f4ecf5683b14f2c4316e1e7268dc64d0c46464` (byte-identical copy of `experiments/spectral_ramanujan_expanders/SpectralRamanujanLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":101,"edges":221,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_spectral_ramanujan_expanders.om` — Linux AArch64 default `omc` compile: `PASS`, ELF 64-bit ARM aarch64)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":22,"edges":34,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_spectral_ramanujan_expanders_publish.om` — Linux AArch64 default `omc` compile: `PASS`, ELF 64-bit ARM aarch64)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x985cf1b5a0abe256","root_digest":"0x124d2a273bfa5e5f"}
```
(`paper/spectral_ramanujan_expanders.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Publisher (`TEX1`, `ZENO`, `CFF1` on tampered capsule): `rc=61`, `0` bytes emitted
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`

## 3. Witness Engine Output (`./build/omsci_spectral_ramanujan_expanders < /dev/null`)

```text
OMSC01_SPECTRAL_RAMANUJAN_EXPANDERS_WITNESS
  pillar1_srg_and_paley PASS flagship=3112(hs_girth5=PASS) paley8=10904 norm_sum=448672
  pillar2_pg2_and_eml_cheeger PASS pg2=2636 eml_cheeger=102(hs_I15_sat=2480625,paley17_Zsqrt17=PASS)
  pillar3_alon_boppana_traces PASS graphs=8 pos_entries=16652 tr4_ge_nT4=PASS tr6_ge_nT6=PASS
  pillar4_neg_ctrls_and_lean4 PASS nc_runtime=14/14 tot_entries=19737 tot_eml=107 lean4=90/90(14_NC) guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x985cf1b5a0abe256 root_digest=0x124d2a273bfa5e5f
OMSC01_SPECTRAL_RAMANUJAN_EXPANDERS_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Independent Cross-Check

- `proofs/SpectralRamanujanLaw.lean`: `fb34996d4139d061ac0bf1c792f4ecf5683b14f2c4316e1e7268dc64d0c46464`
- `src/omsci_spectral_ramanujan_expanders.om`: `a10ec2f53a18d4ac91da411dc692825b7eaa9d3f8a4e01c13ec833eb18610ca9`
- `src/omsci_spectral_ramanujan_expanders_publish.om`: `b63f95b4c4cf754c7625d429bbea29ed5190802da67e70919665b91a0624c334`
- `paper/spectral_ramanujan_expanders.omp` (`672` bytes): `c30c5318ff930cc6f6d0fd8901ffe9a9e9e6a3a63c5aa806e0be3d4e7792fd53` (`CAPS` stdout and `argv[1]` file bit-exact)
- `paper/spectral_ramanujan_expanders.tex`: `0daf8bf0cdcbf64e01e064c37c6afe14d09b741912cdd710bee159441f7424f0`
- `paper/spectral_ramanujan_expanders.pdf`: `860d91dd1be7ff3cdebb77513bcaf11da9f1c09f8bfad776a298293cd29dac65` (`tectonic`, `OVERFULL_HBOX=0`)
- `paper/spectral_ramanujan_expanders.zenodo.json`: `adcb2d040be6f7cbde0a8ceab34a33da0fbc5aeb45a953ce44f672b26b7ecfe3` (`jq .` valid)
- `paper/spectral_ramanujan_expanders.cff`: `2e1bb5422aead426a79b360969105aca7abe4a0b4a0ec9fbc40f5fe6aa7f8331`
- **Source & Independent Exact-Integer Oracle:**
  - `experiments/spectral_ramanujan_expanders/ramanujan_expander_cert.om`: `26cdd64d235bae9c9420b35b312a863bb07b988d46ab12e1cdf0d56e169db505` (`42/42` checks PASS, `19,737` total matrix entries, `107` EML evaluations)
  - `experiments/spectral_ramanujan_expanders/verify_ramanujan_exact.py`: `0cdbf1712eaef34d9dcbadef0b2590cdc7dc7ff6a2c2548e797be6d5c20cd327` (`PYTHON_ORACLE_VERDICT=ALL_EXACT_MATCH` — Kneser `KG(5,2)` Petersen, projective-coordinate `PG(2,2..4)`, exhaustive `1,022`-subset Petersen EML saturation ratio `4`, Hoffman-Singleton `I_15` saturation, `256` Paley(17) $\mathbb{Z}[\sqrt{17}]$ pairs, `14/14` NCs)
