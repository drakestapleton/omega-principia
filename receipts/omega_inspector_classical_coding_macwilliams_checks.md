---
audit_metadata:
  stem: classical_coding_macwilliams
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/ClassicalCodingMacWilliamsLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 155
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: ClassicalCodingMacWilliams.neg_ctrl_01_binary_23_13_7_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_02_ternary_11_7_5_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_03_binary_7_5_3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_04_binary_15_12_3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_05_binary_10_4_6_plotkin_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_06_binary_linear_10_4_6_griesmer_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_07_binary_mds_5_3_3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_08_rs17_16_4_14_singleton_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_09_binary_8_5_4_plotkin_boundary_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_10_golay24_1bit_flip_breaks_self_duality
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_11_golay24_1bit_flip_breaks_typeII
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_12_golay24_wrong_weight_breaks_macwilliams
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_13_ter_golay12_1trit_flip_breaks_self_duality
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_14_ter_golay12_wrong_weight_breaks_macwilliams
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_15_wrong_gleason_const_golay24_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: ClassicalCodingMacWilliams.neg_ctrl_16_rm25_1bit_flip_breaks_self_duality
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `classical_coding_macwilliams` (Paper #530)

- **Title:** Exact Classical Algebraic Coding Theory: Universal Bounds, Perfect Golay and Reed-Muller Codes, Reed-Solomon MDS, MacWilliams-Gleason Duality, and 155-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** The full Tietäväinen–van Lint classification theorem proving that no other nontrivial perfect codes exist over arbitrary prime-power alphabets (requiring Lloyd's polynomial theorem) is **outside this scope** and is **explicitly NOT claimed**. The universal Singleton, Hamming (Sphere-Packing, plus universal binary Hamming `[2^r-1, 2^r-1-r, 3]` perfectness), Plotkin (`2d > n` and `2d = n` boundary `|C| <= 2n`), and Griesmer bounds, all `7` MacWilliams dualities (`10` directed transforms), all `3` Gleason identities, and all `16` concrete code parameter & enumerator certificates are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_classical_coding_macwilliams.om` | `CLEAN` | `0` | `143` | `11` | `0` | `0` | `0` | `0` | `PASS` (`46664` B) | `fb61cdf83ee0fcbb06cc76f02c6e33041860e0584a8c9a5f94f5549b34cba072` |
| `src/omsci_classical_coding_macwilliams_publish.om` | `CLEAN` | `0` | `24` | `9` | `0` | `0` | `0` | `0` | `PASS` (`29192` B) | `f86702e4b2e8ba43b84e23837443f3988e548619061693eb223ee6180b38cadf` |
| `experiments/classical_coding_macwilliams/coding_macwilliams_cert.om` | `CLEAN` | `0` | `109` | `11` | `0` | `0` | `0` | `0` | Reference source | `a72fad7afc4a1590393648264aadc5231ea6e5f2bdc7e8b5f8eb9a6f0051a575` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/classical_coding_macwilliams.omp` (`672` bytes, SHA-256 `c1bac623210600d61963636e999ba5c09d7b154331a22e2ce8bfbf6c05197909`)
- **`omh08_x0`:** `0x4a37bbec844b8646`
- **`root_digest`:** `0x348457a72999dec1`
- **`receipt_fnv64`:** `936641965333426497`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x4a37bbec844b8646` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_classical_coding_macwilliams.om`:**
  - Binary Hamming & Simplex: `[7,4,3]` (`A_3=7, A_4=7`), `[7,3,4]` (`A_4=7`), Type-II Extended `[8,4,4]` (`A_4=14`, `4|w`), `[15,11,3]` (`A_3=35, A_7=435`), `[15,4,8]` (`A_8=15`); all orthogonality/self-duality checks `0` errors.
  - Binary & Ternary Golay: Perfect `[23,12,7]` (`253, 506, 1288, 1288`), Type-II `[24,12,8]` (`759, 2576, 759`, `4|w`), Perfect `[11,6,5]_3` (`132, 132, 330, 110, 24`), Type-III `[12,6,6]_3` (`264, 440, 24`, `3|w`).
  - Reed-Muller: `RM(1,4)` (`A_8=30`), `RM(2,4)` (`A_4=140, A_8=870`), `RM(1,5)` (`A_16=62`), and exhaustive `65,536`-codeword Type-II `RM(2,5)` `[32,16,8]` (`620, 13888, 36518, 13888, 620`, `4|w`).
  - Reed-Solomon MDS over `F_17` (`alpha=3`): `[16,4,13]_17`, `[16,8,9]_17`, `[16,12,5]_17` (`orth=0`, `15/15` exact `(d-1)`-erasure Lagrange recoveries).
  - Exact 2-limb Base-`10^15` BigInt MacWilliams duality across all `7` dual pairs (`10` directed transforms, `0` mismatches) and `3` exact Gleason decompositions (`Golay24: 42`, `RM(2,5): 56`, `TerGolay12: 24`, `0` mismatches).
  - Universal Bounds across all `16` codes: `16/16` pass (`4` Hamming perfect, `3` Singleton MDS, `5` Plotkin, `11` Griesmer).
  - `16/16` runtime negative controls PASS.
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/classical_coding_macwilliams/verify_coding_exact.py` (SHA-256 `cb5b28d0869da37ac899fb0f441538cf8a0cb63b3e998a066602170d079bab32`): `OM-2 vs Python exact cross-check: 28/28 fields EXACT MATCH (receipt_fnv64=936641965333426497)`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/ClassicalCodingMacWilliamsLaw.lean` (SHA-256 `0a7cb137f319d95d061b58f5378dbc788166ebb7c16c62b6f12a54fa832e266b`)
- **Command:** `lean -DwarningAsError=true proofs/ClassicalCodingMacWilliamsLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `155/155` verified theorems (`139` universal/structural/certificate theorems + `16` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`155/155` theorems, standard core axioms only; universal Singleton, Hamming, Griesmer, and bound-derived negative controls use `[propext, Classical.choice, Quot.sound]`, universal Plotkin bounds use `[propext, Quot.sound]`, and all MacWilliams and Gleason theorems use `[propext]` only).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/classical_coding_macwilliams.omp` | `672` B, `verify-capsule rc=0` | `c1bac623210600d61963636e999ba5c09d7b154331a22e2ce8bfbf6c05197909` |
| `paper/classical_coding_macwilliams.tex` | `PLURAL_PRONOUN_COUNT=0` | `a065303b7129b66591643a13d6a5431779aae218526df1975043e213dea802fe` |
| `paper/classical_coding_macwilliams.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `40a3265a09168b277d79188e20e1c0549d88fc5fdfce3e702493c23e9d25495e` |
| `paper/classical_coding_macwilliams.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `790a2439a20038df97822dc832faf5a2a4dd5f964070d0d0001f42a046e7deda` |
| `paper/classical_coding_macwilliams.cff` | `PLURAL_PRONOUN_COUNT=0` | `539321c34561d155bc93723d606ef06d2b6323c0a205c508be7b6f29af7d9fb9` |
