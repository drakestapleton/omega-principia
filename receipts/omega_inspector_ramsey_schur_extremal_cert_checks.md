---
audit_metadata:
  stem: ramsey_schur_extremal_cert
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/RamseySchurExtremalLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 87
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: RamseySchurExtremal.neg_ctrl_01_c5_plus_v6_forces_k3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_02_paley17_flip_edge_creates_k4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_03_paley17_delete_edge_creates_i4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_04_z8_flip_edge_creates_k3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_05_z13_flip_edge_creates_k3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_06_z24_flip_edge_creates_k4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_07_schur_k2_n5_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_08_schur_wrong_lift_3m_plus_2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_09_schur_s4_corrupt_one_breaks
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_10_vdw_w23_extend_to_9_breaks
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_11_vdw_w24_flip_bit_breaks
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_12_vdw_w33_corrupt_one_breaks
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_13_vdw_w25_flip_bit_breaks
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_14_ramsey_parity_needs_even
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: RamseySchurExtremal.neg_ctrl_15_paley41_has_k5
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `ramsey_schur_extremal_cert` (Paper #526)

- **Title:** Exact Ramsey, Schur, and Van der Waerden Extremal Certificates via Pure Seeded OM-2 and 87-Theorem Zero-Sorry Standalone Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Exact value of `R(5,5)` (`[43, 46]`), Heule (2018) 2-PB SAT upper bound `S(5) <= 160` (I certify `S(5) >= 133` and `S(5) >= 144` without overclaiming `160`), and `W(2,5) <= 178` (I certify the exact optimal witness `W(2,5) > 177`) are **explicitly NOT claimed**; every reported witness and exhaustive upper bound is 100% machine-checked.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_ramsey_schur_extremal_cert.om` | `CLEAN` | `0` | `90` | `10` | `0` | `0` | `0` | `0` | `PASS` (`36776` B) | `250e1c3ad732d3a3d0a051da246a568dbb065222906a92ea4524a4a37d5acecf` |
| `src/omsci_ramsey_schur_extremal_cert_publish.om` | `CLEAN` | `0` | `24` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30780` B) | `10001bdf4234c0d436e761529b68b6992304c971735d14b4ef3043fa4fa2875c` |
| `experiments/ramsey_schur_extremal_cert/ramsey_schur_cert.om` | `CLEAN` | `0` | `47` | `14` | `2` | `0` | `0` | `0` | Reference source | `39cf4ea7153d552df510229c16dfab9ec6b2ada518354b0744a44aac3e113245` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/ramsey_schur_extremal_cert.omp` (`672` bytes, SHA-256 `aa38bd0900a51c039d0a6e2d69912775e1d52310dab156abfa90ab03b8437283`)
- **`omh08_x0`:** `0x7dcdffa033905478`
- **`root_digest`:** `0xaae12502aa98ac49`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x7dcdffa033905478` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_ramsey_schur_extremal_cert.om`:**
  - `24/24` positive certificates: Ramsey `R(3,3)=6` (`32,768` graphs), `R(3,4)=9` (exhaustive 3-regular triangle-free DFS), `R(3,5)>13`, `R(3,6)>17`, `R(4,4)>17` (Paley(17)), `R(4,5)>24`, `R(5,5)>37` (Paley(37)), `R(5,5)>41` (`Z_41`); Schur `S(1)=1`, `S(2)=4`, `S(3)=13` (exhaustive DFS at `N=14`), `S(4)>=44`, `S(5)>=133` (`3m+1` lift), `S(5)>=144`; Van der Waerden `W(2,3)=9` (`512` colorings), `W(2,4)>34`, `W(3,3)>26`, `W(2,5)>177` (exact optimal witness).
  - `14/14` runtime negative controls including `Paley(41)` refutation (`K_5=205, I_5=205`), single-edge flips, wrong `3m+2=134` lift (`bad=11`), `S(4)` corruption (`bad=7`), and `W(2,5)` flip (`bad=10`).
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/ramsey_schur_extremal_cert/verify_ramsey_schur.py` (SHA-256 `788fd0bbe7d85d6c2cd0672415a0dfc218b35a65ea2173440498cdf28dfd30fb`): `PYTHON_ORACLE_PARITY_PASS` (`24/24` positive certs + `14/14` negative controls bit-exact).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/RamseySchurExtremalLaw.lean` (SHA-256 `48f63f9f2827b7ea3d0c27dcadb3868f6bea667d038b26215f2fc75807dc3a90`)
- **Command:** `lean -DwarningAsError=true proofs/RamseySchurExtremalLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `87/87` verified theorems (`72` universal/structural/witness theorems + `15` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`87/87` theorems, standard core axioms only; `ramsey_even_strict`, `schur_template_lift`, and `neg_ctrl_15_paley41_has_k5` use only `[propext, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/ramsey_schur_extremal_cert.omp` | `672` B, `verify-capsule rc=0` | `aa38bd0900a51c039d0a6e2d69912775e1d52310dab156abfa90ab03b8437283` |
| `paper/ramsey_schur_extremal_cert.tex` | `PLURAL_PRONOUN_COUNT=0` | `95621a211d159585fcaa9cdfa1f05809b967259c8bafc13b66e982f1a2d3f34b` |
| `paper/ramsey_schur_extremal_cert.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `e5ce0c87cfc23a6a4eb5c7e28bbea0e3ff55ea8088586fb62db975d974b63e9d` |
| `paper/ramsey_schur_extremal_cert.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `632067729590d7139ec751b7201c11a2796c5b0e0eec5b734bf005ce343b1efb` |
| `paper/ramsey_schur_extremal_cert.cff` | `PLURAL_PRONOUN_COUNT=0` | `f680205c193d59df18d32420b98aae449f33816e4187ca04f82d0023225fc5cb` |
