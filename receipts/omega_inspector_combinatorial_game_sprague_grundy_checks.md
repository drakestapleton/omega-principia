---
audit_metadata:
  stem: combinatorial_game_sprague_grundy
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/CombinatorialGameGrundyLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 135
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: CombinatorialGameGrundyLaw.neg_ctrl_nim_p_to_p_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_nim_wrong_move_nonzero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_nim_sum_not_addition
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_sg_sum_not_addition
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_sg_copycat_never_N
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_beatty_ratio_3_2_collides
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_beatty_rational_8_5_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_beatty_off_by_one_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_beatty_overlap_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_wythoff_2_3_not_cold
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_wythoff_nim_rule_fails_1_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_kayles_preperiod_70_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_kayles_wrong_period_6_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_dchess_preperiod_51_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_dchess_wrong_period_17_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_dkayles_preperiod_52_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_sub125_claimed_p7_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: CombinatorialGameGrundyLaw.neg_ctrl_sub145_p9_and_sub247_n7_fail
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `combinatorial_game_sprague_grundy` (Paper #528)

- **Title:** Exact Combinatorial Game Theory: Bouton's Nim, Sprague-Grundy Disjunctive Sums, Guy-Smith Octal Periodicity, Golden-Ratio Wythoff-Beatty Partition, and 135-Theorem Zero-Sorry Standalone Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** The general Guy-Smith periodicity conjecture for all finite octal games (e.g., Grundy's game and `0.6`) and a closed-form solution for `3 x n` Chomp remain **OPEN** and are **explicitly NOT claimed**. Universal Bouton's theorem, universal Sprague-Grundy disjunctive-sum equivalence, the Golden-Ratio Beatty Partition, Wythoff cold-kernel uniqueness, unbounded periodicity for five subtraction games, and unbounded Guy-Smith periodicity for Kayles (`0.77`), Dawson's Chess (`0.137`), and Dawson's Kayles (`0.07`) are proved unconditionally in Lean 4.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_combinatorial_game_sprague_grundy.om` | `CLEAN` | `0` | `98` | `11` | `0` | `0` | `0` | `0` | `PASS` (`36748` B) | `93e89a1be298e5d4e102dde770bcf64010a3163b8c213b6c3047825433f75e8b` |
| `src/omsci_combinatorial_game_sprague_grundy_publish.om` | `CLEAN` | `0` | `24` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30496` B) | `bad8d55a859f8d464d5a07a5b1c316f23744585dc3afb66e90a01e587989036e` |
| `experiments/combinatorial_game_sprague_grundy/cgt_sprague_grundy_cert.om` | `CLEAN` | `0` | `61` | `11` | `0` | `0` | `0` | `0` | Reference source | `e9540aa37d3f5d12af33628c10828a44a4a5894e8712259b1806286029ef5449` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/combinatorial_game_sprague_grundy.omp` (`672` bytes, SHA-256 `dbe9c17f5db393b0121c8fb84de1cfdaa2feaa2ecf1815a4a78477cac16adfbf`)
- **`omh08_x0`:** `0x9eb63e2492a7d8c0`
- **`root_digest`:** `0x95d480d6160f100f`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x9eb63e2492a7d8c0` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_combinatorial_game_sprague_grundy.om`:**
  - Bouton Nim DP: 3-heap `0..20^3` (`9,261` states, `331` P-positions, `0` mismatches) and 4-heap `0..10^4` (`14,641` states, `0` mismatches).
  - Live Disjunctive Sum DP (`Sub{1,3,4} + Sub{1,4,5}`, `51 x 51 = 2,601` states): `0` mismatches vs XOR (`FNV-1a = 11222298908797506858`).
  - Octal Games (`n=0..250`): Kayles `0.77` (`p=12, n0=71`, `FNV-1a = 6883631079870637151`), Dawson's Chess `0.137` (`p=34, n0=52`, `FNV-1a = 5310220925031941282`), Dawson's Kayles `0.07` (`p=34, n0=53`, `0` shift discrepancies vs `0.137`, `FNV-1a = 7714042086343194150`).
  - Subtraction Games (`n=0..250`): `{1,3,4}` (`p=7`, `13250082668630285705`), `{1,2,5}` (`p=3`, `10330523261271648729`), `{1,4,5}` (`p=8`, `12845346992067534842`), `{1,3,6}` (`p=9`), `{2,4,7}` (`p=3, n0=8`).
  - Zero-Float Golden-Ratio Beatty & Zeckendorf (`n=1..500`): `a_500 = 809`, `b_500 = 1309`, `0` duplicates / `0` missing on `1..809`, `500/500` Zeckendorf even-index shifts (`a` hash `8580152305205574360`, `b` hash `13426146853184586584`).
  - Exhaustive Wythoff `200 x 200` DP (`40,000` cells): `153` P-positions, `0` discrepancies vs algebraic Beatty pairs (`FNV-1a = 12631906198922952524`).
  - Exact Chomp DP: `3x3` (`G=5`), `3x4` (`G=9`), `3x5` (`G=11, P=10`), `3x6` (`G=12, P=13`), `4x4` (`G=6`), `4x5` (`G=13, P=16`).
  - `16/16` runtime negative controls PASS.
  - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/combinatorial_game_sprague_grundy/verify_cgt_exact.py` (SHA-256 `2380e3ba5abd02d791cce3217eb24f2c5a9b72e3efa0b9164bdeefdbc499dd6a`): `BIT-EXACT OM-2 vs PYTHON PARITY: 31/31 keys & FNV-1a 64-bit hashes IDENTICAL (0 discrepancies)`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/CombinatorialGameGrundyLaw.lean` (SHA-256 `ac7cf22547bd3772feb2174f252e3a5f0fbd0f74aef33ab853ae8022c1ce6e41`)
- **Command:** `lean -DwarningAsError=true proofs/CombinatorialGameGrundyLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `135/135` verified theorems (`117` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`135/135` theorems, standard core axioms only; `wythoffCold_symm`, `wythoffMove_symm`, `dkayles_packed_eq_shift`, and `neg_ctrl_beatty_ratio_3_2_collides` are axiom-free `[]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/combinatorial_game_sprague_grundy.omp` | `672` B, `verify-capsule rc=0` | `dbe9c17f5db393b0121c8fb84de1cfdaa2feaa2ecf1815a4a78477cac16adfbf` |
| `paper/combinatorial_game_sprague_grundy.tex` | `PLURAL_PRONOUN_COUNT=0` | `5a847069b75e1beca84c29eb1db097d7a4261f7565a7c76366e3f14928cf3e27` |
| `paper/combinatorial_game_sprague_grundy.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `85ca985d702e76db943c1aa08d8b8350bc06c329e1555bb2dc8ead9f9fd9344c` |
| `paper/combinatorial_game_sprague_grundy.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `177a1dd8891fcbc838f647c09b3df5378ec72651590e08c3dd875e9965c2ce17` |
| `paper/combinatorial_game_sprague_grundy.cff` | `PLURAL_PRONOUN_COUNT=0` | `99a915b4a53ae9c3d2f8bdea7f026aca39b5de19d5f4883d62cb52eb0b12d918` |
