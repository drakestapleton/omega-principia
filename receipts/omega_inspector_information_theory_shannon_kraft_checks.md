---
audit_metadata:
  stem: information_theory_shannon_kraft
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/InformationTheoryKraftLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 118
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: InformationTheoryKraftLaw.neg_ctrl_01_kraft_exceeds_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_02_prefix_collision
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_03_duplicate_codeword
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_04_swapped_huffman_suboptimal
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_05_unary_wrapper_suboptimal
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_06_markov_fails_negative_rv
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_07_chebyshev_cannot_be_halved
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_08_cantelli_cannot_be_sharpened
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_09_paley_zygmund_fails_negative_rv
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_10_chi2_tv_constant_cannot_exceed_four
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_11_chi2_not_symmetric
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_12_non_stochastic_breaks_tv_dpi
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_13_directed_cycle_not_reversible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_14_non_stationary_c6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_15_hamming_7_5_3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_16_singleton_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_17_tv_sq_violates_triangle
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: InformationTheoryKraftLaw.neg_ctrl_18_bec_rate_above_capacity
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `information_theory_shannon_kraft` (Paper #543)

- **Title:** Exact Zero-Float Information Theory, Prefix-Free Coding, Concentration Inequalities, and Reversible Markov Mixing: Universal Kraft-McMillan, Huffman Optimality, Data Processing, Chi-Squared vs Total Variation, and 118-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Asymptotic Shannon noisy-channel coding achievability via random-codebook typicality (`lim n->inf`) and transcendental logarithmic KL-divergence Pinsker bounds on continuous measure spaces remain **strictly outside** this finite zero-float algebraic scope. All finite Kraft-McMillan, Huffman optimality, exact TV / Pearson `chi2` / Le Cam-Hellinger / DPI, finite concentration (Markov, Chebyshev, Cantelli, Paley-Zygmund + exact tightness), reversible Markov spectral mixing, BEC contraction, and Hamming/Singleton code-bound theorems and runtime witnesses are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_information_theory_shannon_kraft.om` | `CLEAN` | `0` | `124` | `11` | `0` | `0` | `0` | `0` | `PASS` (`66572` B) | `235af1ed14069442ad069ad39b364f3877403432c9363d46eb47945179bb153b` |
| `src/omsci_information_theory_shannon_kraft_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`31316` B) | `e489c3496d223370ec737ce6c3005325455e309a5467769db5630e6c76ffd0fa` |
| `experiments/information_theory_shannon_kraft/info_theory_kraft_cert.om` | `CLEAN` | `0` | `87` | `11` | `0` | `0` | `0` | `0` | `PASS` (`61004` B) | `e320d58c1a1dc64f3732300fe032803989c9a47a1b95eb9f88530c17cd758097` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/information_theory_shannon_kraft.omp` (`672` bytes, SHA-256 `3d6f75e5b3633575394863f38afa6cdd69faae077d0fbad520023cea1306e906`)
- **`omh08_x0`:** `0xa9ae2f5898b8fbc4`
- **`root_digest`:** `0x2dde5a76c064e183`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0xa9ae2f5898b8fbc4` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_information_theory_shannon_kraft.om` (`141/141` checks, `0` failures):**
  - **Pillar 1 (`10/10` Huffman/Kraft distributions):** Dyadic-4 (`W=14, Lmax=3`), Dyadic-5 (`W=30, Lmax=4`), Uniform-4/6/8 (`W=8, 16, 24`), Fibonacci-6 (`W=45, Lmax=5`), Fibonacci-8 (`W=132, Lmax=7`), Zipf-8 (`W=433, Lmax=4`), Skewed-10 (`W=411, Lmax=8`), Skewed-16 (`W=466, Lmax=7`); all exact `kraft=1/1`, prefix-free, `WPL = internal_sum`, 32-symbol round-trip decoding, swap-optimal, and exhaustive Kraft-DFS globally optimal for `m <= 6`.
  - **Pillar 2 (`52/52` checks = `24` Div + `24` DPI + `4` Triangle):** Exact TV, Pearson `chi2`, Le Cam / Hellinger rational sandwich (`1/4 * LeCam <= H^2 <= 1/2 * LeCam`), `chi2 >= 4*TV^2` (`24/24`, with exact `2`-state uniform-reference saturation `chi2 = 4*TV^2` on pairs `0..3` plus trivial zero pair `8`), stochastic-channel DPI contraction for both TV and `chi2` (`24/24`), and TV triangle inequality (`4/4`).
  - **Pillar 3 (`16/16` Concentration distributions):** Binomial `n=2..12`, Uniform-8, Geometric-6, plus 3 explicit tightness witnesses: Case 13 (Markov tight `2/5 = 2/5`), Case 14 (Chebyshev tight `1/4 = 1/4`), and Case 15 (Cantelli tight `1/5 = 1/5` and Paley-Zygmund tight `1/5 = 1/5`); Cantelli strictly sharper than Chebyshev everywhere.
  - **Pillar 4 (`30/30` checks = `6` Reversible Markov chains + `24` mixing steps `t=1..4`):** Lazy Ehrenfest `N=4` (`5` states, `lam=3/4`), Ehrenfest `N=6` (`7` states, `lam=5/6`), `C6` (`6` states, `lam=3/4`), `K5` (`5` states, `lam=3/8`, exact `lam^(2t)` saturation at every `t=1..4`), hypercube `Q3` (`8` states, `lam=2/3`), and Petersen graph (`10` states, `lam=2/3`, exact `t=4` `chi2=27307/139968 <= 256/729`, `TV=71/360`).
  - **Pillar 5 (`17/17` checks = `8` BEC + `9` Code Bounds):** Exact `(1-eps)` TV and `chi2` contraction across `eps in {0, 1/8, 1/4, 1/3, 1/2, 2/3, 3/4, 1}`; 9 Hamming sphere-packing and Singleton code bounds certifying 4 perfect codes (`Rep(3,1,3)`, `Hamming(7,4,3)`, `Hamming(15,11,3)`, `Golay(23,12,7)`) and 5 MDS codes (including `RS(4,2,3)_5` and `RS(6,4,3)_7`).
  - **Negative Controls & Capsule Guards:** `16/16` runtime negative controls PASS (`nc_mask = 65535`); `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/information_theory_shannon_kraft/verify_info_theory_exact.py` (SHA-256 `0c466c82e95938943c3c3d18ad00bcf1b4b227aaf82090f3f5568c9c1363681f`): `ORACLE_EXACT_MATCH PASS: 141/141 exact cross-checked records — 0 mismatches, 0 floats.`

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/InformationTheoryKraftLaw.lean` (SHA-256 `59573d22395452298019c42da41ec8e23d102e8245564cb1a59306ba1276a5cf`)
- **Command:** `lean -DwarningAsError=true proofs/InformationTheoryKraftLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `118/118` verified theorems (`100` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`, `0` recursive `unfold`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`118/118` theorems, standard core axioms only: `28` completely axiom-free `[]`, `18` `[propext]`, `65` `[propext, Quot.sound]`, `7` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/information_theory_shannon_kraft.omp` | `672` B, `verify-capsule rc=0` | `3d6f75e5b3633575394863f38afa6cdd69faae077d0fbad520023cea1306e906` |
| `paper/information_theory_shannon_kraft.tex` | `PLURAL_PRONOUN_COUNT=0` | `5a3502835bf6627717d629d08ae21f6dad8c0f033c3bedc17c4b8e4143e1a900` |
| `paper/information_theory_shannon_kraft.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `11ebb0043e19125f3264740e66cc52761f66cbbef80027396c2a5928aa4ae354` |
| `paper/information_theory_shannon_kraft.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `37050f0708b864e0f1489084eb670c471df9093f4c289677f25fdea65cb997c9` |
| `paper/information_theory_shannon_kraft.cff` | `PLURAL_PRONOUN_COUNT=0` | `d23624b0a7557df45ddc385d480419233aebdfecfd5b89e95154e588dfd9505c` |
