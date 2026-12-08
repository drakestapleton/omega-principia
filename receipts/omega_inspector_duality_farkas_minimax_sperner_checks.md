---
audit_metadata:
  stem: duality_farkas_minimax_sperner
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/DualityFarkasSpernerLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 120
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: DualityFarkasSpernerLaw.neg_ctrl_sperner_1d_same_endpoints_zero_flips
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_sperner_2d_hypotenuse_violation_zero_rainbows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_sperner_2d_bottom_violation_zero_rainbows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_sperner_2d_left_violation_zero_rainbows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_lp1_primal_infeasible_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_lp1_negative_primal_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_lp1_dual_infeasible_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_lp1_suboptimal_gap
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_kleeminty3d_comp_slackness_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_farkas_negative_y_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_farkas_negative_ATy_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_farkas_zero_bTy_not_infeasible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_minimax_rps_biased_strategy_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_minimax_asym3_wrong_value_2_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_maxflow_net6_suboptimal_cut_and_overcap
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_pd_coop_not_nash
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_bos_uniform_not_nash
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: DualityFarkasSpernerLaw.neg_ctrl_braess_social_optimum_not_wardrop_with_shortcut
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `duality_farkas_minimax_sperner` (Paper #540)

- **Title:** Exact Zero-Float Combinatorial Fixed Points, Convex Duality, and Game Theory: Universal 2D Sperner's Lemma, Farkas and LP Strong Duality, von Neumann Minimax, Max-Flow Min-Cut, Braess's Paradox, and 120-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** The continuous limit passage from discrete 2D Sperner simplices to continuous Brouwer, Kakutani, or general `N`-player mixed Nash existence via Bolzano-Weierstrass compactness remains **strictly outside** this purely discrete zero-float algebraic scope. All arbitrary-`N` 1D and 2D Kuhn Sperner theorems, universal LP weak/strong duality and complementary slackness laws, Farkas infeasibility theorems, von Neumann minimax value uniqueness and saddle interchangeability, Max-Flow <= Min-Cut duality, universal mixed-deviation Nash optimality, universal rational-flow Braess's Paradox uniqueness, and all exact rational certificates and negative controls are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_duality_farkas_minimax_sperner.om` | `CLEAN` | `0` | `131` | `11` | `0` | `0` | `0` | `0` | `PASS` (`59020` B) | `55d99ea5b5973d52d5039e1d2c9dc29d1c099ca07cd030c44511179a71109686` |
| `src/omsci_duality_farkas_minimax_sperner_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`29684` B) | `640e55b08888313c94d169b8efc1ae82b7778ae7e30c0eecd3b8c3177e09762c` |
| `experiments/duality_farkas_minimax_sperner/duality_sperner_cert.om` | `CLEAN` | `0` | `97` | `11` | `0` | `0` | `0` | `0` | `PASS` (`45176` B) | `e3f178347f4b6337bb6499af273ca01789accd90dbf0d7779e8eee5a0b2614a7` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/duality_farkas_minimax_sperner.omp` (`672` bytes, SHA-256 `9e43866475c29556f139dee7cb36b5b0b481242cece9e55da522a2e94dce8664`)
- **`omh08_x0`:** `0x33da8353ba4a3153`
- **`root_digest`:** `0xc3c586130a19f42c`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x33da8353ba4a3153` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_duality_farkas_minimax_sperner.om`:**
  - **Pillar 1 — Exact 1D & 2D Kuhn Sperner Triangulations:** `12` diverse proper coloring families x `N=1..16` = `192` 1D instances (`0` mismatches) and `192` 2D triangulations (`17,952` elementary triangles, `3,160` rainbow triangles, max `197`, `0` mismatches, exact door identity `2*int_01 + bnd_01 = 2*twoCol_01 + rainbow`, `sperner_hash = 0xe024b1d2bb56c77c`).
  - **Pillar 2 — Exact Rational LP Strong Duality, Farkas Infeasibility & Max-Flow/Min-Cut:**
    - `8/8` exact rational LPs with complementary slackness (`LP1` 3x3 fractional `opt=32`; `LP2` 5x6 transportation `opt=-150`; `LP3` 18x10 6-node Max-Flow/Min-Cut `opt=23`; `LP4` 8x9 bipartite Konig-Egervary `opt=3`; `LP5` 3D Klee-Minty `opt=125`; `LP6` 4D Klee-Minty `opt=625`; `LP7` 3x4 resource allocation `opt=191/3`; `LP8` 4x4 portfolio blending `opt=3305/43`).
    - `4/4` exact Farkas infeasibility certificates (`y >= 0`, `A^T y >= 0`, `b^T y in {-1, -1, -2, -1}`).
    - Direct 6-node, 10-arc Max-Flow/Min-Cut duality `= 23` (`S={0,1,2,4}, T={3,5}`, `12+7+4=23`; `lp_farkas_hash = 0xe435a5b52c94e89f`).
  - **Pillar 3 — Exact Rational von Neumann Minimax, Bimatrix Nash & Braess's Paradox:**
    - `7/7` rational minimax saddle-point checks across `6` zero-sum games (Matching Pennies `v=0`, RPS `v=0`, Asymmetric 3x3 `v=16/9`, Two-Finger Morra 4x4 `v=0`, Colonel Blotto 6v6 4x4 `v=0` with 2 distinct interchangeable column equilibria `q1=(1,1,1,0)/3` and `q2=(3,3,0,1)/7`, Asymmetric 5x5 `v=103/49`).
    - `10/10` exact bimatrix Nash equilibria (Prisoner's Dilemma `1`, Stag Hunt `3`, Battle of the Sexes `3`, Hawk-Dove `3`).
    - Braess's Paradox on 4,000-commuter Wheatstone network: before `(2000, 2000)` latency `65` -> after shortcut `(0, 0, 4000)` latency `80`, penalty `+15`, exact Price of Anarchy `16/13` (`game_braess_hash = 0x91858a27e34c3ba9`).
  - **Pillar 4 — Runtime Negative Controls & Capsule Guards:** `18/18` runtime negative controls PASS (`nc_mask = 262143`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/duality_farkas_minimax_sperner/verify_duality_sperner.py` (SHA-256 `89a326dce16d2b23fda4730a2a9aa2ab024ed1352007e2799a53ea99de510af2`): `PYTHON_OM2_EXACT_PARITY=PASS (20/20 keys bit-exact)`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/DualityFarkasSpernerLaw.lean` (SHA-256 `ea0e8725ba2ba188348b1cb79689b64f8c4f1baba88a2f478692d7a5285b6621`)
- **Command:** `lean -DwarningAsError=true proofs/DualityFarkasSpernerLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `120/120` verified public theorems (`102` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` `if_pos`/`if_neg`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`120/120` theorems, standard core axioms only: `10` completely axiom-free `[]`, `3` `[propext]`, `104` `[propext, Quot.sound]`, `3` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/duality_farkas_minimax_sperner.omp` | `672` B, `verify-capsule rc=0` | `9e43866475c29556f139dee7cb36b5b0b481242cece9e55da522a2e94dce8664` |
| `paper/duality_farkas_minimax_sperner.tex` | `PLURAL_PRONOUN_COUNT=0` | `976d7b177ca40a9a51b4626ebb476e8d58fe23acc25b8ac5b6a9e716f4c14d26` |
| `paper/duality_farkas_minimax_sperner.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `0d46f73d4f7fb0cc22b96e5ad9e4e815bdd887aef4e0f14fb0865f55dcd1cd3d` |
| `paper/duality_farkas_minimax_sperner.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `420beddd6db5301e8ce59daadfbfed97b9e7b1eb9b1bd591ee3b7eab06d5a8b8` |
| `paper/duality_farkas_minimax_sperner.cff` | `PLURAL_PRONOUN_COUNT=0` | `9558682bd5f6bbf1fd77300d39c28d95fc371caeb9444bc236885037b4d9bac3` |
