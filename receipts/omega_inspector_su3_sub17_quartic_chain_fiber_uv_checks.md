---
audit_metadata:
  paper_stem: su3_sub17_quartic_chain_fiber_uv
  audit_floor: "2026-11-28"
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_verified: true
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_01_lstar23_strictly_beats_clique24_at_beta29
    - neg_ctrl_02_lstar23_rejects_beta28
    - neg_ctrl_03_kp_fails_at_beta16_while_one_clique_fp_passes
    - neg_ctrl_04_beta15_rejected_even_under_wave7_one_clique_fp
    - neg_ctrl_05_adjoint_z3_center_breaks_wave6_9_8_constant
    - neg_ctrl_06_cosh_monotone_fails_above_unit_radius
    - neg_ctrl_07_kuhn_parabola_neg_curv_above_alpha1
    - neg_ctrl_08_physical_beta6_outside_all_wave7_uv_closures
    - neg_ctrl_09_wrong_sign_b0_destroys_sub17_uv_flow
    - neg_ctrl_10_fixed_spacing_canyon_1_1205_to_16_remains_open
    - neg_ctrl_01_wave6_clique24_fails_at_29 (Companion)
    - neg_ctrl_02_lstar23_rejects_28 (Companion)
    - neg_ctrl_03_kp_fails_at_16_while_one_clique_fp_passes (Companion)
    - neg_ctrl_04_beta15_rejected_under_wave7_fp (Companion)
    - neg_ctrl_05_adjoint_z3_center_refutes_9_8 (Companion)
    - neg_ctrl_06_physical_beta6_outside_all_wave7_closures (Companion)
    - neg_ctrl_07_fixed_spacing_canyon_1_1205_to_16_open (Companion)
    - neg_ctrl_08_haar_jac_and_i4_tail_ablation (Companion)
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_sub17_quartic_chain_fiber_uv` (Mathlib Module #58)

- **Date:** 2026-12-08
- **Live Zenodo DOI:** `10.5281/zenodo.24971375` (Concept `10.5281/zenodo.24971374`, https://zenodo.org/records/24971375, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Wave 5 IR (`1.0900` op-norm / `1.1205` plaq4, Module #57): `10.5281/zenodo.24968912` (https://zenodo.org/records/24968912)
  - Wave 6 UV (`17` axial / `30` D504, Module #56): `10.5281/zenodo.24968327` (https://zenodo.org/records/24968327)
  - Wave 4 Continuum OS Bridge (Module #55): `10.5281/zenodo.24964840` (https://zenodo.org/records/24964840)
  - Wave 2 UV FP (Module #54): `10.5281/zenodo.24964423` (https://zenodo.org/records/24964423)
  - Wave 1 IR Knabe (Module #53): `10.5281/zenodo.24963868` (https://zenodo.org/records/24963868)

## 1. Execution Scope & Hardware Disclosure
- **Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, zero GPU claims).
- **Nodes Verified (3-Node Bit-Exact Parity):**
  - Apple Silicon MacBook ARM64 (`a64macos`, `omc` + `lean 4.32.2` + `omega-inspector` + `tectonic`)
  - DGX Spark Grace ARM64 (`aarch64`, `omc` + `lean 4.32.0` Mathlib + `lean 4.36.0`)
  - Raspberry Pi 5 `hub` ARM64 (`aarch64`, `omc`)
- **Open Mathematical Boundaries (No Overclaiming):** Physical $\beta = 6.0$, the remaining fixed-spacing crossover canyon $(1.1205, 16)$ (ratio $14.28\times$ unfixed plaquette / $14.68\times$ operator-norm vs Wave 5 IR), and the Clay Millennium continuum limit $a \to 0$ remain **explicitly OPEN** and are formally proved outside all Wave 7 UV closures inside both Lean 4 modules.

## 2. Static, Literal-Audit & 3-Node Capsule Verification (`omega-inspector` + `omsci_literal_audit_gate`)
- `experiments/ym_overnight_w7_breakthrough/src/su3_uv_floor_w7_sub17.om` (SHA-256 `1d89453c084910b172c873e5f8f47777693ba9b5cec08a3e31bd4ec39e9dce4a`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=15`, `spill_regs=0`, `reg_over=0`, `eager_bounds=0`; 3-target compiles (`a64macos`, `aarch64`, `x86linux`) PASS; dual-node zero-float bit-exact output SHA-256 `9717fbc12aeacdd875053c4ab2f5315145f7a351e86f0a270b111f0c5cd60916` (`MacBook == Spark`, `ALL_WAVE7_UV_GATES_PASS=1`).
- `src/omsci_su3_sub17_quartic_chain_fiber_uv.om` (SHA-256 `95eb965c707717812a8901dbc44e8715a3765da6bb71c3836d3c59eadaccdcac`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=13`, `spill_regs=0`, `reg_over=0`, `param_over6=0`; `src/omsci_literal_audit_gate.om` $\rightarrow$ `AUDIT_PASS` (`rc=0`, `audited_fns=50`, `live_checked=21`, `dyn_odec_prints=21`, `0` flags, zero hardcoded summary literals); live FIPS 180-4 SHA-256 matches `9717fbc1...`; `5/5` adversarial mutation tests PASS (`mutation_tests.txt`).
- `src/omsci_su3_sub17_quartic_chain_fiber_uv_publish.om` (SHA-256 `d87fa82abe27b14c568707d7514c3aadf21c66da953c49f4e51b90b210dd91fa`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=11`, `spill_regs=0`, `reg_over=0`; `TEX1`/`ZEN1`/`CFF1` emission PASS (`paper/su3_sub17_quartic_chain_fiber_uv.tex` `46cd582f...`, `.zenodo.json` `6cfbd92c...`, `.cff` `74f6bc97...`); 1-bit tamper control fails closed (`rc=61`); `tectonic` PDF build (`paper/su3_sub17_quartic_chain_fiber_uv.pdf`, `134,857 B`, SHA-256 `8ac9c940ac05f34532c47e504615a0eeec99298e86eff281ccff07ad0d2ee07b`) yields `OVERFULL_HBOX=0`, `MISSING_CHAR=0`.
- `paper/su3_sub17_quartic_chain_fiber_uv.omp` (672 bytes): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS`, `omh08_x0=0xe5d8a00e0372e3f1`, `root_digest=0x69b5af374e30c9bb`, 3-node SHA-256 `d5402570211f3251644525224da96dc42fdbcbd5897d740ce471aceb6f5255ad` (`MacBook == Spark == Pi 5`), 1-bit tamper test fails closed (`rc=61`).

## 3. Dual Lean 4 Verification (`0 sorry`, `0 native_decide`, Standard Axioms Only)
- **Mathlib Module #58** (`proofs/yang_su3_mathlib/SU3Sub17QuarticChainFiberUVClosure.lean`, SHA-256 `bbcd58701183aefe1fc5ead0dbfdd579c41e4c033d2f2502f9b0882bf9ab4f0e`):
  - Verified on DGX Spark via `lake build SU3Sub17QuarticChainFiberUVClosure` (`8714 jobs`) and `lake env lean SU3Sub17QuarticChainFiberUVClosure.lean` (`0` errors, `0` warnings).
  - `26/26` audited theorems (`16` core theorems + `10` `neg_ctrl_*`): `0 sorry`, `0 native_decide`.
  - `#print axioms: [propext, Classical.choice, Quot.sound]` across all 26 theorems (standard core axioms only; `maximal_axial_tree_plaquette_conservation` uses `[propext, Quot.sound]` only).
- **Zero-`Classical.choice` Standalone Companion** (`proofs/SU3Sub17QuarticChainFiberCompanion.lean`, SHA-256 `17f7519e958f7ce3f9a8588b2ed15e427ed6d1ed2f3de2a6b7cdc5b5e6d4b400`):
  - Verified bit-identically on Apple Silicon MacBook (`lean 4.32.2`) and DGX Spark (`lean 4.36.0`).
  - `18/18` audited theorems (`10` core theorems + `8` `neg_ctrl_*`): `0 sorry`, `0 native_decide`, zero `Classical.choice` (`17/18` depend on `[]`, `thm_09_su3_traceless_quartic_cayley_hamilton_int` depends on `[propext, Quot.sound]`).

- **Combined Totals:** `44/44` audited Lean 4 theorems, `18` formal broken-model negative controls refuted (PASS), `8` zero-float `OM-2` negative controls (`PASS`), `16` runtime capsule negative controls (`PASS`), `5/5` adversarial witness mutation tests (`PASS`), `0 sorry`, `0 native_decide`.

## 4. Broken-Model Negative Controls (`18` Lean + `8` Zero-Float `OM-2` + `16` Runtime Capsule NCs)

| Control ID | Broken-Model / Adversarial Claim Tested | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_lstar23_strictly_beats_clique24_at_beta29` | Wave 6 Disjoint 2/4-Clique FP claimed at $\beta = 29$ while Wave 7 L-Star 2/3-Clique closes strictly | Mathlib Module `#58` + Companion | `REFUTED` (rejected broken model: Wave 6 2/4-clique fails at $\beta = 29$) |
| `neg_ctrl_02_lstar23_rejects_beta28` | Wave 7 L-Star 2/3-Clique FP claimed at $\beta = 28$ | Mathlib Module `#58` + Companion | `REFUTED` (rejected broken model: $\beta = 28$ violates face fixed point) |
| `neg_ctrl_03_kp_fails_at_beta16_while_one_clique_fp_passes` | Old Kotecký–Preiss ($1/e$) claimed sufficient at $\beta = 16$ | Mathlib Module `#58` + Companion | `REFUTED` (rejected broken model: $0.4594 > 1/e$, proving 1-Clique FP is necessary) |
| `neg_ctrl_04_beta15_rejected_even_under_wave7_one_clique_fp` | Sub-16 ($\beta = 15$) claimed closed under Wave 7 1-Clique FP | Mathlib Module `#58` + Companion | `REFUTED` (rejected broken model: $0.9762 > 1/2$) |
| `neg_ctrl_05_adjoint_z3_center_breaks_wave6_9_8_constant` | Wave 6 adjoint constant $c_2 = 9/8$ claimed valid at $Z_3$ center $d = 3/2$ | Mathlib Module `#58` + Companion | `REFUTED` (rejected broken model: $27/32 > 0$, fixed sharply to $c_2(8) = 3/2$) |
| `neg_ctrl_06_cosh_monotone_fails_above_unit_radius` | Radial $\cosh$ monotonicity claimed for $r = 2 > 1$ | Mathlib Module `#58` | `REFUTED` (rejected broken model: $\cosh(2) > \cosh(1)$) |
| `neg_ctrl_07_kuhn_parabola_neg_curv_above_alpha1` | Kuhn parabola convexity claimed for $\alpha = 2 > 1$ | Mathlib Module `#58` | `REFUTED` (rejected broken model: curvature turns negative) |
| `neg_ctrl_08_physical_beta6_outside_all_wave7_uv_closures` | Physical crossover coupling $\beta = 6.0$ claimed inside Wave 7 UV closure | Mathlib Module `#58` + Companion | `REFUTED` (rejected broken model: $\epsilon_{3\mathrm{ch}}(6) > 1/2$, $\epsilon_{504}(6) > 1/40$) |
| `neg_ctrl_09_wrong_sign_b0_destroys_sub17_uv_flow` | Wrong-sign $b_0$ claimed to preserve Sub-17 RG flow | Mathlib Module `#58` | `REFUTED` (rejected broken model: anti-AF flow breaks RG descent) |
| `neg_ctrl_10_fixed_spacing_canyon_1_1205_to_16_remains_open` | Fixed-spacing canyon $(1.1205, 16)$ and Clay $a \to 0$ claimed closed | Mathlib Module `#58` + Companion | `REFUTED` (rejected broken model: $16/1.1205 > 14 > 1$, $\beta = 6.0$ strictly inside canyon) |
