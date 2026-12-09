---
audit_metadata:
  paper_stem: su3_wave9_canyon_closure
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
    - neg_ctrl_w9_01_unit_disk_sharp_at_one
    - neg_ctrl_w9_02_beta14_fails_unit_and_beta15_fails_half
    - neg_ctrl_w9_03_schur_commutator_penalty_strict
    - neg_ctrl_w9_04_temporal_crossing_10910_fails
    - neg_ctrl_w9_05_unfixed_plaq4_crossing_11230_fails
    - neg_ctrl_w9_06_degree14_crossing_06710_fails
    - neg_ctrl_w9_07_d504_beta28_rejected
    - NEG_CTRL_W9_HONEST_BETA6_OPEN
    - neg_ctrl_w9_01_beta14_and_half15_rejected (Companion)
    - neg_ctrl_w9_02_temporal_crossing_10910_fails (Companion)
    - neg_ctrl_w9_03_plaq4_crossing_11230_fails (Companion)
    - neg_ctrl_w9_04_degree14_crossing_06710_fails (Companion)
    - neg_ctrl_w9_05_drop_3d_to_1d_fails_L8_b16 (Companion)
    - NEG_CTRL_W9_HONEST_BETA6_OPEN (Companion)
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_wave9_canyon_closure` (Mathlib Module #60)

- **Date:** 2026-12-09
- **Live Zenodo DOI:** `10.5281/zenodo.25010186` (Concept `10.5281/zenodo.25010185`, https://zenodo.org/records/25010186, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Wave 8 GB10 GPU (Module #59): `10.5281/zenodo.24974107` (https://zenodo.org/records/24974107)
  - Wave 7 UV (`16` axial / `29` D504, Module #58): `10.5281/zenodo.24971375` (https://zenodo.org/records/24971375)
  - Wave 5 IR (`1.0900` op-norm / `1.1205` plaq4, Module #57): `10.5281/zenodo.24968912` (https://zenodo.org/records/24968912)
  - Wave 6 UV (`17` axial / `30` D504, Module #56): `10.5281/zenodo.24968327` (https://zenodo.org/records/24968327)
  - Wave 4 Continuum OS Bridge (Module #55): `10.5281/zenodo.24964840` (https://zenodo.org/records/24964840)
  - Wave 2 UV FP (Module #54): `10.5281/zenodo.24964423` (https://zenodo.org/records/24964423)
  - Wave 1 IR Knabe (Module #53): `10.5281/zenodo.24963868` (https://zenodo.org/records/24963868)

## 1. Execution Scope & Hardware Disclosure
- **Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, `0%` GB10 GPU usage; zero contention with GB10 jobs).
- **Nodes Verified (3-Node Bit-Exact Parity):**
  - Apple Silicon MacBook ARM64 (`a64macos`, `omc` + `lean 4.32.2` + `omega-inspector` + `tectonic`)
  - DGX Spark Grace ARM64 (`aarch64`, `omc` + `lean 4.36.0` Mathlib + `omega-inspector`, CPU-only)
  - Raspberry Pi 5 `hub` ARM64 (`aarch64`, `omc` + `omega-inspector`)
- **Open Mathematical Boundaries (No Overclaiming):** `D_bdry = 504` (`ALL-M, ALL-L`) remains honestly at $\beta_k \ge 29$ ($\beta = 28$ rejected). Physical $\beta = 6.0$, the compressed analytic crossover canyon $(1.1215, 15)$ (ratio $13.375\times < 13.38\times$ unfixed plaquette / $(1.0905, 15)$, ratio $13.755\times < 13.76\times$ operator-norm), and the Clay Millennium continuum limit $a \to 0$ remain **explicitly OPEN** and are formally proved outside all Wave 9 closures inside both Lean 4 modules (`NEG_CTRL_W9_HONEST_BETA6_OPEN`).

## 2. Static, Literal-Audit & 3-Node Capsule Verification (`omega-inspector` + `omsci_literal_audit_gate`)
- `experiments/ym_overnight_w9_canyon/src/su3_uv_floor_w9_canyon.om` (SHA-256 `25af3be5d1c77e3f846dc789a6295371ba87ecd1bd0f97a866458338c7b5d0d9`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=32`, `reg_over=0`, `spill_regs=4`, `eager_bounds=0`; dual-node bit-exact output SHA-256 `2e68b9e79405a9fc2555fc77ba238f96f1a3282f16f1e1945cda9695cb20b6d0` (`MacBook == Spark`, `ALL_WAVE9_UV_GATES_PASS=1`).
- `experiments/ym_overnight_w9_canyon/src/su3_ir_gap_w9_canyon.om` (SHA-256 `f7cf105053b1ab76a215dd7674833c9cdf03b01ff9bb218f4199c854d565c451`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=16`, `reg_over=0`, `spill_regs=1`, `eager_bounds=0`; 7 certified IR runs (`ir_r21.txt`, `ir_fine_r25.txt`, `ir_ctrl_11230_spark.txt`, `ir_fine_r23.txt`, `ir_fine_r24.txt`, `ir_fine_r27.txt` == `su3_ir_gap_w9_r27_mac.txt` SHA-256 `c3489614211ab85887e28954d9b1be5c4efd8fe622e4ce98774f66aadeebf10f`, `ir_r22.txt`; `checks_passed=12` on all 7 runs).
- `experiments/ym_overnight_w9_canyon/wave9_canyon_live_bundle.txt` (`19,755` bytes, SHA-256 `a6d5eb4b8db93fd25bea70890fbf6c49bedf7185e3b00adaa6c6859125d1dbe9`): verbatim concatenation of the UV log and all 7 IR logs.
- `src/omsci_su3_wave9_canyon_closure.om` (SHA-256 `4ff52394b199f03036befd4578cb28c98d837e9ee25f4fd2d41876b574146290`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=13`, `reg_over=0`, `spill_regs=0`, `param_over6=0`; `src/omsci_literal_audit_gate.om` $\rightarrow$ `AUDIT_PASS` (`rc=0`, `audited_fns=60`, `live_checked=30`, `dyn_odec_prints=27`, `0` flags, zero hardcoded summary literals); live FIPS 180-4 SHA-256 matches `a6d5eb4b...`; `8/8` adversarial mutation tests PASS (`mutation_tests.txt`); 3-target compiles (`a64macos`, `aarch64`, `x86linux`) PASS.
- `src/omsci_su3_wave9_canyon_closure_publish.om` (SHA-256 `d16b9e102bab9268212498d0230a639f813dff94dc99771859d3ea9a0368515e`): `omega-inspector scan --strict` $\rightarrow$ `rc=0 CLEAN`, `max_regs=11`, `reg_warn=0`, `reg_over=0`, `spill_regs=0`; `TEX1`/`ZEN1`/`CFF1` emission PASS (`paper/su3_wave9_canyon_closure.tex` `69e95a06...`, `.zenodo.json` `b238f5ca...`, `.cff` `c69dcf6d...`); 1-bit tamper fails closed (`rc=61`, 0 bytes emitted); `tectonic` PDF build (`paper/su3_wave9_canyon_closure.pdf`, `116,700` bytes, SHA-256 `827686f504a91c42a2b9764a46f77089646a66b54affb96855031e2d272bfb0d`) yields `OVERFULL_HBOX=0`, `MISSING_CHAR=0`; solo-author voice audit (`0` plural pronouns).
- `paper/su3_wave9_canyon_closure.omp` (672 bytes): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS` on all 3 nodes (`MacBook`, `Spark`, `Pi 5`), `omh08_x0=0x982b8fc1e01316bd`, `root_digest=0x75fd5701dd469356`, 3-node SHA-256 `4b59157a10ee7e201e5b4ce59aa0c1fdfa874abd4741976b54b7babe86393d4d`, 1-bit tamper fails closed (`rc=61` in both `VERI` mode and `omega-inspector`).

## 3. Dual Lean 4 Verification (`0 sorry`, `0 native_decide`, Standard Axioms Only)
- **Mathlib Module #60** (`proofs/yang_su3_mathlib/SU3Wave9CanyonClosure.lean`, SHA-256 `c0d539f3b518210919a672728fe3b94b05bc9f36ddeb299a497a63004ab1c97a`):
  - Verified on DGX Spark Mathlib `v4.36.0` (`lake env lean`, `exit 0`, `0` errors, `0` warnings; verbatim axiom output in `experiments/ym_overnight_w9_canyon/mathlib_w9_spark.ax`).
  - `17/17` audited theorems (`9` core theorems + `8` broken-model negative controls): `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]` across all 17 theorems.
- **Zero-`Classical.choice` Standalone Companion** (`proofs/SU3Wave9CanyonCompanion.lean`, SHA-256 `1a0b35dbefaed60f060d981475e6df881190eddf94c1a21d54b4284b682cc552`):
  - Verified bit-identically on Apple Silicon MacBook (`lean 4.32.2`) and DGX Spark (`lean 4.36.0`, `companion_mac.txt` == `companion_spark.txt`, 0-byte diff).
  - `11/11` audited theorems (`5` core theorems + `6` broken-model negative controls): `0 sorry`, `0 native_decide`, zero `Classical.choice` (`10/11` depend on `[]` — no axioms — and `thm_05_su3_schur_plaquette_int_identity` depends strictly on `[propext, Quot.sound]`).

- **Combined Totals:** `28/28` audited Lean 4 theorems, `14` formal broken-model negative controls refuted (`PASS`), `8` zero-float UV `OM-2` negative controls + `3` sharp IR crossing controls (`PASS`), `16` runtime capsule negative controls (`PASS`), `8/8` adversarial witness mutation tests (`PASS`), `0 sorry`, `0 native_decide`.

## 4. Broken-Model Negative Controls (`14` Formal Lean + `16` Runtime Capsule NCs)

| Control ID | Broken-Model / Adversarial Claim Tested | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_w9_01_unit_disk_sharp_at_one` | `1`-Clique Unit-Disk nonvanishing claimed at $S = 1$ ($w_0 = -1$) | Mathlib Module `#60` | `REFUTED` ($Z(\{0\}) = 1 + (-1) = 0$; strict $S < 1$ is sharp) |
| `neg_ctrl_w9_02_beta14_fails_unit_and_beta15_fails_half` | $\beta = 14$ claimed closed under $S < 1$, or $\beta = 15$ claimed closed under $S < 1/2$ | Mathlib Module `#60` + Companion | `REFUTED` ($S(14) = 1.518 > 1$; $S(15) = 0.634 > 1/2$) |
| `neg_ctrl_w9_03_schur_commutator_penalty_strict` | Schur-Lemma commutator penalty $-\frac{9}{8}(\lambda_1 - \alpha)^2$ claimed zero for $\lambda_1 \ne \alpha$ | Mathlib Module `#60` | `REFUTED` (strict penalty at $\lambda_1 = 0.94, \alpha = 0.92$) |
| `neg_ctrl_w9_04_temporal_crossing_10910_fails` | Temporal-gauge operator-norm claimed closed on $[1.0905, 1.0910]$ | Mathlib Module `#60` + Companion | `REFUTED` ($4\gamma_{\mathrm{sp}} + 2(1-\rho) - 5 < 0$, `tempG42=-0.001271`) |
| `neg_ctrl_w9_05_unfixed_plaq4_crossing_11230_fails` | Unfixed $4$-link plaquette claimed $> 5/6$ on $[1.1205, 1.1230]$ | Mathlib Module `#60` + Companion | `REFUTED` ($\gamma_P = 0.832003 < 5/6$, `BELOW_5/6_(CONTROL)`) |
| `neg_ctrl_w9_06_degree14_crossing_06710_fails` | Degree-$14$ $2$-link Knabe claimed closed on $[0.5600, 0.6710]$ | Mathlib Module `#60` + Companion | `REFUTED` ($14\rho = 1.0035 > 1$) |
| `neg_ctrl_w9_07_d504_beta28_rejected` | Coarse-block $D_{\mathrm{bdry}} = 504$ L-star claimed closed at $\beta = 28$ | Mathlib Module `#60` | `REFUTED` ($\beta = 28$ violates corner fixed point) |
| `neg_ctrl_w9_05_drop_3d_to_1d_fails_L8_b16` | Dropping 3D Free Lattice Gaussian to Wave 7's 1D chain claimed sufficient at $L=8, \beta=16$ ($S < 1/2$) | Companion | `REFUTED` (3D Gaussian passes at $0.4088 < 1/2$; 1D fails $> 0.54$) |
| `NEG_CTRL_W9_HONEST_BETA6_OPEN` | Physical $\beta = 6.0$ or Clay continuum limit $a \to 0$ claimed closed | Mathlib Module `#60` + Companion | `REFUTED` ($1.1215 < 6.0 < 15$, canyon $> 13.37\times$, explicitly OPEN) |
