---
audit_metadata:
  paper_stem: su3_path1_b600_L16_26k_prereg
  audit_floor: "2026-11-28"
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  claims_gpu: true
  gpu_verdict: FULL_WORKLOAD_GPU_PASS
  workload_kind: full_workload
  payload_bytes: 18874368
  xid_delta: 0
  lean_verified: true
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_1_imbalanced_hot_cold
    - neg_ctrl_2_duplicate_seed
    - neg_ctrl_3_archival_late_window_leak
    - neg_ctrl_4_nonpositive_replicate_refutes_claims
    - neg_ctrl_5_wide_ci_refutes_equivalence
    - neg_ctrl_6_negative_weight_breaks_chi2_nonneg
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_path1_b600_L16_26k_prereg` (Paper #575)

- **Date:** 2026-12-09
- **Publication Status:** `PRE_PUBLISH_AUDIT` (awaiting `@verifier` approval before minting live Zenodo DOI via `publish_bundle.sh --zenodo-only`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - 3-Grid Physically Matched GEVP & Continuum Extrapolation (Paper #574): `10.5281/zenodo.25010566` (https://zenodo.org/records/25010566)
  - Wave 9 Dual-Cliff Canyon Closure (Paper #573): `10.5281/zenodo.25010186` (https://zenodo.org/records/25010186)
  - Wave 8 GB10 GPU Dual-Cliff (Paper #572): `10.5281/zenodo.24974107` (https://zenodo.org/records/24974107)

## 1. Execution Scope & Live GB10 Hardware Telemetry (`FULL_WORKLOAD_GPU_PASS`)
- **GPU Scope Verdict:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=full_workload`, `lattice_shape=16^4x4_links`, `payload_bytes=18874368`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=PID_POST=201107`, `RUN_RC=0`, `POST_TEST_VEC_RC=0`, `DMESG_BASE=0`, `DMESG_AFTER=0`, Spark `BOARD.md` `CLAIM 2026-12-09T11:27:17Z -> RELEASE 2026-12-09T12:08:19Z`).
- **Frozen Preregistration & Section 5 Pre-Production Gate:**
  - `experiments/su3_4d_b600_L16_path1_26k/PREREGISTRATION.md` (SHA-256 `fd47a167a408a564d0227f48c5cbb9e0cd3476f8de6c67dd6d4934e775f31d14`, unmodified).
  - `SECTION5_GATE_PASS scope=FULL_WORKLOAD_GPU_PASS`: identical-field $16^4$ `P3 abs=6.0e-9`, `staples_k1=8.09e-7`, `or_k3=8.77e-7`, `ape10=3.28e-7`, `B1=2.53e-7`, `B2=4.95e-7`, `ape17=4.45e-7`, `P5=7.57e-7`, `6^4` & `16^4` HB within `0.70` & `1.96` sigma, `unit16=7.67e-7`, `gauge_inv=2.93e-8`, `temporal_loc=0.0`.
- **Live $N=26,000$ Production Ensemble (`26 x 1,000`, `13` HOT / `13` COLD, seeds `20269000..20269025`):**
  - `P3_spatial = 0.593684 +/- 0.000004` (HOT-vs-COLD `z = 1.4676`), thermalization `26/26` (`max |z| = 2.2634`), mean `tau_int = 0.6965` (`max = 0.8759`), `max_unit_err = 8.01e-7`.
  - **Frozen Predeclared Verdicts (Primary Late Window `[0.373, 0.559] fm`, $\tau \in \{4,5,6\}$, Margin $\pm 0.25\,r_0 m$):**
    - `LATE_FIT_STATUS=ALL_POSITIVE` (`0/26` failed replicates); `VISIBILITY_VERDICT=BOTH_VISIBLE_AT_0559FM` (`SNR_B2(6)=6.0423`, `SNR_P5(6)=7.0013`).
    - Early `[0.093, 0.373] fm` (`Delta(r_0 m) = +0.3038`, `z = +11.33`) converges on late `[0.373, 0.559] fm` to `Delta(r_0 m) = -0.0356`, `95%` Student-$t_{25}$ CI `[-0.3231, +0.2520]`, `z = -0.2547`.
    - Strictly honest verdicts: **`EQUIVALENCE_INCONCLUSIVE`** (CI straddles `±0.25`), **`NO_RESOLVED_DIRECTION`** (CI straddles `0`), **`INDEP_NULL_GATE=PASS`** (Arvesen `max |z| = 1.1159 <= 4.0` across `325` pairs).
- **Nodes Verified (3-Node Bit-Exact Capsule Parity):**
  - Apple Silicon MacBook ARM64 (`a64macos`, `omc` + `lean 4.32.2` + `omega-inspector` + `tectonic`)
  - DGX Spark Grace ARM64 (`aarch64`, `omc` + `omega-inspector`, CPU-only capsule replay; prior GPU generation verified on live 48-SM SM121 VFIO v6)
  - Raspberry Pi 5 `hub` ARM64 (`aarch64`, `omc` + `omega-inspector`)
- **Open Mathematical Boundaries (No Overclaiming):** This paper reports a finite-spacing $\beta=6.00, L=16$ lattice probe comparison whose frozen late-window equivalence interval `[-0.3231, +0.2520]` is explicitly inconclusive against `±0.25`. It does **not** claim to prove the analytical Clay Millennium $a \to 0$ continuum Yang--Mills mass gap, which remains explicitly OPEN.

## 2. Static, Literal-Audit & 3-Node Capsule Verification (`omega-inspector` + `omsci_literal_audit_gate`)
- `experiments/su3_4d_b600_L16_path1_26k/raw_logs/su3_path1_b600_L16_26k_live_bundle.txt` (`21,315` bytes, `235` lines, SHA-256 `ec116744714898c22f814eb300fde7bd666fa20f7868986ef9fc2e9749fba96b`): verbatim concatenation of `PREREGISTRATION.sha256`, `cpu_ref16.log`, `section5_gate.log`, `run_path1.log`, `summary_checkpoint_20k.txt`, and `summary_final_26k.txt`.
- `src/omsci_su3_path1_b600_L16_26k_prereg.om` (SHA-256 `d08fe52214f75d7fc32bc1f158b9e94b6c62e5995e56728e71caeadb40668536`):
  - `omega-inspector scan --strict --json` (`omega_inspector_witness.json`): `rc=0 CLEAN`, `functions=80`, `max_regs=13`, `reg_over=0`, `spill_regs=0`, `param_over6=0`, `call_cycles=0`.
  - `src/omsci_literal_audit_gate.om` (`literal_audit_gate.txt`): `AUDIT_PASS` (`rc=0`, `audited_fns=54`, `live_checked=30`, `dyn_odec_prints=22`, `0` flags, zero hardcoded summary literals).
  - Live FIPS 180-4 SHA-256 matches `ec116744714898c22f814eb300fde7bd666fa20f7868986ef9fc2e9749fba96b`; `8/8` adversarial mutation tests PASS (`mutation_tests.txt`); 3-target compiles (`a64macos`, `aarch64`, `x86linux`) PASS.
- `src/omsci_su3_path1_b600_L16_26k_prereg_publish.om` (SHA-256 `69555fbfe669dc774028ec318dfe827b721f88c241e65d7351e6e699759c7fa2`):
  - `omega-inspector scan --strict --json` (`omega_inspector_publish.json`): `rc=0 CLEAN`, `functions=20`, `max_regs=11`, `reg_warn=0`, `reg_over=0`, `spill_regs=0`.
  - `TEX1`/`ZEN1`/`CFF1` emission PASS (`paper/su3_path1_b600_L16_26k_prereg.tex` `eb400cad...`, `.zenodo.json` `2553b40f...`, `.cff` `613bf13a...`); 1-bit tamper fails closed (`rc=61`, 0 bytes emitted); `tectonic` PDF build (`paper/su3_path1_b600_L16_26k_prereg.pdf`, `106,337` bytes, SHA-256 `edde48e3bf3e3317af70984011c57674c9a4b8dbdce3c6758d8ece0b153d313a`) yields `OVERFULL_HBOX=0`, `MISSING_CHAR=0`; solo-author voice audit (`0` plural pronouns).
- `paper/su3_path1_b600_L16_26k_prereg.omp` (`672`-byte OMSC01 capsule): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS` on all 3 nodes (`MacBook`, `Spark`, `Pi 5`), `omh08_x0=0xa2dc228728ebef47`, `root_digest=0x7b0cfdbe95bbe043`, 3-node SHA-256 `dd68ce15a1d66f8f525809b34bace51b0b1a51cc104fee9ef87d3a09476c8368`, 1-bit tamper fails closed (`rc=61` in both `VERI` mode and `omega-inspector`).

## 3. Lean 4 Formal Verification (`0 sorry`, `0 native_decide`, Standard Axioms Only)
- `proofs/Su3Path1B600L16Law.lean` (SHA-256 `8cea710bf72831ee68515dfd6802c7b871ab172d056a09d8cb6f8f1ae0208413`):
  - Verified with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings) on both Apple Silicon MacBook and DGX Spark Lean `4.36.0`.
  - `24/24` audited theorems (`18` core theorems + `6` `neg_ctrl_*` broken-model negative controls): `0 sorry`, `0 native_decide`, strictly standard Lean 4 core axioms (`19/24` depend on `[]`, `2/24` on `[propext]`, `2/24` on `[propext, Quot.sound]`, `1/24` on `[propext, Classical.choice, Quot.sound]`).
- **Combined Totals:** `24/24` audited Lean 4 theorems, `6` formal broken-model negative controls refuted (`PASS`), `16` runtime capsule negative controls (`PASS`), `8/8` adversarial witness mutation tests (`PASS`), `0 sorry`, `0 native_decide`.

## 4. Broken-Model Negative Controls (`6` Formal Lean 4 + `16` Runtime Capsule NCs)

| Control ID | Broken-Model / Adversarial Claim Tested | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_1_imbalanced_hot_cold` | Imbalanced HOT/COLD chain split (`14/12` instead of `13/13`) claimed balanced | `Su3Path1B600L16Law.lean` | `REFUTED` (balance predicate strictly false) |
| `neg_ctrl_2_duplicate_seed` | Reused chain seed across independent trajectories claimed distinct | `Su3Path1B600L16Law.lean` | `REFUTED` (seed injectivity violated) |
| `neg_ctrl_3_archival_late_window_leak` | Out-of-window lags ($\tau = 3$ or $\tau = 7$) claimed inside `[0.373, 0.559] fm` | `Su3Path1B600L16Law.lean` | `REFUTED` ($\tau=3 \leftrightarrow 0.279\,\mathrm{fm}$, $\tau=7 \leftrightarrow 0.652\,\mathrm{fm}$) |
| `neg_ctrl_4_nonpositive_replicate_refutes_claims` | Failed nonpositive jackknife replicate claimed compatible with equivalence or direction | `Su3Path1B600L16Law.lean` | `REFUTED` (fail-closed gate blocks claims) |
| `neg_ctrl_5_wide_ci_refutes_equivalence` | Wide 95% CI straddling `±0.25` (as observed: `[-0.3231, +0.2520]`) claimed equivalent | `Su3Path1B600L16Law.lean` | `REFUTED` (`EQUIVALENCE_INCONCLUSIVE` forced) |
| `neg_ctrl_6_negative_weight_breaks_chi2_nonneg` | Negative WLS weights claimed to preserve quadratic $\chi^2 \ge 0$ | `Su3Path1B600L16Law.lean` | `REFUTED` (explicit negative-$\chi^2$ counterexample) |
