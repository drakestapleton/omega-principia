---
audit_metadata:
  paper_number: 578
  paper_stem: su3_beta6_badblock_correlations
  audit_floor: "2026-11-28"
  status: LIVE
  zenodo_doi: "10.5281/zenodo.25020138"
  zenodo_url: "https://zenodo.org/records/25020138"
  hardware_scope: FULL_WORKLOAD_GPU_PASS
  gpu_verdict: FULL_WORKLOAD_GPU_PASS
  workload_kind: full_workload
  payload_bytes: 18874368
  xid_delta: 0
  part2_scope: CPU_ONLY
  lean_file: proofs/Su3Beta6BadBlockLaw.lean
  lean_verified: true
  lean_declarations: 16
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_01_b96_fails_even_site_reflection
    - neg_ctrl_02_wrong_cell_cardinalities_refuted
    - neg_ctrl_03_wrong_pair_multiplicities_refuted
    - neg_ctrl_04_L2_degenerates_bcell_from_216_to_96
    - neg_ctrl_05_L4_breaks_unique_touching_interface
    - neg_ctrl_06_spanning_plaq_at_2b_plus_2_escapes_cell
    - neg_ctrl_07_wrong_targets_refuted
  omc_target_audit:
    witness: CLEAN
    publisher: CLEAN
  capsule_sha256: 0724883abf018e2f045b733054c2cc822d678e65a155ea02c32fdefc17715d0d
  omh08_x0: "0xb8d9f113e94cd30d"
  root_digest: "0xbd215f5501d6cb1a"
---

# Omega Inspector & Audit Receipt — Paper #578 (`su3_beta6_badblock_correlations`)

- **Date:** 2026-12-09
- **Live Zenodo DOI:** `10.5281/zenodo.25020138` (Concept `10.5281/zenodo.25020137`, https://zenodo.org/records/25020138, HTTP `200 OK`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes; anonymous Paper `#573`/`#576`/`#577` reader gratefully credited for proposing the touching-block and direct all-block studies)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Wave 9 Dual-Cliff Canyon Closure (Paper #573): `10.5281/zenodo.25010186` (https://zenodo.org/records/25010186)
  - Degree-40 Chebyshev Majorant & Even-Torus Chessboard Obstruction (Paper #576): `10.5281/zenodo.25013133` (https://zenodo.org/records/25013133)
  - 1/16-Density Stride-2 Osterwalder-Seiler Breakthrough (Paper #577): `10.5281/zenodo.25015897` (https://zenodo.org/records/25015897)

## 1. Pure Seeded OM-2 Witness & S9 Publisher Audit

- **Witness:** `src/omsci_su3_beta6_badblock_correlations.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `functions=97`, `edges=203`, `max_regs=13`, `spill_regs=0`, `param_over6=0`)
- **Literal-Capsule Gate (`literal_audit_gate.txt`):** `src/omsci_literal_audit_gate.om`: `AUDIT_PASS`, `audited_fns=71`, `live_checked=48`, `fixed_pass_text=0`, `lit_only_stage=0`, `lit_tautology_if=0`, `dyn_odec_prints=27`, `no_dyn_report=0`, `no_live_compute=0`
- **Publisher (`S9 PUBLISH`):** `src/omsci_su3_beta6_badblock_correlations_publish.om` (`omega-inspector scan --strict --json`: `rc=0 CLEAN`, `functions=20`, `max_regs=11`, `spill_regs=0`, `param_over6=0`)
- **Verbatim Unified Live Bundle:** `experiments/ym_beta6_badblock_test/raw_logs/su3_beta6_badblock_live_bundle.txt` (`559,430` bytes, `1,749` lines, FIPS 180-4 SHA-256 `dd45e4db438d7e5170fe1348792281be8019f5e0d7ce31a1d2a18c48b12f4396`)
- **8/8 Adversarial Mutation Suite (`mutation_tests.txt`):** `MUTATION_TESTS_PASS=8/8` (`M1` valid perturbation shifts stdout & capsule `386e41a9...`, `M2`..`M8` all trap `rc=108`)

## 2. 3-Node Bit-Exact `OMSC01` Capsule Parity & Fail-Closed Tamper

- **MacBook (`a64macos`):** `paper/su3_beta6_badblock_correlations.omp` (`672`-byte container, SHA-256 `0724883abf018e2f045b733054c2cc822d678e65a155ea02c32fdefc17715d0d`, `verify-capsule rc=0`, `omh08_x0=0xb8d9f113e94cd30d`, `root_digest=0xbd215f5501d6cb1a`)
- **DGX Spark (`aarch64` Linux CPU):** byte-identical `0724883abf018e2f045b733054c2cc822d678e65a155ea02c32fdefc17715d0d`, `verify-capsule rc=0`, 1-bit tamper `rc=61`
- **Raspberry Pi 5 `hub` (`aarch64` Linux):** byte-identical `0724883abf018e2f045b733054c2cc822d678e65a155ea02c32fdefc17715d0d`, `verify-capsule rc=0`, 1-bit tamper `rc=61`
- **`x86linux` cross-compile check:** `omc target x86linux` emits valid `432,668`-byte ELF binary
- **Publisher tamper test:** 1-bit byte-64 tamper exits `rc=61` emitting `0` bytes (`paper/su3_beta6_badblock_correlations.{tex,pdf,zenodo.json,cff}` emit cleanly with `OVERFULL_HBOX=0`, `MISSING_CHAR=0`, `0` plural pronouns)

## 3. Silicon Scope: Part 1 (`FULL_WORKLOAD_GPU_PASS`) & Part 2 (`CPU_ONLY`)

- **Part 1 (`FULL_WORKLOAD_GPU_PASS`, 48-SM Blackwell GB10 SM121 Zero-CUDA VFIO v6):**
  - `workload_kind=full_workload` (`lattice_qcd`), `payload_bytes=18874368` (`16^4 x 4` links), `PID_PRE=PID_POST=201107`, `RUN_RC=0`, `POST_TEST_VEC_RC=0`, `NVIDIA_MODS=0`, `DMESG_BASE=0`, `DMESG_AFTER=0`, `XID_DELTA=0`, `DMESG_TOTAL_LINES=1777`.
  - Pre-production `8^4` fixed-field parity vs pure-OM-2 FP64 CPU: `GPU_GATE8_PASS`, `P3` GPU `0.4447657957` vs CPU `0.4447657801` (`abs_diff=1.56e-8`), `max_plaq_abs_diff=2.187e-7`, `n_bad_gpu=n_bad_cpu=115`, `b96_mismatch=0`, `bcell_mismatch=0`.
  - `48` chains (`16`/volume = `8 HOT + 8 COLD`), `56,000` configs (`L=8: 32,000`, `L=12: 16,000`, `L=16: 8,000`), `61,696,000` block samples, `max_unit_err=8.35e-7`, `total_gpu_us=468885426`.
  - `B_b^96` clears $P_1, P_{2,\text{face}}, C_3, C_4$ at $L=16$ (`2.21x`, `4.51x` with `R_face=1.0845`, `8.96x`, `16.7x` below `c = 4573/136080 = 0.033605232`), `91.29%` strictly separated at `L=16` (`29,975/32,836`; `91.33%` = `55,884/61,190` pooled across `L=8,12,16`); `B_b^cell` (`216` plaq/cell, even-reflection invariant `bcell_leaks=0`) fails (`P1=1.005c`, `P2_face=5.78c^2`, `R_face=5.717`, `C3=23.4c^3`, `C4=554c^4`).
- **Part 2 (`CPU_ONLY`, 0% GPU, `1,048` Spark Grace CPU runs, `unit_errs=0`, `viol_errs=0`):**
  - Exact $\beta=0$ 2D Haar Migdal-Weyl quadrature (`q0_N256=0.1395714458`) + Dual-TI (`|z_dual| < 1 sigma`: `0.963`, `0.015`, `0.395`, `0.442` at $\beta=6.0$):
  - `OS-96` `PASS_AT_BETA6` on `L=4,8` (`p_wall=0.020884 / 0.025643 < c`, `beta*=5.888 / 5.941`, `n_uniq=n_ge`, `ridge_max<=0.294`).
  - `OS-CELL` `OBSTRUCTED_AT_BETA6` on `L=4,8` (`p_wall=0.277724 / 0.243689`, `beta*=8.455 / 7.730`) via `89.8%-97.4%` shared-2D-ridge collapse (`n_uniq=0.275/0.341`).

## 4. Lean 4 Formal Verification (`#print axioms`, `0 sorry`, `0 native_decide`) & Negative Controls

- `proofs/Su3Beta6BadBlockLaw.lean` (`SHA-256 0c966f65c5bd85cf12f66388c66f2945d4486352d1790601a4d2849a3ad6f39d`):
  - Verified bit-identically with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings) on Apple Silicon MacBook (`lean_mac.txt`) and DGX Spark (`lean_spark.txt`).
  - `16/16` `#print axioms` declarations (`9` theorems + `7` broken-model controls), `0 sorry`, `0 native_decide`, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]`; Mac `7` `[]`, `1` `[propext]`, `5` `[propext, Quot.sound]`, `3` `[propext, Classical.choice, Quot.sound]`; Spark `7` `[]`, `1` `[propext]`, `2` `[propext, Quot.sound]`, `6` `[propext, Classical.choice, Quot.sound]`).

| Control ID | Broken-Model / Adversarial Claim Refuted | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_b96_fails_even_site_reflection` | `B_b^96` claimed even-site reflection invariant | `Su3Beta6BadBlockLaw.lean` | `REFUTED` |
| `neg_ctrl_02_wrong_cell_cardinalities_refuted` | Wrong interior/face/ridge decomposition of `B_b^cell` | `Su3Beta6BadBlockLaw.lean` | `REFUTED` |
| `neg_ctrl_03_wrong_pair_multiplicities_refuted` | Wrong face/edge/diagonal pair multiplicities | `Su3Beta6BadBlockLaw.lean` | `REFUTED` |
| `neg_ctrl_04_L2_degenerates_bcell_from_216_to_96` | `L=2` claimed to preserve 216-plaquette non-degeneracy | `Su3Beta6BadBlockLaw.lean` | `REFUTED` |
| `neg_ctrl_05_L4_breaks_unique_touching_interface` | `L=4` wraparound claimed to keep touching interface unique | `Su3Beta6BadBlockLaw.lean` | `REFUTED` |
| `neg_ctrl_06_spanning_plaq_at_2b_plus_2_escapes_cell` | Spanning boundary plaquette at `2b+2` claimed inside cell | `Su3Beta6BadBlockLaw.lean` | `REFUTED` |
| `neg_ctrl_07_wrong_targets_refuted` | Falsified Paper #573 3-channel rational targets `c, c^2, c^3, c^4` | `Su3Beta6BadBlockLaw.lean` | `REFUTED` |

- **Honest Open / `NOT_RUN` Scope:** Torus volumes $L > 16$ (`NOT_RUN`), an analytic zero-MC proof of $B_b^{96}$ decorrelation without boundary-ridge enlargement (OPEN), and the Clay $a \to 0$ continuum mass gap (OPEN) are explicitly marked non-claimed.
