---
audit_metadata:
  paper_stem: su3_beta6_chebyshev_chessboard_obstruction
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
    - neg_ctrl_01_paper573_boltzmann_cannot_close_beta6
    - neg_ctrl_02_shifted_majorant_fails_left_at_3_4
    - neg_ctrl_03_shifted_majorant_fails_right_at_5_4
    - neg_ctrl_04_majorant_nontrivial_below_threshold
    - neg_ctrl_05_perturbed_c40_fails_nonneg
    - neg_ctrl_06_certifier_rejects_overshifted_targets
---

# Omega Inspector & Lean 4 Audit Receipt: `su3_beta6_chebyshev_chessboard_obstruction` (Paper #576)

- **Date:** 2026-12-09
- **Publication Status:** `PRE_PUBLISH_AUDIT` (awaiting `@verifier` approval before minting live Zenodo DOI via `publish_bundle.sh --zenodo-only`)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes; anonymous Paper #573 reader gratefully credited for the degree-40 Chebyshev majorant coefficients and chessboard test proposal)
- **License:** `Apache-2.0 WITH LLVM-exception` (code & proofs); `CC-BY-4.0` (manuscript)
- **Cited Predecessor DOIs (HTTP `200 OK`):**
  - Path 1 Preregistered N=26,000 Beta=6.00 Study (Paper #575): `10.5281/zenodo.25011364` (https://zenodo.org/records/25011364)
  - 3-Grid Physically Matched GEVP & Continuum Extrapolation (Paper #574): `10.5281/zenodo.25010566` (https://zenodo.org/records/25010566)
  - Wave 9 Dual-Cliff Canyon Closure (Paper #573): `10.5281/zenodo.25010186` (https://zenodo.org/records/25010186)

## 1. Execution Scope & Hardware Disclosure (`CPU_ONLY`)
- **Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, `0%` GB10 GPU usage; executed strictly on Apple Silicon MacBook ARM64 and DGX Spark Grace CPU ARM64).
- **Part A Verdict (`PASS`, `14.20σ` below target):**
  - Zero-float 288-bit integer Bernstein certifier (`experiments/ym_beta6_chessboard_test/src/chebyshev_majorant_cert.om`): proves $P(D) \ge +3.647\times 10^{-8} > 0$ on $[-1, 2/3]$ (`33` leaves) and $P(D) \ge 1 + 6.456\times 10^{-8} > 1$ on $[2/3, 1]$ (`42` leaves), exact Paper #573 3-channel target $p_{\mathrm{block,max}} = 4573/136080 \approx 0.033605232$, Boltzmann floor $96 e^{-7.5} > 0.053 > 0.0336052$, and `2/2` shifted runtime negative controls fail as expected.
  - Independent 4-chain (2 HOT + 2 COLD, `3,000` configs = `73,728,000` plaquettes, `0` violations) $8^4$ Wilson MC at $\beta = 6.0$ (`su3_beta6_L8_majorant_mc.om`): $\langle\text{plaq}\rangle = 0.594199 \pm 0.000061$, $\Pr(D \ge 1.25) = 0.00015757 \pm 0.00000160$, $\mathbb{E}[P(D)] = 0.00031645 \pm 0.00000237$, **$96\,\mathbb{E}[P(D)] = 0.030380 \pm 0.000227 < 0.0336052$ (`14.20σ` margin; HOT vs COLD $|z| \le 1.05$)**.
- **Part B Verdict (`CORRELATION_OBSTRUCTION` at $\beta = 6.0$; exact crossing $\beta^* = 8.028 \pm 0.002$):**
  - Exact $\beta = 0$ 2D Haar Migdal–Weyl baseline (`su3_beta0_haar_torus_exact.om`, `1e-10` convergence, $10^6$-draw 2D Haar MC cross-check $z = -1.09$): $F_2(0) = -1.964979$, $F_{4,6,8,\infty}(0) = -1.969179$, $q_\infty(0) = 0.1395714458$.
  - 33-point $\beta$-TI across even tori $L \in \{2, 4, 6, 8\}$ (`685` Spark CPU ensembles, `132` staggered-vs-randomized ergodicity pairs) + 4 independent 32-point direct $\lambda$-wall TI checks (`+0.18σ`, `-0.40σ`, `+1.27σ`, `-1.21σ`): $96\,q_L(6.0) = 0.3985 \to 0.4191 \to 0.4229 \to \mathbf{0.4251}$ (`12.65×` target, `28.10×` single-plaquette) $\rightarrow$ `CORRELATION_OBSTRUCTION`; crossing at **$\beta^*(L=8) = 8.028 \pm 0.002$** (Wave 9 dynamic **`7.575`**), cutting Wave 9's $\beta = 15$ cliff nearly in half (`96 q_8 = 0.01039` at $\beta = 9$, `0.0000055` at $\beta = 15$).
- **Nodes Verified (3-Node Bit-Exact Capsule Parity):**
  - Apple Silicon MacBook ARM64 (`a64macos`, `omc` + `lean 4.32.2` + `omega-inspector` + `tectonic`)
  - DGX Spark Grace ARM64 (`aarch64`, `omc` + `lean 4.36.0` + `omega-inspector`, CPU-only)
  - Raspberry Pi 5 `hub` ARM64 (`aarch64`, `omc` + `omega-inspector`)
- **Open Mathematical Boundaries (No Overclaiming):** Physical $\beta = 6.0$, the narrowed chessboard gap $[6.0, 8.03)$, and the analytical Clay Millennium $a \to 0$ continuum Yang--Mills mass gap remain **explicitly OPEN**.

## 2. Static, Literal-Audit & 3-Node Capsule Verification (`omega-inspector` + `omsci_literal_audit_gate`)
- All `6/6` experiment `.om` engines (`chebyshev_majorant_cert.om`, `chebyshev_root_factors.om`, `su3_beta6_L8_majorant_mc.om`, `su3_beta0_haar_torus_exact.om`, `su3_chessboard_ti.om`, `su3_chessboard_analyze.om`): `omega-inspector scan --strict --json` $\rightarrow$ `rc=0 CLEAN`, `param_over6=0`, `7/7` MacBook == Spark 0-byte diff parity.
- `experiments/ym_beta6_chessboard_test/raw_logs/su3_beta6_chebyshev_chessboard_live_bundle.txt` (`14,079` bytes, `235` lines, SHA-256 `3188f628412b1d9e00f9d5624e0bed3ac47a4239c9bc6e659e6a7de0088f75b2`): verbatim concatenation of `chebyshev_cert_mac.txt`, `root_factors_mac.txt`, `L8_mc_selftest_mac.txt`, `beta0_exact_mac.txt`, `chess_ti_selftest_mac.txt`, and `analyze_mac.txt`.
- `src/omsci_su3_beta6_chebyshev_chessboard_obstruction.om` (SHA-256 `6fba027c952b6fb442bf45928909b7f5b4bf78f489a3c06baae137f3398fc250`):
  - `omega-inspector scan --strict --json` (`omega_inspector_witness.json`): `rc=0 CLEAN`, `functions=81`, `max_regs=13`, `reg_over=0`, `spill_regs=0`, `param_over6=0`, `call_cycles=0`.
  - `src/omsci_literal_audit_gate.om` (`literal_audit_gate.txt`): `AUDIT_PASS` (`rc=0`, `audited_fns=55`, `live_checked=33`, `dyn_odec_prints=23`, `0` flags, zero hardcoded summary literals).
  - Live FIPS 180-4 SHA-256 matches `3188f628412b1d9e00f9d5624e0bed3ac47a4239c9bc6e659e6a7de0088f75b2`; `8/8` adversarial mutation tests PASS (`mutation_tests.txt`); 3-target compiles (`a64macos`, `aarch64`, `x86linux`) PASS.
- `src/omsci_su3_beta6_chebyshev_chessboard_obstruction_publish.om` (SHA-256 `8136a22827bd490fec7d7ca8fba4ae24d3cabd943377ea50c47daad42b19adc3`):
  - `omega-inspector scan --strict --json` (`omega_inspector_publish.json`): `rc=0 CLEAN`, `functions=20`, `max_regs=11`, `reg_warn=0`, `reg_over=0`, `spill_regs=0`.
  - `TEX1`/`ZEN1`/`CFF1` emission PASS (`paper/su3_beta6_chebyshev_chessboard_obstruction.tex` `9c12b590...`, `.zenodo.json` `fede25d9...`, `.cff` `f91f4863...`); 1-bit tamper fails closed (`rc=61`, 0 bytes emitted); `tectonic` PDF build (`paper/su3_beta6_chebyshev_chessboard_obstruction.pdf`, `108,549` bytes, SHA-256 `744f7c36f89cf114c19608390e3b830ea6a6422719a3132d015b405bd99f3b1c`) yields `OVERFULL_HBOX=0`, `MISSING_CHAR=0`; solo-author voice audit (`0` plural pronouns).
- `paper/su3_beta6_chebyshev_chessboard_obstruction.omp` (`672`-byte OMSC01 capsule): `omega-inspector verify-capsule` $\rightarrow$ `rc=0 PASS` on all 3 nodes (`MacBook`, `Spark`, `Pi 5`), `omh08_x0=0x56ea3c937ed164b0`, `root_digest=0x1cf91503f0758db9`, 3-node SHA-256 `a3296dff693169a4b9fbdf484f10f82eec6355b35ad71cd847d0b1e505ec2027`, 1-bit tamper fails closed (`rc=61` in both `VERI` mode and `omega-inspector`).

## 3. Lean 4 Formal Verification (`0 sorry`, `0 native_decide`, Standard Axioms Only)
- `proofs/Su3Beta6ChebyshevMajorantLaw.lean` (SHA-256 `e64caee5e623ec4bcc0681e970c75c0bb9ec33b70db340c2f4cd8fc2104531a9`):
  - Verified bit-identically with `lean -DwarningAsError=true` (`exit 0`, `0` errors, `0` warnings, `lean_mac.txt == lean_spark.txt`) on Apple Silicon MacBook (`Lean 4.32.2`) and DGX Spark (`Lean 4.36.0`).
  - `15/15` audited declarations (`9` core theorems/certificates + `6` `neg_ctrl_*` broken-model negative controls): `0 sorry`, `0 native_decide`, strictly standard Lean 4 core axioms (`7/15` depend on `[]`, `5/15` on `[propext, Quot.sound]`, `3/15` on `[propext, Classical.choice, Quot.sound]`).
- **Combined Totals:** `15/15` audited Lean 4 declarations, `6` formal broken-model negative controls refuted (`PASS`), `2` zero-float Bernstein runtime negative controls (`PASS`), `16` runtime capsule negative controls (`PASS`), `8/8` adversarial witness mutation tests (`PASS`), `0 sorry`, `0 native_decide`.

## 4. Broken-Model Negative Controls (`6` Formal Lean 4 + `16` Runtime Capsule NCs)

| Control ID | Broken-Model / Adversarial Claim Tested | Source Module | Verdict |
|---|---|---|---|
| `neg_ctrl_01_paper573_boltzmann_cannot_close_beta6` | Paper #573 bare Boltzmann floor $96 e^{-7.5}$ claimed $\le 0.0336052$ | `Su3Beta6ChebyshevMajorantLaw.lean` | `REFUTED` ($96 e^{-7.5} > 0.053 > 0.0336052$) |
| `neg_ctrl_02_shifted_majorant_fails_left_at_3_4` | Left-shifted majorant $Q(x) - 1000$ claimed $\ge 0$ on $[-1, 2/3]$ | `Su3Beta6ChebyshevMajorantLaw.lean` | `REFUTED` ($Q(0) - 1000 = -370 < 0$) |
| `neg_ctrl_03_shifted_majorant_fails_right_at_5_4` | Right-shifted majorant $Q(x) - 10^8 - 100$ claimed $\ge 0$ on $[2/3, 1]$ | `Su3Beta6ChebyshevMajorantLaw.lean` | `REFUTED` (fails strictly at $x = 2/3$) |
| `neg_ctrl_04_majorant_nontrivial_below_threshold` | Majorant claimed trivially constant ($\ge 10^{-5}$ everywhere) | `Su3Beta6ChebyshevMajorantLaw.lean` | `REFUTED` ($P(3/4) = 6.3\times 10^{-6} < 10^{-5}$) |
| `neg_ctrl_05_perturbed_c40_fails_nonneg` | Perturbing top Chebyshev coefficient $c_{40}$ claimed harmless | `Su3Beta6ChebyshevMajorantLaw.lean` | `REFUTED` (breaks non-negativity at $x = 0$) |
| `neg_ctrl_06_certifier_rejects_overshifted_targets` | Kernel Bernstein certificate verifier claimed to accept overshifted targets | `Su3Beta6ChebyshevMajorantLaw.lean` | `REFUTED` (fails closed on both Left & Right shifts) |
