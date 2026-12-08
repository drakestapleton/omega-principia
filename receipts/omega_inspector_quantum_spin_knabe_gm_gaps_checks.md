---
audit_metadata:
  paper_id: paper513_quantum_spin_knabe_gm_gaps
  stem: quantum_spin_knabe_gm_gaps
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/QuantumSpinKnabeLaw.lean
  lean_version: "4.32.2 (MacBook Apple Silicon arm64-apple-darwin24.6.0)"
  lean_theorems: 62
  lean_audited_axioms_theorems: 17
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_xxx_fm_linear_ramp_below_gm
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_xxx_fm_n4_strictly_below_gm
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_xxx_afm_n3_frustrated
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_non_projector_idempotence_breaks_knabe
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_non_commuting_distant_breaks_knabe
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_negative_ldlt_pivot_refutes_psd
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_below_knabe_threshold_nonpositive
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_below_gm_threshold_nonpositive
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_unverified_gm_prefactor_violates_commuting_ceiling
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_non_dd_remainder_allows_indefinite
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wrong_kernel_vector_invalidates_lift
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_honeycomb_below_threshold_nonpositive
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #513 — `quantum_spin_knabe_gm_gaps`

- **Title:** Exact Rational Knabe, Gosset–Mozgunov, and 2D Honeycomb Spectral Mass-Gap Certificates for Quantum Spin Systems in Pure Seeded Omega and Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_PRONOUN_COUNT=0`)
- **Date:** `2026-12-07`
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon macOS `a64macos` standalone verification; zero GPU touch, `gpu_silicon: NOT_RUN`, zero SSH, zero C/GCC/libc/CUDA/Wolfram, zero floats).

## Lean 4 Verification (`proofs/QuantumSpinKnabeLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/QuantumSpinKnabeLaw.lean` -> `rc=0` (zero errors, zero warnings)
- **File SHA-256:** `879e2f9a02b85173c3b9986fdbc03de6e1fa3540fc0e81a8fcc7452bfbc20002` (bit-identical to `experiments/quantum_spin_knabe_gaps/QuantumSpinKnabeLaw.lean`, verified on MacBook Lean `4.32.2`)
- **Counts:** `62` `theorem` declarations (`17` audited via `#print axioms`, `12` broken-model `neg_ctrl_*` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.

## Headline Certified Rational Spectral Mass Gaps (Pure Zero-Float OM-2)

- **Knabe (1988) & Gosset–Mozgunov (2016) Theorem 2:** Exact quadratic-weight Dirichlet Laplacian derivation ($c_j = j(n-j)$, $6S_1 = (n-1)n(n+1)$, $\alpha - \beta = S_1$, $5\beta = S_1(n^2-4)$), exact prefactor $\frac{5n(n+1)}{6(n^2-4)}$ respecting commuting-projector ceiling $\le 1$ (refuting sketch prefactor $\frac{5(n^2+n+6)}{3n(n+1)}$ which gives $5/4 > 1$ at $n=3$), strictly sharper threshold $\frac{6}{n(n+1)} < \frac{1}{n-1}$ for all $n \ge 4$.
- **2D Honeycomb ($z = 3$):** 4-site star / 6-site hexagon $\gamma_\infty^{\text{2D}} \ge 2(\gamma_{\text{hex}} - 1/2)$, 12-site unweighted extended hexagon $\gamma_\infty^{\text{2D}} \ge \frac{4}{3}(\gamma_{\text{ext}} - 1/4)$, and 12-site weighted extended hexagon (inner weight $3$, spoke weight $2$; $S_1=10, c_H=4, \alpha=26, \beta=21, \rho_{\text{disj}} \le 13 \le 21$) proving $\gamma_\infty^{\text{2D}} \ge \frac{25}{21}(\gamma_{\text{ext}} - \frac{1}{5})$.
- **1D Spin-1 AKLT ($P_{S=2}$, $n=6$, $d=141$, $S=16384$ margin `302231324`):** $\gamma_6 \ge 199/500$ certifies Knabe $\gamma_\infty^{\text{AKLT}} \ge 99/400 = 0.2475$, **GM $\gamma_\infty^{\text{AKLT}} \ge 893/3200 = 0.2790625$** (projector units) and **$\Delta_\infty^{\text{AKLT}} \ge 893/1600 = 0.558125$** (standard Spin-1 operator units $2\sum P_{S=2}$). Strict monotonic progression $37/180 < 71/280 < 893/3200$ across $n=4,5,6$.
- **1D Spin-1/2 Majumdar–Ghosh ($P_{S=3/2}$, 2-site blocked $k=4$, 8 spins, $d=70$, $S=16384$ margin `181303285`):** $\tilde{\gamma}_4 \ge 171/500$ with exact $2/3$ blocking reduction certifies Knabe $\gamma_\infty^{\text{MG}} \ge 13/1500$, **GM $\gamma_\infty^{\text{MG}} \ge 7/180 \approx 0.038889$** (projector units) and **$\Delta_\infty^{\text{MG}} \ge 7/240 \approx 0.029167 > 0$** (physical Spin-1/2 units $\frac{3}{4}\sum P_{S=3/2}$).
- **Gapless & Frustrated Controls:** XXX-FM ($P_{S=0}$, $n=3..6$) refuses GM thresholds $6/(n(n+1))$ with exact linear-ramp Rayleigh quotient $R(v) = \frac{6}{n(n+1)}$ for all $n \ge 2$ (and explicit $n=4$ witness $17/58 < 3/10$); frustrated XXX-AFM ($P_{S=1}$, $n=3..6$) certifies $H_n \succeq \frac{49}{100}I$ with zero kernel lift ($\ker H_n = \{0\}$).

## Verbatim `omega-inspector` Static & Capsule Audit

### Witness Engine (`src/omsci_quantum_spin_knabe_gm_gaps.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":97,"edges":155,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Fail-Closed Publisher (`src/omsci_quantum_spin_knabe_gm_gaps_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Capsule Verification & 1-Bit Tamper Controls (`paper/quantum_spin_knabe_gm_gaps.omp`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x8433b21c6c5cc82f","root_digest":"0x4e4956e798aaa696"}
```
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x8433b21c6c5cc82f","root_digest":"0x4e4956e798aaa696"}
```
- Witness self-test: `OMSC01_QUANTUM_SPIN_KNABE_GM_GAPS_WITNESS: PASS` (`16/16` runtime NCs, `6/6` capsule guards, `CAPS_CLI_BIT_EXACT=1`, `VERI_PASS omh08_x0=0x8433b21c6c5cc82f`).
- Publisher 1-bit tamper check (`byte[64] ^= 1`): `TAMPER_INSPECTOR_RC=61`, `TAMPER_PUB_RC=61`, `TAMPER_PUB_BYTES=0`.

## Typesetting, Metadata & Artifact SHA-256 Manifest

- `jq . paper/quantum_spin_knabe_gm_gaps.zenodo.json`: `JQ_VALID=1`
- `tectonic -X compile paper/quantum_spin_knabe_gm_gaps.tex --outdir paper`: `OVERFULL_HBOX=0`
- Solo-author voice check: `PLURAL_PRONOUN_COUNT=0`
- `receipt-lint-cli.js check receipts/omega_inspector_quantum_spin_knabe_gm_gaps_checks.md --json`: `rc=0`, `"ok": true`, `"errorCount": 0`, `"warnCount": 0`, `"findings": []`

| Artifact | SHA-256 |
| :--- | :--- |
| `src/omsci_quantum_spin_knabe_gm_gaps.om` | `22ca8f96928c057f36564b022b557c8a37576cd8adf25028125dfb89c8a214ae` |
| `src/omsci_quantum_spin_knabe_gm_gaps_publish.om` | `2e16c17bd2d9e70e8fd4fd11a24d4aced25bd9163f985f8bde4a1b54be2dd13f` |
| `proofs/QuantumSpinKnabeLaw.lean` | `879e2f9a02b85173c3b9986fdbc03de6e1fa3540fc0e81a8fcc7452bfbc20002` |
| `paper/quantum_spin_knabe_gm_gaps.omp` | `c2ba5e99fdb353c43dcc44daa1714bbe34cdb68c9e7db36379fe6e0f0c73916f` |
| `paper/quantum_spin_knabe_gm_gaps.tex` | `b1476a6cb002fefb6e7cd327cbe13ddf8dac7dee4bec85c30c6ad4fdb2cf3b1e` |
| `paper/quantum_spin_knabe_gm_gaps.pdf` | `9ed214d3b9fd0d4460677e0577fd1f799acd902fddfa8b20480280ba90e4e0d0` |
| `paper/quantum_spin_knabe_gm_gaps.zenodo.json` | `438aa5569893122075fda1e4817fae399910a22e4227514ea0aea5c66f876031` |
| `paper/quantum_spin_knabe_gm_gaps.cff` | `de4afdf5bdcc981a9ae6b1e1e8dc2d117b0fb9bf743b81524cd37bba1d4c17bb` |

## Honest Boundaries

- **Hardware Scope:** Strictly `CPU_HOST_VERIFIED` on Apple Silicon macOS (`a64macos`; `gpu_silicon: NOT_RUN`; zero GPU claims, zero SSH).
- **Spin Sectors & Exact Gaps:** Finite-cluster certifications operate in the $S^z = 0$ (and $S^z = 1/2$) sectors (cross-$S^z$ $SU(2)$ verified for AKLT $n=3,4$); exact thermodynamic-limit gap values beyond these proven rational lower bounds remain open.
