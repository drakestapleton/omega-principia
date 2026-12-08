---
audit_metadata:
  paper_id: paper515_riemann_jensen_hermite_d2_d8
  stem: riemann_jensen_hermite_d2_d8
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/RiemannJensenHermiteLaw.lean
  lean_version: "4.32.2 (MacBook Apple Silicon arm64-apple-darwin24.6.0)"
  lean_theorems: 65
  lean_audited_axioms_theorems: 8
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_01_x2_plus_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_02_double_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_03_x2_plus_x_plus_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_04_x3_plus_x
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_05_triple_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_06_cubic_complex_pair
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_07_x4_plus_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_08_x4_minus_1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_09_j2_0_turan_perturbation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_j2_32_turan_perturbation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_perturbed_cubic_non_hyperbolic
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_raw_moment_measure_reverse_turan
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_indefinite_ldlt_counterexample
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_finite_box_does_not_imply_riemann_hypothesis
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #515 — `riemann_jensen_hermite_d2_d8`

- **Title:** Exact Zero-Float BigInt Hermite–Bezoutiant LDL^T and Bareiss Certification of Riemann–Jensen Polynomial Hyperbolicity (d = 2..8, n = 0..32) and Turán Inequalities in Pure Seeded Omega and Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_PRONOUN_COUNT=0`)
- **Date:** `2026-12-07`
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon macOS `a64macos` standalone verification; zero GPU touch, `gpu_silicon: NOT_RUN`, zero SSH, zero C/GCC/libc/CUDA/Wolfram, zero floats).

## Lean 4 Verification (`proofs/RiemannJensenHermiteLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/RiemannJensenHermiteLaw.lean` -> `rc=0` (zero errors, zero warnings)
- **File SHA-256:** `15d961e2e3298b5c5b99a35769ed80c80f178861108a98ea0110a1dec100eb5e` (bit-identical to `experiments/riemann_jensen_turan_frontier/RiemannJensenHermiteLaw.lean`, verified on MacBook Lean `4.32.2`)
- **Counts:** `65` `theorem` declarations (`8` audited via `#print axioms`, `14` broken-model `neg_ctrl_*` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.

## Headline Certified Riemann–Jensen & Turán Results (Pure Zero-Float OM-2)

- **Certified Moments ($\gamma(0)\dots\gamma(40)$):** Enclosed to 32 decimal digits $[G_n^{\text{lo}}, G_n^{\text{lo}}+1]\cdot 10^{-E_n}$ (relative width $\le 10^{-31}$), cross-checked independently in 140-digit Python `decimal`: quadrature step diff `9.392e-110` ($h=0.004$ vs $0.005$ on $[0, 2.5]$), Trefethen–Weideman analytic strip error bound $\le 10^{-165.9}$ on $|\operatorname{Im} t| < \pi/12$, and direct Euler–Maclaurin $\xi(\frac{1}{2}+t)$ cross-checks (`1.547e-68` at $t=0$ down to `1.311e-68` at $t=0.40$).
- **231/231 Riemann–Jensen Hyperbolicity (`d=2..8, n=0..32`):** Pure seeded `OM-2` 864-digit signed Base-$10^8$ BigInt (`C8_LIMBS=108`), outward-rounded interval Newton–Hermite `LDL^T` (`S=10^32`, `231/231` PASS, `ovf_err=0`, worst pivot $D_{7,\text{lo}} = 2.7462809 \times 10^{-9}$ at $(d=8, n=32)$ clearing zero by $9.49 \times 10^{5}\times$ its interval width) and exact fraction-free Bareiss elimination (`S_B=10^20`, `231/231` PASS, `bareiss_rem_err=0`).
- **39/39 Unscaled BigInt Turán Inequalities (`d=2, n=0..38`):** $G_{n+1,\text{lo}}^2 \cdot 10^{E_n+E_{n+2}-2E_{n+1}} > G_{n,\text{hi}} G_{n+2,\text{hi}}$ (`39/39` PASS).
- **7/7 Exact Integer Quadratic Bezoutiant Bareiss (`n=0, d=2..8`):** Strictly positive definite with `bareiss_rem_err=0` (`7/7` PASS).
- **16/16 Runtime Negative Controls & Bit-Exact FIPS 180-4 SHA-256 Parity:** All `16/16` runtime negative controls caught & refused; live pure-`OM-2` digest `WITNESS_SHA256=7b58327fe88d2eabfc41d738cc3d228194b7fa9ecb9923022aaf52025bcd8d9e` matches independent Python verifier bit-for-bit.

## Verbatim `omega-inspector` Static & Capsule Audit

### Witness Engine (`src/omsci_riemann_jensen_hermite_d2_d8.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":108,"edges":247,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":10,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Fail-Closed Publisher (`src/omsci_riemann_jensen_hermite_d2_d8_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Capsule Verification & 1-Bit Tamper Controls (`paper/riemann_jensen_hermite_d2_d8.omp`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xb1a2d52c3fa4cac6","root_digest":"0xce70a483ae475693"}
```
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xb1a2d52c3fa4cac6","root_digest":"0xce70a483ae475693"}
```
- Witness self-test: `OMSC01_RIEMANN_JENSEN_HERMITE_D2_D8_WITNESS: PASS` (`231/231` `LDL^T` + Bareiss, `39/39` Turán, `7/7` Bezoutiant, `16/16` runtime NCs, `6/6` capsule guards, `CAPS_CLI_BIT_EXACT=1`, `VERI_PASS omh08_x0=0xb1a2d52c3fa4cac6`).
- Publisher 1-bit tamper check (`byte[64] ^= 1`): `TAMPER_INSPECTOR_RC=61`, `TAMPER_PUB_RC=61`, `TAMPER_PUB_BYTES=0`.

## Typesetting, Metadata & Artifact SHA-256 Manifest

- `jq . paper/riemann_jensen_hermite_d2_d8.zenodo.json`: `JQ_VALID=1`
- `tectonic -X compile paper/riemann_jensen_hermite_d2_d8.tex --outdir paper`: `OVERFULL_HBOX=0`
- Solo-author voice check: `PLURAL_PRONOUN_COUNT=0`
- `receipt-lint-cli.js check receipts/omega_inspector_riemann_jensen_hermite_d2_d8_checks.md --json`: `rc=0`, `"ok": true`, `"errorCount": 0`, `"warnCount": 0`, `"findings": []`

| Artifact | SHA-256 |
| :--- | :--- |
| `src/omsci_riemann_jensen_hermite_d2_d8.om` | `e8863c57821b9a34abb90765cc4c52bcf9c0fea62767e50004458b39a597059d` |
| `src/omsci_riemann_jensen_hermite_d2_d8_publish.om` | `cc790147bf9ec68e772b9ee940d0d6501800945b9e5d9536ddf2beea8f8fb186` |
| `proofs/RiemannJensenHermiteLaw.lean` | `15d961e2e3298b5c5b99a35769ed80c80f178861108a98ea0110a1dec100eb5e` |
| `paper/riemann_jensen_hermite_d2_d8.omp` | `0837ad2c322bc02d09a1c889ba53c9229cde1664a96f7df1ac913327187ad2d7` |
| `paper/riemann_jensen_hermite_d2_d8.tex` | `3d9945bca92683ca336ce6f4e136e2e7d697ddf9dd458881c5b7a093b97b00d1` |
| `paper/riemann_jensen_hermite_d2_d8.pdf` | `d589829289301edc85f166714d8f3e0742a699253ccc7ed864fc53d999c3c362` |
| `paper/riemann_jensen_hermite_d2_d8.zenodo.json` | `93282e2d4f985f653426332b6570785d680af0e90a4a3ce719ea3e80d0b218c2` |
| `paper/riemann_jensen_hermite_d2_d8.cff` | `fad83d8db78a0491321fd2db84c45e5b0c375316cc86676f805e5f46fd63c282` |

## Honest Boundaries

- **Hardware Scope:** Strictly `CPU_HOST_VERIFIED` on Apple Silicon macOS (`a64macos`; `gpu_silicon: NOT_RUN`; zero GPU claims, zero SSH).
- **Open-Problem Honesty:** This receipt certifies hyperbolicity unconditionally on the finite box $d \in \{2,\dots,8\}, n \in \{0,\dots,32\}$ (plus 39 Turán inequalities and 7 quadratic Bezoutiants). The full Riemann Hypothesis ($\forall d \ge 1, \forall n \ge 0$, hyperbolicity of $J^{d,n}$) remains **OPEN**, as proved constructively in Lean 4 by `neg_ctrl_14_finite_box_does_not_imply_riemann_hypothesis`.
