---
audit_metadata:
  paper_id: paper519_nt_phase9_erdos302_h2_h5
  stem: nt_phase9_erdos302_h2_h5
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaPhase9ExactLaw.lean
  lean_version: "4.32.2 (arm64-apple-darwin24.6.0)"
  lean_theorems: 52
  lean_audited_axioms_theorems: 43
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_1_non_dominated_vertex_breaks_tau
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2_invalid_wk7_pair_allows_2hit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_3_dwk9_bad_second_wing_allows_3hit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_4_non_fresh_wk7_breaks_tau
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_5_non_fresh_twk11_allows_4hit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_6_non_fresh_qwk13_allows_5hit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_7_fake_uf_triple_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_8_signed2_reversed_lam_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_9_h2_k12600_below_8
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_h3_k785000_below_12
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_h4_k46m_below_16
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_h5_k2650m_below_20
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_even_tamper_covers_mod2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_prime_le_k_hits_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_15_strict_threshold_required
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_16_erdos302_absurd_0848_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #519 — `nt_phase9_erdos302_h2_h5`

- **Title:** Zero-Float Four-Rung Winged-Kite Tower for Open Erdős Problem #302 (<0.848766) and Signed Two-Exponential Sieve Bounds for Prime Gaps $H_2 \le 135{,}460$ through $H_5 \le 68{,}282{,}223{,}834$ in Pure Seeded Omega and Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_PRONOUN_COUNT=0`)
- **Date:** `2026-12-07`
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon ARM64 MacBook `a64macos`, with both `.om` sources also verified to compile cleanly with stock `a64linux` `omc`; zero GPU touch, `gpu_silicon: NOT_RUN`, `spark_cpu: NOT_RUN`, zero C/GCC/libc/CUDA/Wolfram).

## Lean 4 Verification (`proofs/OmegaPhase9ExactLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/OmegaPhase9ExactLaw.lean` -> `rc=0` (zero errors, zero warnings, Lean `4.32.2`)
- **File SHA-256:** `a5907d850ba1a4f319399acc35cb84c77f67ff9dd9185dd03823f8ba4b0203ee` (verbatim bit-identical copy of `experiments/nt_phase9_frontier/OmegaPhase9ExactLaw.lean`; `#print axioms` ledger digest `cd3f88c7fbe37175bd7e70df6c1438560530e56189c7974fbd98d47e007098cc`)
- **Counts:** `52` `theorem` declarations (`43` audited via `#print axioms`, `16` broken-model `neg_ctrl_*` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.

## Verbatim `omega-inspector` Static & Capsule Audit

### Witness Engine (`src/omsci_nt_phase9_erdos302_h2_h5.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":106,"edges":333,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
- Stock `a64linux` compile via `omc`: PASS (`60,964` bytes).
- Native `a64macos` compile + ad-hoc codesign: PASS.

### Fail-Closed Publisher (`src/omsci_nt_phase9_erdos302_h2_h5_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
- Stock `a64linux` compile via `omc`: PASS (`28,000` bytes).
- Native `a64macos` compile + ad-hoc codesign: PASS (`TEX1`, `ZENO`/`ZEN1`, `CFF1`).

### Capsule Verification & 1-Bit Tamper Controls (`paper/nt_phase9_erdos302_h2_h5.omp`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x9fb65f1e4d920331","root_digest":"0x1099d1b3471783b2"}
```
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x9fb65f1e4d920331","root_digest":"0x1099d1b3471783b2"}
```
- Witness self-test: `OMSC01_NT_PHASE9_ERDOS302_H2_H5_WITNESS: PASS` (`16/16` runtime NCs, `6/6` capsule guards, `CAPS` == `argv[1]` bit-exact `672` bytes, `VERI_PASS omh08_x0=0x9fb65f1e4d920331`).
- Live witness engine re-derives all four `288`-digit BigInt Signed Two-Exponential Euler-Lagrange sieve rationals (`H_2`, `H_3`, `H_4`, `H_5`), the exact `2D` oracle (`790585 >= 418997`), zero-float Rosser–Schoenfeld (1962) log certificates for `H_4`/`H_5`, exhaustive `WK7` (`0/21`), `DWK9` (`0/84`), `TWK11` (`0/330`), and `QWK13` (`0/1287`) hitting-set audits, and the `36`-digit exact Erdős #302 rational (`< 849/1000`) at runtime.
- Publisher 1-bit tamper check (`byte[64] ^= 1`): `TAMPER_INSPECTOR_RC=61`, `TAMPER_PUB_RC=61`, `TAMPER_PUB_BYTES=0`.

## Typesetting, Metadata & Artifact SHA-256 Manifest

- `jq . paper/nt_phase9_erdos302_h2_h5.zenodo.json`: `JQ_VALID=1`
- `tectonic -X compile paper/nt_phase9_erdos302_h2_h5.tex --outdir paper`: `OVERFULL_HBOX=0`
- Solo-author voice check: `PLURAL_PRONOUN_COUNT=0`
- `receipt-lint-cli.js check receipts/omega_inspector_nt_phase9_erdos302_h2_h5_checks.md --json`: `rc=0`, `"ok": true`, `"errorCount": 0`, `"warnCount": 0`, `"findings": []`

| Artifact | SHA-256 |
| :--- | :--- |
| `src/omsci_nt_phase9_erdos302_h2_h5.om` | `9f6048ba8944a90c25cf3626d9f94554b69e096da62f3bc17db93b7a1a19f566` |
| `src/omsci_nt_phase9_erdos302_h2_h5_publish.om` | `52b12c634936fadcdf5a8967d005b2c3ab29103b8e10313d942b76586030b63d` |
| `proofs/OmegaPhase9ExactLaw.lean` | `a5907d850ba1a4f319399acc35cb84c77f67ff9dd9185dd03823f8ba4b0203ee` |
| `paper/nt_phase9_erdos302_h2_h5.omp` | `9bd366ee2286ec7dee1e076a5b9259210d043a9d653d50893311f57b9124b02c` |
| `paper/nt_phase9_erdos302_h2_h5.tex` | `d9d07788a8a9212f06d56c97f31d36d752917eb069515ea65820155b8379e593` |
| `paper/nt_phase9_erdos302_h2_h5.pdf` | `a69198bf21bd55dbeae300e43e5ead4989ce5e624aaa6d474f7d71d8cecc49fd` |
| `paper/nt_phase9_erdos302_h2_h5.zenodo.json` | `724401f764f0cc0c81bfc92d700eb99c7033d8e9f75d6bdb25fcd53994d7aa94` |
| `paper/nt_phase9_erdos302_h2_h5.cff` | `7fff74bc2ff12944f3cd2100784b231aff405c4d508d27166d7b3c6402d81392` |

## Honest Boundaries

- **Open Erdős Problem #302:** Exact maximal density $d^*$ (`< 1/2` conjecture) remains open ($1/2 \le d^* \le 0.84876511$; `0.848000` explicitly refuted by `neg_ctrl_16`).
- **Unconditional Prime Gaps ($H_2, H_3, H_4, H_5$):** Classical Bombieri–Vinogradov ($\vartheta = 1/2$), Maynard–Tao sieve positivity, and Rosser–Schoenfeld (1962, eqs. 3.6 & 3.13) for $H_4$/$H_5$ are cited as established analytic inputs; the full Twin Prime Conjecture ($H_1 = 2$) remains open.
- **Hardware Scope:** Strictly `CPU_HOST_VERIFIED` (`gpu_silicon: NOT_RUN`, `spark_cpu: NOT_RUN`; zero GPU claims).
