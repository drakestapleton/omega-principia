---
audit_metadata:
  paper_id: paper509_nt_phase8_erdos302_h2_h3
  stem: nt_phase8_erdos302_h2_h3
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaPhase8ExactLaw.lean
  lean_version: "4.32.2 (MacBook) / 4.36.0 (DGX Spark)"
  lean_theorems: 40
  lean_audited_axioms_theorems: 36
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
    - name: neg_ctrl_2_invalid_wing_pair_allows_2hit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_3_dwk9_bad_second_wing_allows_3hit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_4_non_fresh_wing_breaks_tau
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_5_fake_uf_triple_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_6_erdos302_absurd_0849_refuted
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_7_phase7_failed_085
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_8_h2_k15500_below_8
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_9_h3_k900000_below_12
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_even_tamper_covers_mod2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_prime_le_k_hits_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_strict_threshold_required
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #509 — `nt_phase8_erdos302_h2_h3`

- **Title:** Zero-Float Winged-Kite Tower for Open Erdős Problem #302 (<0.85) and Unconditional Prime Gaps $H_2 \le 170{,}640$, $H_3 \le 14{,}529{,}488$ in Pure Seeded Omega and Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo-author `I`/`my`/`me`, `PLURAL_PRONOUN_COUNT=0`)
- **Date:** `2026-12-07`
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon ARM64 MacBook `a64macos` + DGX Spark Grace AArch64 CPU `a64linux`; zero GPU touch, `gpu_silicon: NOT_RUN`, zero C/GCC/libc/CUDA/Wolfram).

## Lean 4 Verification (`proofs/OmegaPhase8ExactLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/OmegaPhase8ExactLaw.lean` -> `rc=0` (zero errors, zero warnings)
- **File SHA-256:** `dc16f381b17181a2996d877242b44cde9288bd40b1b10e9fdb2cb10c84c713be` (bit-identical to `experiments/nt_phase8_frontier/OmegaPhase8ExactLaw.lean`, verified on MacBook Lean `4.32.2` and DGX Spark Lean `4.36.0` with bit-identical `#print axioms` digest `d53cca2be0ecc37dc57016d339e38f4188f7b9f8d24aab8dff50f50976c3938a`)
- **Counts:** `40` `theorem` declarations (`36` audited via `#print axioms`, `12` broken-model `neg_ctrl_*` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.

## Verbatim `omega-inspector` Static & Capsule Audit

### Witness Engine (`src/omsci_nt_phase8_erdos302_h2_h3.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":53,"edges":99,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":3,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Fail-Closed Publisher (`src/omsci_nt_phase8_erdos302_h2_h3_publish.om`)
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### Capsule Verification & 1-Bit Tamper Controls (`paper/nt_phase8_erdos302_h2_h3.omp`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x94060079da7df478","root_digest":"0xf3db7c99b247be8b"}
```
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x94060079da7df478","root_digest":"0xf3db7c99b247be8b"}
```
- Witness self-test: `OMSC01_NT_PHASE8_ERDOS302_H2_H3_WITNESS: PASS` (`16/16` runtime NCs, `6/6` capsule guards, `VERI_PASS omh08_x0=0x94060079da7df478`).
- Publisher 1-bit tamper check (`byte[64] ^= 1`): `TAMPER_INSPECTOR_RC=61`, `TAMPER_PUB_RC=61`, `TAMPER_PUB_BYTES=0`.

## Typesetting, Metadata & Artifact SHA-256 Manifest

- `jq . paper/nt_phase8_erdos302_h2_h3.zenodo.json`: `JQ_VALID=1`
- `tectonic paper/nt_phase8_erdos302_h2_h3.tex`: `OVERFULL_HBOX=0`
- Solo-author voice check: `PLURAL_PRONOUN_COUNT=0`
- `receipt-lint-cli.js check receipts/omega_inspector_nt_phase8_erdos302_h2_h3_checks.md --json`: `rc=0`, `"ok": true`, `"errorCount": 0`, `"warnCount": 0`, `"findings": []`

| Artifact | SHA-256 |
| :--- | :--- |
| `src/omsci_nt_phase8_erdos302_h2_h3.om` | `0e010098f6824c33fa5fe29f378bcf5de1f43810f50dcb75a285944c74557c76` |
| `src/omsci_nt_phase8_erdos302_h2_h3_publish.om` | `ed41c1b106be94ad56b64e9ce81093e181f4f6eda5ab4ebacc300bf403e71824` |
| `proofs/OmegaPhase8ExactLaw.lean` | `dc16f381b17181a2996d877242b44cde9288bd40b1b10e9fdb2cb10c84c713be` |
| `paper/nt_phase8_erdos302_h2_h3.omp` | `142f5bdb459709baa5ed4bf3179175016dfe8208f43d811240411565b6c57862` |
| `paper/nt_phase8_erdos302_h2_h3.tex` | `dc7510a928df16fced0aea691a24b400823bc25f195eddbb78462ad048967587` |
| `paper/nt_phase8_erdos302_h2_h3.pdf` | `4ef08c194d7fb9b7f9ff2cbcaa630c92831f00d974fe2d5c38af6fa2471111de` |
| `paper/nt_phase8_erdos302_h2_h3.zenodo.json` | `5a33cc7c2a61afa8c9b4d0546a1b20fd522c626dc0e5ab4e46d95d855a05d60d` |
| `paper/nt_phase8_erdos302_h2_h3.cff` | `80af9086cb14324d7a57f140b612776081859737cf1a0bb2d2088636908071e1` |

## Honest Boundaries

- **Open Erdős Problem #302:** Exact maximal density $d^*$ remains open ($1/2 \le d^* \le 0.84963810$; `0.849000` explicitly refuted by `neg_ctrl_6`).
- **Unconditional Prime Gaps ($H_2, H_3$):** Classical Bombieri–Vinogradov ($\vartheta = 1/2$) and Maynard–Tao sieve positivity are cited as established analytic inputs; Twin Primes ($H_1 = 2$) remain open.
- **Hardware Scope:** Strictly `CPU_HOST_VERIFIED` (`gpu_silicon: NOT_RUN`; zero GPU claims).
