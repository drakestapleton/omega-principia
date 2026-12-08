---
audit_metadata:
  paper_id: paper501_omega_browser_zero_http
  stem: omega_browser_zero_http
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaBrowserZeroHttpLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 53
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_http_downgrade_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_javascript_uri_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_file_uri_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_imds_169_254_ssrf_blocked
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_rfc1918_and_cgnat_ssrf_blocked
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wildcard_bind_0000_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_one_bit_digest_tamper_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_reserved_flags_bad_req
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_wrong_magic_and_zero_url_bad_req
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_oversized_url_1025_bad_req
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_nul_and_crlf_smuggling_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_browser_js_http_cookies_forbidden
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #501 — `omega_browser_zero_http`

- **Title:** Zero-HTTP Native Desktop Browser Architecture: Pure Seeded Omega (`OM-2`) AppKit UI, Fail-Closed `OMNET1` Airlock with Embedded FIPS 180-4 SHA-256 Verification, and Standalone RFC 8446 TLS 1.3 Distillation
- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`, AIEN)
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos` + DGX Spark Linux AArch64 `omega-webgate` parity from `omega-browser` Milestone 1 receipts; zero GPU claims, zero C/GCC/OpenSSL/libcurl/Wolfram).

## 1. Lean 4 Verification (`proofs/OmegaBrowserZeroHttpLaw.lean`)

- Command: `lean -DwarningAsError=true proofs/OmegaBrowserZeroHttpLaw.lean` (`rc=0`, Lean `4.32.2`, standalone zero-Mathlib).
- Theorem count: `53/53` verified, `12/12` `neg_ctrl_*` broken-model negative controls refuted, `sorry_count: 0`, `native_decide_count: 0`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only).

## 2. Verbatim `omega-inspector` Static & Capsule Checks

### `omega-inspector scan --strict --json src/omsci_omega_browser_zero_http.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":59,"edges":93,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":6,"unbounded_while":0,"witt_xor_guard":2,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### `omega-inspector scan --strict --json src/omsci_omega_browser_zero_http_publish.om`
```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

### `omega-inspector verify-capsule --json paper/omega_browser_zero_http.omp`
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xd9964ff66fee95b2","root_digest":"0x503aa61729b0038c"}
```

### 1-Bit Tamper Refusal Control (`byte[64] ^= 1`)
```json
{"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xd9964ff66fee95b2","root_digest":"0x503aa61729b0038c"}
```
- `verify-capsule` tamper exit code: `rc=61`
- Witness `VERI` tamper exit code: `rc=61` (`VERI_FAIL rc=61`)
- Publisher `TEX1` tamper exit code: `rc=61` (`0` bytes emitted)

## 3. Verbatim Witness Engine Output & Capsule Manifest

```text
OMSC01_OMEGA_BROWSER_ZERO_HTTP_WITNESS
  pillar1_omnet1_sha256_airlock PASS nist_abc=1 ct_tamper_refused=1 req_guards=6/6
  pillar2_ssrf_loopback_isolation PASS ssrf_cidrs=8/8 wildcard_0000_rc=12 zero_http_tcb=1
  pillar3_linear_distill_footprint PASS storm_steps=10000 browser_kb=178.2 gate_kb=691.2 combined_kb=869.4
  pillar4_lean4_and_controls PASS lean4=53/53(12_NC) qa_controls=42/42 nc_runtime=16/16 capsule_guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0xd9964ff66fee95b2 root_digest=0x503aa61729b0038c
OMSC01_OMEGA_BROWSER_ZERO_HTTP_WITNESS: PASS
```

- **Capsule (`paper/omega_browser_zero_http.omp`, `672 B`):**
  - `omh08_x0`: `0xd9964ff66fee95b2`
  - `root_digest`: `0x503aa61729b0038c`
  - `SHA-256`: `5c6986e5d265b090a203aa74e3a55e57ec7c95b931df31abd3d371e632a951c4`
  - `CAPS` stdin protocol bit-exact parity: `PASS`
  - `VERI` stdin protocol verification: `VERI_PASS omh08_x0=0xd9964ff66fee95b2`

## 4. Typesetting, Metadata & Voice Checks

- `tectonic paper/omega_browser_zero_http.tex`: `rc=0`, `OVERFULL_HBOX_COUNT=0`, emitted `paper/omega_browser_zero_http.pdf` (`98,602 B`).
- `jq . paper/omega_browser_zero_http.zenodo.json`: `JQ_VALID=PASS`.
- Solo-author first-person singular audit across `.tex`, `.zenodo.json`, `.cff`: `PLURAL_PRONOUN_COUNT=0`.
- Source evidence verified in `/Users/drakestapleton/workspace/omega-browser`:
  - `docs/evidence/MILESTONE1-20261128/RECEIPT.md`
  - `mac/docs/evidence/RECEIPT.md`
  - `gate/docs/evidence/RECEIPT.md`
  - `gate/docs/evidence/SECURITY-QA-RECEIPT.md`
  - `gate/docs/OMNET1.md`
