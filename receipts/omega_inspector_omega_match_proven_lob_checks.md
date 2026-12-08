---
audit_metadata:
  paper_id: paper504_omega_match_proven_lob
  stem: omega_match_proven_lob
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaMatchLobLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 50
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_broken_mint_violates_cash
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_phantom_fill_violates_qty_conservation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_unreserved_buy_violates_nonneg
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_crossing_book_violates_spread
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_lifo_inversion_violates_fifo_priority
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_frontrun_swap_changes_chain_digest
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_one_bit_price_tamper_changes_chain_digest
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_two_byzantine_replicas_fail_3of4_quorum
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #504 — `omega_match_proven_lob`

- **Title:** Zero-Allocation Pure-Omega Limit Order Book and Clearing Engine: Wire-Speed Per-Order SHA-256 Anti-Front-Running Proofs, Algebraic Delta Margin, and Machine-Checked Lean 4 Invariants
- **Hardware Scope:** `CPU_HOST_VERIFIED` (primary source hardware measurements from `/Users/drakestapleton/workspace/omega-match/docs/evidence/RECEIPT.md` on NVIDIA DGX Spark Grace Cortex-X925 CPU 5 `3.9 GHz` via `taskset -c 5`, plus Apple Silicon M2 `target a64macos`; zero GPU claims, zero C/GCC/libc/Python/floats/Wolfram in the first-party Omega engine and capsule pipeline).
- **Lean 4 Verification (`proofs/OmegaMatchLobLaw.lean`, `lean -DwarningAsError=true`, Lean `4.32.2`):**
  - `50/50` theorems verified (`LEAN_EXIT=0`, zero warnings), `8/8` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.
- **`omega-inspector` Verbatim Static & Capsule Audit (Zero Wolfram):**
  - `omega-inspector scan --strict --json src/omsci_omega_match_proven_lob.om`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":48,"edges":75,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":7,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector scan --strict --json src/omsci_omega_match_proven_lob_publish.om`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector verify-capsule --json paper/omega_match_proven_lob.omp`:
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xb9a42d853c937e8b","root_digest":"0xa02e28ddd52e6b3a"}
    ```
  - 1-bit tamper check (`byte[64] ^= 1`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xb9a42d853c937e8b","root_digest":"0xa02e28ddd52e6b3a"}
    ```
    - Witness `VERI` tamper check: `VERI_FAIL rc=61` (`rc=61`)
    - Publisher `TEX1` tamper check: `rc=61`, `0` bytes emitted
- **Witness Self-Test (`./build/omsci_omega_match_proven_lob </dev/null`):**
  ```text
  OMSC01_OMEGA_MATCH_PROVEN_LOB_WITNESS
    pillar1_lob_clearing_conservation PASS zero_phantom=1 cash_conserved=1 deltaM_O1_equity=1 spread_noncrossing=1
    pillar2_sha256_order_chain PASS fips180_4_live=1 replay_exact=1 swap_tamper_detected=1 bit_tamper_detected=1
    pillar3_spark_bft_receipts PASS pure=37038065_ops/s(27.0ns) sha256=5094602_ops/s_vs_openssl=3348020 bft_3of4=PASS
    pillar4_lean4_and_controls PASS lean4=50/50(8_NC) nc_runtime=16/16 capsule_guards=6/6
    sealed_capsule PASS bytes=672 omh08_x0=0xb9a42d853c937e8b root_digest=0xa02e28ddd52e6b3a
  OMSC01_OMEGA_MATCH_PROVEN_LOB_WITNESS: PASS
  ```
- **672-Byte Capsule & Published Artifact Checksums (SHA-256):**
  - `paper/omega_match_proven_lob.omp`: `6cc01775e70083631b2c6d43f7b80b0536d0aacbb22709042a6c5867093bec06` (`672` bytes)
  - `paper/omega_match_proven_lob.tex`: `bea4d748b219526d9e9529770feaa240db4a35811f26e4eccba0bf7997c1e636`
  - `paper/omega_match_proven_lob.pdf`: `728b23bb0594f4345032c92a5612f70c227961ada7ba2f738021f7244a5f8971`
  - `paper/omega_match_proven_lob.zenodo.json`: `e43b9777d174c7aaaa8b94e7186d4b221df1f0a60eec4d56e0f935fdcb14fe01` (`jq .` valid)
  - `paper/omega_match_proven_lob.cff`: `289ddf9fc2e732224b7bfe68a47e425dfee47f52fe4761953c313d6a8dc60bbd`
- **Source Hardware Receipts (`omega-match/docs/evidence/results.json`):**
  - Static Linux AArch64 ELF size: `46,280` bytes (`45.2 KiB`, zero dynamic deps)
  - Pure matching (`FAST_PURE_MATCH`, DGX Spark CPU 5): `37,038,065 ops/s` median (`27.00 ns` mean, `b64 p50=29 ns`, `p99=36 ns`) vs Python 3.12 (`1,235,845 ops/s`, `29.97x` faster) and unsafe C `gcc -O3 -mcpu=native` (`88,695,807 ops/s`, `2.39x` faster)
  - Per-order SHA-256 (`PROOF_SHA256_CHAIN`, DGX Spark CPU 5): `5,094,602 ops/s` median (`196.29 ns` mean, `b64 p50=197 ns`, `p99=221 ns`) beating C `gcc -O3 -mcpu=native` + OpenSSL `SHA256()` (`3,348,020 ops/s`, `298.68 ns`, `1.52x` faster) and Python `hashlib` (`732,043 ops/s`, `6.96x` faster), while hand-unrolled C scalar SHA-256 reaches `8,430,715 ops/s` (`1.65x` faster)
  - 5-way bit-exact parity (`trade_digest` `a12b9d1993aa59a11fe01581ad5fa3fc`, `order_chain_sha256` `913ce7ba4080fca72c28892a064884f9519487c87ed525e5087e01d28993ba79`, `settle_root_sha256` `4a6a91bd9eae7daffe0f6ec47a962428ee2efd401c0f6932643ec4b03d29aa19`) across DGX Spark OM-2, Apple M2 OM-2 (`2,425,151 ops/s`), C OpenSSL, C scalar SHA-256, and Python 3.
- **Typesetting & Voice:** `tectonic` `OVERFULL_HBOX=0`, `PLURAL_PRONOUN_COUNT=0`, `JQ_VALID=0`.
