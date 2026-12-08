---
audit_metadata:
  paper_id: paper496_omega_aegis_post_pnp_crypto
  stem: omega_aegis_post_pnp_crypto
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaAegisPostPnpLaw.lean
  lean_version: "4.36.0"
  lean_theorems: 54
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_two_time_pad_leaks_msg_diff
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_estrin_fault_detected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_noncanonical_m127_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_pq_downgrade_blocked_by_it_policy
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_broken_vault_leaks_after_tamper
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_seq_u64_wrap_unsafe
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_sponge_short_tag_capped_by_n
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_composite_modulus_zero_divisor
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #496 — `omega_aegis_post_pnp_crypto`

- **Title:** OMEGA-AEGIS: Sovereign Zero-SHA, Quantum-Immune & Post-$P=NP$ Fail-Stop Cryptographic Architecture in Pure Seeded `OM-2`: Unconditional `IT-CORE`, `OM-HELIX-1024`, Sticky `HALT-SEAL`, and Lean 4 Proofs
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`, DGX Spark Cortex-X925 `a64linux`, Raspberry Pi 5 `hub` `aarch64`; zero GPU claims, zero C/GCC/libc/heap/Python/CUDA/Wolfram in witness, publisher, and formal proofs).
- **Lean 4.36.0 Verification (`proofs/OmegaAegisPostPnpLaw.lean`):**
  - `54/54` theorems verified, `8/8` broken-model `neg_ctrl_*` controls refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.
- **`omega-inspector` Static & Capsule Audit (Verbatim Output):**
  - `omega-inspector scan src/omsci_omega_aegis_post_pnp_crypto.om --strict --json` (`rc=0`):
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":54,"edges":91,"max_regs":13,"reg_warn":2,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":7,"unbounded_while":0,"witt_xor_guard":4,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector scan src/omsci_omega_aegis_post_pnp_crypto_publish.om --strict --json` (`rc=0`):
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector verify-capsule --json paper/omega_aegis_post_pnp_crypto.omp` (`rc=0`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xbd3b5c803698cfc9","root_digest":"0xb3487552dbc49c2f"}
    ```
  - 1-bit tamper check (byte 64 flipped):
    - `omega-inspector verify-capsule --json`:
      ```json
      {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xbd3b5c803698cfc9","root_digest":"0xb3487552dbc49c2f"}
      ```
    - Publisher (`./build/omsci_omega_aegis_post_pnp_crypto_publish`): `rc=61`, `0` bytes emitted.
- **3-Node Bit-Exact 672-Byte `.omp` Parity (`paper/omega_aegis_post_pnp_crypto.omp`):**
  - `omh08_x0`: `0xbd3b5c803698cfc9`
  - `root_digest`: `0xb3487552dbc49c2f`
  - Apple Silicon MacBook (`a64macos`): `1e25ad24c4147272fab3ea8f3f6fd06442a562670b580458507f0e38cee7f790`
  - DGX Spark (`Linux aarch64`): `1e25ad24c4147272fab3ea8f3f6fd06442a562670b580458507f0e38cee7f790`
  - Raspberry Pi 5 `hub` (`Linux aarch64`): `1e25ad24c4147272fab3ea8f3f6fd06442a562670b580458507f0e38cee7f790`
- **Hardware & Empirical Receipts (`omega-aegis`):**
  - Exhaustive 1-bit flip torture: `5,432/5,432` individual bits halted (`100.00%`, `0` plaintext bytes leaked) across `CASCADE`, `IT-ONLY`, `PQ-SPONGE` envelopes (`3 x 1,384`) and `160`-byte `vault.state` (`1,280`), plus `24/24` non-canonical `M127` / `pq` downgrade / AD shift / RO-state / `u64::MAX` attacks and `30/30` self-binary manifest / Shamir / live Horner vs Estrin ALU fault (`trap 8` / `exit 108`) probes.
  - Pure scalar `dit 1` native binaries: `96,892 B` Spark static ELF (`OM-HELIX-1024` 64 KiB: `30.241 MB/s`, post-hardening `2,168,815 ns`; `DM127-MAC` 64 KiB: `46.433 MB/s`, `1,406,837 ns`; `CASCADE` 4 KiB: `11.040 MB/s`, `370,490 ns`) and `133,232 B` Apple Silicon Mach-O (`21.043 MB/s` / `3,958,286 ns`, `39.035 MB/s` / `1,597,052 ns`, `7.758 MB/s` / `521,976 ns`).
  - Explicit limits documented honestly: `padgen` uses `/dev/urandom` (true $P=NP$ secrecy requires external TRNG/QRNG pad), `OM-HELIX-1024` awaits independent third-party cryptanalysis, static zero-heap ceilings (`64/128/256 KiB`), physical power/EM side channels `NOT_RUN`, OS filesystem pad erasure and unkeyed Shamir share seal scope.
- **Typesetting, Metadata & Voice:**
  - `paper/omega_aegis_post_pnp_crypto.tex` -> `paper/omega_aegis_post_pnp_crypto.pdf` (`105,506 B`): `tectonic` `rc=0`, `OVERFULL_HBOX=0`.
  - `paper/omega_aegis_post_pnp_crypto.zenodo.json`: `jq .` valid (`OK`).
  - `paper/omega_aegis_post_pnp_crypto.cff`: CFF 1.2.0 generated.
  - Strict solo-author first-person singular check: `PLURAL_PRONOUN_COUNT=0`.
