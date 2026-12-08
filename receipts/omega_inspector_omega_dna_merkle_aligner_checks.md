---
audit_metadata:
  paper_id: paper505_omega_dna_merkle_aligner
  stem: omega_dna_merkle_aligner
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaDnaMerkleLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 39
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_invalid_base_N_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_lowercase_a_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_truncated_read_127_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_oversized_read_129_refused
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_broken_swar_misses_high_bit
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_delta_without_subtraction_drifts
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_single_locus_mark_misses_boundary
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_1base_read_tamper_breaks_concrete_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_1bit_snp_tamper_breaks_concrete_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_unseparated_hash_allows_leaf_node_collision
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #505 — `omega_dna_merkle_aligner`

- **Title:** Sovereign Offline DNA Aligner, Exact Algebraic Delta Variant Re-Caller, and Clinical SHA-256 Merkle Chain-of-Custody in 31.19 KB Pure Seeded Omega
- **Hardware Scope:** `CPU_HOST_VERIFIED` (NVIDIA DGX Spark Grace AArch64 Cortex-X925 CPU `16` @ `3.9 GHz`, `taskset -c 16`, `gpu_touched=false`, `MEASURED_DGX_SPARK_GRACE_A64` benchmark receipts from `omega-dna/docs/evidence/RECEIPT.md`; Apple Silicon MacBook `a64macos` OMSC01 witness & publisher verification; zero GPU claims, zero C/GCC/libc/floats/Wolfram in first-party OM-2 sources).
- **Lean 4.32.2 Verification (`proofs/OmegaDnaMerkleLaw.lean`, `lean -DwarningAsError=true`):**
  - `39/39` theorems verified, `10/10` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (standard core axioms only).
- **Verbatim `omega-inspector scan --strict --json` Outputs:**
  - `src/omsci_omega_dna_merkle_aligner.om`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":58,"edges":104,"max_regs":10,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":5,"unbounded_while":0,"witt_xor_guard":1,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `src/omsci_omega_dna_merkle_aligner_publish.om`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":22,"edges":35,"max_regs":7,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
- **Verbatim `omega-inspector verify-capsule --json` Outputs (`paper/omega_dna_merkle_aligner.omp`):**
  - Clean 672-byte capsule (`rc=0`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x71e817bbd5ea1b13","root_digest":"0xf9f466be9851c9ce"}
    ```
  - 1-bit tampered capsule (`byte 64 ^= 1`, `rc=61`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x71e817bbd5ea1b13","root_digest":"0xf9f466be9851c9ce"}
    ```
  - Fail-closed publisher refusal on 1-bit tamper: `PUB_TAMPER_RC=61`, `PUB_TAMPER_BYTES=0`.
- **Witness Self-Test & `VERI` Protocol (`a64macos`):**
  - `OMSC01_OMEGA_DNA_MERKLE_ALIGNER_WITNESS: PASS` (`16/16` runtime negative controls, `6/6` capsule guards, `FILE_ARG_PARITY=IDENTICAL`).
  - `VERI_PASS omh08_x0=0x71e817bbd5ea1b13`.
  - `.omp` SHA-256 (`672 B`): `3121b1a01e113cc3c6b9ab198f8485c3e726021f538782556cc0fad670879a48`.
- **Verified DGX Spark Hardware Receipts (`omega-dna/docs/evidence/RECEIPT.md`):**
  - Static AArch64 ELF: `31,936 B` (`31.19 KB`, `22.13x` smaller than `706,792 B` static C, `245.65x` smaller than `7,845,048 B` `python3.12`), zero libc, zero heap, zero floats.
  - `5%`-Locus Delta: `6.81 ms` (`6,806,983 ns`) vs OM-2 Full `121.26 ms` (`17.81x`), C `-O3` Full `36.52 ms` (`5.37x`), Python 3.12 Full `1,911.73 ms` (`280.85x`). Honest same-algorithm boundary: C `-O3` beats OM-2 by `3.32x` Full / `3.14x` Delta; scalar SHA-256 accounts for `74.5%` of OM-2 Full time.
  - 3-Way Bit-Exact Parity (`OM-2 == C99 == Python 3.12`): `24/24` keys across `9` interleaved runs (`102,397` mapped = `99,950` SWAR + `2,447` Myers+SW, `3` unmapped, `SCORE_SUM=25,369,262`, `250` SNPs = `110` het + `140` hom-alt, `0` mismatches across `262,144` pileup counters, `65,536` base calls, and `32` Merkle root bytes; `112` vs `2,047` Merkle SHA-256 ops = `18.28x` fewer; `8/8` `dna-gate` PASS).
- **Typesetting, JSON & Solo-Author Voice:**
  - `tectonic paper/omega_dna_merkle_aligner.tex`: `OVERFULL_HBOX=0`, `paper/omega_dna_merkle_aligner.pdf` (`92.43 KiB`).
  - `jq . paper/omega_dna_merkle_aligner.zenodo.json`: `JQ_VALID=OK`.
  - Solo-author pronoun audit: `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`.
