---
audit_metadata:
  paper_id: paper499_omega_forge_bft_4strand_ci
  stem: omega_forge_bft_4strand_ci
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaForgeBftLaw.lean
  lean_version: "4.32.2 (local) / 4.36.0-compatible (Spark batch pending)"
  lean_theorems: 36
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_quorum_2_allows_split_brain
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_colluding_2v2_refused_by_bft4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_divergent_2_1_1_refused_by_bft4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_hostile_passwd_openat_blocked
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_hostile_net_socket_blocked
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_hostile_fork_blocked
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_rlimit_nproc_nonzero_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_mtime_cache_misses_disk_tamper
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_single_strand_ships_trojan_while_bft4_heals
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #499 — `omega_forge_bft_4strand_ci`

- **Title:** 4-Strand Byzantine Fault-Tolerant Build Consensus and Hermetic `execpure` CI/CD Grown from a 408-Byte Seed: Diverse Double Compilation, `OMEGA-MEMO` Attestation, and Lean 4 Proofs
- **Hardware Scope:** `CPU_HOST_VERIFIED` (`MEASURED_DGX_SPARK_GRACE_A64` on DGX Spark Cortex-X925 CPU 8 `Linux 7.0.0-1019-nvidia` from `omega-forge-ci/docs/evidence/RECEIPT.md`; local capsule & static audit on Apple Silicon MacBook `a64macos`; zero GPU claims, zero C/GCC/libc/Docker/Python/Wolfram).
- **Lean 4 Verification (`proofs/OmegaForgeBftLaw.lean`, `-DwarningAsError=true`):**
  - `36/36` theorems verified, `9/9` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Quot.sound]`.
  - Local verification passed under `Lean 4.32.2`; Spark `Lean 4.36.0` batch verification deferred to coordinator.
- **`omega-inspector` Static & Capsule Audit (Verbatim JSON, Zero Wolfram):**
  - `omega-inspector scan src/omsci_omega_forge_bft_4strand_ci.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":40,"edges":70,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":10,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector scan src/omsci_omega_forge_bft_4strand_ci_publish.om --strict --json`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `omega-inspector verify-capsule --json paper/omega_forge_bft_4strand_ci.omp`:
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xe888323e6d5ffb24","root_digest":"0x5d073d925793b6ef"}
    ```
  - 1-bit tamper check (`byte 64 ^= 1`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0xe888323e6d5ffb24","root_digest":"0x5d073d925793b6ef"}
    ```
    - Publisher 1-bit tamper check: `rc=61`, `0` bytes emitted.
- **Deterministic 672-Byte `.omp` Capsule (`paper/omega_forge_bft_4strand_ci.omp`):**
  - Apple Silicon MacBook (`a64macos`): `11b4f4ee2fc159395d498563bdf0c57b4ac84e4c84c9bfefd9f315007613f067` (`672` bytes)
  - `omh08_x0`: `0xe888323e6d5ffb24`
  - `root_digest`: `0x5d073d925793b6ef`
  - Witness runtime: `16/16` runtime negative controls, `6/6` capsule guards, `OMSC01_OMEGA_FORGE_BFT_4STRAND_CI_WITNESS: PASS`.
  - Spark & Raspberry Pi 5 3-node parity: deferred to coordinator batch.
- **Source Hardware Receipts (`omega-forge-ci/docs/evidence/RECEIPT.md`):**
  - `bin/forge-ci` (`70,980 B` / `69.32 KB`, pure seeded OM-2 static AArch64 ELF), `bin/forge-ci-gate` `PASS (11 pass, 0 fail)`.
  - Live 3-way DDC fixpoint (`om4.bin` `16,200 B` -> `omc_stage1` -> `omc_stage2` == pinned `omc` `962,240 B`) in `35 ms`.
  - DGX Spark CPU 8 (`taskset -c 8`, 5 trials, 16-module benchmark, `16/16` stdout parity vs ISO C11): cold `30.56 ms` vs `856.19 ms` (`28.01x`), incremental `3.11 ms` vs `28.78/31.21 ms` (`9.24x--10.02x`), warm `1.86 ms` (`1.00x`), 4-strand BFT 16-module `99.33 ms` (`8.62x`), 3/4 Trojan quarantine `85.93 ms` (`9.96x`), 2/4 double-compromise fail-closed halt `37.05 ms` (`exit 20`), binary size `1.2 KB / 20.1 KB` vs `68.8 KB / 1.13 MB` (`56.6x / 55.9x` smaller).
  - Hostile `execpure` controls (`/etc/passwd`, `socknew`, `fork()`): `100%` kernel-blocked (`child_rc=77,78,79`, `cli_rc=22`, `196--357 us`).
- **Typesetting & Voice:** `tectonic` `OVERFULL_HBOX=0`, `PLURAL_PRONOUNS=0`, `ZENODO_JSON_VALID=1`.
