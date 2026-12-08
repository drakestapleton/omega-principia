---
audit_metadata:
  paper_id: paper503_omega_lockstep_zero_rootkit
  stem: omega_lockstep_zero_rootkit
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/OmegaLockstepLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 53
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_barrett_wrong_mult_20159_underflows
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_barrett_out_of_domain_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_mldsa_single_pass_exceeds_2q
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_broken_strassen_missing_m6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_carry_zeroing_leaks_37_subunits
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_speedhack_proof_caught_rc2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_teleport_proof_caught_rc2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_forged_digest_caught_rc2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_zero_ticks_rejected_rc1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_ring0_driver_forbidden
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #503 — `omega_lockstep_zero_rootkit`

- **Title:** Zero-Rootkit Multiplayer Anti-Cheat and Bit-Exact Lockstep in 56.8 KiB of Pure Seeded Omega (OM-2): Strassen-49 Transforms, Division-Free ML-KEM/ML-DSA Commitments, Carry-Conserving Physics, and 88-Byte OLS1 Proofs
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon M2 `a64macos`, DGX Spark NVIDIA Grace `Linux 7.0.0-1019-nvidia` ARM64, Bare-Metal Intel Core i5-7500 x86_64; zero GPU claims, zero C/GCC/libc/Python/Ring-0 driver/Wolfram; `bin/omega-lockstep-linux-x86_64` Linux OS runtime `NOT_RUN`).
- **Source Repository:** `/Users/drakestapleton/workspace/omega-lockstep` (`tests/anticheat_gate.sh`: `ALL_ANTICHEAT_GATES_PASS`).
- **Lean 4.32.2 Verification (`lean -DwarningAsError=true proofs/OmegaLockstepLaw.lean`):**
  - `53/53` theorems verified, `10/10` broken-model `neg_ctrl_*` controls refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.
- **Verbatim `omega-inspector scan --strict --json` Audits:**
  - `src/omsci_omega_lockstep_zero_rootkit.om`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":59,"edges":99,"max_regs":12,"reg_warn":2,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":13,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
  - `src/omsci_omega_lockstep_zero_rootkit_publish.om`:
    ```json
    {"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":20,"edges":32,"max_regs":12,"reg_warn":1,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":2,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
    ```
- **Verbatim `omega-inspector verify-capsule --json` & Tamper Refusal:**
  - Sealed capsule (`paper/omega_lockstep_zero_rootkit.omp`, `672 B`, SHA-256 `399da790c6ea50df4a46216a684f14cbca76d5a3408aab3030d0b657bd1b8837`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x8c6f6468cbbe3c91","root_digest":"0xc73032fcd832b036"}
    ```
  - 1-bit tamper check (`byte[64] ^= 1`):
    ```json
    {"tool":"omega-inspector","command":"verify-capsule","rc":61,"verdict":"FAIL","omh08_x0":"0x8c6f6468cbbe3c91","root_digest":"0xc73032fcd832b036"}
    ```
  - Witness `VERI` tamper check: `VERI_FAIL rc=61` (`rc=61`).
  - Publisher `TEX1` tamper check: `PUB_TAMPER_RC=61`, `PUB_TAMPER_BYTES=0`.
- **Verbatim Witness Execution (`build/omsci_omega_lockstep_zero_rootkit`):**
  ```text
  OMSC01_OMEGA_LOCKSTEP_ZERO_ROOTKIT_WITNESS
    pillar1_strassen49_carry_physics PASS strassen49_vs_naive64=16/16 carry_conserved=1920/1920
    pillar2_pq_barrett_mldsa_exact PASS mlkem_3329_barrett=10001/10001 mldsa_8380417_shift13=10001/10001
    pillar3_ols1_88b_anticheat PASS seed=20261129 mldsa=7705753 mlkem=1213 legit=0 cheats_caught=4/4 bad_fmt=1
    pillar4_cross_arch_and_lean4 PASS lean4=53/53(10_NC) nc_runtime=16/16 capsule_guards=6/6
    sealed_capsule PASS bytes=672 omh08_x0=0x8c6f6468cbbe3c91 root_digest=0xc73032fcd832b036
  OMSC01_OMEGA_LOCKSTEP_ZERO_ROOTKIT_WITNESS: PASS
  ```
- **Typesetting, Metadata & Voice Gates:**
  - `tectonic paper/omega_lockstep_zero_rootkit.tex`: `OVERFULL_HBOX=0` (`paper/omega_lockstep_zero_rootkit.pdf`, `93.4 KiB`).
  - `jq . paper/omega_lockstep_zero_rootkit.zenodo.json`: `JQ_VALID=PASS`.
  - Solo-author pronoun audit (`.tex`, `.zenodo.json`, `.cff`): `PLURAL_PRONOUN_COUNT=0`.
