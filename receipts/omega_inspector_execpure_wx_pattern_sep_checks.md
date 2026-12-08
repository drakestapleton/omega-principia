---
audit_metadata:
  paper_id: paper495_execpure_wx_pattern_sep
  stem: execpure_wx_pattern_sep
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/ExecpureWxPatternSepLaw.lean
  lean_version: "4.36.0"
  lean_theorems: 46
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_pair_count_collapse_shortcut
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_bit_index_scorer_breaks_invariance
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_rwx_0700_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_foreign_glibc_brk_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_ensures_999_traps_110
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_broken_contract_rejected
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_elitist_without_memo_trapped
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_bad_weight_14_not_w15
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #495 — `execpure_wx_pattern_sep`

- **Title:** Self-Compiling `W^X` + `execpure` Symbolic Pattern-Separation Proposer Collider for $A(32,12,15)$: Sub-Millisecond Native `omc` Evolution, $S_{32}\times S_M$ `OMEGA-MEMO` Invariance, and Lean 4 Proofs
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`, DGX Spark 20-core Grace ARMv9 `Linux 7.0.0-1019-nvidia`, Raspberry Pi 5 `hub` `Linux 7.0.0-1023-raspi`; zero GPU claims, zero C/GCC/libc/Python/CUDA/Wolfram).
- **Lean 4.36.0 Verification (`proofs/ExecpureWxPatternSepLaw.lean`, `-DwarningAsError=true`):**
  - `46/46` theorems verified, `8/8` broken-model `neg_ctrl_*` refuted, `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]`.
- **`omega-inspector` Static & Capsule Audit (Zero Wolfram):**
  - `src/omsci_execpure_wx_pattern_sep.om`: `rc=0, verdict=CLEAN, functions=43, max_regs=16, reg_over=0`
  - `src/omsci_execpure_wx_pattern_sep_publish.om`: `rc=0, verdict=CLEAN, functions=20, max_regs=12, reg_over=0, spill_regs=0`
  - `experiments/cwc_z31_independent/cwc32_omega_execpure_collider.om`: `rc=0, verdict=CLEAN, functions=71, max_regs=17, reg_over=0`
  - `experiments/cwc_z31_independent/crystallized_proposer_champ.om`: `rc=0, verdict=CLEAN, functions=49, max_regs=13, reg_over=0, spill_regs=0`
  - `omega-inspector verify-capsule --json paper/execpure_wx_pattern_sep.omp`: `rc=0, verdict=PASS, omh08_x0=0x82de93d44b51bfb2, root_digest=0xc289387e83c94f70`
  - 1-bit tamper check: `verify-capsule` `rc=61`, publisher `rc=61` (`0` bytes emitted).
- **3-Node Bit-Exact 672-Byte `.omp` Parity (`paper/execpure_wx_pattern_sep.omp`):**
  - Apple Silicon MacBook (`a64macos`): `b4468dfb54ff3508d0ad109c2507b84ebc66740643b2f81f6f6ed4d1bc9798ef`
  - DGX Spark (`Linux aarch64`): `b4468dfb54ff3508d0ad109c2507b84ebc66740643b2f81f6f6ed4d1bc9798ef`
  - Raspberry Pi 5 `hub` (`Linux aarch64`): `b4468dfb54ff3508d0ad109c2507b84ebc66740643b2f81f6f6ed4d1bc9798ef`
- **Live Spark Kernel & Empirical Receipts (`experiments/cwc_z31_independent/PATTERN_SEP_RECEIPT.md`):**
  - `OMEGA_EXECPURE_SELFTEST_PASS` (`4/4`): `/usr/bin/true` refused (`wait=32256`), `0500` `O_WRONLY` refused (`errno=-13`), `ENSURES` trap `110`, $S_{32}\times S_M$ digest `13084649105531752130` identical.
  - `14/14` matched head-to-head 20-core `execpure` wins (`v3 + v4`, `ov >= 12 = 0` on `53/53` runs): `v4` `M=700` 3-seed mean `520.3` (`E=537.3`) vs `638.3` (`E=667.3`), best `511` (`E=523`); `M=644`: `2` vs `5`; `M=647`: `20` vs `27`; `900` live `omc` native AArch64 ELF compiles in `376–412 ms` (`0.42–0.46 ms`/binary).
- **Typesetting & Voice:** `tectonic` `OVERFULL_HBOX=0`, `PLURAL_PRONOUN_COUNT=0`.
- **Live Zenodo Publication & Owl Library:**
  - **DOI:** `10.5281/zenodo.24960711` ([https://zenodo.org/records/24960711](https://zenodo.org/records/24960711), Concept `10.5281/zenodo.24960710`, HTTP `200`, `12` uploaded files including per-record `SHA256SUMS.txt`).
  - **Owl Library of Liberty:** `OWL_LIBRARY_SYNC: PASS` & `OWL_CHAMBER_CARD_ASSERT: PASS` (`489/489` capsules, `74,764` Lean 4 theorems, `4,246` broken-model negative controls).
