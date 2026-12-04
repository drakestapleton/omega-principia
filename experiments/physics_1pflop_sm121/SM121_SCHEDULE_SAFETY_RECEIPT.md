# Driverless Blackwell GB10 (SM121) 1-PFLOP Schedule Safety & Live Silicon Receipt

- **Verdict / Scope:** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=524288`, `gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128`, `sms=48`, `tensor_cores=192`, `warps=384`, `threads=12288`)
- **Hardware Telemetry:** `XID_DELTA=0`, `NVIDIA_MODS=0`, `pre_tv=0`, `post_tv=0`, `PID_PRE=43466 == PID_POST=43466`, `DMESG_BASE=1518 == DMESG_AFTER=1518`, peak **`996.859 TFLOP/s` (`0.9969 PFLOP/s`)**, cumulative **`1,616.281 TFLOPs` (`1.616 PFLOP`)** across 7 real scientific physics domains (see `receipts/phys_sm121_1pflop_receipt.md` and `receipts/phys_sm121_wave2b_receipt.md`).

## Lean 4.36.0 Formal Schedule-Safety Verification (`proofs/PhysSm121ScheduleSafety.lean`)

- **File:** `proofs/PhysSm121ScheduleSafety.lean` (`549` lines, `sha256: df3c41ee5c674ad7ee37b94a727251446f7dc0492d56143341ece4f333a67b81`)
- **Compiler:** Spark Lean `4.36.0` (`-DwarningAsError=true`, zero Mathlib)
- **`sorry_count: 0`**, **`native_decide_count: 0`**, `warnings: 0`
- **`#print axioms` (24/24 declarations verified):** `axioms: [propext, Classical.choice, Quot.sound]` (`6` zero-axiom `[]`, `18` standard core axioms only, `0` disallowed)
- **`broken_model_controls` (`8/8` structural hardware-hazard negative controls refuted):**
  1. `neg_ctrl_1_stall2_alu_raw` (dependent `MOV st=2 -> IMAD` ALU RAW hazard)
  2. `neg_ctrl_2_uninit_gpr_read` (uninitialized `R21` read)
  3. `neg_ctrl_3_omma_short_interleave` (`OMMA.SF.SP.168128` RAW gap `4 < 29`)
  4. `neg_ctrl_4_gpr_oob_r62` (`R62 > R61` Blackwell register ceiling)
  5. `neg_ctrl_5_ldg_addr_war` (`LDG.E.128` address register overwrite before barrier wait)
  6. `neg_ctrl_6_r6_scaleb_overlap` (`scale_B=R6` overlapping sparse `A` fragment `R4..R7`)
  7. `neg_ctrl_7_illegal_opex_1f` (illegal SM121 `TABLES_opex_1=0x1f`, `stall=15 + yield=1`)
  8. `neg_ctrl_8_isetp_st6_bra_hazard` (`ISETP -> BRA` with `st=6 < 14` stale-predicate hazard)

## Pure-`OM-2` & 3-Node `OMSC01` Proof Capsule (`OM_AUDIT_VERDICT: PASS`)

- `src/omsci_phys_sm121_witness.om` (`sha256: 1db72c8f6a41039a19d257214620efb39b910ab6a9edf304244407ceb253f205`): `omega-inspector --strict` `rc=0 CLEAN` (`max_regs=12`, `reg_over=0`, `0` hazards), MacBook `a64macos` (`51168 B`), Spark static AArch64 ELF zero-`libc` (`15176 B`), `6/6` tamper/hygiene guards (`rc=61..66`) PASS.
- `experiments/physics_1pflop_sm121/phys_sm121_capsule.omp` (`672` bytes, `sha256: 014d4e2f1bed6b0014b270f5f3716f1a74fd46ffb6f5a51efca889d323b2fdc4`, `omh08_x0=0x4086a54d4de45c46`, `root_digest=0x26a92bbcb63cdd94`): `omega-inspector verify-capsule` `rc=0 PASS`, 1-bit tamper at byte `20` & `600` -> `rc=61`, 3-node bit-exact parity (`MacBook == Spark == Pi 5 hub`).
