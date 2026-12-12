# OMTENSOR-OS v1.1 & OMEGA-FIELD v1.1 Verification Receipt (`2026-11-29`)

- **Specification:** [`specs/OMTENSOR_OS_V1.md`](../specs/OMTENSOR_OS_V1.md) (`OMTENSOR-OS v1.1` Hardened)
- **Implementations:** [`src/omtensor_os.om`](../src/omtensor_os.om) + [`src/omega_field.om`](../src/omega_field.om) (`100%` pure seeded `OM-2`, zero C, zero `libc`, zero CUDA/PTX, zero `nvidia.ko`)
- **Formal Proofs:** [`proofs/OmTensorOsProofs.lean`](../proofs/OmTensorOsProofs.lean) (`11` theorems) + [`proofs/OmegaFieldProofs.lean`](../proofs/OmegaFieldProofs.lean) (`10` theorems)
- **Pinned Rung-4 Basis:** `RUNG4_BASIS_HASH = 0x949e18774e11f38e` (`Slots 768..783`)
- **Live GPU Silicon Status:** `verdict: NOT_RUN` (live GB10 `/dev/vfio/20` channel `0xcec0` dispatch not executed in this build; CPU oracle + Lean 4 verified)

## 1. Measured Verification Results (Executed Live on Host)

| Artifact / Gate | Host Plane | Measured Result |
| --- | --- | --- |
| `src/omtensor_os.om` -> `omtensor_os` | **Apple Silicon MacBook (`Darwin/arm64`)** | `100,400 B` Mach-O (`target a64macos`), `OMTENSOR_OS_V1_1: PASS neg_ctrls=8/8 omma_tiles=258`, `seal=0x25c40d927fc26c6d` |
| `src/omtensor_os.om` -> `omtensor_os` | **DGX Spark Grace CPU (`Linux/aarch64`)** | `49,984 B` static ELF (`NEEDED=0, PT_INTERP=0`), bit-identical `OMTENSOR_OS_V1_1: PASS neg_ctrls=8/8 omma_tiles=258` |
| `src/omega_field.om` -> `omega_field` | **DGX Spark Grace CPU (`Linux/aarch64`)** | `46,156 B` static ELF (`NEEDED=0, PT_INTERP=0`), `OMEGA_FIELD_V1_1: PASS clean=9 healed=196 dropped=10` (`7/7` neg ctrls) + `OMEGA_FIELD_TX_BURST keyed_mac=1 sent_frames=4 port=18851` |
| Full Unfiltered Syscall Audit (`strace -f`) | **DGX Spark Grace CPU (`Linux/aarch64`)** | `PASS` (`omega_field`: `openat=0, unlinkat=0, child_execve=0`; `omtensor_os`: `non_urandom_openat=0, urandom_openat=3, unlinkat=0, child_execve=0`) |
| Lean 4 Kernel Audit (`4.36.0` & `4.35.0`) | **DGX Spark (`aarch64-unknown-linux-gnu`)** | `21/21` theorems checked (`OmTensorOsProofs` `11` + `OmegaFieldProofs` `10`), `sorry_count: 0`, `native_decide_count: 0`, `0` disallowed axioms |
| Live GB10 VFIO GPU Dispatch (`/dev/vfio/20`) | **DGX Spark GB10** | **`verdict: NOT_RUN`** (pending dedicated `spark-window` with `XID_DELTA=0`) |

## 2. Lean 4 Formal Verification Summary

- **Toolchain:** `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` (also checked on `4.35.0`)
- **Model-to-system link:** Arena budget constants (`937,984 B`, `106,496 B`, `901,120 B`), `stepReplay` 64-epoch window, `freivaldsSum3` root bound, `verifyPureFragment` (`768..783`), and `stepWx` (`openWrite`, `emitWords`, `syncArm64Icache`, `sealRx`, `enterCall`, `exitCall`) match `src/omtensor_os.om` and `src/omega_field.om` directly.
- `sorry_count: 0`
- `native_decide_count: 0`
- `axioms: [propext, Classical.choice, Quot.sound]`
- **Broken-model negative controls (`6/6` refuted as expected):**
  1. `OmTensorOs.neg_ctrl_naive_256_unpack_overflows_l2` (`[]`): proves naive `256`-expert unpack (`28,835,840 B`) overflows `2 MiB` L2 and is rejected (`false`).
  2. `OmTensorOs.neg_ctrl_public_probes_forged_by_vanishing_poly` (`[]`): proves `(ρ - 3)(ρ - 17)(ρ - 101)` fools fixed public probes `{3, 17, 101}` yet is caught by secret probe `29`.
  3. `OmTensorOs.neg_ctrl_wrapping_u32_midpoint_and_fragment_gate` (`[]`): proves unsigned `u32` wrapping midpoint diverges at `(2,500,000,000, 3,000,000,000)` and `verifyPureFragment` rejects `TOK_IMPURE_U32_DIV = 900`.
  4. `OmTensorOs.neg_ctrl_wx_illegal_transitions_trap` (`[]`): proves executing `RW`, sealing before `IC IVAU`, writing to `SEALED_RX`, and opening write with `activeCallers = 1` all return `none`.
  5. `OmegaField.neg_duplicate_row_singular` (`[propext, Quot.sound]`): proves duplicate RLNC rows yield a singular system.
  6. `OmegaField.neg_unsealed_hamming_ball_unsound` (`[]`): proves Gate 64 without keyed MAC accepts distinct 1-token swaps (`Slot 778` vs. `Slot 779`).

## 3. Derived Algebraic & Hardware Bounds

- **Streamed 8-Expert L2 Window (Derived Exact Cap):** `8 * 112,640 B = 901,120 B` (`880 KiB`); combined with `937,984 B` compressed `OLLMSP02` vault and `106,496 B` operator bank = `1,945,600 B < 2,097,152 B` (`2.00 MiB`, proved in `OmTensorOs.l2_streamed_active8_budget_sound`).
- **8-Column Secret-Probe R1CS Soundness (Derived Schwartz–Zippel Bound):** Conditioned on prime `GL_P = 2^64 - 2^32 + 1`, degree `<= Q`, and post-commitment CSPRNG challenges `rho_0..rho_7` drawn from `/dev/urandom` (`Schwartz 1980`, `Zippel 1979`), false-accept probability is algebraically bounded by `(Q / GL_P)^8` (`< 2^-351` for `Q <= 2^20`, `< 2^-493` for `Q = 5`); deterministic root bound (`<= 2` non-zero roots for degree-3 Freivalds checks) is proved in `OmTensorOs.r1cs_secret_probe_root_bound`.
- **Two-Phase Page-Isolated `W^X` Invariant (Proved State Machine):** `not (canWrite and canExec)`, `canExec -> icacheSynced`, and active-caller eviction lock proved across all 6 transitions in `OmTensorOs.wx_step_preserves_invariants`.

## 4. Raw Self-Test Logs (Bit-Identical `omtensor_os` Across MacBook ARM64 & Spark AArch64)

```text
OMTENSOR_OS_V1_1_SELFTEST
  arena_v1_1_map PASS iova=0x0000001000000000 total_kib=4096 packed_vault=937984 op_bank=106496 active8_win=901120 hot_l2_bytes=1945600 basis_hash=0x949e18774e11f38e
  stage1_rlnc_keyed_mac PASS mac=OMFD_MAC_256b replay_win=64 healed_col=5 dropped_rows=0,2 limbs=32/32 bytes=224/224 peak_fp32=97 scalar_parity=1
  stage2_omcheck_r1cs PASS pure_fragment=768_783 constraints=5 entropy=urandom_256b freivalds_cols=8/8 S0_S7_zero=1 peak_fp32=66
  stage3_active8_gate64 PASS packed_vault=937984 streamed_n=8/256 valid=8/8 win_stream=[772,775,778,776] win_cycles=10
  stage4_wx_two_phase PASS mode=RW_ICIVAU_RX_zero_RWX barrier_words=5 a64_words=40 sass_words=16 omma_w0=0x0800747f wx_commit_seq=1 seal=0x25c40d927fc26c6d
  neg_ctrls_core_4of4 PASS rc91_e2m1_5=1 rc92_3of4_quad=1 rc88_r1cs_8of8=1 rc64_gate64=1
  neg_ctrls_v1_1_4of4 PASS rc97_l2_256_ovf=1 rc86_87_auth_replay=1 rc89_impure_u32_poly=1 rc98_99_wx_icache_caller=1
OMTENSOR_OS_V1_1: PASS neg_ctrls=8/8 omma_tiles=258

OMEGA_FIELD_V1_1_KEYED_SELFTEST START
  [1/6] rung4_pin_and_256b_kfleet_schedule PASS hash=0x949e18774e11f38e
  [2/6] pack56_bijection_and_msb_witness PASS limbs=8
  [3/6] step1_anchor_snap_and_keyed_mac PASS anchor_heals=32
  [4/6] tier2_wormhole24_single_bit_heal PASS healed=100 x0=0x9d5f21e92b568a80
  [5/6] tier1_dual_frame_limb_splice PASS fused=64
  [6/6] rlnc_k8_r4_fountain_and_auth_replay_ctrls PASS loss=4/12 neg_ctrls=7/7
OMEGA_FIELD_V1_1: PASS clean=9 healed=196 dropped=10
OMEGA_FIELD_TX_BURST keyed_mac=1 sent_frames=4 port=18851
```
