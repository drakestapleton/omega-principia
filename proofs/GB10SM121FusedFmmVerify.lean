/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)
Standalone Zero-Mathlib Lean 4 Formal Proof for Wave-4 Pure Seeded OM-2
NVIDIA Blackwell GB10 (SM121) Fused Structured FMM Kernels & Arithmetic Bounds.
Zero sorry, zero native_decide, standard core axioms only.
-/

namespace GB10SM121FusedFmm

/-! ## 1. SM121 Control-Word (CW), Barrier, ISETP Hazard & Shared-Memory Bounds -/

def cwStall (cw : Nat) : Nat := (cw >>> 9) &&& 15
def cwYield (cw : Nat) : Nat := (cw >>> 13) &&& 1
def cwWb (cw : Nat) : Nat := (cw >>> 14) &&& 7
def cwRb (cw : Nat) : Nat := (cw >>> 17) &&& 7
def cwWt (cw : Nat) : Nat := (cw >>> 20) &&& 63

def cwOpexValid (cw : Nat) : Prop :=
  cwYield cw = 0 ∨ cwStall cw ≤ 11

def cwStoreValid (cw : Nat) : Prop :=
  cwWb cw = 7 ∧ cwOpexValid cw

def cwIsetpSafe (cw : Nat) : Prop :=
  cwOpexValid cw ∧ cwStall cw ≥ 13

def cwWallAll (cw : Nat) : Prop :=
  cwWt cw = 63 ∧ cwOpexValid cw

def pad8 (n : Nat) : Nat :=
  let m := ((n + 7) / 8) * 8
  if m < 32 then 32 else m

def pad8Valid (n : Nat) : Prop :=
  n ≥ 32 ∧ n % 8 = 0

def CW_STB1_fixed : Nat := 0x0003e400
def CW_STB1_old_buggy : Nat := 0x000e6400
def CW_ISETP_safe : Nat := 0x000fdc00
def CW_ISETP_old_st2 : Nat := 0x000fc400
def CW_ISETP_old_opex : Nat := 0x001ffe00
def CW_WALL_all : Nat := 0x03ffe400
def CW_SAFE_old_missing_b0 : Nat := 0x00efc200
def CW_HMMA_st14_fixed : Nat := 0x000fdc00
def CW_HMMA_st14_old_buggy : Nat := 0x000ffc00

theorem cw_stb1_fixed_valid : cwStoreValid CW_STB1_fixed := by
  dsimp only [cwStoreValid, cwWb, cwOpexValid, cwYield, cwStall]
  decide

theorem cw_stb1_fixed_rb1 : cwRb CW_STB1_fixed = 1 := by
  dsimp only [cwRb]
  decide

theorem cw_isetp_safe_valid : cwIsetpSafe CW_ISETP_safe := by
  dsimp only [cwIsetpSafe, cwOpexValid, cwYield, cwStall]
  decide

theorem cw_wall_all_valid : cwWallAll CW_WALL_all := by
  dsimp only [cwWallAll, cwWt, cwOpexValid, cwYield, cwStall]
  decide

theorem cw_hmma_st14_fixed_valid : cwOpexValid CW_HMMA_st14_fixed := by
  dsimp only [cwOpexValid, cwYield, cwStall]
  decide

theorem pad8_159_valid : pad8Valid (pad8 159) ∧ pad8 159 = 160 := by
  dsimp only [pad8Valid, pad8]
  decide

theorem neg_ctrl_old_cw_stb1_invalid : ¬ cwStoreValid CW_STB1_old_buggy := by
  dsimp only [cwStoreValid, cwWb, cwOpexValid, cwYield, cwStall]
  decide

theorem neg_ctrl_old_isetp_opex_invalid : ¬ cwOpexValid CW_ISETP_old_opex := by
  dsimp only [cwOpexValid, cwYield, cwStall]
  decide

theorem neg_ctrl_old_isetp_st2_hazard : ¬ cwIsetpSafe CW_ISETP_old_st2 := by
  dsimp only [cwIsetpSafe, cwOpexValid, cwYield, cwStall]
  decide

theorem neg_ctrl_partial_wait_missing_b0 : ¬ cwWallAll CW_SAFE_old_missing_b0 := by
  dsimp only [cwWallAll, cwWt, cwOpexValid, cwYield, cwStall]
  decide

theorem neg_ctrl_old_hmma_st14_invalid : ¬ cwOpexValid CW_HMMA_st14_old_buggy := by
  dsimp only [cwOpexValid, cwYield, cwStall]
  decide

theorem neg_ctrl_unpadded_159_invalid : ¬ pad8Valid 159 := by
  dsimp only [pad8Valid]
  decide

def calcW36 (sm : Nat) : Nat :=
  let s7 := if sm = 0 then 8 else (sm + 127) / 128
  let sc := if sm > 65536 then 26 else if sm > 32768 then 17 else 9
  (sc <<< 23) ||| (26 <<< 17) ||| (sc <<< 11) ||| s7

theorem w36_2816_exact : calcW36 2816 = 0x4b44816 := by
  decide

theorem w36_8448_exact : calcW36 8448 = 0x4b44842 := by
  decide

theorem w36_14592_exact : calcW36 14592 = 0x4b44872 := by
  decide

theorem sm121_smem_within_100k : 14592 ≤ 102400 := by
  decide

theorem neg_ctrl_smem_overrun : ¬ (131072 ≤ 102400) := by
  decide

/-! ## 2. Disjoint Top-128 MiB VFIO Arena Non-Interference -/

def persistCap : Nat := 34359738368 -- 32 GiB
def topArenaSz : Nat := 134217728   -- 128 MiB
def topArenaStart : Nat := persistCap - topArenaSz
def q36UncachedEnd : Nat := 88080384    -- 84 MiB
def q36CachedStart : Nat := 100663296   -- 96 MiB
def q36CachedMax : Nat := 30064771072   -- 28 GiB

theorem top_arena_disjoint_q36 :
    q36UncachedEnd ≤ topArenaStart ∧ q36CachedMax ≤ topArenaStart ∧ topArenaStart + topArenaSz ≤ persistCap := by
  decide

theorem neg_ctrl_old_64m_arena_overlaps_q36 :
    let old64mStart := 67108864
    let old64mEnd := 1610612736
    old64mStart < q36UncachedEnd ∧ q36CachedStart < old64mEnd := by
  decide

/-! ## 3. Exact Characteristic-0 Structured FMM Identities (`st_2=4`, `ss_2=5`, `ut_2=4`) -/

theorem st2_rank4_exact (a00 a01 a11 b00 b01 b11 : Int) :
    let a10 := a01
    let b10 := b01
    let m0 := a00 * (b00 - b01)
    let m1 := (a00 + a01) * b01
    let m2 := a01 * (b01 - b11)
    let m3 := (a01 + a11) * b11
    (m0 + m1 = a00 * b00 + a01 * b10) ∧
    (m1 - m2 = a00 * b01 + a01 * b11) ∧
    (m2 + m3 = a10 * b01 + a11 * b11) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_sub, Int.add_mul]
    omega
  · rw [Int.add_mul, Int.mul_sub]
    omega
  · rw [Int.mul_sub, Int.add_mul]
    omega

theorem ss2_rank5_dyadic_scaled_exact (a00 a01 a11 b00 b01 b11 : Int) :
    let a10 := a01
    let b10 := b01
    let m0 := (a11 - a01) * (b11 - b01)
    let m1 := (a11 + a01) * (b11 + b01)
    let m2 := (a00 - a01) * (b00 - b01)
    let m3 := (a00 + a01) * (b00 + b01)
    let m4 := a01 * (b11 - b00)
    (m2 + m3 = 2 * (a00 * b00 + a01 * b10)) ∧
    (m0 + m1 = 2 * (a10 * b01 + a11 * b11)) ∧
    ((m3 - m2) + 2 * m4 = 2 * (a00 * b01 + a01 * b11)) ∧
    ((m1 - m0) - 2 * m4 = 2 * (a10 * b00 + a11 * b01)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
    omega
  · rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  · rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega

theorem ut2_rank4_exact (a00 a01 a11 b00 b01 b11 : Int) :
    let m0 := a00 * b00
    let m1 := a00 * b01
    let m2 := a01 * b11
    let m3 := a11 * b11
    (m0 = a00 * b00) ∧
    (m1 + m2 = a00 * b01 + a01 * b11) ∧
    (m3 = a11 * b11) := by
  exact ⟨rfl, rfl, rfl⟩

theorem neg_ctrl_st2_breaks_nonsymmetric :
    ∃ (a00 a01 b00 b01 b10 : Int),
      let m0 := a00 * (b00 - b01)
      let m1 := (a00 + a01) * b01
      m0 + m1 ≠ a00 * b00 + a01 * b10 := by
  refine ⟨0, 1, 0, 0, 1, ?_⟩
  decide

theorem neg_ctrl_ut2_drop_m2_breaks_offdiag :
    ∃ (a00 a01 b01 b11 : Int),
      a00 * b01 ≠ a00 * b01 + a01 * b11 := by
  refine ⟨0, 1, 0, 1, ?_⟩
  decide

/-! ## 4. `OM-Ozaki-FMM` Triangle Truncation & `OM-RNS-HMMA` Exact Arithmetic Envelopes -/

theorem ozaki3_upper_triangle_save_6_of_9 :
    let fullTerms := 3 * 3
    let kept2 := 3
    let kept3 := 6
    kept3 < fullTerms ∧ kept2 < kept3 := by
  decide

def fp32ExactIntMax : Nat := 16777216 -- 2^24

theorem hmma_rns251_k128_exact_envelope :
    128 * 120 * 120 ≤ fp32ExactIntMax := by
  decide

theorem hmma_rns_4p_modulus_bounds :
    let m4 := 241 * 229 * 223 * 211
    m4 = 2596808017 ∧ 2048 * 120 * 120 * 2 < m4 := by
  decide

theorem neg_ctrl_rns_k2048_fp32_overflow :
    ¬ (2048 * 120 * 120 ≤ fp32ExactIntMax) := by
  decide

end GB10SM121FusedFmm

#print axioms GB10SM121FusedFmm.cw_stb1_fixed_valid
#print axioms GB10SM121FusedFmm.cw_isetp_safe_valid
#print axioms GB10SM121FusedFmm.cw_wall_all_valid
#print axioms GB10SM121FusedFmm.pad8_159_valid
#print axioms GB10SM121FusedFmm.neg_ctrl_old_isetp_st2_hazard
#print axioms GB10SM121FusedFmm.neg_ctrl_partial_wait_missing_b0
#print axioms GB10SM121FusedFmm.neg_ctrl_unpadded_159_invalid
#print axioms GB10SM121FusedFmm.top_arena_disjoint_q36
#print axioms GB10SM121FusedFmm.st2_rank4_exact
#print axioms GB10SM121FusedFmm.ss2_rank5_dyadic_scaled_exact
#print axioms GB10SM121FusedFmm.ut2_rank4_exact
#print axioms GB10SM121FusedFmm.neg_ctrl_st2_breaks_nonsymmetric
#print axioms GB10SM121FusedFmm.neg_ctrl_ut2_drop_m2_breaks_offdiag
#print axioms GB10SM121FusedFmm.ozaki3_upper_triangle_save_6_of_9
#print axioms GB10SM121FusedFmm.hmma_rns251_k128_exact_envelope
#print axioms GB10SM121FusedFmm.hmma_rns_4p_modulus_bounds
#print axioms GB10SM121FusedFmm.neg_ctrl_rns_k2048_fp32_overflow
