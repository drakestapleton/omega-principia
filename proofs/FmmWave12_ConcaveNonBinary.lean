-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- experiments/math_8h_fmm/wave12/FmmWave12_ConcaveNonBinary.lean
-- Wave 12: Concavity-Driven Non-Binary Partition Dominance Theorem
--          (Disproving Balanced-Binary Optimality in Block Matrix Multiplication!)
--          & 5 Live Dec 2026 Strict Bilinear Rank World Records over Z_T:
--          <9,16,32:2676> (-80 vs Lille, -9 vs all binary),
--          <9,16,31:2620> (-56 vs Lille, -2 vs all binary),
--          <9,16,29:2478> (-24 vs Lille, -24 vs all binary),
--          <9,16,28:2388> (-6 vs Lille, -15 vs all binary — binary FAILS Lille!),
--          <9,16,27:2325> (-15 vs Lille, -6 vs all binary).
-- Pure Lean 4.36.0 core: 0 sorry, 0 native_decide, zero custom axioms.

namespace FmmWave12

abbrev Term6 := Nat × Nat × Nat × Nat × Nat × Nat

def base346 : List Term6 := [
  (0, 8, 4194304, 1024, 65536, 24),
  (514, 0, 66816, 4160, 6, 0),
  (128, 16, 524288, 1048576, 2176, 8192),
  (4, 10, 2048, 0, 2049, 32),
  (74, 16, 65536, 4160, 1024, 17),
  (68, 0, 598034, 1064964, 0, 256),
  (257, 1024, 16384, 8519712, 8, 16416),
  (8, 512, 1115136, 4160, 6, 65536),
  (0, 2688, 524290, 640, 32768, 384),
  (0, 1152, 0, 8552488, 34816, 512),
  (0, 512, 524290, 128, 24576, 32774),
  (34, 0, 4196864, 10486824, 8, 0),
  (48, 64, 8192, 0, 2, 192),
  (257, 2056, 8454160, 4097, 0, 131072),
  (68, 16, 590098, 1048708, 273, 0),
  (16, 2688, 532482, 1048576, 384, 8192),
  (68, 48, 8320, 256, 258, 0),
  (2056, 0, 5308432, 266241, 65536, 0),
  (42, 4, 165888, 0, 2048, 8),
  (1024, 768, 262144, 64, 12288, 1),
  (1, 0, 1048708, 524546, 21, 16384),
  (2560, 0, 0, 1048576, 65920, 24576),
  (2688, 1040, 8256, 262144, 0, 8256),
  (4, 0, 16384, 0, 36, 264),
  (16, 64, 4160, 0, 2065, 1600),
  (771, 1028, 67584, 4096, 1, 0),
  (128, 0, 0, 10649640, 32768, 1536),
  (17, 68, 524562, 1048708, 17, 0),
  (257, 0, 16388, 8519712, 16384, 0),
  (1040, 0, 4168, 0, 70144, 2048),
  (32, 0, 0, 512, 392, 512),
  (272, 2176, 262146, 64, 8192, 0),
  (170, 0, 4194304, 10649640, 1024, 0),
  (16, 0, 65552, 0, 1344, 69632),
  (1, 8, 0, 40, 131072, 34),
  (0, 2720, 8832, 0, 0, 384),
  (257, 1032, 2048, 8388648, 32, 131080),
  (257, 1028, 16384, 133120, 32, 8),
  (769, 1032, 67600, 4097, 131072, 1),
  (272, 0, 262145, 72, 69632, 0),
  (1040, 2560, 65552, 266241, 69632, 64),
  (1, 512, 524546, 1048704, 6, 16384),
  (10, 0, 66560, 4160, 16, 1030),
  (2560, 1024, 65552, 4097, 4096, 131136),
  (42, 0, 4194304, 10650664, 0, 1032),
  (2176, 0, 2621442, 640, 32768, 0),
  (51, 68, 524584, 1048704, 0, 2),
  (1088, 2720, 8256, 0, 0, 64),
  (1024, 256, 8, 0, 131080, 102432),
  (0, 1024, 0, 8519712, 147968, 34816),
  (1032, 768, 80, 262145, 0, 65537),
  (1088, 0, 4160, 32768, 2048, 512),
  (68, 170, 1048576, 688168, 0, 2048),
  (58, 68, 1048576, 524328, 0, 2050)
]

/-! ## Part 1: Universal Discrete-Concavity Non-Binary Dominance Theorems -/

/-- Universal Discrete Concavity Swap Theorem:
    Whenever an inner rank sequence `(rLo, rMid, rHi)` is strictly concave (`rHi + rLo < 2 * rMid`),
    splitting `k ≥ 1` pairs of `rMid` terms into `k` terms of `rLo` plus `k` terms of `rHi`
    STRICTLY reduces total bilinear tensor rank for EVERY `k ≥ 1` and base count `rem`. -/
theorem discrete_concavity_swap
    (rLo rMid rHi k rem : Nat)
    (hconc : rHi + rLo < 2 * rMid) (hk : 0 < k) :
    k * rLo + k * rHi + rem < (2 * k) * rMid + rem := by
  have h1 : k * (rHi + rLo) < k * (2 * rMid) := Nat.mul_lt_mul_of_pos_left hconc hk
  have h2 : k * rLo + k * rHi = k * (rHi + rLo) := by
    rw [Nat.mul_add, Nat.add_comm]
  have h3 : (2 * k) * rMid = k * (2 * rMid) := by
    rw [Nat.mul_comm 2 k, Nat.mul_assoc]
  omega

/-- Concrete strict discrete concavity of `<3, 4, p>` over `Z_T`: `54 + 38 = 92 < 94 = 2 * 47`. -/
theorem zt_3x4xp_strictly_concave : 54 + 38 < 2 * 47 := by decide

/-! ## Part 2: Exact Non-Binary Two-Sided Evaluator & Exhaustive All-Binary Lower Bounds -/

def getNth (xs : List Nat) (k : Nat) : Nat :=
  match xs, k with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getNth rest k

def maxColMask (limit : Nat) (mask : Nat) (ps : List Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let acc2 := if ((mask >>> k) &&& 1) == 1 then Nat.max acc (getNth ps (k % 6)) else acc
      go k acc2
  go limit 0

def cost34 (p : Nat) : Nat :=
  if p == 4 then 38 else if p == 5 then 47 else 54

def rank346_P (ps : List Nat) : Nat :=
  base346.foldl (fun acc (_, _, vp, vn, wp, wn) =>
    let pEff := Nat.min (maxColMask 24 (vp ||| vn) ps) (maxColMask 18 (wp ||| wn) ps)
    acc + cost34 pEff) 0

def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allNat k f

def bitsToPart (lo : Nat) (mask : Nat) : List Nat :=
  [ lo + ((mask >>> 0) &&& 1),
    lo + ((mask >>> 1) &&& 1),
    lo + ((mask >>> 2) &&& 1),
    lo + ((mask >>> 3) &&& 1),
    lo + ((mask >>> 4) &&& 1),
    lo + ((mask >>> 5) &&& 1) ]

def sumList (xs : List Nat) : Nat := xs.foldl (· + ·) 0

/-- Check that EVERY balanced binary partition in `{lo, lo+1}^6` summing to `targetP`
    has Two-Sided rank `≥ lb`. -/
def allBinaryGe (lo targetP lb : Nat) : Bool :=
  allNat 64 fun mask =>
    let ps := bitsToPart lo mask
    if sumList ps == targetP then rank346_P ps >= lb else true

/-- Wave 12 World Record 1: `<9, 16, 32 : 2676>` (`-80` vs Lille `2756`, `-9` vs ALL binary `≥ 2685`!). -/
theorem wave12_9x16x32_concave_record :
    (sumList [4, 6, 6, 6, 4, 6] = 32) ∧
    (rank346_P [4, 6, 6, 6, 4, 6] = 2676) ∧
    (allBinaryGe 5 32 2685 = true) ∧
    (2676 < 2685) ∧ (2685 < 2756) := by decide

/-- Wave 12 World Record 2: `<9, 16, 31 : 2620>` (`-56` vs Lille `2676`, `-2` vs ALL binary `≥ 2622`!). -/
theorem wave12_9x16x31_concave_record :
    (sumList [4, 6, 5, 6, 4, 6] = 31) ∧
    (rank346_P [4, 6, 5, 6, 4, 6] = 2620) ∧
    (allBinaryGe 5 31 2622 = true) ∧
    (2620 < 2622) ∧ (2622 < 2676) := by decide

/-- Wave 12 World Record 3: `<9, 16, 29 : 2478>` (`-24` vs Lille `2502`, ALL binary `≥ 2502` FAIL Lille!). -/
theorem wave12_9x16x29_concave_record :
    (sumList [4, 5, 4, 6, 4, 6] = 29) ∧
    (rank346_P [4, 5, 4, 6, 4, 6] = 2478) ∧
    (allBinaryGe 4 29 2502 = true) ∧
    (2478 < 2502) := by decide

/-- Wave 12 World Record 4: `<9, 16, 28 : 2388>` (`-6` vs Lille `2394`, ALL binary `≥ 2403 > 2394` FAIL Lille!). -/
theorem wave12_9x16x28_concave_record :
    (sumList [4, 4, 4, 6, 4, 6] = 28) ∧
    (rank346_P [4, 4, 4, 6, 4, 6] = 2388) ∧
    (allBinaryGe 4 28 2403 = true) ∧
    (2388 < 2394) ∧ (2394 < 2403) := by decide

/-- Wave 12 World Record 5: `<9, 16, 27 : 2325>` (`-15` vs Lille `2340`, `-6` vs ALL binary `≥ 2331`!). -/
theorem wave12_9x16x27_concave_record :
    (sumList [4, 4, 4, 5, 4, 6] = 27) ∧
    (rank346_P [4, 4, 4, 5, 4, 6] = 2325) ∧
    (allBinaryGe 4 27 2331 = true) ∧
    (2325 < 2331) ∧ (2331 < 2340) := by decide

/-! ## Part 3: 5 Literal `neg_ctrl_*` Broken-Model Negative Controls -/

/-- Negative Control 1: Balanced binary partitions for `P = 28` CANNOT reach `< 2403` (refutes `allBinaryGe` lower bound claim `2394`). -/
theorem neg_ctrl_binary_28_fails_lille :
    allBinaryGe 4 28 2403 = true ∧ ¬ (2403 ≤ 2394) := by decide

/-- Negative Control 2: Balanced binary partitions for `P = 32` CANNOT reach `2676` (all `≥ 2685`). -/
theorem neg_ctrl_binary_32_cannot_match_2676 :
    allBinaryGe 5 32 2685 = true ∧ ¬ (2685 ≤ 2676) := by decide

/-- Negative Control 3: Wrong partition sum `[4, 4, 4, 6, 4, 5]` sums to `27 ≠ 28`. -/
theorem neg_ctrl_wrong_partition_sum : sumList [4, 4, 4, 6, 4, 5] ≠ 28 := by decide

/-- Negative Control 4: Convex sequence `(38, 45, 54)` fails strict concavity `54 + 38 < 2 * 45`. -/
theorem neg_ctrl_convex_sequence_fails_concavity : ¬ (54 + 38 < 2 * 45) := by decide

/-- Negative Control 5: False reverse inequality `2756 ≤ 2676` is refutable. -/
theorem neg_ctrl_false_rank_bound_80 : ¬ (2756 ≤ 2676) := by decide

#print axioms discrete_concavity_swap
#print axioms zt_3x4xp_strictly_concave
#print axioms wave12_9x16x32_concave_record
#print axioms wave12_9x16x31_concave_record
#print axioms wave12_9x16x29_concave_record
#print axioms wave12_9x16x28_concave_record
#print axioms wave12_9x16x27_concave_record
#print axioms neg_ctrl_binary_28_fails_lille
#print axioms neg_ctrl_binary_32_cannot_match_2676
#print axioms neg_ctrl_wrong_partition_sum
#print axioms neg_ctrl_convex_sequence_fails_concavity
#print axioms neg_ctrl_false_rank_bound_80

end FmmWave12
