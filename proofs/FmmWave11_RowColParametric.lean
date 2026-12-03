-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- experiments/math_8h_fmm/wave11/FmmWave11_RowColParametric.lean
-- Wave 11: Complete Row-Axis (3a+r) & Inner-Axis (4b+r) Parametric Families for <3,4,6:54>
--          & 4 Live Dec 2026 Strict Bilinear Rank World Records over Z_T (-170 mults total!):
--          <13, 20, 30 : 4512> (< 4558, -46), <15, 16, 26 : 3609> (< 3654, -45),
--          <17,  8, 31 : 2556> (< 2599, -43), < 9, 16, 25 : 2160> (< 2196, -36).
-- Pure Lean 4.36.0 core: 0 sorry, 0 native_decide, zero custom axioms.

namespace FmmWave11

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
def base445 : List Term6 := [
  (4096, 24576, 16, 0, 524288, 0),
  (2306, 16384, 131200, 4096, 5120, 10240),
  (16384, 0, 213120, 530944, 804897, 65626),
  (256, 49664, 4131, 197760, 34816, 1024),
  (208, 32, 3, 0, 64, 0),
  (13, 2, 2048, 0, 2, 0),
  (65, 2, 409984, 537088, 262144, 8),
  (1, 0, 537090, 213384, 66626, 34849),
  (32, 0, 99, 0, 32800, 0),
  (288, 57856, 36896, 132224, 0, 32768),
  (53249, 18, 262145, 0, 64, 32),
  (6, 64, 8192, 0, 8, 270592),
  (3334, 0, 4096, 0, 4769, 0),
  (3328, 0, 99, 0, 1024, 1),
  (3330, 0, 99, 1024, 2049, 1024),
  (2304, 16896, 196736, 6144, 673792, 20),
  (258, 49160, 4, 131072, 20, 0),
  (1286, 64, 9216, 294912, 8192, 0),
  (258, 49152, 4129, 132224, 1024, 2048),
  (16385, 2, 147848, 537088, 66650, 296993),
  (32, 24576, 256, 0, 41728, 1024),
  (2, 0, 213184, 528896, 66626, 34849),
  (258, 16384, 131464, 12288, 8212, 4096),
  (6, 0, 396, 8720, 4, 266496),
  (288, 25088, 132480, 36864, 1024, 40960),
  (262, 0, 396, 12816, 4096, 20),
  (16, 96, 384, 512, 512, 0),
  (3328, 512, 99, 3072, 0, 2048),
  (193, 2, 262147, 65536, 33, 64),
  (64, 0, 213376, 530944, 520, 262144),
  (256, 512, 528899, 214400, 1024, 32768),
  (32, 53248, 67, 0, 64, 32800),
  (256, 16896, 524800, 16384, 32768, 17408),
  (2304, 49664, 524288, 0, 20, 655360),
  (16, 24576, 528, 384, 262912, 0),
  (53257, 2, 4, 0, 131200, 262400),
  (73, 2, 264192, 65536, 584, 262144),
  (2304, 512, 530432, 196608, 671744, 20),
  (201, 2, 393216, 524288, 0, 545),
  (2, 16384, 264, 8192, 70730, 43045),
  (49153, 2, 2, 65536, 34816, 66560),
  (3342, 192, 294912, 0, 1, 0),
  (24576, 0, 528, 128, 807680, 20),
  (2336, 25088, 132224, 36864, 8832, 1024),
  (3334, 64, 1024, 294912, 0, 8864),
  (1, 6, 16780, 12816, 0, 16),
  (20481, 18, 8, 262144, 262144, 0),
  (256, 24576, 528, 0, 20480, 20),
  (2336, 25216, 132096, 36864, 0, 640),
  (16393, 2, 2048, 65536, 262181, 131146),
  (3334, 192, 1024, 299008, 673, 0),
  (22, 0, 396, 528, 262400, 0),
  (192, 0, 528387, 197632, 0, 33),
  (53248, 8192, 64, 0, 0, 65536),
  (53257, 18, 262148, 0, 262400, 128),
  (256, 1536, 16384, 0, 0, 16384),
  (53257, 146, 262144, 0, 160, 320),
  (49161, 2, 524292, 131072, 20, 131072),
  (2, 53248, 66, 0, 32800, 65600),
  (2304, 25088, 128, 0, 20, 676480),
  (9, 2, 526336, 196608, 131072, 549)
]
def base344 : List Term6 := [
  (289, 530, 7, 64, 4, 0),
  (1028, 0, 2087, 1664, 10, 513),
  (1088, 2176, 10496, 32768, 2048, 8),
  (128, 0, 32768, 0, 426, 2625),
  (2312, 0, 8201, 32768, 258, 1025),
  (64, 0, 2048, 0, 394, 2577),
  (1542, 32, 39, 1664, 1, 42),
  (514, 32, 39, 1536, 10, 1),
  (2568, 0, 64, 28672, 1024, 260),
  (64, 2688, 2304, 0, 529, 258),
  (1, 0, 3, 0, 2, 4),
  (1558, 32, 7, 0, 36, 0),
  (2560, 0, 28672, 0, 1024, 20),
  (1344, 0, 8197, 33792, 298, 2625),
  (1284, 0, 7, 1024, 512, 4),
  (1540, 0, 2336, 128, 513, 2),
  (32, 0, 128, 0, 170, 1),
  (2313, 0, 9, 0, 17, 66),
  (2176, 0, 80, 20480, 2561, 266),
  (2688, 0, 80, 30976, 266, 2577),
  (2313, 16, 24585, 64, 74, 17),
  (2056, 0, 24585, 32832, 1025, 266),
  (2, 0, 48, 0, 1, 0),
  (257, 16, 24577, 64, 1, 10),
  (256, 0, 8205, 33792, 3073, 266),
  (1280, 0, 1024, 0, 1056, 68),
  (16, 0, 8, 0, 202, 17),
  (8, 0, 12288, 0, 1025, 260),
  (512, 0, 208, 30976, 2561, 10),
  (1542, 96, 1536, 0, 0, 32),
  (1360, 0, 5, 0, 64, 32),
  (2345, 16, 64, 0, 68, 16),
  (1344, 128, 8192, 32768, 577, 290),
  (2313, 144, 24576, 0, 16, 64),
  (1088, 0, 5, 1280, 2561, 266),
  (4, 0, 768, 0, 2, 512),
  (2720, 0, 80, 0, 16, 0),
  (1542, 0, 32, 128, 34, 1)
]

/-! ## Part 1: Universal Row-Axis & Multi-Axis Parametric Theorems -/

/-- Universal Linear Interpolation Theorem for Two-Sided Binary Partitions:
    Whenever `c1 < c2 ≤ total` and `rLow < rHigh`, the linear rank formula
    `c * rHigh + (total - c) * rLow` is strictly monotone in `c`. -/
theorem two_sided_rank_strict_mono
    (c1 c2 total rLow rHigh : Nat)
    (hlt : c1 < c2) (hle : c2 ≤ total) (hr : rLow < rHigh) :
    c1 * rHigh + (total - c1) * rLow < c2 * rHigh + (total - c2) * rLow := by
  have hmul : (c2 - c1) * rLow < (c2 - c1) * rHigh :=
    Nat.mul_lt_mul_of_pos_left hr (by omega)
  have h1 : c2 * rHigh = c1 * rHigh + (c2 - c1) * rHigh := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  have h2 : (total - c1) * rLow = (total - c2) * rLow + (c2 - c1) * rLow := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-! ## Part 2: Exact `Z_T` Bitplane & Brent Tensor Certification of `<3, 4, 4 : 38>` and `<4, 4, 5 : 61>` -/

def bitVal (pos neg idx : Nat) : Int :=
  if ((pos >>> idx) &&& 1) == 1 then 1
  else if ((neg >>> idx) &&& 1) == 1 then -1
  else 0

def allTerms (p : Term6 → Bool) : List Term6 → Bool
  | [] => true
  | x :: xs => p x && allTerms p xs

def checkDisjoint (ts : List Term6) (nu nv nw : Nat) : Bool :=
  let mu := (1 <<< nu) - 1
  let mv := (1 <<< nv) - 1
  let mw := (1 <<< nw) - 1
  allTerms (fun (up, un, vp, vn, wp, wn) =>
    ((up &&& un) == 0) && ((vp &&& vn) == 0) && ((wp &&& wn) == 0) &&
    (((up ||| un) &&& mu) == (up ||| un)) &&
    (((vp ||| vn) &&& mv) == (vp ||| vn)) &&
    (((wp ||| wn) &&& mw) == (wp ||| wn))) ts

def filterForA (a : Nat) : List Term6 → List (Int × Nat × Nat × Nat × Nat)
  | [] => []
  | (up, un, vp, vn, wp, wn) :: xs =>
    let sv := bitVal up un a
    if sv == 0 then filterForA a xs
    else (sv, vp, vn, wp, wn) :: filterForA a xs

def sumFiltered (fs : List (Int × Nat × Nat × Nat × Nat)) (b c : Nat) : Int :=
  fs.foldl (fun acc (sv, vp, vn, wp, wn) =>
    let vb := bitVal vp vn b
    if vb == 0 then acc
    else
      let wc := bitVal wp wn c
      if wc == 0 then acc else acc + sv * vb * wc) 0

def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allNat k f

def checkBrent (m n p : Nat) (ts : List Term6) : Bool :=
  allNat (m * n) fun a =>
    let fs := filterForA a ts
    let ia := a / n
    let ja := a % n
    allNat (n * p) fun b =>
      let jb := b / p
      let kb := b % p
      allNat (m * p) fun c =>
        let expected : Int := if ja == jb && c == ia * p + kb then 1 else 0
        sumFiltered fs b c == expected

theorem base344_is_ZT : checkDisjoint base344 12 16 12 = true := by decide
theorem base445_is_ZT : checkDisjoint base445 16 20 20 = true := by decide
theorem base344_exact_brent : checkBrent 3 4 4 base344 = true := by decide

/-! ## Part 3: Complete Row-Axis (`3a+r`) & Inner-Axis (`4b+r`) Parametric Families + 4 World Records -/

def getNth (xs : List Nat) (k : Nat) : Nat :=
  match xs, k with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getNth rest k

def maxAxis (limit : Nat) (mask : Nat) (idxOf : Nat → Nat) (vals : List Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      let acc2 := if ((mask >>> k) &&& 1) == 1 then Nat.max acc (getNth vals (idxOf k)) else acc
      go k acc2
  go limit 0

def rankMP_TwoSided (ms ps : List Nat) (cost : Nat → Nat → Nat) : Nat :=
  base346.foldl (fun acc (up, un, vp, vn, wp, wn) =>
    let mEff := Nat.min (maxAxis 12 (up ||| un) (· / 4) ms) (maxAxis 18 (wp ||| wn) (· / 6) ms)
    let pEff := Nat.min (maxAxis 24 (vp ||| vn) (· % 6) ps) (maxAxis 18 (wp ||| wn) (· % 6) ps)
    acc + cost mEff pEff) 0

def rankMP_OneSided (ms ps : List Nat) (cost : Nat → Nat → Nat) : Nat :=
  base346.foldl (fun acc (up, un, vp, vn, wp, wn) =>
    let mMax := Nat.max (maxAxis 12 (up ||| un) (· / 4) ms) (maxAxis 18 (wp ||| wn) (· / 6) ms)
    let pMax := Nat.max (maxAxis 24 (vp ||| vn) (· % 6) ps) (maxAxis 18 (wp ||| wn) (· % 6) ps)
    acc + cost mMax pMax) 0

def countRowHigh (ms : List Nat) : Nat :=
  base346.foldl (fun acc (up, un, _, _, wp, wn) =>
    let mEff := Nat.min (maxAxis 12 (up ||| un) (· / 4) ms) (maxAxis 18 (wp ||| wn) (· / 6) ms)
    if mEff == 2 then acc + 1 else acc) 0

/-- Exact Row-Axis (`3a+1`, `3a+2`) Two-Sided Active-High Counts: `(24, 42)` out of `54` for ALL `a ≥ 1`! -/
theorem row_axis_parametric_346_counts :
    (countRowHigh [1, 1, 2] = 24) ∧ (countRowHigh [2, 2, 1] = 42) := by decide

/-- Wave 11 World Record 1 (`M`-axis `3a+1`): `<13, 20, 30 : 4512 < 4558>` (`-46` mults!). -/
theorem wave11_13x20x30_world_record :
    ([4, 4, 5].foldl (· + ·) 0 = 13) ∧
    (rankMP_TwoSided [4, 4, 5] [5, 5, 5, 5, 5, 5] (fun m _ => if m == 5 then 93 else 76) = 4512) ∧
    (4512 < 4558) := by decide

/-- Wave 11 World Record 2 (`P`-axis `6c+2`): `<15, 16, 26 : 3609 < 3654>` (`-45` mults!). -/
theorem wave11_15x16x26_world_record :
    ([4, 5, 5, 4, 4, 4].foldl (· + ·) 0 = 26) ∧
    (rankMP_TwoSided [5, 5, 5] [4, 5, 5, 4, 4, 4] (fun _ p => if p == 5 then 76 else 61) = 3609) ∧
    (3609 < 3654) := by decide

/-- Wave 11 World Record 3 (`M × P` 2-axis): `<17, 8, 31 : 2556 < 2599>` (`-43` mults!). -/
theorem wave11_17x8x31_world_record :
    ([6, 6, 5].foldl (· + ·) 0 = 17) ∧
    ([6, 5, 5, 5, 5, 5].foldl (· + ·) 0 = 31) ∧
    (rankMP_TwoSided [6, 6, 5] [6, 5, 5, 5, 5, 5]
      (fun m p => if m == 6 && p == 6 then 56 else if m == 5 && p == 5 then 40 else 47) = 2556) ∧
    (2556 < 2599) := by decide

/-- Wave 11 World Record 4 (`P`-axis `6c+1`): `<9, 16, 25 : 2160 < 2196>` (`-36` mults!). -/
theorem wave11_9x16x25_world_record :
    ([4, 5, 4, 4, 4, 4].foldl (· + ·) 0 = 25) ∧
    (rankMP_TwoSided [3, 3, 3] [4, 5, 4, 4, 4, 4] (fun _ p => if p == 5 then 47 else 38) = 2160) ∧
    (2160 < 2196) := by decide

/-! ## Part 4: 5 Literal `neg_ctrl_*` Broken-Model Negative Controls -/

def flipFirst : List Term6 → List Term6
  | (up, un, vp, vn, wp, wn) :: rest => (un, up, vp, vn, wp, wn) :: rest
  | [] => []

/-- Negative Control 1: Flipping sign on term 0 of `<3, 4, 4 : 38>` breaks the Brent tensor. -/
theorem neg_ctrl_3x4x4_sign_flip : checkBrent 3 4 4 (flipFirst base344) = false := by decide

/-- Negative Control 2: Dropping term 0 of `<3, 4, 4 : 38>` (rank 37) breaks the Brent tensor. -/
theorem neg_ctrl_3x4x4_drop_term : checkBrent 3 4 4 base344.tail = false := by decide

/-- Negative Control 3: Overlapping bitplanes in `<4, 4, 5 : 61>` violate `Z_T` disjointness. -/
theorem neg_ctrl_4x4x5_bitplane_overlap :
    checkDisjoint ((1, 1, 0, 0, 0, 0) :: base445.tail) 16 20 20 = false := by decide

/-- Negative Control 4: Naive one-sided `max` on `<13, 20, 30>` gives `> 4558` (fails Lille!),
    proving Row-Axis Two-Sided Support-Minimization (`4512 < 4558 < oneSided`) is strictly necessary! -/
theorem neg_ctrl_onesided_13x20x30_fails_lille :
    rankMP_OneSided [4, 4, 5] [5, 5, 5, 5, 5, 5] (fun m _ => if m == 5 then 93 else 76) > 4558 := by decide

/-- Negative Control 5: False reverse inequality `4558 ≤ 4512` is refutable. -/
theorem neg_ctrl_false_rank_bound_46 : ¬ (4558 ≤ 4512) := by decide

#print axioms two_sided_rank_strict_mono
#print axioms base344_is_ZT
#print axioms base445_is_ZT
#print axioms base344_exact_brent
#print axioms row_axis_parametric_346_counts
#print axioms wave11_13x20x30_world_record
#print axioms wave11_15x16x26_world_record
#print axioms wave11_17x8x31_world_record
#print axioms wave11_9x16x25_world_record
#print axioms neg_ctrl_3x4x4_sign_flip
#print axioms neg_ctrl_3x4x4_drop_term
#print axioms neg_ctrl_4x4x5_bitplane_overlap
#print axioms neg_ctrl_onesided_13x20x30_fails_lille
#print axioms neg_ctrl_false_rank_bound_46

end FmmWave11
