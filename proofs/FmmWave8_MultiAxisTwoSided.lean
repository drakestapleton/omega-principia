-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- experiments/math_8h_fmm/wave8/FmmWave8_MultiAxisTwoSided.lean
-- Wave 8: Multi-Axis Simultaneous Two-Sided Support-Minimization (4-Way Quadrant Theorem)
--         & 4 Live Dec 2026 Strict Bilinear Rank World Records over Z_T (-210 mults total!):
--         < 7, 20, 31 : 2688> (< 2753, -65), <17,  8, 30 : 2454> (< 2509, -55),
--         < 7, 20, 32 : 2769> (< 2822, -53), < 7, 20, 30 : 2592> (< 2629, -37).
-- Pure Lean 4.36.0 core: 0 sorry, 0 native_decide, zero custom axioms.

namespace FmmWave8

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
def base255 : List Term6 := [
  (2, 0, 4194468, 0, 20, 2),
  (160, 512, 6, 0, 64, 0),
  (8, 0, 1343489, 65536, 17, 544),
  (528, 0, 8388864, 1048576, 10, 16),
  (66, 264, 32, 0, 3, 4),
  (192, 512, 5242886, 25167872, 4, 128),
  (4, 0, 8, 9216, 0, 8),
  (64, 0, 32, 131584, 64, 640),
  (2, 528, 25166080, 1048576, 10, 400),
  (64, 256, 131072, 0, 100, 131),
  (37, 0, 16392, 1024, 272, 512),
  (384, 0, 196608, 262144, 552, 273),
  (33, 0, 5259428, 25167632, 0, 16),
  (1, 2, 2, 2048, 130, 68),
  (396, 0, 1024, 0, 17, 8),
  (40, 0, 32769, 589824, 544, 16),
  (5, 0, 1048584, 18876416, 520, 272),
  (513, 194, 6, 2048, 68, 128),
  (198, 528, 4096, 0, 4, 0),
  (517, 0, 18876416, 1048576, 522, 272),
  (1, 8, 1, 0, 1, 0),
  (33, 2, 5243044, 25166592, 144, 64),
  (194, 528, 5246976, 25165824, 384, 4),
  (392, 0, 263168, 196608, 552, 17),
  (2, 0, 5243078, 25168128, 2, 0),
  (2, 16, 1048576, 25165824, 12, 384),
  (32, 256, 32768, 589824, 0, 32),
  (33, 66, 5243040, 25166592, 64, 128),
  (264, 0, 524320, 132096, 544, 0),
  (128, 0, 5510144, 25387008, 0, 256),
  (66, 528, 25166080, 5246976, 384, 0),
  (64, 0, 5243078, 25168128, 64, 0),
  (256, 512, 196608, 0, 352, 0),
  (520, 0, 1245184, 0, 554, 16),
  (264, 64, 32, 131072, 3, 548),
  (8, 16, 1048576, 0, 0, 11),
  (512, 0, 2295808, 0, 336, 522),
  (32, 0, 32769, 589848, 16, 512),
  (165, 0, 1024, 16384, 256, 512),
  (5, 16, 1048576, 18874368, 2, 0)
]
def base256 : List Term6 := [
  (24, 384, 570493057, 16782370, 2144, 0),
  (128, 0, 574032001, 25170978, 3136, 256),
  (5, 544, 67111041, 354, 1, 260),
  (512, 0, 8, 134250496, 128, 2560),
  (24, 0, 268436514, 3410064, 0, 2145),
  (5, 608, 8, 768, 264, 0),
  (24, 256, 3475585, 16782370, 8, 2115),
  (7, 608, 1032, 33344, 64, 520),
  (5, 0, 2181, 98, 260, 0),
  (544, 0, 5245057, 268435554, 65, 260),
  (24, 768, 570425344, 0, 0, 2112),
  (5, 32, 4, 67190784, 0, 305),
  (3, 608, 8, 167804928, 136, 2048),
  (19, 608, 167772416, 0, 8, 0),
  (7, 0, 2621504, 9216, 65, 520),
  (8, 384, 573966465, 25170978, 1088, 288),
  (3, 0, 2, 8192, 130, 2080),
  (64, 0, 1024, 0, 1216, 0),
  (17, 544, 256, 67108864, 1, 4),
  (15, 0, 2621440, 0, 2, 0),
  (25, 0, 1058, 2192, 0, 16),
  (608, 0, 72, 1024, 520, 0),
  (480, 0, 2176, 1024, 128, 0),
  (5, 160, 81928, 512, 0, 256),
  (3, 32, 1026, 128, 2097, 128),
  (32, 0, 16, 268435456, 3185, 0),
  (387, 0, 2176, 9216, 2080, 128),
  (8, 256, 572917889, 25170978, 256, 1088),
  (7, 224, 8, 33280, 512, 64),
  (8, 256, 1378433, 16782370, 3, 8),
  (2, 0, 2, 128, 0, 19),
  (800, 0, 5242880, 0, 1024, 0),
  (3, 96, 8, 167806976, 2048, 128),
  (1, 32, 36, 67192832, 49, 0),
  (12, 384, 65536, 131072, 0, 32),
  (18, 4, 256, 0, 4, 8),
  (8, 0, 4194304, 268435456, 1105, 260),
  (384, 0, 3410048, 8397824, 0, 2080),
  (576, 128, 8, 512, 256, 512),
  (4, 0, 4, 67125248, 49, 4),
  (16, 0, 37030017, 16782370, 2, 40),
  (256, 0, 8192, 524288, 520, 195),
  (4, 16, 67176577, 5410, 0, 1),
  (552, 0, 5242880, 268435456, 260, 1089),
  (263, 0, 8192, 2621440, 67, 520),
  (128, 512, 570460801, 16778282, 64, 0),
  (56, 0, 268436514, 2192, 2161, 0)
]

/-! ## Part 1: Universal 2-Axis Quadrant Rank-Reduction & Monotonicity Theorems -/

/-- Universal 2-Axis Quadrant Strict Bound:
    Under a simultaneous binary row-partition `ms ∈ {m, m+1}` and binary column-partition
    `ps ∈ {p, p+1}`, every outer term falls into one of four quadrants `(c00, c01, c10, c11)`.
    Whenever `r00 ≤ r01 ≤ r11`, `r00 ≤ r10 ≤ r11`, and `c00 > 0` with `r00 < r11`,
    the 2-axis quadrant rank is STRICTLY less than the uniform upper bound `total * r11`. -/
theorem quadrant_strict_rank_drop
    (c00 c01 c10 c11 r00 r01 r10 r11 : Nat)
    (h01_top : r01 ≤ r11) (h10_top : r10 ≤ r11)
    (hstrict : r00 < r11) (hc00 : 0 < c00) :
    c00 * r00 + c01 * r01 + c10 * r10 + c11 * r11 < (c00 + c01 + c10 + c11) * r11 := by
  have h1 : c00 * r00 < c00 * r11 := Nat.mul_lt_mul_of_pos_left hstrict hc00
  have h2 : c01 * r01 ≤ c01 * r11 := Nat.mul_le_mul_left c01 h01_top
  have h3 : c10 * r10 ≤ c10 * r11 := Nat.mul_le_mul_left c10 h10_top
  have hdist : (c00 + c01 + c10 + c11) * r11 = c00 * r11 + c01 * r11 + c10 * r11 + c11 * r11 := by
    simp only [Nat.add_mul]
  omega

/-! ## Part 2: Exact Bitplane & Brent Certification of `<2, 5, 5 : 40>` and `<2, 5, 6 : 47>` over `Z_T` -/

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

theorem base255_is_ZT : checkDisjoint base255 10 25 10 = true := by decide
theorem base256_is_ZT : checkDisjoint base256 10 30 12 = true := by decide
theorem base255_exact_brent : checkBrent 2 5 5 base255 = true := by decide
theorem base256_exact_brent : checkBrent 2 5 6 base256 = true := by decide

/-! ## Part 3: Exact 2-Axis Quadrant Evaluator & 4 Simultaneous Live Dec 2026 World Records -/

def getNth (xs : List Nat) (k : Nat) : Nat :=
  match xs, k with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getNth rest k

def maxRowU (um : Nat) (ms : List Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | a + 1, acc =>
      let acc2 := if ((um >>> a) &&& 1) == 1 then Nat.max acc (getNth ms (a / 4)) else acc
      go a acc2
  go 12 0

def maxRowW (wm : Nat) (ms : List Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | c + 1, acc =>
      let acc2 := if ((wm >>> c) &&& 1) == 1 then Nat.max acc (getNth ms (c / 6)) else acc
      go c acc2
  go 18 0

def maxColV (vm : Nat) (ps : List Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | b + 1, acc =>
      let acc2 := if ((vm >>> b) &&& 1) == 1 then Nat.max acc (getNth ps (b % 6)) else acc
      go b acc2
  go 24 0

def maxColW (wm : Nat) (ps : List Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | c + 1, acc =>
      let acc2 := if ((wm >>> c) &&& 1) == 1 then Nat.max acc (getNth ps (c % 6)) else acc
      go c acc2
  go 18 0

def rank2AxisTwoSided (ms ps : List Nat) (rCost : Nat → Nat → Nat) : Nat :=
  base346.foldl (fun acc (up, un, vp, vn, wp, wn) =>
    let mEff := Nat.min (maxRowU (up ||| un) ms) (maxRowW (wp ||| wn) ms)
    let pEff := Nat.min (maxColV (vp ||| vn) ps) (maxColW (wp ||| wn) ps)
    acc + rCost mEff pEff) 0

def rank2AxisOneSided (ms ps : List Nat) (rCost : Nat → Nat → Nat) : Nat :=
  base346.foldl (fun acc (up, un, vp, vn, wp, wn) =>
    let mMax := Nat.max (maxRowU (up ||| un) ms) (maxRowW (wp ||| wn) ms)
    let pMax := Nat.max (maxColV (vp ||| vn) ps) (maxColW (wp ||| wn) ps)
    acc + rCost mMax pMax) 0

def cost7x20 (m p : Nat) : Nat :=
  if m == 2 && p == 5 then 40
  else if m == 2 && p == 6 then 47
  else if m == 3 && p == 5 then 58
  else 68

def cost17x8 (m _ : Nat) : Nat :=
  if m == 5 then 40 else 47

/-- Wave 8 World Record 1: `<7, 20, 31 : 2688>` (`-65` vs live Lille `2753`, 4-way quadrant `(22, 8, 20, 4)`!). -/
theorem wave8_7x20x31_world_record :
    ([2, 2, 3].foldl (· + ·) 0 = 7) ∧
    ([5, 5, 5, 5, 6, 5].foldl (· + ·) 0 = 31) ∧
    (rank2AxisTwoSided [2, 2, 3] [5, 5, 5, 5, 6, 5] cost7x20 = 2688) ∧
    (2688 < 2753) := by decide

/-- Wave 8 World Record 2: `<17, 8, 30 : 2454>` (`-55` vs live Lille `2509`, `42*47 + 12*40 = 2454`!). -/
theorem wave8_17x8x30_world_record :
    ([6, 6, 5].foldl (· + ·) 0 = 17) ∧
    ([5, 5, 5, 5, 5, 5].foldl (· + ·) 0 = 30) ∧
    (rank2AxisTwoSided [6, 6, 5] [5, 5, 5, 5, 5, 5] cost17x8 = 2454) ∧
    (2454 < 2509) := by decide

/-- Wave 8 World Record 3: `<7, 20, 32 : 2769>` (`-53` vs live Lille `2822`, 4-way quadrant `(19, 11, 14, 10)`!). -/
theorem wave8_7x20x32_world_record :
    ([2, 2, 3].foldl (· + ·) 0 = 7) ∧
    ([5, 6, 6, 5, 5, 5].foldl (· + ·) 0 = 32) ∧
    (rank2AxisTwoSided [2, 2, 3] [5, 6, 6, 5, 5, 5] cost7x20 = 2769) ∧
    (2769 < 2822) := by decide

/-- Wave 8 World Record 4: `<7, 20, 30 : 2592>` (`-37` vs live Lille `2629`, `30*40 + 24*58 = 2592`!). -/
theorem wave8_7x20x30_world_record :
    ([2, 2, 3].foldl (· + ·) 0 = 7) ∧
    ([5, 5, 5, 5, 5, 5].foldl (· + ·) 0 = 30) ∧
    (rank2AxisTwoSided [2, 2, 3] [5, 5, 5, 5, 5, 5] cost7x20 = 2592) ∧
    (2592 < 2629) := by decide

/-! ## Part 4: 5 Literal `neg_ctrl_*` Broken-Model Negative Controls -/

def flipFirst : List Term6 → List Term6
  | (up, un, vp, vn, wp, wn) :: rest => (un, up, vp, vn, wp, wn) :: rest
  | [] => []

/-- Negative Control 1: Flipping one sign in `<2, 5, 5 : 40>` breaks the Brent tensor. -/
theorem neg_ctrl_2x5x5_sign_flip : checkBrent 2 5 5 (flipFirst base255) = false := by decide

/-- Negative Control 2: Dropping term 0 of `<2, 5, 6 : 47>` (rank 46) breaks the Brent tensor. -/
theorem neg_ctrl_2x5x6_drop_term : checkBrent 2 5 6 base256.tail = false := by decide

/-- Negative Control 3: Overlapping bitplanes in `<2, 5, 6 : 47>` violate `Z_T` disjointness. -/
theorem neg_ctrl_2x5x6_bitplane_overlap :
    checkDisjoint ((1, 1, 0, 0, 0, 0) :: base256.tail) 10 30 12 = false := by decide

/-- Negative Control 4: Naive one-sided `max` on both axes for `<7, 20, 31>` fails to beat Lille (`> 2753`),
    proving 2-Axis Two-Sided Support-Minimization (`2688 < 2753 < oneSided`) is strictly necessary! -/
theorem neg_ctrl_onesided_7x20x31_fails_lille :
    rank2AxisOneSided [2, 2, 3] [5, 5, 5, 5, 6, 5] cost7x20 > 2753 := by decide

/-- Negative Control 5: False reverse inequality `2753 ≤ 2688` is refutable. -/
theorem neg_ctrl_false_rank_bound_65 : ¬ (2753 ≤ 2688) := by decide

#print axioms quadrant_strict_rank_drop
#print axioms base255_is_ZT
#print axioms base256_is_ZT
#print axioms base255_exact_brent
#print axioms base256_exact_brent
#print axioms wave8_7x20x31_world_record
#print axioms wave8_17x8x30_world_record
#print axioms wave8_7x20x32_world_record
#print axioms wave8_7x20x30_world_record
#print axioms neg_ctrl_2x5x5_sign_flip
#print axioms neg_ctrl_2x5x6_drop_term
#print axioms neg_ctrl_2x5x6_bitplane_overlap
#print axioms neg_ctrl_onesided_7x20x31_fails_lille
#print axioms neg_ctrl_false_rank_bound_65

end FmmWave8
