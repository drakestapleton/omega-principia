-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/CoveringDesignC20_5_3Law.lean
-- Paper #339: Standalone Lean 4.36.0 machine-checked proof of C(20,5,3) <= 132
-- via an explicit 33-base-block Z_4-symmetric covering design (five 4-cycles,
-- zero fixed points) covering all 1,140 trios of Fin 20 with 0 missing trios.
-- Zero sorry, zero native_decide, standard core axioms only.

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace CoveringDesignC20_5_3Law

def rotZ4 (v : Nat) : Nat :=
  (v / 4) * 4 + (v + 1) % 4

def rotZ4Pow : Nat → Nat → Nat
  | 0, v => v
  | s + 1, v => rotZ4Pow s (rotZ4 v)

def maskOf5 (b : Nat × Nat × Nat × Nat × Nat) : Nat :=
  let (a, b1, c, d, e) := b
  (1 <<< a) ||| (1 <<< b1) ||| (1 <<< c) ||| (1 <<< d) ||| (1 <<< e)

def rotBlock (s : Nat) (b : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (a, b1, c, d, e) := b
  (rotZ4Pow s a, rotZ4Pow s b1, rotZ4Pow s c, rotZ4Pow s d, rotZ4Pow s e)

def baseBlocks33 : List (Nat × Nat × Nat × Nat × Nat) := [
  (6, 12, 13, 14, 17),
  (1, 5, 6, 10, 17),
  (0, 3, 5, 10, 12),
  (0, 6, 10, 16, 19),
  (3, 5, 8, 14, 15),
  (2, 7, 10, 15, 19),
  (8, 14, 16, 17, 19),
  (1, 3, 15, 16, 19),
  (2, 3, 12, 13, 19),
  (6, 8, 15, 18, 19),
  (1, 9, 10, 14, 15),
  (2, 8, 9, 11, 19),
  (5, 7, 10, 14, 16),
  (1, 2, 6, 17, 19),
  (3, 4, 5, 7, 13),
  (2, 5, 7, 9, 17),
  (0, 6, 7, 17, 18),
  (2, 3, 10, 14, 17),
  (7, 8, 10, 15, 17),
  (1, 3, 6, 10, 12),
  (0, 8, 9, 13, 18),
  (1, 6, 8, 9, 17),
  (3, 7, 12, 15, 17),
  (3, 6, 10, 13, 15),
  (4, 10, 14, 16, 18),
  (1, 10, 12, 14, 16),
  (7, 8, 9, 11, 15),
  (5, 6, 11, 12, 19),
  (1, 11, 14, 15, 19),
  (0, 2, 3, 6, 8),
  (0, 7, 8, 10, 15),
  (3, 6, 7, 14, 19),
  (0, 4, 5, 8, 11)
]

def schedule132 : List Nat :=
  baseBlocks33.flatMap fun b =>
    [ maskOf5 (rotBlock 0 b),
      maskOf5 (rotBlock 1 b),
      maskOf5 (rotBlock 2 b),
      maskOf5 (rotBlock 3 b) ]

/-- O(1) kernel-reducible bitmask table, proved equal to schedule132 below. -/
def schedMask : Nat → Nat
  | 0 => 159808
  | 1 => 319616
  | 2 => 577552
  | 3 => 110624
  | 4 => 132194
  | 5 => 264388
  | 6 => 524696
  | 7 => 66097
  | 8 => 5161
  | 9 => 10307
  | 10 => 16774
  | 11 => 33308
  | 12 => 590913
  | 13 => 198786
  | 14 => 393492
  | 15 => 786984
  | 16 => 49448
  | 17 => 37441
  | 18 => 13442
  | 19 => 26644
  | 20 => 558212
  | 21 => 71704
  | 22 => 139553
  | 23 => 279106
  | 24 => 737536
  | 25 => 492032
  | 26 => 922624
  | 27 => 862208
  | 28 => 622602
  | 29 => 200709
  | 30 => 401418
  | 31 => 802821
  | 32 => 536588
  | 33 => 90121
  | 34 => 180227
  | 35 => 299014
  | 36 => 819520
  | 37 => 594560
  | 38 => 205840
  | 39 => 411680
  | 40 => 50690
  | 41 => 39940
  | 42 => 14600
  | 43 => 25345
  | 44 => 527108
  | 45 => 67336
  | 46 => 134657
  | 47 => 265474
  | 48 => 83104
  | 49 => 165968
  | 50 => 266656
  | 51 => 533072
  | 52 => 655430
  | 53 => 327820
  | 54 => 655385
  | 55 => 327715
  | 56 => 8376
  | 57 => 16497
  | 58 => 32994
  | 59 => 4308
  | 60 => 131748
  | 61 => 263256
  | 62 => 526497
  | 63 => 65874
  | 64 => 393409
  | 65 => 786578
  | 66 => 589876
  | 67 => 196712
  | 68 => 148492
  | 69 => 296969
  | 70 => 528643
  | 71 => 74246
  | 72 => 165248
  | 73 => 268816
  | 74 => 533792
  | 75 => 84544
  | 76 => 5194
  | 77 => 10373
  | 78 => 16666
  | 79 => 33317
  | 80 => 271105
  | 81 => 542210
  | 82 => 101380
  | 83 => 137480
  | 84 => 131906
  | 85 => 263812
  | 86 => 527384
  | 87 => 67873
  | 88 => 168072
  | 89 => 274449
  | 90 => 548898
  | 91 => 114756
  | 92 => 42056
  | 93 => 22657
  | 94 => 41234
  | 95 => 21028
  | 96 => 345104
  | 97 => 690208
  | 98 => 332096
  | 99 => 664192
  | 100 => 87042
  | 101 => 174084
  | 102 => 282888
  | 103 => 565761
  | 104 => 35712
  | 105 => 5904
  | 106 => 11808
  | 107 => 19776
  | 108 => 530528
  | 109 => 74176
  | 110 => 148112
  | 111 => 295984
  | 112 => 575490
  | 113 => 102660
  | 114 => 143880
  | 115 => 287745
  | 116 => 333
  | 117 => 651
  | 118 => 1047
  | 119 => 2094
  | 120 => 34177
  | 121 => 6674
  | 122 => 9508
  | 123 => 19016
  | 124 => 540872
  | 125 => 98449
  | 126 => 135218
  | 127 => 270436
  | 128 => 2353
  | 129 => 866
  | 130 => 1732
  | 131 => 3224
  | _ => 0

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (m &&& 1) + popcountAux k (m >>> 1)

def popcount20 (m : Nat) : Nat :=
  popcountAux 20 m

def validBlockMask (m : Nat) : Bool :=
  (m < 1048576) && (popcount20 m == 5)

def coversTrio (m a b c : Nat) : Bool :=
  ((m >>> a) &&& 1 == 1) && ((m >>> b) &&& 1 == 1) && ((m >>> c) &&& 1 == 1)

def allTrios : List (Nat × Nat × Nat) :=
  (List.range 20).flatMap fun a =>
    (List.range 20).flatMap fun b =>
      if a < b then
        (List.range 20).filterMap fun c =>
          if b < c then some (a, b, c) else none
      else []

def trioWitnesses : List Nat := [
  118, 117, 118, 55, 9, 117, 70, 117, 118, 9, 70, 9, 34, 34, 55, 34, 55, 70, 116, 118,
  79, 116, 77, 116, 79, 118, 77, 29, 77, 31, 79, 29, 29, 31, 31, 54, 8, 116, 117, 116,
  117, 8, 69, 8, 33, 33, 69, 33, 54, 69, 54, 7, 57, 125, 128, 7, 118, 128, 89, 89,
  57, 125, 7, 54, 89, 54, 57, 62, 22, 7, 8, 62, 8, 22, 57, 79, 7, 22, 55, 62,
  64, 116, 17, 12, 9, 17, 9, 57, 17, 12, 64, 64, 12, 120, 117, 120, 62, 93, 77, 93,
  120, 125, 64, 64, 62, 43, 120, 87, 70, 22, 43, 120, 87, 22, 80, 70, 46, 46, 17, 43,
  43, 17, 7, 46, 80, 103, 46, 8, 115, 115, 120, 12, 46, 115, 12, 93, 9, 93, 69, 87,
  46, 69, 62, 89, 93, 17, 29, 29, 89, 70, 33, 103, 33, 22, 80, 103, 34, 33, 34, 31,
  31, 125, 34, 69, 103, 29, 55, 12, 64, 54, 31, 119, 118, 119, 52, 10, 10, 71, 118, 119,
  35, 71, 10, 35, 71, 52, 35, 52, 78, 119, 76, 117, 78, 117, 76, 119, 76, 30, 78, 28,
  28, 30, 30, 28, 126, 63, 65, 63, 121, 118, 121, 121, 94, 78, 94, 63, 126, 65, 65, 4,
  58, 129, 129, 4, 119, 126, 90, 90, 58, 55, 4, 55, 90, 58, 63, 23, 4, 9, 76, 9,
  23, 58, 63, 4, 23, 52, 10, 117, 18, 13, 18, 18, 10, 58, 13, 13, 65, 65, 84, 47,
  47, 70, 94, 10, 94, 63, 84, 47, 70, 40, 121, 121, 71, 23, 40, 71, 84, 23, 81, 47,
  18, 18, 40, 40, 100, 4, 47, 81, 121, 9, 112, 112, 13, 13, 47, 112, 18, 100, 35, 100,
  126, 35, 70, 90, 94, 71, 30, 30, 90, 34, 100, 34, 23, 81, 28, 34, 35, 28, 13, 55,
  28, 30, 52, 65, 11, 119, 116, 53, 116, 11, 68, 119, 32, 32, 68, 11, 53, 68, 53, 32,
  66, 59, 59, 14, 11, 118, 19, 59, 19, 19, 11, 66, 14, 14, 66, 127, 60, 122, 60, 122,
  119, 95, 122, 95, 79, 66, 60, 127, 66, 5, 116, 130, 130, 5, 59, 127, 91, 91, 91, 52,
  5, 52, 10, 60, 20, 5, 59, 77, 10, 20, 53, 60, 5, 20, 44, 122, 44, 113, 122, 10,
  113, 113, 14, 14, 44, 85, 44, 95, 71, 95, 11, 71, 60, 85, 44, 41, 41, 122, 68, 20,
  82, 68, 85, 20, 41, 19, 19, 41, 82, 101, 5, 44, 32, 95, 35, 29, 29, 35, 32, 19,
  101, 71, 101, 127, 32, 91, 91, 68, 31, 31, 82, 101, 35, 20, 29, 53, 66, 14, 52, 31,
  56, 61, 6, 6, 11, 61, 21, 21, 56, 78, 11, 21, 54, 61, 6, 67, 56, 16, 15, 8,
  119, 8, 56, 16, 16, 67, 67, 15, 15, 124, 116, 123, 61, 123, 76, 92, 123, 92, 67, 67,
  61, 124, 6, 117, 131, 131, 88, 56, 124, 88, 53, 88, 53, 6, 45, 45, 42, 42, 42, 16,
  16, 45, 83, 102, 6, 45, 123, 114, 114, 123, 11, 45, 114, 15, 15, 86, 8, 92, 68, 92,
  45, 68, 61, 86, 21, 42, 123, 69, 21, 83, 69, 86, 32, 102, 88, 21, 83, 102, 32, 33,
  92, 33, 30, 30, 32, 16, 33, 68, 102, 124, 28, 88, 69, 28, 67, 53, 28, 30, 54, 15,
  57, 56, 128, 7, 111, 128, 126, 56, 57, 111, 7, 126, 111, 66, 59, 63, 51, 61, 49, 59,
  51, 57, 49, 63, 49, 61, 51, 6, 110, 131, 131, 59, 56, 110, 125, 125, 110, 65, 6, 105,
  105, 128, 105, 94, 78, 94, 63, 14, 14, 6, 105, 73, 73, 51, 110, 11, 7, 110, 73, 51,
  86, 105, 38, 96, 111, 38, 38, 61, 86, 21, 19, 19, 49, 21, 49, 73, 86, 89, 2, 2,
  21, 126, 73, 2, 19, 94, 38, 38, 89, 51, 2, 96, 110, 96, 2, 125, 49, 111, 2, 38,
  96, 66, 14, 54, 65, 58, 129, 129, 4, 108, 108, 127, 57, 58, 67, 4, 127, 108, 50, 60,
  48, 62, 50, 56, 48, 58, 48, 60, 50, 62, 129, 74, 87, 50, 22, 16, 16, 87, 22, 50,
  74, 106, 106, 95, 106, 95, 79, 7, 60, 15, 15, 106, 8, 74, 48, 111, 48, 4, 111, 74,
  108, 106, 39, 97, 87, 39, 39, 62, 3, 95, 3, 3, 126, 50, 108, 90, 3, 3, 22, 127,
  74, 16, 48, 39, 39, 90, 3, 97, 111, 97, 67, 55, 66, 39, 97, 15, 109, 130, 130, 5,
  59, 109, 124, 58, 109, 64, 5, 124, 84, 107, 107, 98, 109, 107, 36, 63, 84, 36, 36, 130,
  75, 17, 51, 23, 17, 75, 84, 23, 51, 107, 76, 92, 107, 92, 12, 4, 61, 12, 108, 9,
  75, 49, 75, 49, 5, 108, 0, 0, 17, 98, 0, 98, 108, 0, 92, 109, 0, 127, 51, 91,
  75, 0, 23, 124, 91, 49, 36, 36, 67, 98, 12, 64, 52, 36, 104, 72, 104, 50, 109, 10,
  72, 109, 72, 50, 6, 85, 104, 37, 99, 110, 104, 37, 60, 85, 37, 131, 18, 18, 48, 20,
  48, 72, 85, 20, 93, 77, 93, 104, 13, 13, 5, 62, 18, 93, 88, 37, 88, 50, 37, 1,
  1, 109, 99, 1, 99, 1, 48, 110, 1, 124, 125, 72, 1, 20, 13, 53, 37, 64, 99, 65,
  45, 44, 105, 43, 43, 104, 45, 84, 80, 44, 47, 105, 74, 107, 72, 45, 72, 47, 74, 42,
  42, 107, 104, 87, 83, 47, 44, 42, 102, 113, 98, 83, 50, 70, 43, 94, 109, 22, 80, 74,
  16, 24, 24, 102, 24, 113, 72, 36, 36, 24, 98, 24, 14, 24, 36, 46, 105, 106, 40, 40,
  45, 46, 85, 81, 73, 106, 75, 104, 75, 46, 73, 44, 114, 95, 17, 37, 114, 73, 37, 43,
  103, 71, 99, 80, 51, 40, 75, 110, 23, 81, 25, 25, 25, 103, 25, 25, 37, 25, 99, 15,
  41, 106, 107, 41, 82, 46, 47, 86, 18, 100, 41, 100, 26, 26, 26, 115, 92, 38, 38, 115,
  74, 40, 48, 68, 96, 81, 82, 72, 111, 20, 38, 96, 12, 26, 26, 26, 42, 93, 41, 21,
  83, 73, 108, 19, 101, 27, 101, 27, 27, 112, 75, 39, 39, 112, 82, 49, 69, 97, 13, 27,
  27, 39, 97, 27, 0, 3, 3, 0, 89, 32, 2, 100, 0, 102, 2, 3, 88, 35, 2, 29,
  98, 37, 26, 26, 26, 1, 33, 0, 1, 90, 3, 101, 1, 103, 38, 27, 27, 30, 99, 27,
  91, 34, 1, 2, 24, 96, 24, 39, 24, 31, 25, 25, 28, 25, 97, 36, 25, 24, 27, 26
]

def checkPairs : List (Nat × Nat × Nat) → List Nat → Bool
  | [], [] => true
  | (a, b, c) :: ts, i :: ws =>
      (i < 132) && coversTrio (schedMask i) a b c && checkPairs ts ws
  | _, _ => false

def allDistinctAux : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctAux xs

def countCover (sched : List Nat) (a b c : Nat) : Nat :=
  sched.foldl (fun acc m => if coversTrio m a b c then acc + 1 else acc) 0

def dropIdx : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropIdx k xs

def schedule131Drop112 : List Nat := dropIdx 112 ((List.range 132).map schedMask)

-- ===== Group Action & Structural Theorems =====

theorem z4_orbit_closed : ∀ v : Fin 20, rotZ4 v.val < 20 := by
  decide

theorem z4_order_four : ∀ v : Fin 20, rotZ4Pow 4 v.val = v.val := by
  decide

theorem z4_zero_fixed_points : ∀ v : Fin 20, rotZ4 v.val ≠ v.val := by
  decide

theorem base_blocks_count_33 : baseBlocks33.length = 33 := by
  decide

theorem schedule_len_132 : schedule132.length = 132 := by
  decide

theorem schedMask_eq_schedule132 : (List.range 132).map schedMask = schedule132 := by
  decide

theorem schedule_all_valid_5_distinct : ((List.range 132).map schedMask).all validBlockMask = true := by
  decide

theorem schedule_all_132_distinct : allDistinctAux ((List.range 132).map schedMask) = true := by
  decide

theorem trio_count_1140 : allTrios.length = 1140 := by
  decide

theorem witness_count_1140 : trioWitnesses.length = 1140 := by
  decide

-- ===== Main Covering Theorem: C(20,5,3) <= 132 =====

theorem all_1140_trios_witnessed : checkPairs allTrios trioWitnesses = true := by
  decide

theorem checkPairs_sound :
    ∀ (ts : List (Nat × Nat × Nat)) (ws : List Nat),
      checkPairs ts ws = true →
      ∀ t ∈ ts, ∃ i < 132, coversTrio (schedMask i) t.1 t.2.1 t.2.2 = true := by
  intro ts ws h
  induction ts generalizing ws with
  | nil =>
      intro t ht
      cases ht
  | cons hd tl ih =>
      cases ws with
      | nil => cases h
      | cons w ws' =>
          simp only [checkPairs, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨hw, hcov⟩, hrest⟩
          intro t ht
          cases ht with
          | head => exact ⟨w, hw, hcov⟩
          | tail _ hmem => exact ih ws' hrest t hmem

theorem mem_allTrios_of_lt (a b c : Fin 20) (hab : a.val < b.val) (hbc : b.val < c.val) :
    (a.val, b.val, c.val) ∈ allTrios := by
  have ha : a.val ∈ List.range 20 := List.mem_range.mpr a.isLt
  have hb : b.val ∈ List.range 20 := List.mem_range.mpr b.isLt
  have hc : c.val ∈ List.range 20 := List.mem_range.mpr c.isLt
  simp only [allTrios, List.mem_flatMap]
  refine ⟨a.val, ha, b.val, hb, ?_⟩
  simp only [hab, ↓reduceIte]
  exact List.mem_filterMap.mpr ⟨c.val, hc, by simp [hbc]⟩

theorem schedule_covers_all_1140_trios :
    ∀ a b c : Fin 20, a.val < b.val → b.val < c.val →
      ∃ i < 132, coversTrio (schedMask i) a.val b.val c.val = true := by
  intro a b c hab hbc
  exact checkPairs_sound allTrios trioWitnesses all_1140_trios_witnessed
    (a.val, b.val, c.val) (mem_allTrios_of_lt a b c hab hbc)

theorem schedule_improves_ljcr_133 : schedule132.length < 133 := by
  decide

theorem block112_five_unique_trios :
    countCover ((List.range 132).map schedMask) 1 11 14 = 1 ∧
    countCover ((List.range 132).map schedMask) 1 11 15 = 1 ∧
    countCover ((List.range 132).map schedMask) 1 11 19 = 1 ∧
    countCover ((List.range 132).map schedMask) 11 14 15 = 1 ∧
    countCover ((List.range 132).map schedMask) 11 14 19 = 1 := by
  decide

theorem lower_bounds_gap :
    116 ≤ 124 ∧ 124 < schedule132.length ∧ schedule132.length < 133 ∧
    schedule132.length * 10 - allTrios.length = 180 := by
  decide

-- ===== Broken-Model Negative Controls (5 independent falsifiers) =====

theorem neg_ctrl_drop_block112_uncovers_trio :
    countCover schedule131Drop112 1 11 14 = 0 := by
  decide

theorem neg_ctrl_drop_block112_missing5 :
    schedule131Drop112.length = 131 ∧
    countCover schedule131Drop112 1 11 14 = 0 ∧
    countCover schedule131Drop112 1 11 15 = 0 ∧
    countCover schedule131Drop112 1 11 19 = 0 ∧
    countCover schedule131Drop112 11 14 15 = 0 ∧
    countCover schedule131Drop112 11 14 19 = 0 := by
  decide

theorem neg_ctrl_duplicate_person_invalid :
    validBlockMask (maskOf5 (0, 1, 2, 3, 3)) = false := by
  decide

theorem neg_ctrl_out_of_range_invalid :
    validBlockMask (maskOf5 (0, 1, 2, 3, 20)) = false := by
  decide

theorem neg_ctrl_four_person_invalid :
    validBlockMask ((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 3)) = false := by
  decide

end CoveringDesignC20_5_3Law

#print axioms CoveringDesignC20_5_3Law.schedule_covers_all_1140_trios
#print axioms CoveringDesignC20_5_3Law.schedMask_eq_schedule132
#print axioms CoveringDesignC20_5_3Law.schedule_all_valid_5_distinct
#print axioms CoveringDesignC20_5_3Law.schedule_all_132_distinct
#print axioms CoveringDesignC20_5_3Law.block112_five_unique_trios
#print axioms CoveringDesignC20_5_3Law.neg_ctrl_drop_block112_uncovers_trio
#print axioms CoveringDesignC20_5_3Law.neg_ctrl_drop_block112_missing5
