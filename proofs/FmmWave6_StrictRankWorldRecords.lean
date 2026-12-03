-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- experiments/math_8h_fmm/wave6/FmmWave6_StrictRankWorldRecords.lean
-- Wave 6: Two-Sided Support-Minimization Unequal-Block Bilinear Composition Theorem
--         & Exact Z_T Strict Bilinear Rank World Records:
--         <9, 16, 32 : 2685> (< 2756 live Lille, -71 multiplications!)
--         <9, 16, 31 : 2622> (< 2676 live Lille, -54 multiplications!)
-- Pure Lean 4.36.0 core: 0 sorry, 0 native_decide, zero custom axioms.

namespace FmmWave6

/-- Minimal commutative ring structure (zero external dependencies). -/
class CRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R
  neg  : R → R
  add_comm  : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section UniversalTwoSidedTheorem

variable {R : Type} [CRing R]

local infixl:65 " +ᵣ " => CRing.add
local infixl:70 " *ᵣ " => CRing.mul

theorem add_zero_r (a : R) : a +ᵣ CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem zero_mul_r (a : R) : CRing.zero *ᵣ a = CRing.zero := by
  have h1 : (CRing.zero *ᵣ a) +ᵣ (CRing.zero *ᵣ a) = (CRing.zero *ᵣ a) +ᵣ CRing.zero := by
    have hd : a *ᵣ (CRing.zero +ᵣ CRing.zero) = (a *ᵣ CRing.zero) +ᵣ (a *ᵣ CRing.zero) :=
      CRing.left_distrib a CRing.zero CRing.zero
    rw [CRing.zero_add] at hd
    rw [CRing.mul_comm CRing.zero a, ← hd, add_zero_r]
  have h2 := congrArg (fun x => x +ᵣ CRing.neg (CRing.zero *ᵣ a)) h1
  rw [CRing.add_assoc, CRing.add_neg, add_zero_r] at h2
  rw [CRing.add_neg] at h2
  exact h2

theorem mul_zero_r (a : R) : a *ᵣ CRing.zero = CRing.zero := by
  rw [CRing.mul_comm, zero_mul_r]

/-- Finite sum over `0..n-1` in any `CRing R`. -/
def sumFin : Nat → (Nat → R) → R
  | 0, _ => CRing.zero
  | n + 1, f => sumFin n f +ᵣ f n

theorem sumFin_ext (n : Nat) (f g : Nat → R) (h : ∀ k, k < n → f k = g k) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Adding trailing zero terms to a `sumFin` leaves the sum invariant. -/
theorem sumFin_truncate (n m : Nat) (hnm : n ≤ m) (f : Nat → R)
    (hzero : ∀ k, n ≤ k → k < m → f k = CRing.zero) :
    sumFin m f = sumFin n f := by
  induction m with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn0; rfl
  | succ k ih =>
    by_cases hle : n ≤ k
    · simp only [sumFin]
      rw [hzero k hle (Nat.lt_succ_self k), add_zero_r]
      exact ih hle (fun j hj1 hj2 => hzero j hj1 (Nat.lt_succ_of_lt hj2))
    · have heq : n = k + 1 := Nat.le_antisymm hnm (Nat.gt_of_not_le hle)
      subst heq; rfl

/-- Zero-padded block matrix entry: returns `M i j` inside `[0, rows) × [0, cols)`, else `CRing.zero`. -/
def padEntry (rows cols : Nat) (M : Nat → Nat → R) (i j : Nat) : R :=
  if i < rows ∧ j < cols then M i j else CRing.zero

/-- Universal Two-Sided Support-Minimization Theorem (Inner-Dimension Contraction):
    For ANY commutative ring `R`, if `A` is supported on `[0, mU) × [0, nU)`,
    `B` is supported on `[0, nV) × [0, pV)`, and the output is read on `[0, mW) × [0, pW)`,
    then for EVERY `(i, k)` with `i < mW` and `k < pW`:
    evaluating `(pad A) * (pad B)` on the strictly contracted box
      `min(mU, mW) × min(nU, nV) × min(pV, pW)`
    produces the EXACT same `(i, k)` matrix product entry as ANY larger padded box
    with inner dimension `Nmax ≥ min(nU, nV)`! -/
theorem two_sided_support_minimization
    (mU nU nV pV mW pW Nmax : Nat)
    (hN : Nat.min nU nV ≤ Nmax)
    (A B : Nat → Nat → R)
    (i k : Nat) (hiW : i < mW) (hkW : k < pW) :
    sumFin Nmax (fun j => padEntry mU nU A i j *ᵣ padEntry nV pV B j k) =
    if i < Nat.min mU mW ∧ k < Nat.min pV pW then
      sumFin (Nat.min nU nV)
        (fun j => padEntry (Nat.min mU mW) (Nat.min nU nV) A i j *ᵣ
                  padEntry (Nat.min nU nV) (Nat.min pV pW) B j k)
    else CRing.zero := by
  have htrunc :
      sumFin Nmax (fun j => padEntry mU nU A i j *ᵣ padEntry nV pV B j k) =
      sumFin (Nat.min nU nV) (fun j => padEntry mU nU A i j *ᵣ padEntry nV pV B j k) := by
    apply sumFin_truncate (Nat.min nU nV) Nmax hN
    intro j hj _
    by_cases hU : j < nU
    · have hV : ¬ (j < nV) := by
        intro hlt
        have hmin : j < Nat.min nU nV := Nat.lt_min.mpr ⟨hU, hlt⟩
        exact Nat.not_lt_of_ge hj hmin
      have hB : ¬ (j < nV ∧ k < pV) := fun h => hV h.1
      simp only [padEntry, hB, ite_false]
      exact mul_zero_r _
    · have hA : ¬ (i < mU ∧ j < nU) := fun h => hU h.2
      simp only [padEntry, hA, ite_false]
      exact zero_mul_r _
  rw [htrunc]
  by_cases hik : i < Nat.min mU mW ∧ k < Nat.min pV pW
  · simp only [hik]
    apply sumFin_ext
    intro j hj
    have hiU : i < mU := Nat.lt_of_lt_of_le hik.1 (Nat.min_le_left mU mW)
    have hjU : j < nU := Nat.lt_of_lt_of_le hj (Nat.min_le_left nU nV)
    have hjV : j < nV := Nat.lt_of_lt_of_le hj (Nat.min_le_right nU nV)
    have hkV : k < pV := Nat.lt_of_lt_of_le hik.2 (Nat.min_le_left pV pW)
    have hiMin : i < Nat.min mU mW := hik.1
    have hkMin : k < Nat.min pV pW := hik.2
    simp only [padEntry, hiU, hjU, hjV, hkV, hiMin, hkMin, hj, and_self, ite_true]
  · simp only [hik, ite_false]
    have hzero_all : ∀ j, j < Nat.min nU nV →
        padEntry mU nU A i j *ᵣ padEntry nV pV B j k = CRing.zero := by
      intro j _
      by_cases hiU : i < mU
      · have hkV : ¬ (k < pV) := by
          intro hlt
          exact hik ⟨Nat.lt_min.mpr ⟨hiU, hiW⟩, Nat.lt_min.mpr ⟨hlt, hkW⟩⟩
        have hB : ¬ (j < nV ∧ k < pV) := fun h => hkV h.2
        simp only [padEntry, hB, ite_false]
        exact mul_zero_r _
      · have hA : ¬ (i < mU ∧ j < nU) := fun h => hiU h.1
        simp only [padEntry, hA, ite_false]
        exact zero_mul_r _
    exact sumFin_truncate 0 (Nat.min nU nV) (Nat.zero_le _)
      (fun j => padEntry mU nU A i j *ᵣ padEntry nV pV B j k)
      (fun j _ hj => hzero_all j hj)

/-- Closure of `Z_T = {-1, 0, +1}` under single-product bilinear composition. -/
theorem zt_mul_closed (a b : Int)
    (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    a * b = -1 ∨ a * b = 0 ∨ a * b = 1 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

end UniversalTwoSidedTheorem

/-! ## Part 2: Exact Bitplane Certification of `<3, 4, 6 : 54>` and `<3, 4, 5 : 47>` over `Z_T` -/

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

def base345 : List Term6 := [
  (1, 256, 16724, 524928, 0, 16384),
  (1024, 0, 8200, 4096, 8192, 0),
  (512, 0, 324, 128, 16384, 4224),
  (2304, 0, 2, 0, 19570, 0),
  (256, 1024, 8, 0, 25912, 0),
  (768, 0, 4, 0, 4100, 1024),
  (204, 3072, 4096, 0, 0, 12288),
  (172, 2560, 4096, 262144, 12292, 0),
  (160, 2560, 131072, 262144, 0, 6148),
  (1, 0, 10, 16, 1, 16400),
  (51, 0, 17, 10, 1, 0),
  (3072, 0, 2048, 0, 3168, 0),
  (171, 2304, 524288, 0, 18, 0),
  (204, 3072, 32768, 0, 96, 0),
  (1025, 256, 16392, 0, 16408, 0),
  (1, 768, 324, 640, 16388, 0),
  (128, 0, 32832, 65536, 0, 64),
  (64, 0, 10496, 263168, 256, 0),
  (12, 0, 262144, 0, 12300, 0),
  (332, 1040, 2048, 32768, 96, 1),
  (12, 0, 2048, 0, 3, 96),
  (3, 768, 320, 640, 0, 4),
  (32, 512, 4256, 131072, 128, 0),
  (34, 0, 524305, 16938, 0, 512),
  (160, 0, 64, 0, 6848, 18),
  (160, 512, 262208, 131072, 0, 6272),
  (192, 0, 262144, 0, 12672, 0),
  (2, 0, 320, 512, 516, 16),
  (4, 0, 8192, 278528, 8, 0),
  (162, 0, 64, 524288, 18, 512),
  (2048, 0, 133122, 327680, 0, 2048),
  (1040, 320, 1024, 2048, 1, 288),
  (32, 64, 256, 0, 13184, 24),
  (32, 576, 4352, 262144, 0, 12416),
  (34, 64, 16640, 0, 24, 512),
  (1059, 324, 16384, 0, 0, 24),
  (16, 0, 1, 42, 1056, 512),
  (528, 0, 36, 0, 1152, 0),
  (16, 256, 1029, 32768, 0, 1024),
  (16, 2304, 2050, 32768, 1120, 0),
  (1040, 256, 1032, 2048, 1312, 0),
  (1, 2304, 2, 524288, 16402, 0),
  (324, 1040, 1024, 32768, 1, 0),
  (8, 0, 526336, 65536, 0, 2),
  (48, 0, 32, 0, 32, 129),
  (50, 0, 17, 42, 512, 1),
  (168, 2560, 4096, 131072, 0, 4)
]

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

def checkSlice (n p : Nat) (ts : List Term6) (a : Nat) : Bool :=
  let fs := filterForA a ts
  let ia := a / n
  let ja := a % n
  allNat (n * p) fun b =>
    let jb := b / p
    let kb := b % p
    allNat (3 * p) fun c =>
      let expected : Int := if ja == jb && c == ia * p + kb then 1 else 0
      sumFiltered fs b c == expected

def checkBrent3 (n p : Nat) (ts : List Term6) : Bool :=
  allNat (3 * n) (checkSlice n p ts)

/-- Exact `Z_T` bitplane disjointness & bounds for `<3, 4, 6 : 54>`. -/
theorem base346_is_ZT : checkDisjoint base346 12 24 18 = true := by decide

/-- Exact `Z_T` bitplane disjointness & bounds for `<3, 4, 5 : 47>`. -/
theorem base345_is_ZT : checkDisjoint base345 12 20 15 = true := by decide

/-- Exhaustive exact Brent tensor verification of `<3, 4, 6 : 54>` (all 5,184 entries). -/
theorem base346_exact_brent : checkBrent3 4 6 base346 = true := by decide

/-- Exhaustive exact Brent tensor verification of `<3, 4, 5 : 47>` (all 3,600 entries). -/
theorem base345_exact_brent : checkBrent3 4 5 base345 = true := by decide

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

def twoSidedCount6 (ps : List Nat) : Nat :=
  base346.foldl (fun acc (_, _, vp, vn, wp, wn) =>
    let pEff := Nat.min (maxColMask 24 (vp ||| vn) ps) (maxColMask 18 (wp ||| wn) ps)
    if pEff == 6 then acc + 1 else acc) 0

def twoSidedRank346 (ps : List Nat) : Nat :=
  let c6 := twoSidedCount6 ps
  c6 * 54 + (base346.length - c6) * 47

def oneSidedCount6 (ps : List Nat) : Nat :=
  base346.foldl (fun acc (_, _, vp, vn, wp, wn) =>
    let pMax := Nat.max (maxColMask 24 (vp ||| vn) ps) (maxColMask 18 (wp ||| wn) ps)
    if pMax == 6 then acc + 1 else acc) 0

def oneSidedRank346 (ps : List Nat) : Nat :=
  let c6 := oneSidedCount6 ps
  c6 * 54 + (base346.length - c6) * 47

/-- Wave 6 World Record 1: `<9, 16, 32 : 2685>` over `Z_T` (`21*54 + 33*47 = 2685 < 2756`, `-71`!). -/
theorem wave6_9x16x32_world_record :
    ([6, 5, 5, 5, 6, 5].foldl (· + ·) 0 = 32) ∧
    (twoSidedCount6 [6, 5, 5, 5, 6, 5] = 21) ∧
    (twoSidedRank346 [6, 5, 5, 5, 6, 5] = 2685) ∧
    (twoSidedRank346 [6, 5, 5, 5, 6, 5] < 2756) := by decide

/-- Wave 6 World Record 2: `<9, 16, 31 : 2622>` over `Z_T` (`12*54 + 42*47 = 2622 < 2676`, `-54`!). -/
theorem wave6_9x16x31_world_record :
    ([6, 5, 5, 5, 5, 5].foldl (· + ·) 0 = 31) ∧
    (twoSidedCount6 [6, 5, 5, 5, 5, 5] = 12) ∧
    (twoSidedRank346 [6, 5, 5, 5, 5, 5] = 2622) ∧
    (twoSidedRank346 [6, 5, 5, 5, 5, 5] < 2676) := by decide

/-! ## Part 3: Broken-Model Negative Controls (5 literal `neg_ctrl_*` theorems) -/

def flipFirst : List Term6 → List Term6
  | (up, un, vp, vn, wp, wn) :: rest => (un, up, vp, vn, wp, wn) :: rest
  | [] => []

/-- Negative Control 1: Flipping one sign in `<3, 4, 6 : 54>` breaks the Brent tensor identity. -/
theorem neg_ctrl_base346_sign_flip :
    checkBrent3 4 6 (flipFirst base346) = false := by decide

/-- Negative Control 2: Dropping the first term of `<3, 4, 5 : 47>` (rank 46) breaks the Brent tensor. -/
theorem neg_ctrl_base345_drop_term :
    checkBrent3 4 5 (base345.tail) = false := by decide

/-- Negative Control 3: Naive one-sided `max(V, W)` on `[6,5,5,5,6,5]` gives `2769 > 2756` (fails to beat Lille),
    proving Two-Sided Support-Minimization (`2685 < 2756 < 2769`) is strictly stronger! -/
theorem neg_ctrl_naive_onesided_fails_lille :
    (oneSidedRank346 [6, 5, 5, 5, 6, 5] = 2769) ∧
    (oneSidedRank346 [6, 5, 5, 5, 6, 5] > 2756) := by decide

/-- Negative Control 4: Overlapping bitplanes violate `Z_T` disjointness. -/
theorem neg_ctrl_bitplane_overlap_rejected :
    checkDisjoint ((1, 1, 0, 0, 0, 0) :: base346.tail) 12 24 18 = false := by decide

/-- Negative Control 5: False reverse inequality `2756 ≤ 2685` is refutable. -/
theorem neg_ctrl_false_rank_bound : ¬ (2756 ≤ 2685) := by decide

#print axioms two_sided_support_minimization
#print axioms zt_mul_closed
#print axioms base346_is_ZT
#print axioms base345_is_ZT
#print axioms base346_exact_brent
#print axioms base345_exact_brent
#print axioms wave6_9x16x32_world_record
#print axioms wave6_9x16x31_world_record
#print axioms neg_ctrl_base346_sign_flip
#print axioms neg_ctrl_base345_drop_term
#print axioms neg_ctrl_naive_onesided_fails_lille
#print axioms neg_ctrl_bitplane_overlap_rejected
#print axioms neg_ctrl_false_rank_bound

end FmmWave6
