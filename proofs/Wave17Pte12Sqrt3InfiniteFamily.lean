/-
  Wave 17: Universal 4-Parameter Brahmagupta-Fibonacci Infinite Family of
  Size-12 Ideal Prouhet-Tarry-Escott (PTE) Solutions in Z[sqrt(3)] Matching
  All 11 Power Sums p = 1..11 Identically (Exact Binomial-Norm Law
  S_{2k}(A(u,v)) = (12 * C(2k, k) * (u^2 + v^2)^k, 0) for k = 1..5 and Exact
  Degree-12 Closed Form S_12(A(u,v)) = (11112 * (u^2 + v^2)^6 - 192 * F12(u,v), 0))
  + 5 Kernel-Verified Primitive Disjoint Champions (R = 65, 85, 125, 130, 145).

  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave17Pte12Sqrt3

-- ============================================================================
-- SECTION 1: EXACT Z[sqrt(3)] RING ARITHMETIC & 12-ELEMENT SYMMETRIC SET A(u,v)
-- ============================================================================

/-- Element a + b * sqrt(3) in Z[sqrt(3)]. -/
structure ZSqrt3 where
  re : Int
  im : Int
  deriving DecidableEq

def ZSqrt3.add (x y : ZSqrt3) : ZSqrt3 := ⟨x.re + y.re, x.im + y.im⟩
def ZSqrt3.neg (x : ZSqrt3) : ZSqrt3 := ⟨-x.re, -x.im⟩
def ZSqrt3.sub (x y : ZSqrt3) : ZSqrt3 := ⟨x.re - y.re, x.im - y.im⟩
def ZSqrt3.mul (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩

def ZSqrt3.pow (x : ZSqrt3) : Nat -> ZSqrt3
  | 0 => ⟨1, 0⟩
  | k + 1 => ZSqrt3.mul (ZSqrt3.pow x k) x

/-- The 6 positive-half elements of A(u, v) in Z[sqrt(3)]:
    2u, u + v*sqrt(3), u - v*sqrt(3), 2v, v + u*sqrt(3), v - u*sqrt(3). -/
def halfSet (u v : Int) : List ZSqrt3 :=
  [⟨2 * u, 0⟩, ⟨u, v⟩, ⟨u, -v⟩, ⟨2 * v, 0⟩, ⟨v, u⟩, ⟨v, -u⟩]

/-- Full 12-element symmetric set A(u, v) = halfSet(u, v) U (-halfSet(u, v)). -/
def fullSet (u v : Int) : List ZSqrt3 :=
  halfSet u v ++ (halfSet u v).map ZSqrt3.neg

/-- Exact power sum S_p(xs) = sum_{x in xs} x^p in Z[sqrt(3)]. -/
def powerSum (p : Nat) (xs : List ZSqrt3) : ZSqrt3 :=
  xs.foldl (fun acc x => ZSqrt3.add acc (ZSqrt3.pow x p)) ⟨0, 0⟩

/-- Exact degree-12 discriminator polynomial F12(u, v) = u^2 * v^2 * (u^2 - 3v^2)^2 * (v^2 - 3u^2)^2. -/
def F12 (u v : Int) : Int :=
  u ^ 2 * v ^ 2 * (u ^ 2 - 3 * v ^ 2) ^ 2 * (v ^ 2 - 3 * u ^ 2) ^ 2

-- ============================================================================
-- SECTION 2: UNIVERSAL EXACT POWER-SUM LAWS FOR ALL u, v in Int (p = 1..12)
-- ============================================================================

private theorem neg_pow_odd (x : ZSqrt3) :
    forall m : Nat,
      ZSqrt3.pow (ZSqrt3.neg x) (2 * m + 1) = ZSqrt3.neg (ZSqrt3.pow x (2 * m + 1)) /\
      ZSqrt3.pow (ZSqrt3.neg x) (2 * m) = ZSqrt3.pow x (2 * m) := by
  intro m
  induction m with
  | zero =>
    constructor
    · simp [ZSqrt3.pow, ZSqrt3.mul, ZSqrt3.neg]
    · rfl
  | succ m' ih =>
    have heven : ZSqrt3.pow (ZSqrt3.neg x) (2 * (m' + 1)) = ZSqrt3.pow x (2 * (m' + 1)) := by
      have h1 : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
      rw [h1]
      simp only [ZSqrt3.pow]
      rw [ih.2]
      simp only [ZSqrt3.mul, ZSqrt3.neg]
      congr 1 <;> grind
    have hodd : ZSqrt3.pow (ZSqrt3.neg x) (2 * (m' + 1) + 1) =
        ZSqrt3.neg (ZSqrt3.pow x (2 * (m' + 1) + 1)) := by
      simp only [ZSqrt3.pow]
      rw [heven]
      simp only [ZSqrt3.mul, ZSqrt3.neg]
      congr 1 <;> grind
    exact ⟨hodd, heven⟩

/-- Every odd power sum S_{2m+1}(A(u, v)) = (0, 0) identically for ALL u, v in Int and ALL m in Nat! -/
theorem pte12_sqrt3_odd_powers_zero (m : Nat) (u v : Int) :
    powerSum (2 * m + 1) (fullSet u v) = ⟨0, 0⟩ := by
  simp only [powerSum, fullSet, halfSet, List.map, List.cons_append, List.nil_append,
             List.foldl_cons, List.foldl_nil]
  have h1 := (neg_pow_odd ⟨2 * u, 0⟩ m).1
  have h2 := (neg_pow_odd ⟨u, v⟩ m).1
  have h3 := (neg_pow_odd ⟨u, -v⟩ m).1
  have h4 := (neg_pow_odd ⟨2 * v, 0⟩ m).1
  have h5 := (neg_pow_odd ⟨v, u⟩ m).1
  have h6 := (neg_pow_odd ⟨v, -u⟩ m).1
  rw [h1, h2, h3, h4, h5, h6]
  simp only [ZSqrt3.add, ZSqrt3.neg]
  congr 1 <;> omega

/-- Universal Exact Binomial-Norm Law for Even Power Sums p = 2, 4, 6, 8, 10:
    For EVERY u, v in Int (with R = u^2 + v^2):
      S_2(A(u,v))  = (24 * R, 0)     [12 * C(2,1)]
      S_4(A(u,v))  = (72 * R^2, 0)   [12 * C(4,2)]
      S_6(A(u,v))  = (240 * R^3, 0)  [12 * C(6,3)]
      S_8(A(u,v))  = (840 * R^4, 0)  [12 * C(8,4)]
      S_10(A(u,v)) = (3024 * R^5, 0) [12 * C(10,5)] -/
theorem pte12_sqrt3_S2 (u v : Int) :
    powerSum 2 (fullSet u v) = ⟨24 * (u ^ 2 + v ^ 2), 0⟩ := by
  simp only [powerSum, fullSet, halfSet, List.map, List.cons_append, List.nil_append,
             List.foldl_cons, List.foldl_nil, ZSqrt3.pow, ZSqrt3.mul, ZSqrt3.add, ZSqrt3.neg]
  congr 1 <;> grind

theorem pte12_sqrt3_S4 (u v : Int) :
    powerSum 4 (fullSet u v) = ⟨72 * (u ^ 2 + v ^ 2) ^ 2, 0⟩ := by
  simp only [powerSum, fullSet, halfSet, List.map, List.cons_append, List.nil_append,
             List.foldl_cons, List.foldl_nil, ZSqrt3.pow, ZSqrt3.mul, ZSqrt3.add, ZSqrt3.neg]
  congr 1 <;> grind

theorem pte12_sqrt3_S6 (u v : Int) :
    powerSum 6 (fullSet u v) = ⟨240 * (u ^ 2 + v ^ 2) ^ 3, 0⟩ := by
  simp only [powerSum, fullSet, halfSet, List.map, List.cons_append, List.nil_append,
             List.foldl_cons, List.foldl_nil, ZSqrt3.pow, ZSqrt3.mul, ZSqrt3.add, ZSqrt3.neg]
  congr 1 <;> grind

theorem pte12_sqrt3_S8 (u v : Int) :
    powerSum 8 (fullSet u v) = ⟨840 * (u ^ 2 + v ^ 2) ^ 4, 0⟩ := by
  simp only [powerSum, fullSet, halfSet, List.map, List.cons_append, List.nil_append,
             List.foldl_cons, List.foldl_nil, ZSqrt3.pow, ZSqrt3.mul, ZSqrt3.add, ZSqrt3.neg]
  congr 1 <;> grind

theorem pte12_sqrt3_S10 (u v : Int) :
    powerSum 10 (fullSet u v) = ⟨3024 * (u ^ 2 + v ^ 2) ^ 5, 0⟩ := by
  simp only [powerSum, fullSet, halfSet, List.map, List.cons_append, List.nil_append,
             List.foldl_cons, List.foldl_nil, ZSqrt3.pow, ZSqrt3.mul, ZSqrt3.add, ZSqrt3.neg]
  congr 1 <;> grind

private theorem zsqrt3_pow12_pair (u v : Int) :
    ZSqrt3.add (ZSqrt3.pow ⟨u, v⟩ 12) (ZSqrt3.pow ⟨u, -v⟩ 12) =
      ⟨2 * (u ^ 12 + 198 * u ^ 10 * v ^ 2 + 4455 * u ^ 8 * v ^ 4 + 24948 * u ^ 6 * v ^ 6 +
            40095 * u ^ 4 * v ^ 8 + 16038 * u ^ 2 * v ^ 10 + 729 * v ^ 12), 0⟩ := by
  have hsq : ZSqrt3.pow ⟨u, v⟩ 6 =
      ⟨u ^ 6 + 45 * u ^ 4 * v ^ 2 + 135 * u ^ 2 * v ^ 4 + 27 * v ^ 6,
       6 * u ^ 5 * v + 60 * u ^ 3 * v ^ 3 + 54 * u * v ^ 5⟩ := by
    simp only [ZSqrt3.pow, ZSqrt3.mul]; congr 1 <;> grind
  have hsq2 : ZSqrt3.pow ⟨u, -v⟩ 6 =
      ⟨u ^ 6 + 45 * u ^ 4 * v ^ 2 + 135 * u ^ 2 * v ^ 4 + 27 * v ^ 6,
       -(6 * u ^ 5 * v + 60 * u ^ 3 * v ^ 3 + 54 * u * v ^ 5)⟩ := by
    simp only [ZSqrt3.pow, ZSqrt3.mul]; congr 1 <;> grind
  have hmul6 (x : ZSqrt3) : ZSqrt3.pow x 12 = ZSqrt3.mul (ZSqrt3.pow x 6) (ZSqrt3.pow x 6) := by
    have hmul_assoc (a b c : ZSqrt3) :
        ZSqrt3.mul (ZSqrt3.mul a b) c = ZSqrt3.mul a (ZSqrt3.mul b c) := by
      simp only [ZSqrt3.mul]; congr 1 <;> grind
    have hadd (a : ZSqrt3) (n k : Nat) :
        ZSqrt3.pow a (n + k) = ZSqrt3.mul (ZSqrt3.pow a n) (ZSqrt3.pow a k) := by
      induction k with
      | zero => simp [ZSqrt3.pow, ZSqrt3.mul]
      | succ k' ihk =>
        rw [← Nat.add_assoc, ZSqrt3.pow, ZSqrt3.pow, ihk, hmul_assoc]
    exact hadd x 6 6
  rw [hmul6 ⟨u, v⟩, hmul6 ⟨u, -v⟩, hsq, hsq2]
  simp only [ZSqrt3.mul, ZSqrt3.add]
  clear hsq hsq2 hmul6
  congr 1 <;> grind

/-- Exact Universal Degree-12 Closed Form in Z[sqrt(3)]:
    S_12(A(u, v)) = (11112 * (u^2 + v^2)^6 - 192 * F12(u, v), 0) for ALL u, v in Int! -/
theorem pte12_sqrt3_S12_closed (u v : Int) :
    powerSum 12 (fullSet u v) = ⟨11112 * (u ^ 2 + v ^ 2) ^ 6 - 192 * F12 u v, 0⟩ := by
  simp only [powerSum, fullSet, halfSet, List.map, List.cons_append, List.nil_append,
             List.foldl_cons, List.foldl_nil]
  have h1 : ZSqrt3.pow (ZSqrt3.neg ⟨2 * u, 0⟩) 12 = ZSqrt3.pow ⟨2 * u, 0⟩ 12 := (neg_pow_odd ⟨2 * u, 0⟩ 6).2
  have h2 : ZSqrt3.pow (ZSqrt3.neg ⟨u, v⟩) 12 = ZSqrt3.pow ⟨u, v⟩ 12 := (neg_pow_odd ⟨u, v⟩ 6).2
  have h3 : ZSqrt3.pow (ZSqrt3.neg ⟨u, -v⟩) 12 = ZSqrt3.pow ⟨u, -v⟩ 12 := (neg_pow_odd ⟨u, -v⟩ 6).2
  have h4 : ZSqrt3.pow (ZSqrt3.neg ⟨2 * v, 0⟩) 12 = ZSqrt3.pow ⟨2 * v, 0⟩ 12 := (neg_pow_odd ⟨2 * v, 0⟩ 6).2
  have h5 : ZSqrt3.pow (ZSqrt3.neg ⟨v, u⟩) 12 = ZSqrt3.pow ⟨v, u⟩ 12 := (neg_pow_odd ⟨v, u⟩ 6).2
  have h6 : ZSqrt3.pow (ZSqrt3.neg ⟨v, -u⟩) 12 = ZSqrt3.pow ⟨v, -u⟩ 12 := (neg_pow_odd ⟨v, -u⟩ 6).2
  rw [h1, h2, h3, h4, h5, h6]
  have hp1 := zsqrt3_pow12_pair u v
  have hp2 := zsqrt3_pow12_pair v u
  have h2u : ZSqrt3.pow ⟨2 * u, 0⟩ 12 = ⟨4096 * u ^ 12, 0⟩ := by
    simp only [ZSqrt3.pow, ZSqrt3.mul]; congr 1 <;> grind
  have h2v : ZSqrt3.pow ⟨2 * v, 0⟩ 12 = ⟨4096 * v ^ 12, 0⟩ := by
    simp only [ZSqrt3.pow, ZSqrt3.mul]; congr 1 <;> grind
  rw [h2u, h2v]
  have hre1 : (ZSqrt3.pow ⟨u, v⟩ 12).re + (ZSqrt3.pow ⟨u, -v⟩ 12).re =
      2 * (u ^ 12 + 198 * u ^ 10 * v ^ 2 + 4455 * u ^ 8 * v ^ 4 + 24948 * u ^ 6 * v ^ 6 +
           40095 * u ^ 4 * v ^ 8 + 16038 * u ^ 2 * v ^ 10 + 729 * v ^ 12) := congrArg ZSqrt3.re hp1
  have him1 : (ZSqrt3.pow ⟨u, v⟩ 12).im + (ZSqrt3.pow ⟨u, -v⟩ 12).im = 0 := congrArg ZSqrt3.im hp1
  have hre2 : (ZSqrt3.pow ⟨v, u⟩ 12).re + (ZSqrt3.pow ⟨v, -u⟩ 12).re =
      2 * (v ^ 12 + 198 * v ^ 10 * u ^ 2 + 4455 * v ^ 8 * u ^ 4 + 24948 * v ^ 6 * u ^ 6 +
           40095 * v ^ 4 * u ^ 8 + 16038 * v ^ 2 * u ^ 10 + 729 * u ^ 12) := congrArg ZSqrt3.re hp2
  have him2 : (ZSqrt3.pow ⟨v, u⟩ 12).im + (ZSqrt3.pow ⟨v, -u⟩ 12).im = 0 := congrArg ZSqrt3.im hp2
  simp only [ZSqrt3.add, F12]
  clear h1 h2 h3 h4 h5 h6 hp1 hp2 h2u h2v
  congr 1
  · grind
  · omega

-- ============================================================================
-- SECTION 3: HEADLINE UNIVERSAL SIZE-12 IDEAL PTE & 4-PARAM BRAHMAGUPTA FAMILY
-- ============================================================================

/-- HEADLINE UNIVERSAL SIZE-12 IDEAL PTE THEOREM OVER Z[sqrt(3)]:
    For EVERY u1, v1, u2, v2 in Int with u1^2 + v1^2 = u2^2 + v2^2,
    the two 12-element sets A(u1, v1) and A(u2, v2) in Z[sqrt(3)] match ALL 11
    power sums p = 1..11 identically, with exact degree-12 gap
      S_12(A(u1,v1)) - S_12(A(u2,v2)) = (-192 * (F12(u1,v1) - F12(u2,v2)), 0)! -/
theorem pte12_sqrt3_universal (u1 v1 u2 v2 : Int) (hR : u1 ^ 2 + v1 ^ 2 = u2 ^ 2 + v2 ^ 2) :
    (forall m : Nat, powerSum (2 * m + 1) (fullSet u1 v1) = powerSum (2 * m + 1) (fullSet u2 v2)) /\
    powerSum 2  (fullSet u1 v1) = powerSum 2  (fullSet u2 v2) /\
    powerSum 4  (fullSet u1 v1) = powerSum 4  (fullSet u2 v2) /\
    powerSum 6  (fullSet u1 v1) = powerSum 6  (fullSet u2 v2) /\
    powerSum 8  (fullSet u1 v1) = powerSum 8  (fullSet u2 v2) /\
    powerSum 10 (fullSet u1 v1) = powerSum 10 (fullSet u2 v2) /\
    ZSqrt3.sub (powerSum 12 (fullSet u1 v1)) (powerSum 12 (fullSet u2 v2)) =
      ⟨-192 * (F12 u1 v1 - F12 u2 v2), 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; rw [pte12_sqrt3_odd_powers_zero, pte12_sqrt3_odd_powers_zero]
  · rw [pte12_sqrt3_S2, pte12_sqrt3_S2, hR]
  · rw [pte12_sqrt3_S4, pte12_sqrt3_S4, hR]
  · rw [pte12_sqrt3_S6, pte12_sqrt3_S6, hR]
  · rw [pte12_sqrt3_S8, pte12_sqrt3_S8, hR]
  · rw [pte12_sqrt3_S10, pte12_sqrt3_S10, hR]
  · rw [pte12_sqrt3_S12_closed, pte12_sqrt3_S12_closed, hR]
    simp only [ZSqrt3.sub]
    congr 1 <;> omega

/-- 4-PARAMETER INFINITE BRAHMAGUPTA-FIBONACCI FAMILY OVER ALL (a, b, c, e) in Int^4:
    u1 = a*c - b*e, v1 = a*e + b*c, u2 = a*c + b*e, v2 = a*e - b*c
    satisfies u1^2 + v1^2 = (a^2 + b^2)*(c^2 + e^2) = u2^2 + v2^2 identically! -/
theorem brahmagupta_4param_norm (a b c e : Int) :
    (a * c - b * e) ^ 2 + (a * e + b * c) ^ 2 =
      (a * c + b * e) ^ 2 + (a * e - b * c) ^ 2 := by
  grind

theorem brahmagupta_4param_infinite_pte12 (a b c e : Int) :
    let u1 := a * c - b * e
    let v1 := a * e + b * c
    let u2 := a * c + b * e
    let v2 := a * e - b * c
    (forall m : Nat, powerSum (2 * m + 1) (fullSet u1 v1) = powerSum (2 * m + 1) (fullSet u2 v2)) /\
    powerSum 2  (fullSet u1 v1) = powerSum 2  (fullSet u2 v2) /\
    powerSum 4  (fullSet u1 v1) = powerSum 4  (fullSet u2 v2) /\
    powerSum 6  (fullSet u1 v1) = powerSum 6  (fullSet u2 v2) /\
    powerSum 8  (fullSet u1 v1) = powerSum 8  (fullSet u2 v2) /\
    powerSum 10 (fullSet u1 v1) = powerSum 10 (fullSet u2 v2) /\
    ZSqrt3.sub (powerSum 12 (fullSet u1 v1)) (powerSum 12 (fullSet u2 v2)) =
      ⟨-192 * (F12 u1 v1 - F12 u2 v2), 0⟩ :=
  pte12_sqrt3_universal _ _ _ _ (brahmagupta_4param_norm a b c e)

-- ============================================================================
-- SECTION 4: 5 KERNEL-VERIFIED PRIMITIVE DISJOINT CHAMPIONS (R = 65..145)
-- ============================================================================

def isDistinct12 (xs : List ZSqrt3) : Bool :=
  xs.length == 12 && xs.eraseDups.length == 12

def isDisjoint (xs ys : List ZSqrt3) : Bool :=
  xs.all (fun x => !ys.contains x)

/-- Exact zero-axiom verification of 5 primitive, disjoint, 12-distinct-element
    Size-12 Ideal PTE champions in Z[sqrt(3)] at R = 65, 85, 125, 130, 145! -/
theorem cert_5_primitive_disjoint_pte12_sqrt3 :
    let pairs : List (Int × Int × Int × Int) :=
      [(7, 4, 8, 1), (9, 2, 7, 6), (11, 2, 10, 5), (11, 3, 9, 7), (12, 1, 9, 8)]
    pairs.all (fun (u1, v1, u2, v2) =>
      let A := fullSet u1 v1
      let B := fullSet u2 v2
      (u1 ^ 2 + v1 ^ 2 == u2 ^ 2 + v2 ^ 2) &&
      isDistinct12 A && isDistinct12 B && isDisjoint A B &&
      (F12 u1 v1 != F12 u2 v2)) = true := by
  decide

-- ============================================================================
-- SECTION 5: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 LITERAL neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: Degenerate R = 25 = 5^2 + 0^2 has duplicate elements (not 12 distinct)! -/
theorem neg_ctrl_degenerate_v0_not_distinct12 :
    isDistinct12 (fullSet 5 0) = false := by
  decide

/-- NEG CTRL 2: Swapped pair (u1, v1) = (7, 4) vs (u2, v2) = (4, 7) is NOT disjoint! -/
theorem neg_ctrl_swapped_pair_not_disjoint :
    isDisjoint (fullSet 7 4) (fullSet 4 7) = false := by
  decide

/-- NEG CTRL 3: Unequal norms (7, 4) (R = 65) vs (8, 2) (R = 68) fail S_2 matching! -/
theorem neg_ctrl_unequal_norm_fails_S2 :
    powerSum 2 (fullSet 7 4) ≠ powerSum 2 (fullSet 8 2) := by
  decide

/-- NEG CTRL 4: Tampering one element in A(7, 4) destroys S_2 matching with B(8, 1)! -/
theorem neg_ctrl_tampered_elem_fails_S2 :
    let badA := (fullSet 7 4).set 0 ⟨15, 0⟩
    powerSum 2 badA ≠ powerSum 2 (fullSet 8 1) := by
  decide

-- ============================================================================
-- AXIOM AUDIT
-- ============================================================================
#print axioms pte12_sqrt3_odd_powers_zero
#print axioms pte12_sqrt3_S2
#print axioms pte12_sqrt3_S4
#print axioms pte12_sqrt3_S6
#print axioms pte12_sqrt3_S8
#print axioms pte12_sqrt3_S10
#print axioms pte12_sqrt3_S12_closed
#print axioms pte12_sqrt3_universal
#print axioms brahmagupta_4param_norm
#print axioms brahmagupta_4param_infinite_pte12
#print axioms cert_5_primitive_disjoint_pte12_sqrt3
#print axioms neg_ctrl_degenerate_v0_not_distinct12
#print axioms neg_ctrl_swapped_pair_not_disjoint
#print axioms neg_ctrl_unequal_norm_fails_S2
#print axioms neg_ctrl_tampered_elem_fails_S2

end Wave17Pte12Sqrt3
