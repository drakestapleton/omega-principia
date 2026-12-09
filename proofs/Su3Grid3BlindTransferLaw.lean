/-
Copyright (c) 2026 M. Drake Stapleton.
Released under the Apache-2.0 WITH LLVM-exception license.

Standalone Init-only Lean 4 formalization of the Physically Matched 3-Grid
(a1 : a2 : a3 = 6 : 4 : 3, s_{1->2} = 3/2, s_{1->3} = 2, s_{2->3} = 4/3)
4D SU(3) 8x8 Cross-Correlation GEVP, Transitive Zero-Shot Cross-Grid Weight Transfer
(Grid 1 -> Grid 3 and Grid 2 -> Grid 3), Exact 3-Point Symanzik O(a^2) Collinearity
& Weighted Least-Squares Continuum Extrapolation, and Seven Broken-Model Negative Controls.

Zero Mathlib dependencies; verified with `-DwarningAsError=true` and exhaustive `#print axioms`.
-/

namespace Su3Grid3BlindTransferLaw

-- =========================================================================
-- SECTION 1: Abstract CommRing & OrderedCommRing Algebraic Infrastructure
-- =========================================================================

structure CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_zero : ∀ a : R, mul a zero = zero
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  neg_mul : ∀ a b : R, mul (neg a) b = neg (mul a b)
  mul_neg : ∀ a b : R, mul a (neg b) = neg (mul a b)
  sub_def : ∀ a b : R, sub a b = add a (neg b)
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  neg_neg : ∀ a : R, neg (neg a) = a

structure OrderedCommRing (K : Type) where
  cr : CommRing K
  le : K → K → Prop
  lt : K → K → Prop
  le_refl : ∀ a : K, le a a
  le_trans : ∀ {a b c : K}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : K}, le a b → le b a → a = b
  le_of_lt : ∀ {a b : K}, lt a b → le a b
  lt_of_lt_of_le : ∀ {a b c : K}, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ {a b c : K}, le a b → lt b c → lt a c
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_or_ge : ∀ a b : K, lt a b ∨ le b a
  add_le_add_left : ∀ {a b : K} (c : K), le a b → le (cr.add c a) (cr.add c b)
  add_lt_add_left : ∀ {a b : K} (c : K), lt a b → lt (cr.add c a) (cr.add c b)
  mul_nonneg : ∀ {a b : K}, le cr.zero a → le cr.zero b → le cr.zero (cr.mul a b)
  mul_pos : ∀ {a b : K}, lt cr.zero a → lt cr.zero b → lt cr.zero (cr.mul a b)
  zero_lt_one : lt cr.zero cr.one

def rSq {R : Type} (cr : CommRing R) (x : R) : R := cr.mul x x

def rPow {R : Type} (cr : CommRing R) (x : R) : Nat → R
  | 0 => cr.one
  | n + 1 => cr.mul (rPow cr x n) x

def rTwo {R : Type} (cr : CommRing R) : R := cr.add cr.one cr.one
def rThree {R : Type} (cr : CommRing R) : R := cr.add (rTwo cr) cr.one
def rFour {R : Type} (cr : CommRing R) : R := cr.mul (rTwo cr) (rTwo cr)
def rSeven {R : Type} (cr : CommRing R) : R := cr.add (rFour cr) (rThree cr)
def rNine {R : Type} (cr : CommRing R) : R := cr.mul (rThree cr) (rThree cr)
def rSixteen {R : Type} (cr : CommRing R) : R := cr.mul (rFour cr) (rFour cr)
def rTwenty {R : Type} (cr : CommRing R) : R := cr.add (rSixteen cr) (rFour cr)
def rTwentySeven {R : Type} (cr : CommRing R) : R := cr.mul (rThree cr) (rNine cr)

def dotK {R : Type} (cr : CommRing R) : List R → List R → R
  | [], _ => cr.zero
  | _, [] => cr.zero
  | a :: as, b :: bs => cr.add (cr.mul a b) (dotK cr as bs)

def rpTerm {R : Type} (cr : CommRing R) (v psi : List R) (lam : R) (tau : Nat) : R :=
  cr.mul (rSq cr (dotK cr v psi)) (rPow cr lam tau)

def rpSum {R : Type} (cr : CommRing R) (v : List R) : List (List R × R) → Nat → R
  | [], _ => cr.zero
  | (psi, lam) :: rest, tau => cr.add (rpTerm cr v psi lam tau) (rpSum cr v rest tau)

namespace OCR

theorem add_zero {K : Type} (cr : CommRing K) (a : K) : cr.add a cr.zero = a := by
  rw [cr.add_comm, cr.zero_add]

theorem zero_mul {K : Type} (cr : CommRing K) (a : K) : cr.mul cr.zero a = cr.zero := by
  rw [cr.mul_comm, cr.mul_zero]

theorem neg_add_cancel {K : Type} (cr : CommRing K) (a : K) :
    cr.add (cr.neg a) a = cr.zero := by
  rw [cr.add_comm, cr.add_neg_cancel]

theorem add_sub_cancel {K : Type} (cr : CommRing K) (a b : K) :
    cr.add (cr.sub a b) b = a := by
  rw [cr.sub_def, cr.add_assoc, neg_add_cancel cr b, add_zero cr a]

theorem sub_add_cancel {K : Type} (cr : CommRing K) (a b : K) :
    cr.sub (cr.add a b) b = a := by
  rw [cr.sub_def, cr.add_assoc, cr.add_neg_cancel, add_zero]

theorem neg_mul_neg {K : Type} (cr : CommRing K) (a b : K) :
    cr.mul (cr.neg a) (cr.neg b) = cr.mul a b := by
  rw [cr.neg_mul, cr.mul_neg, cr.neg_neg]

theorem ring_mul_four_pair {K : Type} (cr : CommRing K) (a b c d : K) :
    cr.mul (cr.mul a b) (cr.mul c d) = cr.mul (cr.mul a c) (cr.mul b d) := by
  rw [cr.mul_assoc a b (cr.mul c d), ← cr.mul_assoc b c d, cr.mul_comm b c,
      cr.mul_assoc c b d, ← cr.mul_assoc a c (cr.mul b d)]

theorem add_le_add_right {K : Type} (O : OrderedCommRing K) {a b : K} (c : K)
    (h : O.le a b) : O.le (O.cr.add a c) (O.cr.add b c) := by
  rw [O.cr.add_comm a c, O.cr.add_comm b c]
  exact O.add_le_add_left c h

theorem add_lt_add_right {K : Type} (O : OrderedCommRing K) {a b : K} (c : K)
    (h : O.lt a b) : O.lt (O.cr.add a c) (O.cr.add b c) := by
  rw [O.cr.add_comm a c, O.cr.add_comm b c]
  exact O.add_lt_add_left c h

theorem add_le_add {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.le a b) (h2 : O.le c d) : O.le (O.cr.add a c) (O.cr.add b d) :=
  O.le_trans (add_le_add_right O c h1) (O.add_le_add_left b h2)

theorem add_lt_add {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.lt a b) (h2 : O.lt c d) : O.lt (O.cr.add a c) (O.cr.add b d) :=
  O.lt_of_lt_of_le (add_lt_add_right O c h1) (O.add_le_add_left b (O.le_of_lt h2))

theorem add_pos {K : Type} (O : OrderedCommRing K) {a b : K}
    (ha : O.lt O.cr.zero a) (hb : O.lt O.cr.zero b) : O.lt O.cr.zero (O.cr.add a b) := by
  have h := add_lt_add O ha hb
  rwa [O.cr.zero_add] at h

theorem two_pos {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rTwo O.cr) :=
  add_pos O O.zero_lt_one O.zero_lt_one

theorem three_pos {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rThree O.cr) :=
  add_pos O (two_pos O) O.zero_lt_one

theorem four_pos {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rFour O.cr) :=
  O.mul_pos (two_pos O) (two_pos O)

theorem nine_pos {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rNine O.cr) :=
  O.mul_pos (three_pos O) (three_pos O)

theorem sixteen_pos {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rSixteen O.cr) :=
  O.mul_pos (four_pos O) (four_pos O)

theorem sub_nonneg_of_le {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.le a b) : O.le O.cr.zero (O.cr.sub b a) := by
  have h1 := add_le_add_right O (O.cr.neg a) h
  rw [O.cr.add_neg_cancel a, ← O.cr.sub_def] at h1
  exact h1

theorem sub_pos_of_lt {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.lt a b) : O.lt O.cr.zero (O.cr.sub b a) := by
  have h1 := add_lt_add_right O (O.cr.neg a) h
  rw [O.cr.add_neg_cancel a, ← O.cr.sub_def] at h1
  exact h1

theorem le_of_sub_nonneg {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.le O.cr.zero (O.cr.sub b a)) : O.le a b := by
  have h1 := add_le_add_right O a h
  rw [O.cr.zero_add, add_sub_cancel O.cr] at h1
  exact h1

theorem lt_of_sub_pos {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.lt O.cr.zero (O.cr.sub b a)) : O.lt a b := by
  have h1 := add_lt_add_right O a h
  rw [O.cr.zero_add, add_sub_cancel O.cr] at h1
  exact h1

theorem neg_nonneg_of_nonpos {K : Type} (O : OrderedCommRing K) {a : K}
    (h : O.le a O.cr.zero) : O.le O.cr.zero (O.cr.neg a) := by
  have h1 := sub_nonneg_of_le O h
  rw [O.cr.sub_def, O.cr.zero_add] at h1
  exact h1

theorem sq_nonneg {K : Type} (O : OrderedCommRing K) (a : K) :
    O.le O.cr.zero (rSq O.cr a) := by
  cases O.lt_or_ge O.cr.zero a with
  | inl hp => exact O.le_of_lt (O.mul_pos hp hp)
  | inr hn =>
    have hneg : O.le O.cr.zero (O.cr.neg a) := neg_nonneg_of_nonpos O hn
    have hmul := O.mul_nonneg hneg hneg
    rwa [neg_mul_neg O.cr] at hmul

theorem mul_le_mul_of_nonneg_left {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.le a b) (hc : O.le O.cr.zero c) : O.le (O.cr.mul c a) (O.cr.mul c b) := by
  apply le_of_sub_nonneg O
  have hsub : O.le O.cr.zero (O.cr.sub b a) := sub_nonneg_of_le O h
  have hmul : O.le O.cr.zero (O.cr.mul c (O.cr.sub b a)) := O.mul_nonneg hc hsub
  rwa [O.cr.sub_def, O.cr.mul_add, O.cr.mul_neg, ← O.cr.sub_def] at hmul

theorem mul_le_mul_of_nonneg_right {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.le a b) (hc : O.le O.cr.zero c) : O.le (O.cr.mul a c) (O.cr.mul b c) := by
  rw [O.cr.mul_comm a c, O.cr.mul_comm b c]
  exact mul_le_mul_of_nonneg_left O h hc

theorem mul_lt_mul_of_pos_left {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.lt a b) (hc : O.lt O.cr.zero c) : O.lt (O.cr.mul c a) (O.cr.mul c b) := by
  apply lt_of_sub_pos O
  have hsub : O.lt O.cr.zero (O.cr.sub b a) := sub_pos_of_lt O h
  have hmul : O.lt O.cr.zero (O.cr.mul c (O.cr.sub b a)) := O.mul_pos hc hsub
  rwa [O.cr.sub_def, O.cr.mul_add, O.cr.mul_neg, ← O.cr.sub_def] at hmul

theorem mul_lt_mul_of_pos_right {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.lt a b) (hc : O.lt O.cr.zero c) : O.lt (O.cr.mul a c) (O.cr.mul b c) := by
  rw [O.cr.mul_comm a c, O.cr.mul_comm b c]
  exact mul_lt_mul_of_pos_left O h hc

theorem mul_left_cancel_of_pos {K : Type} (O : OrderedCommRing K) {c a b : K}
    (hc : O.lt O.cr.zero c) (heq : O.cr.mul c a = O.cr.mul c b) : a = b := by
  have hle1 : O.le a b := by
    cases O.lt_or_ge b a with
    | inl hba =>
      have hlt := mul_lt_mul_of_pos_left O hba hc
      rw [heq] at hlt
      exact False.elim (O.lt_irrefl _ hlt)
    | inr hab => exact hab
  have hle2 : O.le b a := by
    cases O.lt_or_ge a b with
    | inl hab =>
      have hlt := mul_lt_mul_of_pos_left O hab hc
      rw [heq] at hlt
      exact False.elim (O.lt_irrefl _ hlt)
    | inr hba => exact hba
  exact O.le_antisymm hle1 hle2

theorem lt_trans {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h1 : O.lt a b) (h2 : O.lt b c) : O.lt a c :=
  O.lt_of_lt_of_le h1 (O.le_of_lt h2)

theorem pow_nonneg {K : Type} (O : OrderedCommRing K) {x : K} (hx : O.le O.cr.zero x) :
    ∀ n : Nat, O.le O.cr.zero (rPow O.cr x n)
  | 0 => O.le_of_lt O.zero_lt_one
  | n + 1 => O.mul_nonneg (pow_nonneg O hx n) hx

theorem pow_le_pow_of_nonneg_le {K : Type} (O : OrderedCommRing K) {a b : K}
    (ha : O.le O.cr.zero a) (hab : O.le a b) :
    ∀ n : Nat, O.le (rPow O.cr a n) (rPow O.cr b n)
  | 0 => O.le_refl O.cr.one
  | n + 1 => by
    have ih := pow_le_pow_of_nonneg_le O ha hab n
    have hb : O.le O.cr.zero b := O.le_trans ha hab
    have h1 := mul_le_mul_of_nonneg_right O ih ha
    have h2 := mul_le_mul_of_nonneg_left O hab (pow_nonneg O hb n)
    exact O.le_trans h1 h2

theorem pow_add {K : Type} (cr : CommRing K) (x : K) (m : Nat) :
    ∀ n : Nat, rPow cr x (m + n) = cr.mul (rPow cr x m) (rPow cr x n)
  | 0 => by
    change rPow cr x m = cr.mul (rPow cr x m) cr.one
    rw [cr.mul_one]
  | n + 1 => by
    have h : m + (n + 1) = (m + n) + 1 := rfl
    rw [h]
    dsimp only [rPow]
    rw [pow_add cr x m n, cr.mul_assoc]

theorem three_plus_one_eq_four {R : Type} (cr : CommRing R) :
    cr.add (rThree cr) cr.one = rFour cr := by
  dsimp only [rFour, rThree, rTwo]
  rw [cr.mul_add, cr.mul_one, cr.add_assoc]

theorem seven_plus_nine_eq_sixteen {R : Type} (cr : CommRing R) :
    cr.add (rSeven cr) (rNine cr) = rSixteen cr := by
  have h2 : rFour cr = cr.add (rTwo cr) (rTwo cr) := by
    dsimp only [rFour, rTwo]
    rw [cr.mul_add, cr.mul_one]
  have h42 : cr.mul (rFour cr) (rTwo cr) = cr.add (rFour cr) (rFour cr) := by
    dsimp only [rTwo]
    rw [cr.mul_add, cr.mul_one]
  have h16 : rSixteen cr = cr.add (cr.add (rFour cr) (rFour cr)) (cr.add (rFour cr) (rFour cr)) := by
    dsimp only [rSixteen]
    calc cr.mul (rFour cr) (rFour cr)
        = cr.mul (rFour cr) (cr.add (rTwo cr) (rTwo cr)) := by rw [h2]
      _ = cr.add (cr.mul (rFour cr) (rTwo cr)) (cr.mul (rFour cr) (rTwo cr)) := cr.mul_add _ _ _
      _ = cr.add (cr.add (rFour cr) (rFour cr)) (cr.add (rFour cr) (rFour cr)) := by rw [h42]
  have h32 : cr.mul (rThree cr) (rTwo cr) = cr.add (rFour cr) (rTwo cr) := by
    dsimp only [rThree]
    rw [cr.add_mul, cr.one_mul]
    rfl
  have h9 : rNine cr = cr.add (cr.add (rFour cr) (rTwo cr)) (rThree cr) := by
    dsimp only [rNine]
    calc cr.mul (rThree cr) (rThree cr)
        = cr.mul (rThree cr) (cr.add (rTwo cr) cr.one) := rfl
      _ = cr.add (cr.mul (rThree cr) (rTwo cr)) (rThree cr) := by rw [cr.mul_add, cr.mul_one]
      _ = cr.add (cr.add (rFour cr) (rTwo cr)) (rThree cr) := by rw [h32]
  have h33 : cr.add (rThree cr) (rThree cr) = cr.add (rFour cr) (rTwo cr) := by
    dsimp only [rThree]
    calc cr.add (cr.add (rTwo cr) cr.one) (cr.add (rTwo cr) cr.one)
        = cr.add (rTwo cr) (cr.add cr.one (cr.add (rTwo cr) cr.one)) := cr.add_assoc _ _ _
      _ = cr.add (rTwo cr) (cr.add (rTwo cr) (cr.add cr.one cr.one)) := by
            rw [← cr.add_assoc cr.one (rTwo cr) cr.one, cr.add_comm cr.one (rTwo cr), cr.add_assoc]
      _ = cr.add (cr.add (rTwo cr) (rTwo cr)) (rTwo cr) := by
            rw [← cr.add_assoc]; rfl
      _ = cr.add (rFour cr) (rTwo cr) := by rw [← h2]
  rw [h9, h16]
  dsimp only [rSeven]
  rw [cr.add_assoc (rFour cr) (rThree cr),
      cr.add_comm (rThree cr) (cr.add (cr.add (rFour cr) (rTwo cr)) (rThree cr)),
      cr.add_assoc (cr.add (rFour cr) (rTwo cr)) (rThree cr) (rThree cr),
      h33]
  calc cr.add (rFour cr) (cr.add (cr.add (rFour cr) (rTwo cr)) (cr.add (rFour cr) (rTwo cr)))
      = cr.add (rFour cr) (cr.add (rFour cr) (cr.add (rTwo cr) (cr.add (rFour cr) (rTwo cr)))) := by
          rw [cr.add_assoc (rFour cr) (rTwo cr)]
    _ = cr.add (rFour cr) (cr.add (rFour cr) (cr.add (rFour cr) (cr.add (rTwo cr) (rTwo cr)))) := by
          rw [← cr.add_assoc (rTwo cr) (rFour cr) (rTwo cr), cr.add_comm (rTwo cr) (rFour cr),
              cr.add_assoc (rFour cr) (rTwo cr) (rTwo cr)]
    _ = cr.add (rFour cr) (cr.add (rFour cr) (cr.add (rFour cr) (rFour cr))) := by rw [← h2]
    _ = cr.add (cr.add (rFour cr) (rFour cr)) (cr.add (rFour cr) (rFour cr)) := by
          rw [← cr.add_assoc (rFour cr) (rFour cr)]

end OCR

-- =========================================================================
-- SECTION 2: Exact 3-Grid Matching (a1 : a2 : a3 = 6 : 4 : 3) & Symanzik O(a^2)
-- =========================================================================

/-- Exact integer matching identities across Grid 1 (L=12, R in {2,4}, t1=2, n_APE in {4,8,12,16}),
    Grid 2 (L=18, R in {3,6}, t1=3, n_APE in {9,18,27,36}), and
    Grid 3 (L=24, R in {4,8}, t1=4, n_APE in {16,32,48,64}). -/
theorem grid3_exact_scale_ratios :
    24 = 2 * 12 ∧ 3 * 24 = 4 * 18 ∧
    4 = 2 * 2 ∧ 8 = 2 * 4 ∧ 3 * 4 = 4 * 3 ∧ 3 * 8 = 4 * 6 ∧
    16 = 4 * 4 ∧ 32 = 4 * 8 ∧ 48 = 4 * 12 ∧ 64 = 4 * 16 ∧
    9 * 16 = 16 * 9 ∧ 9 * 32 = 16 * 18 ∧ 9 * 48 = 16 * 27 ∧ 9 * 64 = 16 * 36 := by
  decide

/-- 3-Grid Physical Separation Invariance: when `a1 = 2 * a3` and `tau3 = 2 * tau1`,
    Grid 1 and Grid 3 evaluate at identical physical Euclidean separation `a1 * tau1 = a3 * tau3`
    (`0.493 r0` for `(tau1, tau3) = (2, 4)`). -/
theorem physical_separation_g1_g3_invariance {R : Type} (cr : CommRing R)
    (a1 a3 tau1 tau3 : R)
    (ha : a1 = cr.mul (rTwo cr) a3)
    (ht : tau3 = cr.mul (rTwo cr) tau1) :
    cr.mul a1 tau1 = cr.mul a3 tau3 := by
  calc cr.mul a1 tau1
      = cr.mul (cr.mul (rTwo cr) a3) tau1 := by rw [ha]
    _ = cr.mul (rTwo cr) (cr.mul a3 tau1) := cr.mul_assoc _ _ _
    _ = cr.mul (rTwo cr) (cr.mul tau1 a3) := by rw [cr.mul_comm a3 tau1]
    _ = cr.mul (cr.mul (rTwo cr) tau1) a3 := (cr.mul_assoc _ _ _).symm
    _ = cr.mul tau3 a3 := by rw [ht]
    _ = cr.mul a3 tau3 := cr.mul_comm _ _

/-- 3-Grid Physical Separation Invariance (Grid 2 vs Grid 3): when `4 * a3 = 3 * a2`
    and `3 * tau3 = 4 * tau2`, Grid 2 and Grid 3 share `a2 * tau2 = a3 * tau3`. -/
theorem physical_separation_g2_g3_invariance {K : Type} (O : OrderedCommRing K)
    (a2 a3 tau2 tau3 : K)
    (ha : O.cr.mul (rFour O.cr) a3 = O.cr.mul (rThree O.cr) a2)
    (ht : O.cr.mul (rThree O.cr) tau3 = O.cr.mul (rFour O.cr) tau2) :
    O.cr.mul a2 tau2 = O.cr.mul a3 tau3 := by
  have hscaled : O.cr.mul (rFour O.cr) (O.cr.mul a3 tau3) =
                 O.cr.mul (rFour O.cr) (O.cr.mul a2 tau2) := by
    calc O.cr.mul (rFour O.cr) (O.cr.mul a3 tau3)
        = O.cr.mul (O.cr.mul (rFour O.cr) a3) tau3 := by rw [← O.cr.mul_assoc]
      _ = O.cr.mul (O.cr.mul (rThree O.cr) a2) tau3 := by rw [ha]
      _ = O.cr.mul (rThree O.cr) (O.cr.mul a2 tau3) := O.cr.mul_assoc _ _ _
      _ = O.cr.mul (rThree O.cr) (O.cr.mul tau3 a2) := by rw [O.cr.mul_comm a2 tau3]
      _ = O.cr.mul (O.cr.mul (rThree O.cr) tau3) a2 := by rw [← O.cr.mul_assoc]
      _ = O.cr.mul (O.cr.mul (rFour O.cr) tau2) a2 := by rw [ht]
      _ = O.cr.mul (rFour O.cr) (O.cr.mul tau2 a2) := O.cr.mul_assoc _ _ _
      _ = O.cr.mul (rFour O.cr) (O.cr.mul a2 tau2) := by rw [O.cr.mul_comm tau2 a2]
  exact (OCR.mul_left_cancel_of_pos O (OCR.four_pos O) hscaled).symm

/-- Physical APE Diffusion Radius Squared Invariance (Grid 1 vs Grid 3):
    when `a1 = 2 * a3` and `n3 = 4 * n1`, `n1 * a1^2 = n3 * a3^2`. -/
theorem physical_smearing_g1_g3_invariance {R : Type} (cr : CommRing R)
    (a1 a3 n1 n3 : R)
    (ha : a1 = cr.mul (rTwo cr) a3)
    (hn : n3 = cr.mul (rFour cr) n1) :
    cr.mul n1 (rSq cr a1) = cr.mul n3 (rSq cr a3) := by
  have ha2 : rSq cr a1 = cr.mul (rFour cr) (rSq cr a3) := by
    rw [ha]
    dsimp only [rSq, rFour]
    exact (OCR.ring_mul_four_pair cr (rTwo cr) (rTwo cr) a3 a3).symm
  calc cr.mul n1 (rSq cr a1)
      = cr.mul n1 (cr.mul (rFour cr) (rSq cr a3)) := by rw [ha2]
    _ = cr.mul (cr.mul n1 (rFour cr)) (rSq cr a3) := (cr.mul_assoc _ _ _).symm
    _ = cr.mul (cr.mul (rFour cr) n1) (rSq cr a3) := by rw [cr.mul_comm n1 (rFour cr)]
    _ = cr.mul n3 (rSq cr a3) := by rw [hn]

/-- Symanzik O(a^2) Discretization Reduction (Grid 1 -> Grid 3):
    when `a1 = 2 * a3`, `4 * (a1^2 - a3^2) = 3 * a1^2` (eliminates 75% of leading O(a^2)). -/
theorem symanzik_o_a2_reduction_g1_to_g3 {R : Type} (cr : CommRing R) (a1 a3 : R)
    (ha : a1 = cr.mul (rTwo cr) a3) :
    cr.mul (rFour cr) (cr.sub (rSq cr a1) (rSq cr a3)) = cr.mul (rThree cr) (rSq cr a1) := by
  have ha2 : rSq cr a1 = cr.mul (rFour cr) (rSq cr a3) := by
    rw [ha]
    dsimp only [rSq, rFour]
    exact (OCR.ring_mul_four_pair cr (rTwo cr) (rTwo cr) a3 a3).symm
  rw [cr.sub_def, cr.mul_add, cr.mul_neg, ← ha2, ← cr.sub_def]
  rw [← OCR.three_plus_one_eq_four cr, cr.add_mul, cr.one_mul, OCR.sub_add_cancel]

/-- Symanzik O(a^2) Discretization Reduction (Grid 2 -> Grid 3):
    when `4 * a3 = 3 * a2`, `16 * (a2^2 - a3^2) = 7 * a2^2` (eliminates 7/16 = 43.75%). -/
theorem symanzik_o_a2_reduction_g2_to_g3 {R : Type} (cr : CommRing R) (a2 a3 : R)
    (ha : cr.mul (rFour cr) a3 = cr.mul (rThree cr) a2) :
    cr.mul (rSixteen cr) (cr.sub (rSq cr a2) (rSq cr a3)) = cr.mul (rSeven cr) (rSq cr a2) := by
  have ha2 : cr.mul (rSixteen cr) (rSq cr a3) = cr.mul (rNine cr) (rSq cr a2) := by
    calc cr.mul (rSixteen cr) (rSq cr a3)
        = rSq cr (cr.mul (rFour cr) a3) := by
            dsimp only [rSixteen, rSq]
            exact OCR.ring_mul_four_pair cr (rFour cr) (rFour cr) a3 a3
      _ = rSq cr (cr.mul (rThree cr) a2) := by rw [ha]
      _ = cr.mul (rNine cr) (rSq cr a2) := by
            dsimp only [rNine, rSq]
            exact (OCR.ring_mul_four_pair cr (rThree cr) (rThree cr) a2 a2).symm
  rw [cr.sub_def, cr.mul_add, cr.mul_neg, ha2, ← cr.sub_def]
  rw [← OCR.seven_plus_nine_eq_sixteen cr, cr.add_mul, OCR.sub_add_cancel]

/-- Exact 3-Point Symanzik O(a^2) Collinearity Identity:
    for ANY linear scaling law `m(a) = c0 + c1 * a^2` evaluated at `a1 : a2 : a3 = 6 : 4 : 3`
    (`x1 = 36*u, x2 = 16*u, x3 = 9*u`), the exact residual `7 * m1 - 27 * m2 + 20 * m3 = 0`
    vanishes identically, and exact continuum recovery gives `3 * c0 = 4 * m3 - m1` and
    `7 * c0 = 16 * m3 - 9 * m2`. -/
theorem symanzik_3grid_collinearity_and_recovery_int (c0 c1 u : Int) :
    let m1 := c0 + c1 * (36 * u)
    let m2 := c0 + c1 * (16 * u)
    let m3 := c0 + c1 * (9 * u)
    (7 * m1 - 27 * m2 + 20 * m3 = 0) ∧
    (4 * m3 - m1 = 3 * c0) ∧
    (16 * m3 - 9 * m2 = 7 * c0) := by
  dsimp only
  have h1 : c1 * (36 * u) = 36 * (c1 * u) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 36, Int.mul_assoc]
  have h2 : c1 * (16 * u) = 16 * (c1 * u) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 16, Int.mul_assoc]
  have h3 : c1 * (9 * u) = 9 * (c1 * u) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 9, Int.mul_assoc]
  rw [h1, h2, h3]
  refine ⟨by omega, by omega, by omega⟩

-- =========================================================================
-- SECTION 3: Weighted Least-Squares 3-Point Continuum Extrapolation
-- =========================================================================

/-- Exact Lagrange Identity for the 3-Point WLS Normal-Equation Determinant:
    `S_w * S_wxx - S_wx^2 = w1*w2*(x1-x2)^2 + w1*w3*(x1-x3)^2 + w2*w3*(x2-x3)^2`. -/
theorem wls_3pt_det_lagrange_identity (w1 w2 w3 x1 x2 x3 : Int) :
    let sw := w1 + w2 + w3
    let swx := w1 * x1 + w2 * x2 + w3 * x3
    let swxx := w1 * (x1 * x1) + w2 * (x2 * x2) + w3 * (x3 * x3)
    sw * swxx - swx * swx =
      w1 * w2 * ((x1 - x2) * (x1 - x2)) +
      w1 * w3 * ((x1 - x3) * (x1 - x3)) +
      w2 * w3 * ((x2 - x3) * (x2 - x3)) := by
  dsimp only
  grind

/-- Strict Non-Singularity of 3-Point Continuum Extrapolation:
    for positive inverse-variance weights `w1, w2, w3 > 0` and strictly ordered squared
    spacings `x1 > x2 > x3`, the WLS determinant is strictly positive. -/
theorem wls_3pt_det_strictly_pos (w1 w2 w3 x1 x2 x3 : Int)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (h12 : x2 < x1) (h23 : x3 < x2) :
    let sw := w1 + w2 + w3
    let swx := w1 * x1 + w2 * x2 + w3 * x3
    let swxx := w1 * (x1 * x1) + w2 * (x2 * x2) + w3 * (x3 * x3)
    0 < sw * swxx - swx * swx := by
  dsimp only
  rw [wls_3pt_det_lagrange_identity w1 w2 w3 x1 x2 x3]
  have d12 : 0 < x1 - x2 := by omega
  have d13 : 0 < x1 - x3 := by omega
  have d23 : 0 < x2 - x3 := by omega
  have t1 : 0 < w1 * w2 * ((x1 - x2) * (x1 - x2)) :=
    Int.mul_pos (Int.mul_pos hw1 hw2) (Int.mul_pos d12 d12)
  have t2 : 0 < w1 * w3 * ((x1 - x3) * (x1 - x3)) :=
    Int.mul_pos (Int.mul_pos hw1 hw3) (Int.mul_pos d13 d13)
  have t3 : 0 < w2 * w3 * ((x2 - x3) * (x2 - x3)) :=
    Int.mul_pos (Int.mul_pos hw2 hw3) (Int.mul_pos d23 d23)
  omega

/-- Exact Unbiasedness of 3-Point WLS Continuum Intercept & Slope:
    whenever `y_k = c0 + c1 * x_k`, the normal equations recover `c0` and `c1` identically
    for any weights `w1, w2, w3`. -/
theorem wls_3pt_exact_recovery (w1 w2 w3 x1 x2 x3 c0 c1 : Int) :
    let y1 := c0 + c1 * x1
    let y2 := c0 + c1 * x2
    let y3 := c0 + c1 * x3
    let sw := w1 + w2 + w3
    let swx := w1 * x1 + w2 * x2 + w3 * x3
    let swy := w1 * y1 + w2 * y2 + w3 * y3
    let swxx := w1 * (x1 * x1) + w2 * (x2 * x2) + w3 * (x3 * x3)
    let swxy := w1 * (x1 * y1) + w2 * (x2 * y2) + w3 * (x3 * y3)
    let det := sw * swxx - swx * swx
    (swxx * swy - swx * swxy = c0 * det) ∧
    (sw * swxy - swx * swy = c1 * det) := by
  dsimp only
  constructor <;> grind

-- =========================================================================
-- SECTION 4: Reflection Positivity & Transitive 3-Grid Standardized Transfer
-- =========================================================================

theorem rp_bilinear_nonneg {K : Type} (O : OrderedCommRing K) (v : List K)
    (states : List (List K × K)) (tau : Nat)
    (hlam : ∀ s : List K × K, s ∈ states → O.le O.cr.zero s.2) :
    O.le O.cr.zero (rpSum O.cr v states tau) := by
  induction states with
  | nil => exact O.le_refl O.cr.zero
  | cons s rest ih =>
    rcases s with ⟨psi, lam⟩
    have hlam_s : O.le O.cr.zero lam := hlam (psi, lam) (by simp)
    have ih_rest := ih (fun s' hs' => hlam s' (by simp [hs']))
    have hterm : O.le O.cr.zero (rpTerm O.cr v psi lam tau) :=
      O.mul_nonneg (OCR.sq_nonneg O (dotK O.cr v psi)) (OCR.pow_nonneg O hlam_s tau)
    have hsum := OCR.add_le_add O hterm ih_rest
    rwa [O.cr.zero_add] at hsum

theorem gevp_rayleigh_ground_state_bound {K : Type} (O : OrderedCommRing K) (v : List K)
    (states : List (List K × K)) (t0 delta : Nat) (lam0 : K)
    (_hlam0 : O.le O.cr.zero lam0)
    (hstates : ∀ s : List K × K, s ∈ states → O.le O.cr.zero s.2 ∧ O.le s.2 lam0) :
    O.le (rpSum O.cr v states (t0 + delta))
         (O.cr.mul (rPow O.cr lam0 delta) (rpSum O.cr v states t0)) := by
  induction states with
  | nil =>
    change O.le O.cr.zero (O.cr.mul (rPow O.cr lam0 delta) O.cr.zero)
    rw [O.cr.mul_zero]
    exact O.le_refl O.cr.zero
  | cons s rest ih =>
    rcases s with ⟨psi, lam⟩
    have hs := hstates (psi, lam) (by simp)
    have ih_rest := ih (fun s' hs' => hstates s' (by simp [hs']))
    dsimp only [rpSum, rpTerm]
    rw [O.cr.mul_add]
    have hpow : O.le (rPow O.cr lam delta) (rPow O.cr lam0 delta) :=
      OCR.pow_le_pow_of_nonneg_le O hs.1 hs.2 delta
    have hnonneg : O.le O.cr.zero (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0)) :=
      O.mul_nonneg (OCR.sq_nonneg O (dotK O.cr v psi)) (OCR.pow_nonneg O hs.1 t0)
    have hterm : O.le (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam (t0 + delta)))
                      (O.cr.mul (rPow O.cr lam0 delta)
                        (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0))) := by
      rw [OCR.pow_add O.cr lam t0 delta, ← O.cr.mul_assoc,
          O.cr.mul_comm (rPow O.cr lam0 delta)]
      exact OCR.mul_le_mul_of_nonneg_left O hpow hnonneg
    exact OCR.add_le_add O hterm ih_rest

def TransferRel {R : Type} (cr : CommRing R) :
    List R → List R → List R → List R → List R → Prop
  | [], [], [], [], [] => True
  | a :: as, w1 :: w1s, w2 :: w2s, p1 :: p1s, p2 :: p2s =>
      (cr.mul a w2 = w1) ∧ (p2 = cr.mul a p1) ∧ TransferRel cr as w1s w2s p1s p2s
  | _, _, _, _, _ => False

theorem dotK_transfer_invariance {R : Type} (cr : CommRing R) :
    ∀ alpha w1 w2 psi1 psi2 : List R,
      TransferRel cr alpha w1 w2 psi1 psi2 →
      dotK cr w2 psi2 = dotK cr w1 psi1
  | [], [], [], [], [], _ => rfl
  | a :: as, w1 :: w1s, w2 :: w2s, p1 :: p1s, p2 :: p2s, ⟨hw, hp, hrest⟩ => by
    dsimp only [dotK]
    have hhead : cr.mul w2 p2 = cr.mul w1 p1 := by
      rw [hp, ← cr.mul_assoc, cr.mul_comm w2 a, hw]
    rw [hhead, dotK_transfer_invariance cr as w1s w2s p1s p2s hrest]
  | [], _ :: _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, h => False.elim h
  | _ :: _, _ :: _, [], _, _, h => False.elim h
  | _ :: _, _ :: _, _ :: _, [], _, h => False.elim h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], h => False.elim h

def MulList {R : Type} (cr : CommRing R) : List R → List R → List R
  | a :: as, b :: bs => cr.mul a b :: MulList cr as bs
  | _, _ => []

/-- Transitivity of Cross-Grid Standardized Weight Transfer (Grid 1 -> Grid 2 -> Grid 3):
    composing diagonal rescalings `alpha` (G1->G2) and `beta` (G2->G3) yields the exact
    direct G1->G3 transfer relation with composite scaling `alpha * beta`. -/
theorem transfer_rel_transitive {R : Type} (cr : CommRing R) :
    ∀ alpha beta w1 w2 w3 p1 p2 p3 : List R,
      TransferRel cr alpha w1 w2 p1 p2 →
      TransferRel cr beta w2 w3 p2 p3 →
      TransferRel cr (MulList cr alpha beta) w1 w3 p1 p3
  | [], [], [], [], [], [], [], [], _, _ => trivial
  | a :: as, b :: bs, w1 :: w1s, w2 :: w2s, w3 :: w3s, p1 :: p1s, p2 :: p2s, p3 :: p3s,
      ⟨hw12, hp12, hr12⟩, ⟨hw23, hp23, hr23⟩ => by
    refine ⟨?_, ?_, transfer_rel_transitive cr as bs w1s w2s w3s p1s p2s p3s hr12 hr23⟩
    · rw [cr.mul_assoc, hw23, hw12]
    · rw [hp23, hp12, ← cr.mul_assoc, cr.mul_comm b a]
  | [], _ :: _, w1, w2, w3, p1, p2, p3, h1, h2 => by
      cases w1 <;> cases w2 <;> cases w3 <;> cases p1 <;> cases p2 <;> cases p3 <;>
        first | exact False.elim h1 | exact False.elim h2
  | _ :: _, [], w1, w2, w3, p1, p2, p3, h1, h2 => by
      cases w1 <;> cases w2 <;> cases w3 <;> cases p1 <;> cases p2 <;> cases p3 <;>
        first | exact False.elim h1 | exact False.elim h2
  | _ :: _, _ :: _, [], _, _, _, _, _, h, _ => False.elim h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h, _ => False.elim h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, h => False.elim h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h, _ => False.elim h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => False.elim h

def ScaledStateTransfer {R : Type} (cr : CommRing R) (alpha w1 w2 : List R) :
    List (List R × R) → List (List R × R) → Prop
  | [], [] => True
  | (p1, l1) :: r1, (p2, l2) :: r2 =>
      (l2 = l1) ∧ TransferRel cr alpha w1 w2 p1 p2 ∧ ScaledStateTransfer cr alpha w1 w2 r1 r2
  | _, _ => False

/-- Transitive 3-Grid Zero-Shot Bilinear & Variational Invariance:
    applying Grid 1's frozen standardized eigenvector zero-shot to Grid 3 (via Grid 3
    discovery sigmas) preserves the exact correlator and ground-state Rayleigh bound. -/
theorem three_grid_zero_shot_transfer_invariance {K : Type} (O : OrderedCommRing K)
    (alpha beta w1 w2 w3 : List K) (t0 delta : Nat) (lam0 : K)
    (hlam0 : O.le O.cr.zero lam0) :
    ∀ s1 s2 s3 : List (List K × K),
      ScaledStateTransfer O.cr alpha w1 w2 s1 s2 →
      ScaledStateTransfer O.cr beta w2 w3 s2 s3 →
      (∀ s : List K × K, s ∈ s1 → O.le O.cr.zero s.2 ∧ O.le s.2 lam0) →
      (∀ tau : Nat, rpSum O.cr w3 s3 tau = rpSum O.cr w1 s1 tau) ∧
      O.le (rpSum O.cr w3 s3 (t0 + delta))
           (O.cr.mul (rPow O.cr lam0 delta) (rpSum O.cr w3 s3 t0)) := by
  have hchain : ∀ a b c : List (List K × K),
      ScaledStateTransfer O.cr alpha w1 w2 a b →
      ScaledStateTransfer O.cr beta w2 w3 b c →
      ∀ tau : Nat, rpSum O.cr w3 c tau = rpSum O.cr w1 a tau := by
    intro a
    induction a with
    | nil =>
      intro b c hab hbc tau
      cases b with
      | nil =>
        cases c with
        | nil => rfl
        | cons _ _ => exact False.elim hbc
      | cons _ _ => exact False.elim hab
    | cons x1 r1 ih =>
      intro b c hab hbc tau
      cases b with
      | nil => exact False.elim hab
      | cons x2 r2 =>
        cases c with
        | nil => exact False.elim hbc
        | cons x3 r3 =>
          rcases x1 with ⟨p1, l1⟩
          rcases x2 with ⟨p2, l2⟩
          rcases x3 with ⟨p3, l3⟩
          rcases hab with ⟨hl12, ht12, hr12⟩
          rcases hbc with ⟨hl23, ht23, hr23⟩
          have hd12 := dotK_transfer_invariance O.cr alpha w1 w2 p1 p2 ht12
          have hd23 := dotK_transfer_invariance O.cr beta w2 w3 p2 p3 ht23
          have hih := ih r2 r3 hr12 hr23 tau
          dsimp only [rpSum, rpTerm]
          rw [hd23, hd12, hl23, hl12, hih]
  intro s1 s2 s3 h12 h23 hbnd
  have heq := hchain s1 s2 s3 h12 h23
  have hray1 := gevp_rayleigh_ground_state_bound O w1 s1 t0 delta lam0 hlam0 hbnd
  refine ⟨heq, ?_⟩
  rw [heq (t0 + delta), heq t0]
  exact hray1

-- =========================================================================
-- SECTION 5: 3-Grid Monotonic Lattice-Mass Scaling & Madras-Sokal
-- =========================================================================

theorem two_grid_lattice_mass_shrinks {K : Type} (O : OrderedCommRing K)
    (inv_a1 inv_a2 am1 am2 m_phys : K)
    (ha1 : O.lt O.cr.zero inv_a1) (hfiner : O.lt inv_a1 inv_a2)
    (h2pos : O.lt O.cr.zero am2)
    (h1 : O.cr.mul inv_a1 am1 = m_phys) (h2 : O.cr.mul inv_a2 am2 = m_phys) :
    O.lt am2 am1 := by
  cases O.lt_or_ge am2 am1 with
  | inl hlt => exact hlt
  | inr hge =>
    have hmul1 := OCR.mul_lt_mul_of_pos_right O hfiner h2pos
    have hmul2 := OCR.mul_le_mul_of_nonneg_left O hge (O.le_of_lt ha1)
    rw [h2] at hmul1
    rw [h1] at hmul2
    exact False.elim (O.lt_irrefl m_phys (O.lt_of_le_of_lt hmul2 hmul1))

/-- 3-Grid Monotonic Lattice-Mass Scaling Law:
    for `0 < r0/a1 < r0/a2 < r0/a3` sharing a common physical mass `m_phys > 0`,
    raw lattice masses strictly decrease monotonically: `am3 < am2 < am1`. -/
theorem three_grid_monotonic_lattice_mass {K : Type} (O : OrderedCommRing K)
    (inv_a1 inv_a2 inv_a3 am1 am2 am3 m_phys : K)
    (ha1 : O.lt O.cr.zero inv_a1)
    (h12 : O.lt inv_a1 inv_a2) (h23 : O.lt inv_a2 inv_a3)
    (h2pos : O.lt O.cr.zero am2) (h3pos : O.lt O.cr.zero am3)
    (e1 : O.cr.mul inv_a1 am1 = m_phys)
    (e2 : O.cr.mul inv_a2 am2 = m_phys)
    (e3 : O.cr.mul inv_a3 am3 = m_phys) :
    O.lt am3 am2 ∧ O.lt am2 am1 := by
  have ha2 : O.lt O.cr.zero inv_a2 := OCR.lt_trans O ha1 h12
  exact ⟨two_grid_lattice_mass_shrinks O inv_a2 inv_a3 am2 am3 m_phys ha2 h23 h3pos e2 e3,
         two_grid_lattice_mass_shrinks O inv_a1 inv_a2 am1 am2 m_phys ha1 h12 h2pos e1 e2⟩

theorem madras_sokal_var_inflation {K : Type} (O : OrderedCommRing K)
    (varNaive twoTauInt : K)
    (hv : O.lt O.cr.zero varNaive) (ht : O.lt O.cr.one twoTauInt) :
    O.lt varNaive (O.cr.mul twoTauInt varNaive) := by
  have h := OCR.mul_lt_mul_of_pos_right O ht hv
  rwa [O.cr.one_mul] at h

-- =========================================================================
-- SECTION 6: Seven Broken-Model Negative Controls (neg_ctrl_*)
-- =========================================================================

/-- Negative Control 1: Using Grid 2's lag `tau3 = 3` instead of matched `tau3 = 4` on Grid 3
    at `a1 : a2 : a3 = 6 : 4 : 3` evaluates at strictly shorter physical separation (`9 < 12`). -/
theorem neg_ctrl_1_unmatched_grid3_lag_bias :
    let a1 : Int := 6
    let a3 : Int := 3
    let tau1 : Int := 2
    let tau3_bad : Int := 3
    a3 * tau3_bad < a1 * tau1 := by
  decide

/-- Negative Control 2: Scaling APE smearing linearly (`4 -> 8`) instead of quadratically
    (`4 -> 16`) at `s = 2:1` halves the physical smearing radius squared (`8*9 = 72 < 144 = 4*36`). -/
theorem neg_ctrl_2_linear_ape_scaling_fails_diffusion :
    let a1 : Int := 6
    let a3 : Int := 3
    let n1 : Int := 4
    let n3_linear : Int := 8
    n3_linear * (a3 * a3) < n1 * (a1 * a1) := by
  decide

/-- Negative Control 3: Transferring raw unstandardized Grid 1 weights directly onto Grid 3
    under diagonal operator renormalization `alpha = (1, 4)` destroys excited-state cancellation. -/
theorem neg_ctrl_3_raw_weight_transfer_g1_to_g3_fails :
    let w1_0 : Int := 1
    let w1_1 : Int := -1
    let psi1_0 : Int := 1
    let psi1_1 : Int := 1
    let a_0 : Int := 1
    let a_1 : Int := 4
    w1_0 * psi1_0 + w1_1 * psi1_1 = 0 ∧
    w1_0 * (a_0 * psi1_0) + w1_1 * (a_1 * psi1_1) ≠ 0 := by
  decide

/-- Negative Control 4: Collapsing all 3 spacings (`x1 = x2 = x3`) makes the 3-point WLS
    continuum extrapolation determinant vanish (`det = 0`), blocking `a^2 -> 0` inversion. -/
theorem neg_ctrl_4_collinear_a2_extrapolation_singular :
    let w1 : Int := 1
    let w2 : Int := 2
    let w3 : Int := 3
    let x : Int := 16
    let sw := w1 + w2 + w3
    let swx := w1 * x + w2 * x + w3 * x
    let swxx := w1 * (x * x) + w2 * (x * x) + w3 * (x * x)
    sw * swxx - swx * swx = 0 := by
  decide

/-- Negative Control 5: A pure O(a^4) curvature term (`m_k = x_k^2` at `x = 36, 16, 9`)
    violates the exact 3-point O(a^2) collinearity identity (`7*m1 - 27*m2 + 20*m3 = 3780 != 0`). -/
theorem neg_ctrl_5_o_a4_curvature_breaks_linear_identity :
    let m1 : Int := 36 * 36
    let m2 : Int := 16 * 16
    let m3 : Int := 9 * 9
    7 * m1 - 27 * m2 + 20 * m3 ≠ 0 := by
  decide

/-- Negative Control 6: Permitting negative spectral weights (`-3`) breaks the Osterwalder-Schrader
    GEVP Rayleigh ground-state bound (`lam0 * C(0) < C(1)`). -/
theorem neg_ctrl_6_nonpositive_spectral_weight_beats_ground_state :
    let lam0 : Int := 2
    let lam1 : Int := 1
    let c1 : Int := 3 * lam0 + (-3) * lam1
    let c0 : Int := 3 + (-3)
    lam0 * c0 < c1 := by
  decide

/-- Negative Control 7: Ignoring Madras-Sokal autocorrelation (`2 * tau_int = 12`) turns a
    stationary chain (`|z_corr|^2 = 4 < 9`) into a false-positive drift alarm (`|z_naive|^2 = 48 > 9`). -/
theorem neg_ctrl_7_naive_se_underestimates_autocorr_var :
    let driftSq : Int := 48
    let varNaive : Int := 1
    let twoTauInt : Int := 12
    let threshSq : Int := 9
    threshSq * varNaive < driftSq ∧ driftSq < threshSq * (twoTauInt * varNaive) := by
  decide

end Su3Grid3BlindTransferLaw

-- =========================================================================
-- SECTION 7: Exhaustive #print axioms Audit for Every Declared Theorem
-- =========================================================================

#print axioms Su3Grid3BlindTransferLaw.OCR.add_zero
#print axioms Su3Grid3BlindTransferLaw.OCR.zero_mul
#print axioms Su3Grid3BlindTransferLaw.OCR.neg_add_cancel
#print axioms Su3Grid3BlindTransferLaw.OCR.add_sub_cancel
#print axioms Su3Grid3BlindTransferLaw.OCR.sub_add_cancel
#print axioms Su3Grid3BlindTransferLaw.OCR.neg_mul_neg
#print axioms Su3Grid3BlindTransferLaw.OCR.ring_mul_four_pair
#print axioms Su3Grid3BlindTransferLaw.OCR.add_le_add_right
#print axioms Su3Grid3BlindTransferLaw.OCR.add_lt_add_right
#print axioms Su3Grid3BlindTransferLaw.OCR.add_le_add
#print axioms Su3Grid3BlindTransferLaw.OCR.add_lt_add
#print axioms Su3Grid3BlindTransferLaw.OCR.add_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.two_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.three_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.four_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.nine_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.sixteen_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.sub_nonneg_of_le
#print axioms Su3Grid3BlindTransferLaw.OCR.sub_pos_of_lt
#print axioms Su3Grid3BlindTransferLaw.OCR.le_of_sub_nonneg
#print axioms Su3Grid3BlindTransferLaw.OCR.lt_of_sub_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.neg_nonneg_of_nonpos
#print axioms Su3Grid3BlindTransferLaw.OCR.sq_nonneg
#print axioms Su3Grid3BlindTransferLaw.OCR.mul_le_mul_of_nonneg_left
#print axioms Su3Grid3BlindTransferLaw.OCR.mul_le_mul_of_nonneg_right
#print axioms Su3Grid3BlindTransferLaw.OCR.mul_lt_mul_of_pos_left
#print axioms Su3Grid3BlindTransferLaw.OCR.mul_lt_mul_of_pos_right
#print axioms Su3Grid3BlindTransferLaw.OCR.mul_left_cancel_of_pos
#print axioms Su3Grid3BlindTransferLaw.OCR.lt_trans
#print axioms Su3Grid3BlindTransferLaw.OCR.pow_nonneg
#print axioms Su3Grid3BlindTransferLaw.OCR.pow_le_pow_of_nonneg_le
#print axioms Su3Grid3BlindTransferLaw.OCR.pow_add
#print axioms Su3Grid3BlindTransferLaw.OCR.three_plus_one_eq_four
#print axioms Su3Grid3BlindTransferLaw.OCR.seven_plus_nine_eq_sixteen
#print axioms Su3Grid3BlindTransferLaw.grid3_exact_scale_ratios
#print axioms Su3Grid3BlindTransferLaw.physical_separation_g1_g3_invariance
#print axioms Su3Grid3BlindTransferLaw.physical_separation_g2_g3_invariance
#print axioms Su3Grid3BlindTransferLaw.physical_smearing_g1_g3_invariance
#print axioms Su3Grid3BlindTransferLaw.symanzik_o_a2_reduction_g1_to_g3
#print axioms Su3Grid3BlindTransferLaw.symanzik_o_a2_reduction_g2_to_g3
#print axioms Su3Grid3BlindTransferLaw.symanzik_3grid_collinearity_and_recovery_int
#print axioms Su3Grid3BlindTransferLaw.wls_3pt_det_lagrange_identity
#print axioms Su3Grid3BlindTransferLaw.wls_3pt_det_strictly_pos
#print axioms Su3Grid3BlindTransferLaw.wls_3pt_exact_recovery
#print axioms Su3Grid3BlindTransferLaw.rp_bilinear_nonneg
#print axioms Su3Grid3BlindTransferLaw.gevp_rayleigh_ground_state_bound
#print axioms Su3Grid3BlindTransferLaw.dotK_transfer_invariance
#print axioms Su3Grid3BlindTransferLaw.transfer_rel_transitive
#print axioms Su3Grid3BlindTransferLaw.three_grid_zero_shot_transfer_invariance
#print axioms Su3Grid3BlindTransferLaw.two_grid_lattice_mass_shrinks
#print axioms Su3Grid3BlindTransferLaw.three_grid_monotonic_lattice_mass
#print axioms Su3Grid3BlindTransferLaw.madras_sokal_var_inflation
#print axioms Su3Grid3BlindTransferLaw.neg_ctrl_1_unmatched_grid3_lag_bias
#print axioms Su3Grid3BlindTransferLaw.neg_ctrl_2_linear_ape_scaling_fails_diffusion
#print axioms Su3Grid3BlindTransferLaw.neg_ctrl_3_raw_weight_transfer_g1_to_g3_fails
#print axioms Su3Grid3BlindTransferLaw.neg_ctrl_4_collinear_a2_extrapolation_singular
#print axioms Su3Grid3BlindTransferLaw.neg_ctrl_5_o_a4_curvature_breaks_linear_identity
#print axioms Su3Grid3BlindTransferLaw.neg_ctrl_6_nonpositive_spectral_weight_beats_ground_state
#print axioms Su3Grid3BlindTransferLaw.neg_ctrl_7_naive_se_underestimates_autocorr_var
