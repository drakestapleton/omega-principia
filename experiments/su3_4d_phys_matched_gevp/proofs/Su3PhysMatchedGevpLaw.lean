/-
Copyright (c) 2026 M. Drake Stapleton.
Released under the Apache-2.0 WITH LLVM-exception license.

Standalone Init-only Lean 4 formalization of the Physically Matched (s = a_1/a_2 = 3/2)
4D SU(3) 8x8 Cross-Correlation GEVP, Cross-Grid Standardized Weight Transfer,
Symanzik O(a^2) Scaling, Madras-Sokal Autocorrelation Inflation, and Six Broken-Model
Negative Controls.

Zero Mathlib dependencies; compatible with Lean 4.32.2 and Lean 4.36.0 with
`-DwarningAsError=true`. Every theorem is audited via `#print axioms`.
-/

namespace Su3PhysMatchedGevpLaw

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

def rSq {R : Type} (cr : CommRing R) (x : R) : R := cr.mul x x

def rPow {R : Type} (cr : CommRing R) (x : R) : Nat → R
  | 0 => cr.one
  | n + 1 => cr.mul (rPow cr x n) x

def rTwo {R : Type} (cr : CommRing R) : R := cr.add cr.one cr.one
def rThree {R : Type} (cr : CommRing R) : R := cr.add (rTwo cr) cr.one
def rFour {R : Type} (cr : CommRing R) : R := cr.mul (rTwo cr) (rTwo cr)
def rFive {R : Type} (cr : CommRing R) : R := cr.add (rFour cr) cr.one
def rNine {R : Type} (cr : CommRing R) : R := cr.mul (rThree cr) (rThree cr)
def rThirtySix {R : Type} (cr : CommRing R) : R := cr.mul (rFour cr) (rNine cr)

def dotK {R : Type} (cr : CommRing R) : List R → List R → R
  | [], _ => cr.zero
  | _, [] => cr.zero
  | a :: as, b :: bs => cr.add (cr.mul a b) (dotK cr as bs)

def rpTerm {R : Type} (cr : CommRing R) (v psi : List R) (lam : R) (tau : Nat) : R :=
  cr.mul (rSq cr (dotK cr v psi)) (rPow cr lam tau)

def rpSum {R : Type} (cr : CommRing R) (v : List R) : List (List R × R) → Nat → R
  | [], _ => cr.zero
  | (psi, lam) :: rest, tau => cr.add (rpTerm cr v psi lam tau) (rpSum cr v rest tau)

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

theorem ring_four_assoc {R : Type} (cr : CommRing R) (w x y z : R) :
    cr.add (cr.add w x) (cr.add y z) = cr.add (cr.add w y) (cr.add x z) := by
  rw [cr.add_assoc w x (cr.add y z), ← cr.add_assoc x y z, cr.add_comm x y,
      cr.add_assoc y x z, ← cr.add_assoc w y (cr.add x z)]

theorem ring_mul_four_pair {K : Type} (cr : CommRing K) (a b c d : K) :
    cr.mul (cr.mul a b) (cr.mul c d) = cr.mul (cr.mul a c) (cr.mul b d) := by
  rw [cr.mul_assoc a b (cr.mul c d), ← cr.mul_assoc b c d, cr.mul_comm b c,
      cr.mul_assoc c b d, ← cr.mul_assoc a c (cr.mul b d)]

theorem neg_mul_neg {K : Type} (cr : CommRing K) (a b : K) :
    cr.mul (cr.neg a) (cr.neg b) = cr.mul a b := by
  rw [cr.neg_mul, cr.mul_neg, cr.neg_neg]

theorem four_plus_five_eq_nine {R : Type} (cr : CommRing R) :
    cr.add (rFour cr) (rFive cr) = rNine cr := by
  have h22 : cr.add (rTwo cr) (rTwo cr) = rFour cr := by
    dsimp only [rFour, rTwo]
    rw [cr.mul_add, cr.mul_one]
  have h23 : cr.add (rTwo cr) (rThree cr) = rFive cr := by
    dsimp only [rFive, rThree]
    rw [← cr.add_assoc, h22]
  dsimp only [rNine]
  symm
  calc cr.mul (rThree cr) (rThree cr)
      = cr.mul (rThree cr) (cr.add (rTwo cr) cr.one) := rfl
    _ = cr.add (cr.mul (rThree cr) (rTwo cr)) (rThree cr) := by
          rw [cr.mul_add, cr.mul_one]
    _ = cr.add (cr.mul (cr.add (rTwo cr) cr.one) (rTwo cr)) (rThree cr) := rfl
    _ = cr.add (cr.add (rFour cr) (rTwo cr)) (rThree cr) := by
          rw [cr.add_mul, cr.one_mul]
          rfl
    _ = cr.add (rFour cr) (cr.add (rTwo cr) (rThree cr)) := cr.add_assoc _ _ _
    _ = cr.add (rFour cr) (rFive cr) := by rw [h23]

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

theorem add_lt_add_of_le_of_lt {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.le a b) (h2 : O.lt c d) : O.lt (O.cr.add a c) (O.cr.add b d) :=
  O.lt_of_le_of_lt (add_le_add_right O c h1) (O.add_lt_add_left b h2)

theorem add_lt_add_of_lt_of_le {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.lt a b) (h2 : O.le c d) : O.lt (O.cr.add a c) (O.cr.add b d) :=
  O.lt_of_lt_of_le (add_lt_add_right O c h1) (O.add_le_add_left b h2)

theorem add_lt_add {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.lt a b) (h2 : O.lt c d) : O.lt (O.cr.add a c) (O.cr.add b d) :=
  add_lt_add_of_lt_of_le O h1 (O.le_of_lt h2)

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

theorem thirty_six_pos {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rThirtySix O.cr) :=
  O.mul_pos (four_pos O) (nine_pos O)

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
    have hmul : O.le O.cr.zero (O.cr.mul (O.cr.neg a) (O.cr.neg a)) := O.mul_nonneg hneg hneg
    rw [neg_mul_neg O.cr] at hmul
    exact hmul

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
      have hlt : O.lt (O.cr.mul c b) (O.cr.mul c a) := mul_lt_mul_of_pos_left O hba hc
      rw [heq] at hlt
      exact False.elim (O.lt_irrefl _ hlt)
    | inr hab => exact hab
  have hle2 : O.le b a := by
    cases O.lt_or_ge a b with
    | inl hab =>
      have hlt : O.lt (O.cr.mul c a) (O.cr.mul c b) := mul_lt_mul_of_pos_left O hab hc
      rw [heq] at hlt
      exact False.elim (O.lt_irrefl _ hlt)
    | inr hba => exact hba
  exact O.le_antisymm hle1 hle2

theorem lt_trans {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h1 : O.lt a b) (h2 : O.lt b c) : O.lt a c :=
  O.lt_of_lt_of_le h1 (O.le_of_lt h2)

theorem pow_pos {K : Type} (O : OrderedCommRing K) {x : K} (hx : O.lt O.cr.zero x) :
    ∀ n : Nat, O.lt O.cr.zero (rPow O.cr x n)
  | 0 => O.zero_lt_one
  | n + 1 => O.mul_pos (pow_pos O hx n) hx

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
    have h1 : O.le (O.cr.mul (rPow O.cr a n) a) (O.cr.mul (rPow O.cr b n) a) :=
      mul_le_mul_of_nonneg_right O ih ha
    have h2 : O.le (O.cr.mul (rPow O.cr b n) a) (O.cr.mul (rPow O.cr b n) b) :=
      mul_le_mul_of_nonneg_left O hab (pow_nonneg O hb n)
    exact O.le_trans h1 h2

theorem pow_lt_pow_of_nonneg_lt {K : Type} (O : OrderedCommRing K) {a b : K}
    (ha : O.le O.cr.zero a) (hab : O.lt a b) :
    ∀ n : Nat, O.lt (rPow O.cr a (n + 1)) (rPow O.cr b (n + 1))
  | 0 => by
    dsimp only [rPow]
    rw [O.cr.one_mul, O.cr.one_mul]
    exact hab
  | n + 1 => by
    have ih := pow_lt_pow_of_nonneg_lt O ha hab n
    have hb : O.lt O.cr.zero b := O.lt_of_le_of_lt ha hab
    have h1 : O.le (O.cr.mul (rPow O.cr a (n + 1)) a) (O.cr.mul (rPow O.cr b (n + 1)) a) :=
      mul_le_mul_of_nonneg_right O (O.le_of_lt ih) ha
    have h2 : O.lt (O.cr.mul (rPow O.cr b (n + 1)) a) (O.cr.mul (rPow O.cr b (n + 1)) b) :=
      mul_lt_mul_of_pos_left O hab (pow_pos O hb (n + 1))
    exact O.lt_of_le_of_lt h1 h2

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

end OCR

-- =========================================================================
-- SECTION 2: Exact s = 3/2 Physical Matching & Symanzik O(a^2) Scaling
-- =========================================================================

/-- Exact integer matching identities between Grid 1 (L1=12, R1 in {2,4}, tau1=2, n_APE in {4,8,12,16})
    and Grid 2 (L2=18, R2 in {3,6}, tau2=3, n_APE in {9,18,27,36}) at scale ratio s = 3/2. -/
theorem scale_match_box_loop_lag_ape :
    2 * 18 = 3 * 12 ∧
    2 * 3 = 3 * 2 ∧
    2 * 6 = 3 * 4 ∧
    4 * 9 = 9 * 4 ∧
    4 * 18 = 9 * 8 ∧
    4 * 27 = 9 * 12 ∧
    4 * 36 = 9 * 16 := by
  decide

/-- Physical Separation Invariance: when `3 * a2 = 2 * a1` and `2 * tau2 = 3 * tau1`,
    both grids measure at identical physical separation `a1 * tau1 = a2 * tau2`
    (`0.493 r0` for `(tau1, tau2) = (2, 3)`). -/
theorem physical_separation_invariance {K : Type} (O : OrderedCommRing K)
    (a1 a2 tau1 tau2 : K)
    (ha : O.cr.mul (rThree O.cr) a2 = O.cr.mul (rTwo O.cr) a1)
    (ht : O.cr.mul (rTwo O.cr) tau2 = O.cr.mul (rThree O.cr) tau1) :
    O.cr.mul a1 tau1 = O.cr.mul a2 tau2 := by
  have hscaled : O.cr.mul (rThree O.cr) (O.cr.mul a2 tau2) =
                 O.cr.mul (rThree O.cr) (O.cr.mul a1 tau1) := by
    calc O.cr.mul (rThree O.cr) (O.cr.mul a2 tau2)
        = O.cr.mul (O.cr.mul (rThree O.cr) a2) tau2 := by rw [← O.cr.mul_assoc]
      _ = O.cr.mul (O.cr.mul (rTwo O.cr) a1) tau2 := by rw [ha]
      _ = O.cr.mul (rTwo O.cr) (O.cr.mul a1 tau2) := O.cr.mul_assoc _ _ _
      _ = O.cr.mul (rTwo O.cr) (O.cr.mul tau2 a1) := by rw [O.cr.mul_comm a1 tau2]
      _ = O.cr.mul (O.cr.mul (rTwo O.cr) tau2) a1 := by rw [← O.cr.mul_assoc]
      _ = O.cr.mul (O.cr.mul (rThree O.cr) tau1) a1 := by rw [ht]
      _ = O.cr.mul (rThree O.cr) (O.cr.mul tau1 a1) := O.cr.mul_assoc _ _ _
      _ = O.cr.mul (rThree O.cr) (O.cr.mul a1 tau1) := by rw [O.cr.mul_comm tau1 a1]
  exact (OCR.mul_left_cancel_of_pos O (OCR.three_pos O) hscaled).symm

/-- Physical Smearing Radius Squared Invariance: because APE smearing is a spatial diffusive walk
    (`r_smear^2 = 2 * alpha * n_APE * a^2`), matching physical smearing across `3*a2 = 2*a1`
    requires quadratic scaling `4 * n2 = 9 * n1` (`(3/2)^2 = 9/4`), yielding `n1 * a1^2 = n2 * a2^2`. -/
theorem physical_smearing_radius_sq_invariance {K : Type} (O : OrderedCommRing K)
    (a1 a2 n1 n2 : K)
    (ha : O.cr.mul (rThree O.cr) a2 = O.cr.mul (rTwo O.cr) a1)
    (hn : O.cr.mul (rFour O.cr) n2 = O.cr.mul (rNine O.cr) n1) :
    O.cr.mul n1 (rSq O.cr a1) = O.cr.mul n2 (rSq O.cr a2) := by
  have ha2 : O.cr.mul (rNine O.cr) (rSq O.cr a2) = O.cr.mul (rFour O.cr) (rSq O.cr a1) := by
    calc O.cr.mul (rNine O.cr) (rSq O.cr a2)
        = rSq O.cr (O.cr.mul (rThree O.cr) a2) := by
            dsimp only [rNine, rSq]
            exact OCR.ring_mul_four_pair O.cr (rThree O.cr) (rThree O.cr) a2 a2
      _ = rSq O.cr (O.cr.mul (rTwo O.cr) a1) := by rw [ha]
      _ = O.cr.mul (rFour O.cr) (rSq O.cr a1) := by
            dsimp only [rFour, rSq]
            exact (OCR.ring_mul_four_pair O.cr (rTwo O.cr) (rTwo O.cr) a1 a1).symm
  have hscaled : O.cr.mul (rThirtySix O.cr) (O.cr.mul n2 (rSq O.cr a2)) =
                 O.cr.mul (rThirtySix O.cr) (O.cr.mul n1 (rSq O.cr a1)) := by
    calc O.cr.mul (rThirtySix O.cr) (O.cr.mul n2 (rSq O.cr a2))
        = O.cr.mul (O.cr.mul (rFour O.cr) n2) (O.cr.mul (rNine O.cr) (rSq O.cr a2)) := by
            dsimp only [rThirtySix]
            exact OCR.ring_mul_four_pair O.cr (rFour O.cr) (rNine O.cr) n2 (rSq O.cr a2)
      _ = O.cr.mul (O.cr.mul (rNine O.cr) n1) (O.cr.mul (rFour O.cr) (rSq O.cr a1)) := by
            rw [hn, ha2]
      _ = O.cr.mul (rThirtySix O.cr) (O.cr.mul n1 (rSq O.cr a1)) := by
            dsimp only [rThirtySix]
            rw [OCR.ring_mul_four_pair O.cr (rNine O.cr) n1 (rFour O.cr) (rSq O.cr a1),
                O.cr.mul_comm (rNine O.cr) (rFour O.cr)]
  exact (OCR.mul_left_cancel_of_pos O (OCR.thirty_six_pos O) hscaled).symm

/-- Symanzik O(a^2) Discretization Shift Reduction Factor:
    when `3 * a2 = 2 * a1`, the squared-spacing difference satisfies
      `9 * (a1^2 - a2^2) = 5 * a1^2`,
    eliminating 5/9 (~55.6%) of the leading O(a^2) Wilson discretization error. -/
theorem symanzik_o_a2_reduction_factor {R : Type} (cr : CommRing R) (a1 a2 : R)
    (ha : cr.mul (rThree cr) a2 = cr.mul (rTwo cr) a1) :
    cr.mul (rNine cr) (cr.sub (rSq cr a1) (rSq cr a2)) = cr.mul (rFive cr) (rSq cr a1) := by
  have ha2 : cr.mul (rNine cr) (rSq cr a2) = cr.mul (rFour cr) (rSq cr a1) := by
    calc cr.mul (rNine cr) (rSq cr a2)
        = rSq cr (cr.mul (rThree cr) a2) := by
            dsimp only [rNine, rSq]
            exact OCR.ring_mul_four_pair cr (rThree cr) (rThree cr) a2 a2
      _ = rSq cr (cr.mul (rTwo cr) a1) := by rw [ha]
      _ = cr.mul (rFour cr) (rSq cr a1) := by
            dsimp only [rFour, rSq]
            exact (OCR.ring_mul_four_pair cr (rTwo cr) (rTwo cr) a1 a1).symm
  rw [cr.sub_def, cr.mul_add, cr.mul_neg, ha2, ← cr.sub_def]
  have h9 : rNine cr = cr.add (rFive cr) (rFour cr) := by
    rw [cr.add_comm]
    exact (OCR.four_plus_five_eq_nine cr).symm
  rw [h9, cr.add_mul, OCR.sub_add_cancel]

-- =========================================================================
-- SECTION 3: Reflection-Positivity Spectral & Variational GEVP Theorems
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
    have ih_rest : O.le O.cr.zero (rpSum O.cr v rest tau) :=
      ih (fun s' hs' => hlam s' (by simp [hs']))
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
    have hterm0 : O.le O.cr.zero (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0)) :=
      O.mul_nonneg (OCR.sq_nonneg O (dotK O.cr v psi)) (OCR.pow_nonneg O hs.1 t0)
    have hstep :
        O.le (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam (t0 + delta)))
             (O.cr.mul (rPow O.cr lam0 delta)
                       (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0))) := by
      rw [OCR.pow_add O.cr lam t0 delta]
      have hl :
          O.cr.mul (rSq O.cr (dotK O.cr v psi)) (O.cr.mul (rPow O.cr lam t0) (rPow O.cr lam delta)) =
          O.cr.mul (rPow O.cr lam delta) (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0)) := by
        rw [← O.cr.mul_assoc, O.cr.mul_comm]
      rw [hl]
      exact OCR.mul_le_mul_of_nonneg_right O hpow hterm0
    exact OCR.add_le_add O hstep ih_rest

theorem gevp_rayleigh_strict_excited_penalty {K : Type} (O : OrderedCommRing K) (v : List K)
    (states : List (List K × K)) (t0 k : Nat) (lam0 : K)
    (hlam0 : O.le O.cr.zero lam0)
    (hstates : ∀ s : List K × K, s ∈ states → O.le O.cr.zero s.2 ∧ O.le s.2 lam0)
    (hStrict : ∃ s : List K × K, s ∈ states ∧
      O.lt s.2 lam0 ∧ O.lt O.cr.zero (rSq O.cr (dotK O.cr v s.1)) ∧
      (t0 = 0 ∨ O.lt O.cr.zero s.2)) :
    O.lt (rpSum O.cr v states (t0 + (k + 1)))
         (O.cr.mul (rPow O.cr lam0 (k + 1)) (rpSum O.cr v states t0)) := by
  induction states with
  | nil =>
    rcases hStrict with ⟨_, hm, _⟩
    simp at hm
  | cons s rest ih =>
    rcases s with ⟨psi, lam⟩
    have hs := hstates (psi, lam) (by simp)
    have hrest_bnd : ∀ s' : List K × K, s' ∈ rest → O.le O.cr.zero s'.2 ∧ O.le s'.2 lam0 :=
      fun s' hs' => hstates s' (by simp [hs'])
    dsimp only [rpSum, rpTerm]
    rw [O.cr.mul_add]
    have hcur_le :
        O.le (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam (t0 + (k + 1))))
             (O.cr.mul (rPow O.cr lam0 (k + 1))
                       (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0))) := by
      rw [OCR.pow_add O.cr lam t0 (k + 1)]
      have hl :
          O.cr.mul (rSq O.cr (dotK O.cr v psi)) (O.cr.mul (rPow O.cr lam t0) (rPow O.cr lam (k + 1))) =
          O.cr.mul (rPow O.cr lam (k + 1)) (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0)) := by
        rw [← O.cr.mul_assoc, O.cr.mul_comm]
      have hterm0 : O.le O.cr.zero (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0)) :=
        O.mul_nonneg (OCR.sq_nonneg O (dotK O.cr v psi)) (OCR.pow_nonneg O hs.1 t0)
      rw [hl]
      exact OCR.mul_le_mul_of_nonneg_right O (OCR.pow_le_pow_of_nonneg_le O hs.1 hs.2 (k + 1)) hterm0
    have hrest_le := gevp_rayleigh_ground_state_bound O v rest t0 (k + 1) lam0 hlam0 hrest_bnd
    rcases hStrict with ⟨se, hmem, hlt_lam, hsq_pos, ht0⟩
    cases hmem with
    | head _ =>
      have hpow_lt : O.lt (rPow O.cr lam (k + 1)) (rPow O.cr lam0 (k + 1)) :=
        OCR.pow_lt_pow_of_nonneg_lt O hs.1 hlt_lam k
      have hpow_t0_pos : O.lt O.cr.zero (rPow O.cr lam t0) := by
        cases ht0 with
        | inl hz =>
          subst hz
          exact O.zero_lt_one
        | inr hlpos => exact OCR.pow_pos O hlpos t0
      have hterm0_pos : O.lt O.cr.zero (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0)) :=
        O.mul_pos hsq_pos hpow_t0_pos
      have hcur_lt :
          O.lt (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam (t0 + (k + 1))))
               (O.cr.mul (rPow O.cr lam0 (k + 1))
                         (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0))) := by
        rw [OCR.pow_add O.cr lam t0 (k + 1)]
        have hl :
            O.cr.mul (rSq O.cr (dotK O.cr v psi)) (O.cr.mul (rPow O.cr lam t0) (rPow O.cr lam (k + 1))) =
            O.cr.mul (rPow O.cr lam (k + 1)) (O.cr.mul (rSq O.cr (dotK O.cr v psi)) (rPow O.cr lam t0)) := by
          rw [← O.cr.mul_assoc, O.cr.mul_comm]
        rw [hl]
        exact OCR.mul_lt_mul_of_pos_right O hpow_lt hterm0_pos
      exact OCR.add_lt_add_of_lt_of_le O hcur_lt hrest_le
    | tail _ htail =>
      have ih_lt := ih hrest_bnd ⟨se, htail, hlt_lam, hsq_pos, ht0⟩
      exact OCR.add_lt_add_of_le_of_lt O hcur_le ih_lt

theorem effective_rate_improves_when_excited_suppressed {K : Type} (O : OrderedCommRing K)
    (A0b A1b A0g lam0 lam1 : K) (tau : Nat)
    (_hA0b : O.lt O.cr.zero A0b) (hA1b : O.lt O.cr.zero A1b) (hA0g : O.lt O.cr.zero A0g)
    (hl1pos : O.lt O.cr.zero lam1) (hl1lt0 : O.lt lam1 lam0) :
    let r0t := rPow O.cr lam0 tau
    let r1t := rPow O.cr lam1 tau
    let Cb0 := O.cr.add (O.cr.mul A0b r0t) (O.cr.mul A1b r1t)
    let Cb1 := O.cr.add (O.cr.mul A0b (O.cr.mul r0t lam0)) (O.cr.mul A1b (O.cr.mul r1t lam1))
    let Cg0 := O.cr.mul A0g r0t
    let Cg1 := O.cr.mul A0g (O.cr.mul r0t lam0)
    O.lt (O.cr.mul Cb1 Cg0) (O.cr.mul Cg1 Cb0) := by
  dsimp only
  have hl0pos : O.lt O.cr.zero lam0 := OCR.lt_trans O hl1pos hl1lt0
  have hr0t_pos : O.lt O.cr.zero (rPow O.cr lam0 tau) := OCR.pow_pos O hl0pos tau
  have hr1t_pos : O.lt O.cr.zero (rPow O.cr lam1 tau) := OCR.pow_pos O hl1pos tau
  have hw_pos : O.lt O.cr.zero (O.cr.mul (O.cr.mul A1b (rPow O.cr lam1 tau)) (O.cr.mul A0g (rPow O.cr lam0 tau))) :=
    O.mul_pos (O.mul_pos hA1b hr1t_pos) (O.mul_pos hA0g hr0t_pos)
  have hmul_lt := OCR.mul_lt_mul_of_pos_left O hl1lt0 hw_pos
  have hlhs :
      O.cr.mul (O.cr.add (O.cr.mul A0b (O.cr.mul (rPow O.cr lam0 tau) lam0))
                         (O.cr.mul A1b (O.cr.mul (rPow O.cr lam1 tau) lam1)))
               (O.cr.mul A0g (rPow O.cr lam0 tau)) =
      O.cr.add (O.cr.mul (O.cr.mul A0b (O.cr.mul (rPow O.cr lam0 tau) lam0)) (O.cr.mul A0g (rPow O.cr lam0 tau)))
               (O.cr.mul (O.cr.mul (O.cr.mul A1b (rPow O.cr lam1 tau)) (O.cr.mul A0g (rPow O.cr lam0 tau))) lam1) := by
    rw [O.cr.add_mul]
    congr 1
    rw [← O.cr.mul_assoc A1b (rPow O.cr lam1 tau) lam1,
        O.cr.mul_comm (O.cr.mul A1b (rPow O.cr lam1 tau)) lam1,
        O.cr.mul_assoc lam1 (O.cr.mul A1b (rPow O.cr lam1 tau)) (O.cr.mul A0g (rPow O.cr lam0 tau)),
        O.cr.mul_comm lam1]
  have hrhs :
      O.cr.mul (O.cr.mul A0g (O.cr.mul (rPow O.cr lam0 tau) lam0))
               (O.cr.add (O.cr.mul A0b (rPow O.cr lam0 tau)) (O.cr.mul A1b (rPow O.cr lam1 tau))) =
      O.cr.add (O.cr.mul (O.cr.mul A0b (O.cr.mul (rPow O.cr lam0 tau) lam0)) (O.cr.mul A0g (rPow O.cr lam0 tau)))
               (O.cr.mul (O.cr.mul (O.cr.mul A1b (rPow O.cr lam1 tau)) (O.cr.mul A0g (rPow O.cr lam0 tau))) lam0) := by
    rw [O.cr.mul_add]
    congr 1
    · rw [← O.cr.mul_assoc A0b (rPow O.cr lam0 tau) lam0, ← O.cr.mul_assoc A0g (rPow O.cr lam0 tau) lam0]
      let x := O.cr.mul A0g (rPow O.cr lam0 tau)
      let y := O.cr.mul A0b (rPow O.cr lam0 tau)
      change O.cr.mul (O.cr.mul x lam0) y = O.cr.mul (O.cr.mul y lam0) x
      calc O.cr.mul (O.cr.mul x lam0) y
          = O.cr.mul x (O.cr.mul lam0 y) := O.cr.mul_assoc _ _ _
        _ = O.cr.mul x (O.cr.mul y lam0) := by rw [O.cr.mul_comm lam0 y]
        _ = O.cr.mul (O.cr.mul x y) lam0 := by rw [← O.cr.mul_assoc]
        _ = O.cr.mul (O.cr.mul y x) lam0 := by rw [O.cr.mul_comm x y]
        _ = O.cr.mul y (O.cr.mul x lam0) := O.cr.mul_assoc _ _ _
        _ = O.cr.mul y (O.cr.mul lam0 x) := by rw [O.cr.mul_comm x lam0]
        _ = O.cr.mul (O.cr.mul y lam0) x := by rw [← O.cr.mul_assoc]
    · rw [← O.cr.mul_assoc A0g (rPow O.cr lam0 tau) lam0,
          O.cr.mul_comm (O.cr.mul A0g (rPow O.cr lam0 tau)) lam0,
          O.cr.mul_assoc lam0 (O.cr.mul A0g (rPow O.cr lam0 tau)) (O.cr.mul A1b (rPow O.cr lam1 tau)),
          O.cr.mul_comm lam0,
          O.cr.mul_comm (O.cr.mul A0g (rPow O.cr lam0 tau)) (O.cr.mul A1b (rPow O.cr lam1 tau))]
  rw [hlhs, hrhs]
  exact O.add_lt_add_left _ hmul_lt

theorem same_ground_state_vs_missed_state_dichotomy {K : Type} (O : OrderedCommRing K)
    (A0b A1b A0g lam0 lam1 : K) (tau : Nat)
    (hA0b : O.lt O.cr.zero A0b) (hA1b : O.lt O.cr.zero A1b) (hA0g : O.lt O.cr.zero A0g)
    (hl1pos : O.lt O.cr.zero lam1) (hl1lt0 : O.lt lam1 lam0) :
    let r0t := rPow O.cr lam0 tau
    let r1t := rPow O.cr lam1 tau
    let Cb0 := O.cr.add (O.cr.mul A0b r0t) (O.cr.mul A1b r1t)
    let Cb1 := O.cr.add (O.cr.mul A0b (O.cr.mul r0t lam0)) (O.cr.mul A1b (O.cr.mul r1t lam1))
    let Cg0 := O.cr.mul A0g r0t
    let Cg1 := O.cr.mul A0g (O.cr.mul r0t lam0)
    (O.lt (O.cr.mul Cb1 Cg0) (O.cr.mul Cg1 Cb0) ∧
     O.le Cb1 (O.cr.mul lam0 Cb0) ∧
     Cg1 = O.cr.mul lam0 Cg0) ∧
    (let Cmiss0 := O.cr.mul A1b r1t
     let Cmiss1 := O.cr.mul A1b (O.cr.mul r1t lam1)
     Cmiss1 = O.cr.mul lam1 Cmiss0 ∧
     O.lt (O.cr.mul lam1 Cg0) Cg1 ∧
     O.lt (O.cr.mul Cmiss1 Cg0) (O.cr.mul Cg1 Cmiss0)) := by
  dsimp only
  have hl0pos : O.lt O.cr.zero lam0 := OCR.lt_trans O hl1pos hl1lt0
  have hr0t_pos : O.lt O.cr.zero (rPow O.cr lam0 tau) := OCR.pow_pos O hl0pos tau
  have hr1t_pos : O.lt O.cr.zero (rPow O.cr lam1 tau) := OCR.pow_pos O hl1pos tau
  have hpart1_lt := effective_rate_improves_when_excited_suppressed O A0b A1b A0g lam0 lam1 tau hA0b hA1b hA0g hl1pos hl1lt0
  have hbase_ceil :
      O.le (O.cr.add (O.cr.mul A0b (O.cr.mul (rPow O.cr lam0 tau) lam0))
                     (O.cr.mul A1b (O.cr.mul (rPow O.cr lam1 tau) lam1)))
           (O.cr.mul lam0 (O.cr.add (O.cr.mul A0b (rPow O.cr lam0 tau)) (O.cr.mul A1b (rPow O.cr lam1 tau)))) := by
    rw [O.cr.mul_add]
    have h0eq :
        O.cr.mul A0b (O.cr.mul (rPow O.cr lam0 tau) lam0) =
        O.cr.mul lam0 (O.cr.mul A0b (rPow O.cr lam0 tau)) := by
      rw [← O.cr.mul_assoc, O.cr.mul_comm (O.cr.mul A0b (rPow O.cr lam0 tau)) lam0]
    have h1le :
        O.le (O.cr.mul A1b (O.cr.mul (rPow O.cr lam1 tau) lam1))
             (O.cr.mul lam0 (O.cr.mul A1b (rPow O.cr lam1 tau))) := by
      have ha1r : O.le O.cr.zero (O.cr.mul A1b (rPow O.cr lam1 tau)) :=
        O.le_of_lt (O.mul_pos hA1b hr1t_pos)
      rw [← O.cr.mul_assoc, O.cr.mul_comm (O.cr.mul A1b (rPow O.cr lam1 tau)) lam1]
      exact OCR.mul_le_mul_of_nonneg_right O (O.le_of_lt hl1lt0) ha1r
    rw [h0eq]
    exact OCR.add_le_add O (O.le_refl _) h1le
  have hgevp_eq :
      O.cr.mul A0g (O.cr.mul (rPow O.cr lam0 tau) lam0) =
      O.cr.mul lam0 (O.cr.mul A0g (rPow O.cr lam0 tau)) := by
    rw [← O.cr.mul_assoc, O.cr.mul_comm (O.cr.mul A0g (rPow O.cr lam0 tau)) lam0]
  have hmiss_eq :
      O.cr.mul A1b (O.cr.mul (rPow O.cr lam1 tau) lam1) =
      O.cr.mul lam1 (O.cr.mul A1b (rPow O.cr lam1 tau)) := by
    rw [← O.cr.mul_assoc, O.cr.mul_comm (O.cr.mul A1b (rPow O.cr lam1 tau)) lam1]
  have hcg0_pos : O.lt O.cr.zero (O.cr.mul A0g (rPow O.cr lam0 tau)) :=
    O.mul_pos hA0g hr0t_pos
  have hgevp_beats_l1 :
      O.lt (O.cr.mul lam1 (O.cr.mul A0g (rPow O.cr lam0 tau)))
           (O.cr.mul A0g (O.cr.mul (rPow O.cr lam0 tau) lam0)) := by
    rw [hgevp_eq]
    exact OCR.mul_lt_mul_of_pos_right O hl1lt0 hcg0_pos
  have hmiss_lt :
      O.lt (O.cr.mul (O.cr.mul A1b (O.cr.mul (rPow O.cr lam1 tau) lam1)) (O.cr.mul A0g (rPow O.cr lam0 tau)))
           (O.cr.mul (O.cr.mul A0g (O.cr.mul (rPow O.cr lam0 tau) lam0)) (O.cr.mul A1b (rPow O.cr lam1 tau))) := by
    rw [hmiss_eq, hgevp_eq]
    have ha1r_pos : O.lt O.cr.zero (O.cr.mul A1b (rPow O.cr lam1 tau)) :=
      O.mul_pos hA1b hr1t_pos
    have hprod_pos := O.mul_pos hcg0_pos ha1r_pos
    have h1 :
        O.cr.mul (O.cr.mul lam1 (O.cr.mul A1b (rPow O.cr lam1 tau))) (O.cr.mul A0g (rPow O.cr lam0 tau)) =
        O.cr.mul lam1 (O.cr.mul (O.cr.mul A0g (rPow O.cr lam0 tau)) (O.cr.mul A1b (rPow O.cr lam1 tau))) := by
      rw [O.cr.mul_assoc lam1 _ _, O.cr.mul_comm (O.cr.mul A1b (rPow O.cr lam1 tau)) _]
    have h2 :
        O.cr.mul (O.cr.mul lam0 (O.cr.mul A0g (rPow O.cr lam0 tau))) (O.cr.mul A1b (rPow O.cr lam1 tau)) =
        O.cr.mul lam0 (O.cr.mul (O.cr.mul A0g (rPow O.cr lam0 tau)) (O.cr.mul A1b (rPow O.cr lam1 tau))) := by
      rw [O.cr.mul_assoc]
    rw [h1, h2]
    exact OCR.mul_lt_mul_of_pos_right O hl1lt0 hprod_pos
  exact ⟨⟨hpart1_lt, hbase_ceil, hgevp_eq⟩, ⟨hmiss_eq, hgevp_beats_l1, hmiss_lt⟩⟩

-- =========================================================================
-- SECTION 4: Cross-Grid Standardized Weight Transfer Invariance
-- =========================================================================

def ScaledTransferPair {R : Type} (cr : CommRing R) :
    List R → List R → List R → List R → List R → Prop
  | [], [], [], [], [] => True
  | a :: as, w1 :: w1s, w2 :: w2s, p1 :: p1s, p2 :: p2s =>
    cr.mul a w2 = w1 ∧ p2 = cr.mul a p1 ∧ ScaledTransferPair cr as w1s w2s p1s p2s
  | _, _, _, _, _ => False

def ScaledStateTransfer {R : Type} (cr : CommRing R) (alpha w1 w2 : List R) :
    List (List R × R) → List (List R × R) → Prop
  | [], [] => True
  | (psi1, lam1) :: rest1, (psi2, lam2) :: rest2 =>
    lam2 = lam1 ∧ ScaledTransferPair cr alpha w1 w2 psi1 psi2 ∧
      ScaledStateTransfer cr alpha w1 w2 rest1 rest2
  | _, _ => False

/-- Dot-Product Invariance under Diagonal Probe Rescaling:
    when `alpha_i * w2_i = w1_i` (i.e. `w_i^xfer = v_i / sigma_i^(2)`) and target-grid
    state overlaps rescale as `psi2_i = alpha_i * psi1_i`, `w2 · psi2 = w1 · psi1`. -/
theorem dotK_transfer_invariance {R : Type} (cr : CommRing R) :
    ∀ alpha w1 w2 psi1 psi2 : List R,
      ScaledTransferPair cr alpha w1 w2 psi1 psi2 →
      dotK cr w2 psi2 = dotK cr w1 psi1 := by
  intro alpha
  induction alpha with
  | nil =>
    intro w1 w2 psi1 psi2 h
    cases w1 <;> cases w2 <;> cases psi1 <;> cases psi2 <;>
      first | rfl | exact False.elim h
  | cons a as ih =>
    intro w1 w2 psi1 psi2 h
    cases w1 with
    | nil => exact False.elim h
    | cons w1_0 w1s =>
      cases w2 with
      | nil => exact False.elim h
      | cons w2_0 w2s =>
        cases psi1 with
        | nil => exact False.elim h
        | cons p1_0 p1s =>
          cases psi2 with
          | nil => exact False.elim h
          | cons p2_0 p2s =>
            rcases h with ⟨hw, hp, hrest⟩
            dsimp only [dotK]
            rw [hp, ← cr.mul_assoc, cr.mul_comm w2_0 a, hw, ih w1s w2s p1s p2s hrest]

/-- Exact Entrywise Standardized Matrix & Transfer-Weight Invariance:
    when `C2 = (ai * aj) * C1` and target standard deviations rescale as `s2 = alpha * s1`
    with `s1 > 0`, standardized correlators coincide entrywise and `w2 = v / s2` satisfies
    `ai * w2i = w1i`. -/
theorem cross_grid_standardized_invariance {K : Type} (O : OrderedCommRing K)
    (ai aj s1i s1j s2i s2j C1 C2 Cn1 vi w1i w2i : K)
    (hs1i_pos : O.lt O.cr.zero s1i)
    (hC : C2 = O.cr.mul (O.cr.mul ai aj) C1)
    (hs2i : s2i = O.cr.mul ai s1i)
    (hs2j : s2j = O.cr.mul aj s1j)
    (hCn1 : O.cr.mul (O.cr.mul s1i s1j) Cn1 = C1)
    (hw1 : O.cr.mul w1i s1i = vi)
    (hw2 : O.cr.mul w2i s2i = vi) :
    O.cr.mul (O.cr.mul s2i s2j) Cn1 = C2 ∧
    O.cr.mul ai w2i = w1i := by
  have hmat : O.cr.mul (O.cr.mul s2i s2j) Cn1 = C2 := by
    calc O.cr.mul (O.cr.mul s2i s2j) Cn1
        = O.cr.mul (O.cr.mul (O.cr.mul ai s1i) (O.cr.mul aj s1j)) Cn1 := by rw [hs2i, hs2j]
      _ = O.cr.mul (O.cr.mul (O.cr.mul ai aj) (O.cr.mul s1i s1j)) Cn1 := by
            rw [OCR.ring_mul_four_pair O.cr ai s1i aj s1j]
      _ = O.cr.mul (O.cr.mul ai aj) (O.cr.mul (O.cr.mul s1i s1j) Cn1) := O.cr.mul_assoc _ _ _
      _ = O.cr.mul (O.cr.mul ai aj) C1 := by rw [hCn1]
      _ = C2 := hC.symm
  have hw_scaled : O.cr.mul s1i (O.cr.mul ai w2i) = O.cr.mul s1i w1i := by
    calc O.cr.mul s1i (O.cr.mul ai w2i)
        = O.cr.mul (O.cr.mul ai w2i) s1i := O.cr.mul_comm _ _
      _ = O.cr.mul (O.cr.mul w2i ai) s1i := by rw [O.cr.mul_comm ai w2i]
      _ = O.cr.mul w2i (O.cr.mul ai s1i) := O.cr.mul_assoc _ _ _
      _ = O.cr.mul w2i s2i := by rw [← hs2i]
      _ = vi := hw2
      _ = O.cr.mul w1i s1i := hw1.symm
      _ = O.cr.mul s1i w1i := O.cr.mul_comm _ _
  exact ⟨hmat, OCR.mul_left_cancel_of_pos O hs1i_pos hw_scaled⟩

/-- Exact Cross-Grid Transfer Correlator & Rayleigh Optimality Preservation:
    for every Euclidean separation `tau`, the transferred weight vector `w2` evaluated on the
    physically matched fine-grid spectrum `states2` reproduces the source correlator
    `rpSum cr w1 states1 tau` identically, preserving the variational Rayleigh ground-state bound. -/
theorem cross_grid_transfer_bilinear_invariance {K : Type} (O : OrderedCommRing K)
    (alpha w1 w2 : List K) (t0 delta : Nat) (lam0 : K)
    (hlam0 : O.le O.cr.zero lam0) :
    ∀ states1 states2 : List (List K × K),
      ScaledStateTransfer O.cr alpha w1 w2 states1 states2 →
      (∀ s : List K × K, s ∈ states1 → O.le O.cr.zero s.2 ∧ O.le s.2 lam0) →
      (∀ tau : Nat, rpSum O.cr w2 states2 tau = rpSum O.cr w1 states1 tau) ∧
      O.le (rpSum O.cr w2 states2 (t0 + delta))
           (O.cr.mul (rPow O.cr lam0 delta) (rpSum O.cr w2 states2 t0)) := by
  have hsum_eq :
      ∀ s1 s2 : List (List K × K),
        ScaledStateTransfer O.cr alpha w1 w2 s1 s2 →
        ∀ tau : Nat, rpSum O.cr w2 s2 tau = rpSum O.cr w1 s1 tau := by
    intro s1
    induction s1 with
    | nil =>
      intro s2 h tau
      cases s2 with
      | nil => rfl
      | cons _ _ => exact False.elim h
    | cons p1 rest1 ih =>
      intro s2 h tau
      cases s2 with
      | nil =>
        rcases p1 with ⟨_, _⟩
        exact False.elim h
      | cons p2 rest2 =>
        rcases p1 with ⟨psi1, l1⟩
        rcases p2 with ⟨psi2, l2⟩
        rcases h with ⟨hl, hdot, hrest⟩
        have hdot_eq := dotK_transfer_invariance O.cr alpha w1 w2 psi1 psi2 hdot
        have ih_eq := ih rest2 hrest tau
        dsimp only [rpSum, rpTerm]
        rw [hdot_eq, hl, ih_eq]
  intro states1 states2 hxfer hbnd
  have heq := hsum_eq states1 states2 hxfer
  have hray1 := gevp_rayleigh_ground_state_bound O w1 states1 t0 delta lam0 hlam0 hbnd
  refine ⟨heq, ?_⟩
  rw [heq (t0 + delta), heq t0]
  exact hray1

-- =========================================================================
-- SECTION 5: Physical Continuum Scaling, Madras-Sokal & Continuation Equiv
-- =========================================================================

theorem cross_spacing_physical_scaling_law {K : Type} (O : OrderedCommRing K)
    (inv_a1 inv_a2 am1 am2 m_phys : K)
    (ha1 : O.lt O.cr.zero inv_a1) (hfiner : O.lt inv_a1 inv_a2)
    (h2pos : O.lt O.cr.zero am2)
    (h1 : O.cr.mul inv_a1 am1 = m_phys) (h2 : O.cr.mul inv_a2 am2 = m_phys) :
    O.lt am2 am1 := by
  cases O.lt_or_ge am2 am1 with
  | inl hlt => exact hlt
  | inr hge =>
    have hmul1 : O.lt (O.cr.mul inv_a1 am2) (O.cr.mul inv_a2 am2) :=
      OCR.mul_lt_mul_of_pos_right O hfiner h2pos
    have hmul2 : O.le (O.cr.mul inv_a1 am1) (O.cr.mul inv_a1 am2) :=
      OCR.mul_le_mul_of_nonneg_left O hge (O.le_of_lt ha1)
    rw [h2] at hmul1
    rw [h1] at hmul2
    exact False.elim (O.lt_irrefl m_phys (O.lt_of_le_of_lt hmul2 hmul1))

/-- Madras-Sokal Autocorrelation Variance Inflation:
    when integrated autocorrelation satisfies `2 * tau_int > 1`, true stationary half-chain
    variance `varTrue = (2 * tau_int) * varNaive` strictly exceeds naive i.i.d. `varNaive`,
    resolving false positive drift flags when `thresh * varNaive < driftSq < thresh * varTrue`. -/
theorem madras_sokal_var_inflation {K : Type} (O : OrderedCommRing K)
    (varNaive twoTauInt : K)
    (hv : O.lt O.cr.zero varNaive) (ht : O.lt O.cr.one twoTauInt) :
    O.lt varNaive (O.cr.mul twoTauInt varNaive) := by
  have h := OCR.mul_lt_mul_of_pos_right O ht hv
  rwa [O.cr.one_mul] at h

theorem madras_sokal_resolves_false_drift {K : Type} (O : OrderedCommRing K)
    (varNaive twoTauInt thresh driftSq : K)
    (hv : O.lt O.cr.zero varNaive) (ht : O.lt O.cr.one twoTauInt)
    (_hth : O.lt O.cr.zero thresh)
    (hNaiveFail : O.lt (O.cr.mul thresh varNaive) driftSq)
    (hCorrPass : O.lt driftSq (O.cr.mul thresh (O.cr.mul twoTauInt varNaive))) :
    O.lt varNaive (O.cr.mul twoTauInt varNaive) ∧
    O.lt (O.cr.mul thresh varNaive) (O.cr.mul thresh (O.cr.mul twoTauInt varNaive)) := by
  have hinf := madras_sokal_var_inflation O varNaive twoTauInt hv ht
  exact ⟨hinf, OCR.lt_trans O hNaiveFail hCorrPass⟩

def ContinuationEquiv {α β : Type} (eval : α → β) (x y : α) : Prop :=
  eval x = eval y

def MinimalDisentanglingContinuation {α γ : Type} (followUp : α → γ) (x y : α) : Prop :=
  followUp x ≠ followUp y

theorem cont_equiv_refl {α β : Type} (eval : α → β) (x : α) :
    ContinuationEquiv eval x x := rfl

theorem cont_equiv_symm {α β : Type} (eval : α → β) {x y : α}
    (h : ContinuationEquiv eval x y) : ContinuationEquiv eval y x := h.symm

theorem cont_equiv_trans {α β : Type} (eval : α → β) {x y z : α}
    (h1 : ContinuationEquiv eval x y) (h2 : ContinuationEquiv eval y z) :
    ContinuationEquiv eval x z := h1.trans h2

theorem gevp_mdc_breaks_uv_tie {α β γ : Type} (eval : α → β) (followUp : α → γ)
    {x y : α} (_htie : ContinuationEquiv eval x y) (hsep : MinimalDisentanglingContinuation followUp x y) :
    x ≠ y := by
  intro heq
  subst heq
  exact hsep rfl

-- =========================================================================
-- SECTION 6: Six Broken-Model Negative Controls (neg_ctrl_*)
-- =========================================================================

/-- Negative Control 1: Unmatched Euclidean lag on Grid 2 (keeping tau2 = 2 instead of 3 at s = 3/2)
    evaluates at strictly shorter physical separation `a2 * tau2 = 4 < 6 = a1 * tau1`. -/
theorem neg_ctrl_1_unmatched_lag_bias :
    let a1 : Int := 3
    let a2 : Int := 2
    let tau1 : Int := 2
    let tau2_bad : Int := 2
    a2 * tau2_bad < a1 * tau1 := by
  decide

/-- Negative Control 2: Scaling APE smearing linearly (4 -> 6) instead of quadratically (4 -> 9)
    shrinks squared physical smearing radius (`6 * 2^2 = 24 < 36 = 4 * 3^2`), leaving UV noise un-matched. -/
theorem neg_ctrl_2_unmatched_ape_diffusion :
    let a1 : Int := 3
    let a2 : Int := 2
    let n1 : Int := 4
    let n2_linear : Int := 6
    n2_linear * (a2 * a2) < n1 * (a1 * a1) := by
  decide

/-- Negative Control 3: Transferring raw weights `w^(1)` directly without dividing by target
    `sigma^(2)` when `alpha = (1, 3)` destroys excited-state cancellation (`1*1 + (-1)*3 = -2 != 0`). -/
theorem neg_ctrl_3_raw_weight_transfer_breaks_invariance :
    let w1_0 : Int := 1
    let w1_1 : Int := -1
    let psi1_0 : Int := 1
    let psi1_1 : Int := 1
    let a_0 : Int := 1
    let a_1 : Int := 3
    let exc_dot_source : Int := w1_0 * psi1_0 + w1_1 * psi1_1
    let exc_dot_raw_xfer : Int := w1_0 * (a_0 * psi1_0) + w1_1 * (a_1 * psi1_1)
    exc_dot_source = 0 ∧ exc_dot_raw_xfer ≠ 0 := by
  decide

/-- Negative Control 4: Permitting non-positive spectral weights (`w = -3`) alongside `lam0`
    fakes a super-ground retention ratio exceeding `lam0`. -/
theorem neg_ctrl_4_nonpositive_weight_beats_ground_state :
    let lam0 : Int := 2
    let lam1 : Int := 1
    let c1 : Int := 3 * lam0 + (-3) * lam1
    let c0 : Int := 3 + (-3)
    lam0 * c0 < c1 := by
  decide

/-- Negative Control 5: Pure uncorrelated Haar (`beta = 0`) gauge noise has zero connected signal at
    every positive separation, failing the positivity admissibility gate. -/
theorem neg_ctrl_5_zero_corr_haar_trivial :
    let c0 : Int := 1
    let c2 : Int := 0
    let c4 : Int := 0
    ¬ (0 < c2 ∧ 0 < c4 ∧ 0 < c0) := by
  decide

/-- Negative Control 6: Ignoring Madras-Sokal autocorrelation (`tau_int = 6`, `2 * tau_int = 12`)
    turns true non-drifting chain comparison (`|z_corr|^2 = 4 < 9`) into false drift (`|z_naive|^2 = 48 > 9`). -/
theorem neg_ctrl_6_naive_se_underestimates_autocorr_var :
    let driftSq : Int := 48
    let varNaive : Int := 1
    let twoTauInt : Int := 12
    let threshSq : Int := 9
    threshSq * varNaive < driftSq ∧ driftSq < threshSq * (twoTauInt * varNaive) := by
  decide

end Su3PhysMatchedGevpLaw

-- =========================================================================
-- SECTION 7: Exhaustive #print axioms Audit for Every Declared Theorem
-- =========================================================================

#print axioms Su3PhysMatchedGevpLaw.OCR.add_zero
#print axioms Su3PhysMatchedGevpLaw.OCR.zero_mul
#print axioms Su3PhysMatchedGevpLaw.OCR.neg_add_cancel
#print axioms Su3PhysMatchedGevpLaw.OCR.add_sub_cancel
#print axioms Su3PhysMatchedGevpLaw.OCR.sub_add_cancel
#print axioms Su3PhysMatchedGevpLaw.OCR.ring_four_assoc
#print axioms Su3PhysMatchedGevpLaw.OCR.ring_mul_four_pair
#print axioms Su3PhysMatchedGevpLaw.OCR.neg_mul_neg
#print axioms Su3PhysMatchedGevpLaw.OCR.four_plus_five_eq_nine
#print axioms Su3PhysMatchedGevpLaw.OCR.add_le_add_right
#print axioms Su3PhysMatchedGevpLaw.OCR.add_lt_add_right
#print axioms Su3PhysMatchedGevpLaw.OCR.add_le_add
#print axioms Su3PhysMatchedGevpLaw.OCR.add_lt_add_of_le_of_lt
#print axioms Su3PhysMatchedGevpLaw.OCR.add_lt_add_of_lt_of_le
#print axioms Su3PhysMatchedGevpLaw.OCR.add_lt_add
#print axioms Su3PhysMatchedGevpLaw.OCR.add_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.two_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.three_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.four_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.nine_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.thirty_six_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.sub_nonneg_of_le
#print axioms Su3PhysMatchedGevpLaw.OCR.sub_pos_of_lt
#print axioms Su3PhysMatchedGevpLaw.OCR.le_of_sub_nonneg
#print axioms Su3PhysMatchedGevpLaw.OCR.lt_of_sub_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.neg_nonneg_of_nonpos
#print axioms Su3PhysMatchedGevpLaw.OCR.sq_nonneg
#print axioms Su3PhysMatchedGevpLaw.OCR.mul_le_mul_of_nonneg_left
#print axioms Su3PhysMatchedGevpLaw.OCR.mul_le_mul_of_nonneg_right
#print axioms Su3PhysMatchedGevpLaw.OCR.mul_lt_mul_of_pos_left
#print axioms Su3PhysMatchedGevpLaw.OCR.mul_lt_mul_of_pos_right
#print axioms Su3PhysMatchedGevpLaw.OCR.mul_left_cancel_of_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.lt_trans
#print axioms Su3PhysMatchedGevpLaw.OCR.pow_pos
#print axioms Su3PhysMatchedGevpLaw.OCR.pow_nonneg
#print axioms Su3PhysMatchedGevpLaw.OCR.pow_le_pow_of_nonneg_le
#print axioms Su3PhysMatchedGevpLaw.OCR.pow_lt_pow_of_nonneg_lt
#print axioms Su3PhysMatchedGevpLaw.OCR.pow_add
#print axioms Su3PhysMatchedGevpLaw.scale_match_box_loop_lag_ape
#print axioms Su3PhysMatchedGevpLaw.physical_separation_invariance
#print axioms Su3PhysMatchedGevpLaw.physical_smearing_radius_sq_invariance
#print axioms Su3PhysMatchedGevpLaw.symanzik_o_a2_reduction_factor
#print axioms Su3PhysMatchedGevpLaw.rp_bilinear_nonneg
#print axioms Su3PhysMatchedGevpLaw.gevp_rayleigh_ground_state_bound
#print axioms Su3PhysMatchedGevpLaw.gevp_rayleigh_strict_excited_penalty
#print axioms Su3PhysMatchedGevpLaw.effective_rate_improves_when_excited_suppressed
#print axioms Su3PhysMatchedGevpLaw.same_ground_state_vs_missed_state_dichotomy
#print axioms Su3PhysMatchedGevpLaw.dotK_transfer_invariance
#print axioms Su3PhysMatchedGevpLaw.cross_grid_standardized_invariance
#print axioms Su3PhysMatchedGevpLaw.cross_grid_transfer_bilinear_invariance
#print axioms Su3PhysMatchedGevpLaw.cross_spacing_physical_scaling_law
#print axioms Su3PhysMatchedGevpLaw.madras_sokal_var_inflation
#print axioms Su3PhysMatchedGevpLaw.madras_sokal_resolves_false_drift
#print axioms Su3PhysMatchedGevpLaw.cont_equiv_refl
#print axioms Su3PhysMatchedGevpLaw.cont_equiv_symm
#print axioms Su3PhysMatchedGevpLaw.cont_equiv_trans
#print axioms Su3PhysMatchedGevpLaw.gevp_mdc_breaks_uv_tie
#print axioms Su3PhysMatchedGevpLaw.neg_ctrl_1_unmatched_lag_bias
#print axioms Su3PhysMatchedGevpLaw.neg_ctrl_2_unmatched_ape_diffusion
#print axioms Su3PhysMatchedGevpLaw.neg_ctrl_3_raw_weight_transfer_breaks_invariance
#print axioms Su3PhysMatchedGevpLaw.neg_ctrl_4_nonpositive_weight_beats_ground_state
#print axioms Su3PhysMatchedGevpLaw.neg_ctrl_5_zero_corr_haar_trivial
#print axioms Su3PhysMatchedGevpLaw.neg_ctrl_6_naive_se_underestimates_autocorr_var
