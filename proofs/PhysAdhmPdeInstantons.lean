-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- PhysAdhmPdeInstantons.lean -- Formal Lean 4.36.0 proof of:
--   1. Universal All-k (k >= 3) 3-Parameter Separated Cyclic-Ring Irreducible SU(3)
--      4D Self-Dual Yang-Mills ADHM Multi-Instanton Family (explicitly instantiating
--      k = 3, 4, 5 and arbitrary k >= 3):
--        (a) Exact Complex ADHM equation: [B1, B2] + I * J = 0
--        (b) Exact Real ADHM equation: [B1, B1^dag] + [B2, B2^dag] + I*I^dag - J^dag*J = 0
--        (c) Exact ADHM Operator Factorization: Delta(z1,z2)^dag * Delta(z1,z2) = I_2 (x) H(z1,z2)
--        (d) Global Strict Positive-Definiteness / Smoothness over ANY linearly ordered
--            commutative ring R (including R = Real, Q, Z):
--            4^(k-3) * h^2 * Q_k(z1, z2, v) >= h^2 * min(q^2, p^2+r^2) * ||v||^2 > 0
--            for ALL (z1, z2) in C_R^2 = R^4 and ALL v in C_R^k
--        (e) Strict Non-'t Hooft ([B1, B2] != 0 of full rank 3), Non-Nilpotent Separated
--            k-gon Ring ((B1^k)_{j,j} = p*r*h^(k-2) != 0), and Schur-Lemma Strict SU(3)
--            Rank-3 Holonomy Irreducibility (commutant of {J*I, J*B1*I} is strictly scalar)
--   2. Universal All-k (k >= 2) Quaternionic Symplectic Sp(1) ~= SU(2) Calogero-Moser
--      Multi-Instanton ADHM Family (B1^T = B1, B2^T = B2, J = eps * I^T):
--        (a) Complex ADHM, Real ADHM, Symplectic Reality, Non-'t Hooft ([B1, B2] != 0)
--        (b) Global Zero-Kernel Smoothness for ALL (z1, z2)
--   3. Five literal broken-model negative controls (neg_ctrl_*).
-- Zero Mathlib, 0 sorry, 0 native_decide, standard/0 axioms only.

namespace PhysAdhmPdeInstantons

/-! ## Section 0: Elementary Integer Positivity Helpers (Zero Mathlib) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have hn : 0 < -x := by omega
    have h2 : 0 < (-x) * (-x) := Int.mul_pos hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hp := int_sq_pos hx; omega

theorem int_sum_sq_eq_zero {x y : Int} (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx := int_sq_nonneg x
  have hy := int_sq_nonneg y
  exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩

theorem int_diff_sq_pos {m n : Int} (hm : n < m) (hn : 0 < n) : 0 < m * m - n * n := by
  have h1 : 0 < m - n := by omega
  have h2 : 0 < m + n := by omega
  have h3 := Int.mul_pos h1 h2
  have heq : (m - n) * (m + n) = m * m - n * n := by grind
  omega

theorem int_mul_cancel_pos {s a b : Int} (hs : 0 < s) (h : s * a = s * b) : a = b := by
  have h0 : s * (a - b) = 0 := by grind
  cases Int.mul_eq_zero.mp h0 with
  | inl h1 => omega
  | inr h2 => omega

/-! ## Section 1: Linearly Ordered Commutative Rings & Complex Numbers C_R -/

/-- Minimal linearly ordered commutative ring class (instantiated by Int, Rat, Real, etc.). -/
class LinOrdCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  zero_le_one : le zero one

namespace LinOrdCommRing

variable {R : Type} [LinOrdCommRing R]

def sub (a b : R) : R := add a (neg b)

def ofNat : Nat → R
  | 0 => zero
  | n + 1 => add (ofNat n) one

def ofInt : Int → R
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 := congrArg (add (neg (mul a zero))) h
  rw [← add_assoc, add_left_neg, zero_add, ← add_assoc, add_left_neg, zero_add] at h2
  exact h2

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  have h2 := congrArg (add (neg a)) h
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    add (add a b) (add (neg a) (neg b))
        = add (add a (neg a)) (add b (neg b)) := by
            rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
                add_assoc (neg a) b (neg b), ← add_assoc]
    _ = add zero zero := by rw [add_right_neg, add_right_neg]
    _ = zero := zero_add zero

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem add_le_add_right {a b : R} (h : le a b) (c : R) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left b h2)

theorem add_nonneg {a b : R} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem neg_nonneg_of_nonpos {a : R} (ha : le a zero) : le zero (neg a) := by
  have h := add_le_add_left (neg a) ha
  rw [add_left_neg, add_zero] at h
  exact h

theorem sq_nonneg (a : R) : le zero (mul a a) := by
  cases le_total zero a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hna : le zero (neg a) := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg hna hna
    rw [neg_mul_neg] at hsq
    exact hsq

theorem le_of_sub_nonneg {a b : R} (h : le zero (sub b a)) : le a b := by
  have h2 := add_le_add_right h a
  rw [zero_add, sub, add_assoc, add_left_neg, add_zero] at h2
  exact h2

theorem sub_nonneg_of_le {a b : R} (h : le a b) : le zero (sub b a) := by
  have h2 := add_le_add_right h (neg a)
  rw [add_right_neg] at h2
  exact h2

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  apply le_of_sub_nonneg
  have hs : le zero (sub b a) := sub_nonneg_of_le h
  have hm : le zero (mul c (sub b a)) := mul_nonneg hc hs
  have heq : mul c (sub b a) = sub (mul c b) (mul c a) := by
    rw [sub, left_distrib, mul_neg, sub]
  rw [heq] at hm
  exact hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem ofNat_nonneg : ∀ n : Nat, le zero (ofNat (R := R) n)
  | 0 => le_refl zero
  | n + 1 => add_nonneg (ofNat_nonneg n) zero_le_one

theorem two_mul (a : R) : mul (ofNat 2) a = add a a := by
  simp only [ofNat, zero_add, right_distrib, one_mul]

/-- Helper: abelian rearrangement (a + b) + (c + d) = (a + c) + (b + d). -/
theorem add4_swap (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c,
      add_assoc c b d, ← add_assoc a c (add b d)]

/-- Expansion of (a - b)^2 = a^2 + -(ab + ab) + b^2 in any commutative ring. -/
theorem sq_sub_expand (a b : R) :
    mul (sub a b) (sub a b) =
    add (add (mul a a) (neg (add (mul a b) (mul a b)))) (mul b b) := by
  rw [sub, left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul_neg,
      mul_comm b a, neg_add, add_assoc,
      ← add_assoc (neg (mul a b)) (neg (mul a b)) (mul b b), ← add_assoc]

/-- Fundamental scalar square-completion identity over ANY commutative ring:
    2*(x - y)^2 + 2*y^2 = x^2 + (x - 2*y)^2. -/
theorem two_sq_sub_add_two_sq (x y : R) :
    add (mul (ofNat 2) (mul (sub x y) (sub x y))) (mul (ofNat 2) (mul y y)) =
    add (mul x x) (mul (sub x (mul (ofNat 2) y)) (sub x (mul (ofNat 2) y))) := by
  rw [sq_sub_expand x y, sq_sub_expand x (mul (ofNat 2) y)]
  have hxy : mul x (mul (ofNat 2) y) = add (mul x y) (mul x y) := by
    rw [two_mul, left_distrib]
  have hyy : mul (mul (ofNat 2) y) (mul (ofNat 2) y) =
      add (add (mul y y) (mul y y)) (add (mul y y) (mul y y)) := by
    rw [two_mul, left_distrib, right_distrib]
  rw [hxy, hyy, two_mul, two_mul, neg_add]
  have h1 :
      add (add (add (add (mul x x) (add (neg (mul x y)) (neg (mul x y)))) (mul y y))
               (add (add (mul x x) (add (neg (mul x y)) (neg (mul x y)))) (mul y y)))
          (add (mul y y) (mul y y)) =
      add (add (add (add (mul x x) (add (neg (mul x y)) (neg (mul x y))))
                    (add (mul x x) (add (neg (mul x y)) (neg (mul x y)))))
               (add (mul y y) (mul y y)))
          (add (mul y y) (mul y y)) := by
    congr 1
    exact add4_swap _ _ _ _
  rw [h1, add_assoc,
      add4_swap (mul x x) (add (neg (mul x y)) (neg (mul x y)))
                (mul x x) (add (neg (mul x y)) (neg (mul x y))),
      ← neg_add (mul x y) (mul x y),
      ← neg_add (add (mul x y) (mul x y)) (add (mul x y) (mul x y)),
      add_assoc (mul x x) (mul x x), add_assoc (mul x x)]

theorem two_sq_sub_ge (x y : R) :
    le (mul x x) (add (mul (ofNat 2) (mul (sub x y) (sub x y))) (mul (ofNat 2) (mul y y))) := by
  rw [two_sq_sub_add_two_sq]
  have h := add_le_add_left (mul x x) (sq_nonneg (sub x (mul (ofNat 2) y)))
  rw [add_zero] at h
  exact h

theorem ofNat_add (a b : Nat) : ofNat (R := R) (a + b) = add (ofNat a) (ofNat b) := by
  induction b with
  | zero => simp [ofNat, add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [ofNat, ih, add_assoc]

theorem ofNat_mul (a b : Nat) : ofNat (R := R) (a * b) = mul (ofNat a) (ofNat b) := by
  induction b with
  | zero => simp [ofNat, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat, left_distrib, mul_one]

theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : le (ofNat (R := R) a) (ofNat b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNat_add]
  have h0 := add_le_add_left (ofNat (R := R) a) (ofNat_nonneg (R := R) d)
  rw [add_zero] at h0
  exact h0

end LinOrdCommRing

/-- Canonical instance: Int is a linearly ordered commutative ring. -/
instance instLinOrdCommRingInt : LinOrdCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_total := Int.le_total
  add_le_add_left := fun c h => Int.add_le_add_left h c
  mul_nonneg := fun ha hb => Int.mul_nonneg ha hb
  zero_le_one := by omega

/-- Complex numbers over any linearly ordered commutative ring R. -/
structure CR (R : Type) where
  re : R
  im : R
  deriving DecidableEq, Repr

namespace CR

open LinOrdCommRing

variable {R : Type} [LinOrdCommRing R]

def zero : CR R := ⟨LinOrdCommRing.zero, LinOrdCommRing.zero⟩
def ofR (x : R) : CR R := ⟨x, LinOrdCommRing.zero⟩
def add (a b : CR R) : CR R := ⟨LinOrdCommRing.add a.re b.re, LinOrdCommRing.add a.im b.im⟩
def neg (a : CR R) : CR R := ⟨LinOrdCommRing.neg a.re, LinOrdCommRing.neg a.im⟩
def sub (a b : CR R) : CR R := ⟨LinOrdCommRing.sub a.re b.re, LinOrdCommRing.sub a.im b.im⟩
def conj (a : CR R) : CR R := ⟨a.re, LinOrdCommRing.neg a.im⟩
def mul (a b : CR R) : CR R :=
  ⟨LinOrdCommRing.sub (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.im b.im),
   LinOrdCommRing.add (LinOrdCommRing.mul a.re b.im) (LinOrdCommRing.mul a.im b.re)⟩
def scaleR (c : R) (a : CR R) : CR R := ⟨LinOrdCommRing.mul c a.re, LinOrdCommRing.mul c a.im⟩
def normSq (a : CR R) : R :=
  LinOrdCommRing.add (LinOrdCommRing.mul a.re a.re) (LinOrdCommRing.mul a.im a.im)

theorem normSq_nonneg (a : CR R) : le LinOrdCommRing.zero (normSq a) :=
  add_nonneg (sq_nonneg a.re) (sq_nonneg a.im)

theorem mul_sq_comm (u v : R) :
    LinOrdCommRing.mul (LinOrdCommRing.mul u v) (LinOrdCommRing.mul u v) =
    LinOrdCommRing.mul (LinOrdCommRing.mul u u) (LinOrdCommRing.mul v v) := by
  calc
    LinOrdCommRing.mul (LinOrdCommRing.mul u v) (LinOrdCommRing.mul u v)
        = LinOrdCommRing.mul u (LinOrdCommRing.mul v (LinOrdCommRing.mul u v)) := mul_assoc _ _ _
    _ = LinOrdCommRing.mul u (LinOrdCommRing.mul u (LinOrdCommRing.mul v v)) := by
        rw [← mul_assoc v u v, mul_comm v u, mul_assoc u v v]
    _ = LinOrdCommRing.mul (LinOrdCommRing.mul u u) (LinOrdCommRing.mul v v) := (mul_assoc _ _ _).symm

theorem normSq_scaleR (c : R) (a : CR R) :
    normSq (scaleR c a) = LinOrdCommRing.mul (LinOrdCommRing.mul c c) (normSq a) := by
  simp only [normSq, scaleR, left_distrib, mul_sq_comm]

theorem sq_add_expand (u v : R) :
    LinOrdCommRing.mul (LinOrdCommRing.add u v) (LinOrdCommRing.add u v) =
    LinOrdCommRing.add (LinOrdCommRing.add (LinOrdCommRing.mul u u)
                        (LinOrdCommRing.add (LinOrdCommRing.mul u v) (LinOrdCommRing.mul u v)))
                       (LinOrdCommRing.mul v v) := by
  rw [left_distrib, right_distrib, right_distrib, mul_comm v u,
      add_assoc, ← add_assoc (LinOrdCommRing.mul u v), ← add_assoc]

/-- Multiplicativity of squared modulus |a*b|^2 = |a|^2 * |b|^2 over ANY commutative ring R. -/
theorem normSq_mul (a b : CR R) :
    normSq (mul a b) = LinOrdCommRing.mul (normSq a) (normSq b) := by
  simp only [normSq, mul]
  rw [sq_sub_expand, sq_add_expand]
  have hcross :
      LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.im b.im) =
      LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.im) (LinOrdCommRing.mul a.im b.re) := by
    calc
      LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.im b.im)
          = LinOrdCommRing.mul a.re (LinOrdCommRing.mul b.re (LinOrdCommRing.mul a.im b.im)) :=
              mul_assoc _ _ _
      _ = LinOrdCommRing.mul a.re (LinOrdCommRing.mul b.im (LinOrdCommRing.mul a.im b.re)) := by
              rw [mul_comm a.im b.im, ← mul_assoc b.re b.im a.im, mul_comm b.re b.im,
                  mul_assoc b.im b.re a.im, mul_comm b.re a.im]
      _ = LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.im) (LinOrdCommRing.mul a.im b.re) :=
              (mul_assoc _ _ _).symm
  rw [← hcross]
  have hre :
      LinOrdCommRing.add
        (LinOrdCommRing.add
          (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.re b.re))
            (LinOrdCommRing.neg (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.im b.im))
                                                    (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.im b.im)))))
          (LinOrdCommRing.mul (LinOrdCommRing.mul a.im b.im) (LinOrdCommRing.mul a.im b.im)))
        (LinOrdCommRing.add
          (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.im) (LinOrdCommRing.mul a.re b.im))
            (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.im b.im))
                                (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.im b.im))))
          (LinOrdCommRing.mul (LinOrdCommRing.mul a.im b.re) (LinOrdCommRing.mul a.im b.re))) =
      LinOrdCommRing.add
        (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.re b.re))
                            (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.im) (LinOrdCommRing.mul a.re b.im)))
        (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.im b.re) (LinOrdCommRing.mul a.im b.re))
                            (LinOrdCommRing.mul (LinOrdCommRing.mul a.im b.im) (LinOrdCommRing.mul a.im b.im))) := by
    rw [add4_swap (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.re b.re)) _)
                  (LinOrdCommRing.mul (LinOrdCommRing.mul a.im b.im) (LinOrdCommRing.mul a.im b.im))
                  (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.im) (LinOrdCommRing.mul a.re b.im)) _)
                  (LinOrdCommRing.mul (LinOrdCommRing.mul a.im b.re) (LinOrdCommRing.mul a.im b.re)),
        add4_swap (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.re) (LinOrdCommRing.mul a.re b.re))
                  (LinOrdCommRing.neg _)
                  (LinOrdCommRing.mul (LinOrdCommRing.mul a.re b.im) (LinOrdCommRing.mul a.re b.im))
                  _,
        add_left_neg, add_zero,
        add_comm (LinOrdCommRing.mul (LinOrdCommRing.mul a.im b.im) (LinOrdCommRing.mul a.im b.im))]
  rw [hre, left_distrib, right_distrib, right_distrib, mul_sq_comm, mul_sq_comm, mul_sq_comm, mul_sq_comm]
  exact add4_swap _ _ _ _

/-- Fundamental complex lower bound over ANY linearly ordered commutative ring R:
    |a|^2 <= 2 * |a - b|^2 + 2 * |b|^2. -/
theorem two_normSq_sub_ge_left (a b : CR R) :
    le (normSq a)
       (LinOrdCommRing.add (LinOrdCommRing.mul (ofNat 2) (normSq (sub a b)))
                           (LinOrdCommRing.mul (ofNat 2) (normSq b))) := by
  simp only [normSq, sub, left_distrib]
  have hsum := add_le_add (two_sq_sub_ge a.re b.re) (two_sq_sub_ge a.im b.im)
  rw [add4_swap] at hsum
  exact hsum

/-- Symmetric complex lower bound: |b|^2 <= 2 * |a - b|^2 + 2 * |a|^2. -/
theorem two_normSq_sub_ge_right (a b : CR R) :
    le (normSq b)
       (LinOrdCommRing.add (LinOrdCommRing.mul (ofNat 2) (normSq (sub a b)))
                           (LinOrdCommRing.mul (ofNat 2) (normSq a))) := by
  have h := two_normSq_sub_ge_left b a
  have hsym : normSq (sub b a) = normSq (sub a b) := by
    simp only [normSq, sub, LinOrdCommRing.sub]
    have hneg : ∀ x y : R,
        LinOrdCommRing.mul (LinOrdCommRing.add y (LinOrdCommRing.neg x))
                           (LinOrdCommRing.add y (LinOrdCommRing.neg x)) =
        LinOrdCommRing.mul (LinOrdCommRing.add x (LinOrdCommRing.neg y))
                           (LinOrdCommRing.add x (LinOrdCommRing.neg y)) := by
      intro x y
      have heq : LinOrdCommRing.add y (LinOrdCommRing.neg x) =
                 LinOrdCommRing.neg (LinOrdCommRing.add x (LinOrdCommRing.neg y)) := by
        rw [neg_add, neg_neg, add_comm]
      rw [heq, neg_mul_neg]
    rw [hneg a.re b.re, hneg a.im b.im]
  rw [hsym] at h
  exact h

end CR

/-! ## Section 2: Gaussian Integers GInt and Exact Fin-Indexed Matrix Algebra -/

/-- Exact Gaussian integers Z[i] with fast native Int arithmetic for ADHM matrix proofs. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def ofInt (n : Int) : GInt := ⟨n, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def normSq (a : GInt) : Int := a.re * a.re + a.im * a.im

theorem ext {a b : GInt} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

theorem add_zero (a : GInt) : add a zero = a := by
  apply ext <;> simp [add, zero]

theorem zero_add (a : GInt) : add zero a = a := by
  apply ext <;> simp [add, zero]

theorem add_comm (a b : GInt) : add a b = add b a := by
  apply ext <;> simp [add, Int.add_comm]

theorem mul_zero (a : GInt) : mul a zero = zero := by
  apply ext <;> simp [mul, zero]

theorem zero_mul (a : GInt) : mul zero a = zero := by
  apply ext <;> simp [mul, zero]

theorem mul_one (a : GInt) : mul a one = a := by
  apply ext <;> simp [mul, one]

theorem one_mul (a : GInt) : mul one a = a := by
  apply ext <;> simp [mul, one]

theorem sub_self (a : GInt) : sub a a = zero := by
  apply ext <;> simp [sub, zero]

theorem comm_sub_factor (p d1 d2 : GInt)
    (h : sub (mul p d2) (mul d1 p) = zero) :
    mul p (sub d2 d1) = zero := by
  have hre := congrArg GInt.re h
  have him := congrArg GInt.im h
  simp only [sub, mul, zero] at hre him
  apply ext <;> simp only [mul, sub, zero] <;> grind

theorem sub_mul_factor (p1 p2 m : GInt)
    (h : sub (mul p1 m) (mul m p2) = zero) :
    mul (sub p1 p2) m = zero := by
  have hre := congrArg GInt.re h
  have him := congrArg GInt.im h
  simp only [sub, mul, zero] at hre him
  apply ext <;> simp only [mul, sub, zero] <;> grind

end GInt

/-- Exact finite sum over Fin n in GInt. -/
def sumFin : ∀ {n : Nat}, (Fin n → GInt) → GInt
  | 0, _ => GInt.zero
  | _ + 1, f => GInt.add (sumFin (fun i => f i.castSucc)) (f (Fin.last _))

theorem sumFin_zero {n : Nat} (f : Fin n → GInt) (h : ∀ i, f i = GInt.zero) :
    sumFin f = GInt.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, h (Fin.last n), GInt.add_zero]
    exact ih (fun i => f i.castSucc) (fun i => h i.castSucc)

theorem sumFin_single {n : Nat} (j0 : Fin n) (f : Fin n → GInt)
    (h : ∀ i : Fin n, i ≠ j0 → f i = GInt.zero) :
    sumFin f = f j0 := by
  induction n with
  | zero => exact Fin.elim0 j0
  | succ n ih =>
    simp only [sumFin]
    by_cases hlast : j0 = Fin.last n
    · subst hlast
      have hrest : sumFin (fun i : Fin n => f i.castSucc) = GInt.zero := by
        apply sumFin_zero
        intro i
        apply h i.castSucc
        intro heq
        have hlt := i.isLt
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        omega
      rw [hrest, GInt.zero_add]
    · have hflast : f (Fin.last n) = GInt.zero := h (Fin.last n) (fun hc => hlast hc.symm)
      rw [hflast, GInt.add_zero]
      have hlt : j0.val < n := by
        have hle := j0.isLt
        have hne : j0.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let j0' : Fin n := ⟨j0.val, hlt⟩
      have hcast : j0'.castSucc = j0 := Fin.ext rfl
      have hih := ih j0' (fun i => f i.castSucc) (fun i hi => by
        apply h i.castSucc
        intro heq
        apply hi
        have hv : i.val = j0'.val := by
          have := congrArg Fin.val heq
          simpa [Fin.val_castSucc, j0'] using this
        exact Fin.ext hv)
      rw [hih, hcast]

theorem sumFin_sub {n : Nat} (f g : Fin n → GInt) :
    sumFin (fun i => GInt.sub (f i) (g i)) = GInt.sub (sumFin f) (sumFin g) := by
  induction n with
  | zero => simp [sumFin, GInt.sub_self]
  | succ n ih =>
    simp only [sumFin, ih]
    apply GInt.ext <;> simp only [GInt.add, GInt.sub] <;> grind

theorem sumFin_congr {n : Nat} {f g : Fin n → GInt} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, h (Fin.last n)]
    rw [ih (fun i => h i.castSucc)]

/-- Exact Fin-indexed matrices over GInt. -/
abbrev Mat (m n : Nat) := Fin m → Fin n → GInt

def matAdd {m n : Nat} (A B : Mat m n) : Mat m n :=
  fun i j => GInt.add (A i j) (B i j)

def matSub {m n : Nat} (A B : Mat m n) : Mat m n :=
  fun i j => GInt.sub (A i j) (B i j)

def matMul {m p n : Nat} (A : Mat m p) (B : Mat p n) : Mat m n :=
  fun i j => sumFin (fun t => GInt.mul (A i t) (B t j))

def matAdj {m n : Nat} (A : Mat m n) : Mat n m :=
  fun i j => GInt.conj (A j i)

def matId (n : Nat) : Mat n n :=
  fun i j => if i = j then GInt.one else GInt.zero

def matScale {m n : Nat} (c : GInt) (A : Mat m n) : Mat m n :=
  fun i j => GInt.mul c (A i j)

def matComm {n : Nat} (A B : Mat n n) : Mat n n :=
  matSub (matMul A B) (matMul B A)

def matPow {n : Nat} (A : Mat n n) : Nat → Mat n n
  | 0 => matId n
  | d + 1 => matMul A (matPow A d)

/-- Complex ADHM residual: mu_C = [B1, B2] + I * J. -/
def adhmComplexRes {k N : Nat} (B1 B2 : Mat k k) (I : Mat k N) (J : Mat N k) : Mat k k :=
  matAdd (matComm B1 B2) (matMul I J)

/-- Real ADHM residual: mu_R = [B1, B1^dag] + [B2, B2^dag] + I * I^dag - J^dag * J. -/
def adhmRealRes {k N : Nat} (B1 B2 : Mat k k) (I : Mat k N) (J : Mat N k) : Mat k k :=
  matAdd (matAdd (matComm B1 (matAdj B1)) (matComm B2 (matAdj B2)))
         (matSub (matMul I (matAdj I)) (matMul (matAdj J) J))

/-- Shifted ADHM matrix A_a(z) = B_a - z * I_k. -/
def shiftMat {k : Nat} (B : Mat k k) (z : GInt) : Mat k k :=
  matSub B (matScale z (matId k))

/-- ADHM Hermitian operator H(z1, z2) = J^dag * J + A1^dag * A1 + A2^dag * A2. -/
def adhmH {k N : Nat} (B1 B2 : Mat k k) (J : Mat N k) (z1 z2 : GInt) : Mat k k :=
  let A1 := shiftMat B1 z1
  let A2 := shiftMat B2 z2
  matAdd (matMul (matAdj J) J)
         (matAdd (matMul (matAdj A1) A1) (matMul (matAdj A2) A2))

/-- ADHM (1,1) block H_top(z1, z2) = I * I^dag + A1 * A1^dag + A2 * A2^dag. -/
def adhmHTop {k N : Nat} (B1 B2 : Mat k k) (I : Mat k N) (z1 z2 : GInt) : Mat k k :=
  let A1 := shiftMat B1 z1
  let A2 := shiftMat B2 z2
  matAdd (matMul I (matAdj I))
         (matAdd (matMul A1 (matAdj A1)) (matMul A2 (matAdj A2)))

/-- ADHM (1,2) off-diagonal block of Delta(z1,z2)^dag * Delta(z1,z2):
    I * J + [B1 - z1*I, B2 - z2*I]. -/
def adhmOffDiag {k N : Nat} (B1 B2 : Mat k k) (I : Mat k N) (J : Mat N k) (z1 z2 : GInt) :
    Mat k k :=
  let A1 := shiftMat B1 z1
  let A2 := shiftMat B2 z2
  matAdd (matMul I J) (matComm A1 A2)

theorem matMul_id_right {m n : Nat} (A : Mat m n) (i : Fin m) (j : Fin n) :
    matMul A (matId n) i j = A i j := by
  simp only [matMul, matId]
  rw [sumFin_single j]
  · simp [GInt.mul_one]
  · intro t ht; simp [ht, GInt.mul_zero]

theorem matMul_id_left {m n : Nat} (A : Mat m n) (i : Fin m) (j : Fin n) :
    matMul (matId m) A i j = A i j := by
  simp only [matMul, matId]
  rw [sumFin_single i]
  · simp [GInt.one_mul]
  · intro t ht
    have hne : i ≠ t := fun h => ht h.symm
    simp [hne, GInt.zero_mul]

theorem matMul_scale_right {m p n : Nat} (A : Mat m p) (c : GInt) (B : Mat p n)
    (i : Fin m) (j : Fin n) :
    matMul A (matScale c B) i j = GInt.mul c (matMul A B i j) := by
  simp only [matMul, matScale]
  induction p with
  | zero => simp [sumFin, GInt.mul_zero]
  | succ p ih =>
    simp only [sumFin]
    rw [ih (fun r t => A r t.castSucc) (fun t s => B t.castSucc s)]
    apply GInt.ext <;> simp only [GInt.add, GInt.mul] <;> grind

theorem matMul_scale_left {m p n : Nat} (c : GInt) (A : Mat m p) (B : Mat p n)
    (i : Fin m) (j : Fin n) :
    matMul (matScale c A) B i j = GInt.mul c (matMul A B i j) := by
  simp only [matMul, matScale]
  induction p with
  | zero => simp [sumFin, GInt.mul_zero]
  | succ p ih =>
    simp only [sumFin]
    rw [ih (fun r t => A r t.castSucc) (fun t s => B t.castSucc s)]
    apply GInt.ext <;> simp only [GInt.add, GInt.mul] <;> grind

theorem matMul_sub_right {m p n : Nat} (A : Mat m p) (B C : Mat p n) (i : Fin m) (j : Fin n) :
    matMul A (matSub B C) i j = GInt.sub (matMul A B i j) (matMul A C i j) := by
  simp only [matMul, matSub]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro t
  apply GInt.ext <;> simp only [GInt.mul, GInt.sub] <;> grind

theorem matMul_sub_left {m p n : Nat} (A B : Mat m p) (C : Mat p n) (i : Fin m) (j : Fin n) :
    matMul (matSub A B) C i j = GInt.sub (matMul A C i j) (matMul B C i j) := by
  simp only [matMul, matSub]
  rw [← sumFin_sub]
  apply sumFin_congr
  intro t
  apply GInt.ext <;> simp only [GInt.mul, GInt.sub] <;> grind

/-- Universal ADHM Shift-Invariance Lemma 1: [B1 - z1*I, B2 - z2*I] = [B1, B2] for ALL z1, z2. -/
theorem shift_comm_eq {k : Nat} (B1 B2 : Mat k k) (z1 z2 : GInt) (i j : Fin k) :
    matComm (shiftMat B1 z1) (shiftMat B2 z2) i j = matComm B1 B2 i j := by
  simp only [matComm, matSub, shiftMat]
  rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_sub_right, matMul_sub_right,
      matMul_scale_right, matMul_scale_left, matMul_scale_left,
      matMul_scale_right, matMul_scale_left, matMul_scale_left,
      matMul_scale_right, matMul_scale_right,
      matMul_id_right, matMul_id_left, matMul_id_right, matMul_id_left,
      matMul_id_right]
  apply GInt.ext <;> simp only [GInt.sub, GInt.mul] <;> grind

/-- Universal ADHM Shift-Invariance Lemma 2: [B - z*I, (B - z*I)^dag] = [B, B^dag] for ALL z. -/
theorem shift_adj_comm_eq {k : Nat} (B : Mat k k) (z : GInt) (i j : Fin k) :
    matComm (shiftMat B z) (matAdj (shiftMat B z)) i j = matComm B (matAdj B) i j := by
  have hadj : matAdj (shiftMat B z) = shiftMat (matAdj B) (GInt.conj z) := by
    funext r s
    simp only [matAdj, shiftMat, matSub, matScale, matId]
    by_cases h : s = r
    · subst h; simp only [ite_true]
      apply GInt.ext <;> simp only [GInt.conj, GInt.sub, GInt.mul, GInt.one] <;> grind
    · have h' : r ≠ s := fun hc => h hc.symm
      simp only [h, h', ite_false]
      apply GInt.ext <;> simp only [GInt.conj, GInt.sub, GInt.mul, GInt.zero] <;> grind
  rw [hadj]
  exact shift_comm_eq B (matAdj B) z (GInt.conj z) i j

/-- Universal ADHM Block Factorization Theorem:
    Whenever the Complex & Real ADHM equations hold, Delta(z1,z2)^dag * Delta(z1,z2)
    is strictly block-diagonal I_2 (x) H(z1,z2) for EVERY spacetime point (z1, z2)! -/
theorem adhm_block_factorization {k N : Nat} (B1 B2 : Mat k k) (I : Mat k N) (J : Mat N k)
    (hC : ∀ i j, adhmComplexRes B1 B2 I J i j = GInt.zero)
    (hR : ∀ i j, adhmRealRes B1 B2 I J i j = GInt.zero)
    (z1 z2 : GInt) (i j : Fin k) :
    adhmOffDiag B1 B2 I J z1 z2 i j = GInt.zero ∧
    adhmHTop B1 B2 I z1 z2 i j = adhmH B1 B2 J z1 z2 i j := by
  constructor
  · simp only [adhmOffDiag, matAdd]
    rw [shift_comm_eq]
    have hc := hC i j
    simp only [adhmComplexRes, matAdd] at hc
    rw [GInt.add_comm]
    exact hc
  · have hr := hR i j
    simp only [adhmRealRes, matAdd, matSub] at hr
    rw [← shift_adj_comm_eq B1 z1 i j, ← shift_adj_comm_eq B2 z2 i j] at hr
    simp only [adhmHTop, adhmH, matAdd, matComm, matSub] at hr ⊢
    apply GInt.ext
    · have hre := congrArg GInt.re hr
      simp only [GInt.add, GInt.sub, GInt.zero] at hre ⊢
      omega
    · have him := congrArg GInt.im hr
      simp only [GInt.add, GInt.sub, GInt.zero] at him ⊢
      omega

/-! ## Section 3: Universal All-k (k >= 3) 3-Parameter Separated Cyclic-Ring Irreducible SU(3) Multi-Instanton Family -/

/-- Pythagorean-Arc SU(3) parameters derived from 3 free integers (m, n, r):
    p = 2*m*n, q = m^2 - n^2, h = m^2 + n^2  (satisfying p^2 + q^2 = h^2 identically). -/
def paramP (m n : Int) : Int := 2 * m * n
def paramQ (m n : Int) : Int := m * m - n * n
def paramH (m n : Int) : Int := m * m + n * n

theorem pythag_identity (m n : Int) :
    paramP m n * paramP m n + paramQ m n * paramQ m n = paramH m n * paramH m n := by
  simp only [paramP, paramQ, paramH]
  grind

/-- Cyclic successor (j + 1) mod k on Fin k. -/
def cycNext {k : Nat} (hk : 3 ≤ k) (j : Fin k) : Fin k :=
  if h : j.val + 1 < k then ⟨j.val + 1, h⟩ else ⟨0, by omega⟩

/-- Cyclic predecessor (j - 1) mod k on Fin k. -/
def cycPrev {k : Nat} (hk : 3 ≤ k) (j : Fin k) : Fin k :=
  if h : j.val = 0 then ⟨k - 1, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem cycNext_prev {k : Nat} (hk : 3 ≤ k) (j : Fin k) :
    cycNext hk (cycPrev hk j) = j := by
  apply Fin.ext
  unfold cycNext cycPrev
  by_cases h0 : j.val = 0
  · simp only [h0, dite_true]
    have hnot : ¬(k - 1 + 1 < k) := by omega
    simp only [hnot, dite_false]
  · simp only [h0, dite_false]
    have hlt : j.val - 1 + 1 < k := by have := j.isLt; omega
    simp only [hlt, dite_true]
    omega

theorem cycPrev_next {k : Nat} (hk : 3 ≤ k) (j : Fin k) :
    cycPrev hk (cycNext hk j) = j := by
  apply Fin.ext
  unfold cycNext cycPrev
  by_cases hlt : j.val + 1 < k
  · simp only [hlt, dite_true]
    have hne : ¬(j.val + 1 = 0) := by omega
    simp only [hne, dite_false]
    omega
  · simp only [hlt, dite_false, dite_true]
    have hj := j.isLt
    omega

theorem cycNext_eq_iff {k : Nat} (hk : 3 ≤ k) (i j : Fin k) :
    cycNext hk i = j ↔ i = cycPrev hk j := by
  constructor
  · intro h; rw [← h, cycPrev_next]
  · intro h; rw [h, cycNext_prev]

/-- Arc weight a(j) for B1 along the 3-arc cycle (s1 = 1, s2 = 2):
    j = 0 -> p;  j = 1 -> r;  j >= 2 -> h. -/
def arcA (m n r : Int) (j : Nat) : Int :=
  if j = 0 then paramP m n
  else if j = 1 then r
  else paramH m n

/-- Arc weight b(j) for B2 along the 3-arc cycle:
    j = 0 -> +p;  j = 1 -> -r;  j >= 2 -> +h. -/
def arcB (m n r : Int) (j : Nat) : Int :=
  if j = 0 then paramP m n
  else if j = 1 then -r
  else paramH m n

/-- SU(3) Cyclic-Ring ADHM matrix B1 (k x k): (B1)_{i, cycNext i} = arcA(i). -/
def su3B1 {k : Nat} (hk : 3 ≤ k) (m n r : Int) : Mat k k :=
  fun i j => if j = cycNext hk i then GInt.ofInt (arcA m n r i.val) else GInt.zero

/-- SU(3) Cyclic-Ring ADHM matrix B2 (k x k): (B2)_{cycNext j, j} = arcB(j). -/
def su3B2 {k : Nat} (hk : 3 ≤ k) (m n r : Int) : Mat k k :=
  fun i j => if i = cycNext hk j then GInt.ofInt (arcB m n r j.val) else GInt.zero

/-- SU(3) framing weights alpha_c at junction vertices 0, 1, 2. -/
def su3Alpha (m n r : Int) (c : Fin 3) : GInt :=
  match c.val with
  | 0 => ⟨paramQ m n, 0⟩
  | 1 => ⟨paramP m n, r⟩
  | _ => ⟨paramH m n, r⟩

/-- SU(3) co-framing weights beta_c at junction vertices 0, 1, 2. -/
def su3Beta (m n r : Int) (c : Fin 3) : GInt :=
  match c.val with
  | 0 => ⟨paramQ m n, 0⟩
  | 1 => ⟨paramP m n, -r⟩
  | _ => ⟨-(paramH m n), r⟩

/-- SU(3) Cyclic-Ring ADHM matrix I (k x 3): supported on junction vertices 0, 1, 2. -/
def su3I {k : Nat} (_hk : 3 ≤ k) (m n r : Int) : Mat k 3 :=
  fun i c => if i.val = c.val then su3Alpha m n r c else GInt.zero

/-- SU(3) Cyclic-Ring ADHM matrix J (3 x k): supported on junction vertices 0, 1, 2. -/
def su3J {k : Nat} (_hk : 3 ≤ k) (m n r : Int) : Mat 3 k :=
  fun c j => if j.val = c.val then su3Beta m n r c else GInt.zero

theorem su3_B1B2_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (su3B1 hk m n r) (su3B2 hk m n r) i j =
    if i = j then GInt.ofInt (arcA m n r i.val * arcB m n r i.val) else GInt.zero := by
  simp only [matMul, su3B1, su3B2]
  rw [sumFin_single (cycNext hk i)]
  · simp only [ite_true]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      apply GInt.ext <;> simp [GInt.mul, GInt.ofInt]
    · have hne : cycNext hk i ≠ cycNext hk j := by
        intro hc
        apply h
        have h2 := congrArg (cycPrev hk) hc
        rw [cycPrev_next, cycPrev_next] at h2
        exact h2
      simp only [h, hne, ite_false, GInt.mul_zero]
  · intro t ht
    simp only [ht, ite_false, GInt.zero_mul]

theorem su3_B2B1_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (su3B2 hk m n r) (su3B1 hk m n r) i j =
    if i = j then GInt.ofInt (arcA m n r (cycPrev hk i).val * arcB m n r (cycPrev hk i).val)
    else GInt.zero := by
  simp only [matMul, su3B1, su3B2]
  rw [sumFin_single (cycPrev hk i)]
  · rw [cycNext_prev]
    simp only [ite_true]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      apply GInt.ext <;> simp only [GInt.mul, GInt.ofInt] <;> grind
    · have hne : j ≠ i := fun hc => h hc.symm
      simp only [h, hne, ite_false, GInt.mul_zero]
  · intro t ht
    have hne : i ≠ cycNext hk t := by
      intro hc
      apply ht
      rw [← (cycNext_eq_iff hk t i).mp hc.symm]
    simp only [hne, ite_false, GInt.zero_mul]

theorem su3_IJ_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (su3I hk m n r) (su3J hk m n r) i j =
    if h : i = j ∧ i.val < 3 then
      GInt.mul (su3Alpha m n r ⟨i.val, h.2⟩) (su3Beta m n r ⟨i.val, h.2⟩)
    else GInt.zero := by
  simp only [matMul, su3I, su3J]
  by_cases hi : i.val < 3
  · let c0 : Fin 3 := ⟨i.val, hi⟩
    rw [sumFin_single c0]
    · simp only [c0, ite_true]
      by_cases hij : i = j
      · subst hij
        simp only [hi, and_self, dite_true, ite_true]
      · have hne : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm)
        simp only [hij, false_and, dite_false, hne, ite_false, GInt.mul_zero]
    · intro c hc
      have hne : i.val ≠ c.val := fun hv => hc (Fin.ext hv.symm)
      simp only [hne, ite_false, GInt.zero_mul]
  · have hz : sumFin (fun c : Fin 3 =>
        GInt.mul (if i.val = c.val then su3Alpha m n r c else GInt.zero)
                 (if j.val = c.val then su3Beta m n r c else GInt.zero)) = GInt.zero := by
      apply sumFin_zero
      intro c
      have hne : i.val ≠ c.val := by have := c.isLt; omega
      simp only [hne, ite_false, GInt.zero_mul]
    rw [hz]
    have hnot : ¬(i = j ∧ i.val < 3) := fun h => hi h.2
    simp only [hnot, dite_false]

/-- UNIVERSAL THEOREM 1 (All-k Complex ADHM Equation):
    For EVERY charge k >= 3 and EVERY integer moduli triple (m, n, r),
    [B1, B2] + I * J = 0 identically! -/
theorem su3_cyclic_complex_adhm_all_k {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    adhmComplexRes (su3B1 hk m n r) (su3B2 hk m n r) (su3I hk m n r) (su3J hk m n r) i j =
    GInt.zero := by
  simp only [adhmComplexRes, matAdd, matComm, matSub]
  rw [su3_B1B2_entry, su3_B2B1_entry, su3_IJ_entry]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    by_cases h0 : i.val = 0
    · have hpv : (cycPrev hk i).val = k - 1 := by simp [cycPrev, h0]
      have hge2 : ¬(k - 1 = 0) ∧ ¬(k - 1 = 1) := by omega
      simp only [hpv, h0, arcA, arcB, hge2.1, hge2.2, ite_true, ite_false,
                 su3Alpha, su3Beta, paramP, paramQ, paramH]
      have hlt3 : (0 : Nat) < 3 := by omega
      simp only [hlt3, and_self, dite_true]
      apply GInt.ext <;> simp only [GInt.add, GInt.sub, GInt.mul, GInt.ofInt, GInt.zero] <;> grind
    · by_cases h1 : i.val = 1
      · have hpv : (cycPrev hk i).val = 0 := by simp [cycPrev, h1]
        simp only [hpv, h1, arcA, arcB, ite_true, su3Alpha, su3Beta]
        have hlt3 : (1 : Nat) < 3 := by omega
        simp only [hlt3, and_self, dite_true]
        apply GInt.ext <;> simp only [GInt.add, GInt.sub, GInt.mul, GInt.ofInt, GInt.zero] <;> grind
      · by_cases h2 : i.val = 2
        · have hpv : (cycPrev hk i).val = 1 := by simp [cycPrev, h2]
          simp only [hpv, h2, arcA, arcB, ite_true, su3Alpha, su3Beta]
          have hlt3 : (2 : Nat) < 3 := by omega
          simp only [hlt3, and_self, dite_true]
          apply GInt.ext <;> simp only [GInt.add, GInt.sub, GInt.mul, GInt.ofInt, GInt.zero] <;> grind
        · have hge3 : ¬(i.val < 3) := by omega
          have hpv : (cycPrev hk i).val = i.val - 1 := by simp [cycPrev, h0]
          have hpge2 : ¬(i.val - 1 = 0) ∧ ¬(i.val - 1 = 1) := by omega
          simp only [hge3, and_false, dite_false, hpv, arcA, arcB, h0, h1, hpge2.1, hpge2.2, ite_false]
          apply GInt.ext <;> simp [GInt.add, GInt.sub, GInt.ofInt, GInt.zero]
  · simp only [hij, false_and, dite_false, ite_false]
    apply GInt.ext <;> simp [GInt.add, GInt.sub, GInt.zero]

theorem su3_B1_B1adj_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (su3B1 hk m n r) (matAdj (su3B1 hk m n r)) i j =
    if i = j then GInt.ofInt (arcA m n r i.val * arcA m n r i.val) else GInt.zero := by
  simp only [matMul, matAdj, su3B1]
  rw [sumFin_single (cycNext hk i)]
  · simp only [ite_true]
    by_cases h : i = j
    · subst h; simp only [ite_true]
      apply GInt.ext <;> simp [GInt.mul, GInt.conj, GInt.ofInt]
    · have hne : cycNext hk i ≠ cycNext hk j := by
        intro hc; apply h
        have h2 := congrArg (cycPrev hk) hc
        rw [cycPrev_next, cycPrev_next] at h2; exact h2
      simp only [h, hne, ite_false, GInt.conj, GInt.zero, GInt.mul]
      apply GInt.ext <;> simp
  · intro t ht; simp only [ht, ite_false, GInt.zero_mul]

theorem su3_B1adj_B1_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (matAdj (su3B1 hk m n r)) (su3B1 hk m n r) i j =
    if i = j then GInt.ofInt (arcA m n r (cycPrev hk i).val * arcA m n r (cycPrev hk i).val)
    else GInt.zero := by
  simp only [matMul, matAdj, su3B1]
  rw [sumFin_single (cycPrev hk i)]
  · rw [cycNext_prev]; simp only [ite_true]
    by_cases h : i = j
    · subst h; simp only [ite_true]
      apply GInt.ext <;> simp [GInt.mul, GInt.conj, GInt.ofInt]
    · have hne : j ≠ i := fun hc => h hc.symm
      simp only [h, hne, ite_false, GInt.mul_zero]
  · intro t ht
    have hne : i ≠ cycNext hk t := by
      intro hc; apply ht; rw [← (cycNext_eq_iff hk t i).mp hc.symm]
    simp only [hne, ite_false, GInt.conj, GInt.zero, GInt.mul]
    apply GInt.ext <;> simp

theorem su3_B2_B2adj_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (su3B2 hk m n r) (matAdj (su3B2 hk m n r)) i j =
    if i = j then GInt.ofInt (arcB m n r (cycPrev hk i).val * arcB m n r (cycPrev hk i).val)
    else GInt.zero := by
  simp only [matMul, matAdj, su3B2]
  rw [sumFin_single (cycPrev hk i)]
  · rw [cycNext_prev]; simp only [ite_true]
    by_cases h : i = j
    · subst h; simp only [ite_true]
      apply GInt.ext <;> simp [GInt.mul, GInt.conj, GInt.ofInt]
    · have hne : j ≠ i := fun hc => h hc.symm
      simp only [h, hne, ite_false, GInt.conj, GInt.zero, GInt.mul]
      apply GInt.ext <;> simp
  · intro t ht
    have hne : i ≠ cycNext hk t := by
      intro hc; apply ht; rw [← (cycNext_eq_iff hk t i).mp hc.symm]
    simp only [hne, ite_false, GInt.zero_mul]

theorem su3_B2adj_B2_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (matAdj (su3B2 hk m n r)) (su3B2 hk m n r) i j =
    if i = j then GInt.ofInt (arcB m n r i.val * arcB m n r i.val) else GInt.zero := by
  simp only [matMul, matAdj, su3B2]
  rw [sumFin_single (cycNext hk i)]
  · simp only [ite_true]
    by_cases h : i = j
    · subst h; simp only [ite_true]
      apply GInt.ext <;> simp [GInt.mul, GInt.conj, GInt.ofInt]
    · have hne : cycNext hk i ≠ cycNext hk j := by
        intro hc; apply h
        have h2 := congrArg (cycPrev hk) hc
        rw [cycPrev_next, cycPrev_next] at h2; exact h2
      simp only [h, hne, ite_false, GInt.mul_zero]
  · intro t ht
    simp only [ht, ite_false, GInt.conj, GInt.zero, GInt.mul]
    apply GInt.ext <;> simp

theorem su3_IIadj_eq_JadjJ {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    matMul (su3I hk m n r) (matAdj (su3I hk m n r)) i j =
    matMul (matAdj (su3J hk m n r)) (su3J hk m n r) i j := by
  simp only [matMul, matAdj, su3I, su3J]
  apply sumFin_congr
  intro c
  by_cases hi : i.val = c.val
  · by_cases hj : j.val = c.val
    · simp only [hi, hj, ite_true]
      match c with
      | ⟨0, _⟩ => apply GInt.ext <;> simp [su3Alpha, su3Beta, GInt.mul, GInt.conj]
      | ⟨1, _⟩ => apply GInt.ext <;> simp only [su3Alpha, su3Beta, GInt.mul, GInt.conj] <;> grind
      | ⟨2, _⟩ => apply GInt.ext <;> simp only [su3Alpha, su3Beta, GInt.mul, GInt.conj] <;> grind
    · simp only [hi, hj, ite_true, ite_false]
      apply GInt.ext <;> simp [GInt.mul, GInt.conj, GInt.zero]
  · simp only [hi, ite_false]
    apply GInt.ext <;> simp [GInt.mul, GInt.conj, GInt.zero]

theorem arcB_sq_eq_arcA_sq (m n r : Int) (j : Nat) :
    arcB m n r j * arcB m n r j = arcA m n r j * arcA m n r j := by
  simp only [arcA, arcB]
  split
  · rfl
  · split
    · grind
    · rfl

/-- UNIVERSAL THEOREM 2 (All-k Real ADHM Equation):
    For EVERY charge k >= 3 and EVERY integer moduli triple (m, n, r),
    [B1, B1^dag] + [B2, B2^dag] + I * I^dag - J^dag * J = 0 identically! -/
theorem su3_cyclic_real_adhm_all_k {k : Nat} (hk : 3 ≤ k) (m n r : Int) (i j : Fin k) :
    adhmRealRes (su3B1 hk m n r) (su3B2 hk m n r) (su3I hk m n r) (su3J hk m n r) i j =
    GInt.zero := by
  simp only [adhmRealRes, matAdd, matSub, matComm]
  rw [su3_B1_B1adj_entry, su3_B1adj_B1_entry, su3_B2_B2adj_entry, su3_B2adj_B2_entry,
      su3_IIadj_eq_JadjJ, GInt.sub_self, GInt.add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, arcB_sq_eq_arcA_sq]
    apply GInt.ext <;> simp only [GInt.add, GInt.sub, GInt.ofInt, GInt.zero] <;> grind
  · simp only [hij, ite_false]
    apply GInt.ext <;> simp [GInt.add, GInt.sub, GInt.zero]

/-- UNIVERSAL THEOREM 3 (All-k Exact Block Factorization of Delta(z1,z2)^dag * Delta(z1,z2)):
    For EVERY charge k >= 3, EVERY (m, n, r), and EVERY (z1, z2),
    Delta(z1,z2)^dag * Delta(z1,z2) = I_2 (x) H(z1,z2) identically! -/
theorem su3_cyclic_delta_factorization_all_k {k : Nat} (hk : 3 ≤ k) (m n r : Int)
    (z1 z2 : GInt) (i j : Fin k) :
    adhmOffDiag (su3B1 hk m n r) (su3B2 hk m n r) (su3I hk m n r) (su3J hk m n r) z1 z2 i j =
      GInt.zero ∧
    adhmHTop (su3B1 hk m n r) (su3B2 hk m n r) (su3I hk m n r) z1 z2 i j =
      adhmH (su3B1 hk m n r) (su3B2 hk m n r) (su3J hk m n r) z1 z2 i j :=
  adhm_block_factorization _ _ _ _
    (su3_cyclic_complex_adhm_all_k hk m n r)
    (su3_cyclic_real_adhm_all_k hk m n r)
    z1 z2 i j

/-! ## Section 4: Universal All-k Global Smoothness / Non-Degeneracy over ANY Linearly Ordered Commutative Ring R (including R^4 = C^2!) -/

open LinOrdCommRing in
/-- Finite sum in R over Fin n. -/
def sumR {R : Type} [LinOrdCommRing R] : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => LinOrdCommRing.zero
  | _ + 1, f => LinOrdCommRing.add (sumR (fun i => f i.castSucc)) (f (Fin.last _))

theorem sumR_nonneg {R : Type} [LinOrdCommRing R] {n : Nat} (f : Fin n → R)
    (h : ∀ i, LinOrdCommRing.le LinOrdCommRing.zero (f i)) :
    LinOrdCommRing.le LinOrdCommRing.zero (sumR f) := by
  induction n with
  | zero => exact LinOrdCommRing.le_refl _
  | succ n ih => exact LinOrdCommRing.add_nonneg (ih _ (fun i => h i.castSucc)) (h (Fin.last n))

/-- Exact Hermitian quadratic form v^dag * H(z1, z2) * v over ANY linearly ordered ring R:
    Q_k(z1, z2, v) = ||J v||^2 + ||(B1 - z1) v||^2 + ||(B2 - z2) v||^2. -/
def su3QuadForm {R : Type} [LinOrdCommRing R] {k : Nat} (hk : 3 ≤ k)
    (m n r : Int) (z1 z2 : CR R) (v : Fin k → CR R) : R :=
  let qR := LinOrdCommRing.ofInt (R := R) (paramQ m n)
  let pR := LinOrdCommRing.ofInt (R := R) (paramP m n)
  let hR := LinOrdCommRing.ofInt (R := R) (paramH m n)
  let rR := LinOrdCommRing.ofInt (R := R) r
  let jTerm :=
    LinOrdCommRing.add
      (CR.normSq (CR.mul ⟨qR, LinOrdCommRing.zero⟩ (v ⟨0, by omega⟩)))
      (LinOrdCommRing.add
        (CR.normSq (CR.mul ⟨pR, LinOrdCommRing.neg rR⟩ (v ⟨1, by omega⟩)))
        (CR.normSq (CR.mul ⟨LinOrdCommRing.neg hR, rR⟩ (v ⟨2, by omega⟩))))
  let b1Term := sumR (fun j : Fin k =>
    CR.normSq (CR.sub (CR.scaleR (LinOrdCommRing.ofInt (arcA m n r j.val)) (v (cycNext hk j)))
                      (CR.mul z1 (v j))))
  let b2Term := sumR (fun j : Fin k =>
    CR.normSq (CR.sub (CR.scaleR (LinOrdCommRing.ofInt (arcB m n r (cycPrev hk j).val)) (v (cycPrev hk j)))
                      (CR.mul z2 (v j))))
  LinOrdCommRing.add jTerm (LinOrdCommRing.add b1Term b2Term)

/-- Exact squared Euclidean norm ||v||^2 = sum_{j=0}^{k-1} |v_j|^2 over R. -/
def vecNormSq {R : Type} [LinOrdCommRing R] {k : Nat} (v : Fin k → CR R) : R :=
  sumR (fun j => CR.normSq (v j))

/-- Sum over a contiguous sub-range {start, ..., start + len - 1} in R. -/
def sumRange {R : Type} [LinOrdCommRing R] (f : Nat → R) (start : Nat) : Nat → R
  | 0 => LinOrdCommRing.zero
  | len + 1 => LinOrdCommRing.add (sumRange f start len) (f (start + len))

theorem sumRange_nonneg {R : Type} [LinOrdCommRing R] (f : Nat → R) (start len : Nat)
    (h : ∀ d, d < len → LinOrdCommRing.le LinOrdCommRing.zero (f (start + d))) :
    LinOrdCommRing.le LinOrdCommRing.zero (sumRange f start len) := by
  induction len with
  | zero => exact LinOrdCommRing.le_refl _
  | succ len ih =>
    exact LinOrdCommRing.add_nonneg (ih (fun d hd => h d (Nat.lt_succ_of_lt hd))) (h len (Nat.lt_succ_self len))

theorem sumRange_congr {R : Type} [LinOrdCommRing R] (f1 f2 : Nat → R) (start len : Nat)
    (h : ∀ d, d < len → f1 (start + d) = f2 (start + d)) :
    sumRange f1 start len = sumRange f2 start len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumRange, h len (Nat.lt_succ_self len)]
    rw [ih (fun d hd => h d (Nat.lt_succ_of_lt hd))]

theorem sumRange_peel {R : Type} [LinOrdCommRing R] (f : Nat → R) : ∀ len : Nat,
    sumRange f 0 (len + 1) =
    LinOrdCommRing.add (f 0) (sumRange (fun d => f (d + 1)) 0 len)
  | 0 => by simp [sumRange, LinOrdCommRing.zero_add, LinOrdCommRing.add_zero]
  | len + 1 => by
    change LinOrdCommRing.add (sumRange f 0 (len + 1)) (f (0 + (len + 1))) =
           LinOrdCommRing.add (f 0) (LinOrdCommRing.add (sumRange (fun d => f (d + 1)) 0 len) (f (0 + len + 1)))
    rw [sumRange_peel f len, LinOrdCommRing.add_assoc, Nat.zero_add, Nat.zero_add]

/-- Helper: algebraic step shared by forward & backward chain bounds. -/
theorem chain_step_algebra {R : Type} [LinOrdCommRing R] (L : Nat) (h2 SL wL wLp1 diffL sumD w0 : R)
    (hh2 : LinOrdCommRing.le LinOrdCommRing.zero h2)
    (hSL0 : LinOrdCommRing.le LinOrdCommRing.zero SL)
    (hwL0 : LinOrdCommRing.le LinOrdCommRing.zero wL)
    (hdiffL0 : LinOrdCommRing.le LinOrdCommRing.zero diffL)
    (hstep : LinOrdCommRing.le (LinOrdCommRing.mul h2 wLp1)
               (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.ofNat 2) diffL)
                                   (LinOrdCommRing.mul (LinOrdCommRing.ofNat 2) (LinOrdCommRing.mul h2 wL))))
    (ih : LinOrdCommRing.le (LinOrdCommRing.mul h2 (LinOrdCommRing.add SL wL))
            (LinOrdCommRing.add (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ L)) (LinOrdCommRing.mul h2 w0))
                                (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ L)) sumD))) :
    LinOrdCommRing.le (LinOrdCommRing.mul h2 (LinOrdCommRing.add (LinOrdCommRing.add SL wL) wLp1))
      (LinOrdCommRing.add
         (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ (L + 1))) (LinOrdCommRing.mul h2 w0))
         (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ (L + 1))) (LinOrdCommRing.add sumD diffL))) := by
  open LinOrdCommRing in
  have h4ih := mul_le_mul_of_nonneg_left ih (ofNat_nonneg 4)
  rw [left_distrib (ofNat 4) (mul (ofNat (4 ^ L)) (mul h2 w0)) (mul (ofNat (4 ^ L)) sumD),
      ← mul_assoc (ofNat 4) (ofNat (4 ^ L)), ← mul_assoc (ofNat 4) (ofNat (4 ^ L))] at h4ih
  have hpow : mul (ofNat (R := R) 4) (ofNat (4 ^ L)) = ofNat (4 ^ (L + 1)) := by
    rw [← ofNat_mul, Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at h4ih
  have h1 : le (mul h2 (add (add SL wL) wLp1))
               (add (add (mul h2 SL) (mul h2 wL))
                    (add (mul (ofNat 2) diffL) (mul (ofNat 2) (mul h2 wL)))) := by
    rw [left_distrib, left_distrib]
    exact add_le_add_left _ hstep
  have hSL_le : le (mul h2 SL) (mul (ofNat 4) (mul h2 SL)) := by
    have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) (by omega : 1 ≤ 4)) (mul_nonneg hh2 hSL0)
    have h1eq : mul (ofNat (R := R) 1) (mul h2 SL) = mul h2 SL := by simp [ofNat, zero_add, one_mul]
    rw [h1eq] at hm
    exact hm
  have hwL_le : le (add (mul h2 wL) (mul (ofNat 2) (mul h2 wL))) (mul (ofNat 4) (mul h2 wL)) := by
    have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) (by omega : 3 ≤ 4)) (mul_nonneg hh2 hwL0)
    have h3eq : mul (ofNat (R := R) 3) (mul h2 wL) = add (mul h2 wL) (mul (ofNat 2) (mul h2 wL)) := by
      simp only [ofNat, right_distrib, one_mul, add_comm]
    rw [h3eq] at hm
    exact hm
  have h24 : 2 ≤ 4 ^ (L + 1) := by
    have hp : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by omega)
    rw [Nat.pow_succ]; omega
  have hdiff_le : le (mul (ofNat 2) diffL) (mul (ofNat (4 ^ (L + 1))) diffL) :=
    mul_le_mul_of_nonneg_right (ofNat_le_ofNat h24) hdiffL0
  have hcomb := add_le_add (add_le_add hSL_le hwL_le) hdiff_le
  rw [← left_distrib, ← left_distrib] at hcomb
  have hrearr :
      add (add (mul h2 SL) (mul h2 wL)) (add (mul (ofNat 2) diffL) (mul (ofNat 2) (mul h2 wL))) =
      add (add (mul h2 SL) (add (mul h2 wL) (mul (ofNat 2) (mul h2 wL)))) (mul (ofNat 2) diffL) := by
    rw [add_comm (mul (ofNat 2) diffL) (mul (ofNat 2) (mul h2 wL)),
        ← add_assoc (add (mul h2 SL) (mul h2 wL)), add_assoc (mul h2 SL)]
  have h2_bound :
      le (add (add (mul h2 SL) (mul h2 wL)) (add (mul (ofNat 2) diffL) (mul (ofNat 2) (mul h2 wL))))
         (add (mul (ofNat 4) (mul h2 (add SL wL))) (mul (ofNat (4 ^ (L + 1))) diffL)) := by
    rw [hrearr]; exact hcomb
  have h3 := add_le_add_right h4ih (mul (ofNat (4 ^ (L + 1))) diffL)
  rw [add_assoc, ← left_distrib] at h3
  exact le_trans (le_trans h1 h2_bound) h3

/-- Forward telescoping chain lower bound (valid whenever |z|^2 <= h^2 over ANY ring R). -/
theorem chain_fwd_bound {R : Type} [LinOrdCommRing R] (hR : R) (z : CR R)
    (hz : LinOrdCommRing.le (CR.normSq z) (LinOrdCommRing.mul hR hR)) (w : Nat → CR R) :
    ∀ L : Nat,
      LinOrdCommRing.le
        (LinOrdCommRing.mul (LinOrdCommRing.mul hR hR) (sumRange (fun d => CR.normSq (w d)) 0 (L + 1)))
        (LinOrdCommRing.add
           (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ L))
             (LinOrdCommRing.mul (LinOrdCommRing.mul hR hR) (CR.normSq (w 0))))
           (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ L))
             (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w (d + 1))) (CR.mul z (w d)))) 0 L)))
  | 0 => by
    simp only [Nat.pow_zero, sumRange, LinOrdCommRing.zero_add, LinOrdCommRing.mul_zero,
               LinOrdCommRing.add_zero, LinOrdCommRing.ofNat, LinOrdCommRing.one_mul]
    exact LinOrdCommRing.le_refl _
  | L + 1 => by
    have ih := chain_fwd_bound hR z hz w L
    have hstep0 := CR.two_normSq_sub_ge_left (CR.scaleR hR (w (L + 1))) (CR.mul z (w L))
    rw [CR.normSq_scaleR, CR.normSq_mul] at hstep0
    have hzW := LinOrdCommRing.mul_le_mul_of_nonneg_right hz (CR.normSq_nonneg (w L))
    have hstep := LinOrdCommRing.le_trans hstep0
      (LinOrdCommRing.add_le_add_left _ (LinOrdCommRing.mul_le_mul_of_nonneg_left hzW (LinOrdCommRing.ofNat_nonneg 2)))
    have hfin := chain_step_algebra L (LinOrdCommRing.mul hR hR)
      (sumRange (fun d => CR.normSq (w d)) 0 L) (CR.normSq (w L)) (CR.normSq (w (L + 1)))
      (CR.normSq (CR.sub (CR.scaleR hR (w (L + 1))) (CR.mul z (w L))))
      (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w (d + 1))) (CR.mul z (w d)))) 0 L)
      (CR.normSq (w 0))
      (LinOrdCommRing.sq_nonneg hR)
      (sumRange_nonneg _ 0 L (fun _ _ => CR.normSq_nonneg _))
      (CR.normSq_nonneg _) (CR.normSq_nonneg _) hstep
      (by simpa only [sumRange, Nat.zero_add] using ih)
    simpa only [sumRange, Nat.zero_add] using hfin

/-- Backward telescoping chain lower bound (valid whenever h^2 <= |z|^2 over ANY ring R). -/
theorem chain_bwd_bound {R : Type} [LinOrdCommRing R] (hR : R) (z : CR R)
    (hz : LinOrdCommRing.le (LinOrdCommRing.mul hR hR) (CR.normSq z)) (w : Nat → CR R) :
    ∀ L : Nat,
      LinOrdCommRing.le
        (LinOrdCommRing.mul (LinOrdCommRing.mul hR hR) (sumRange (fun d => CR.normSq (w d)) 0 (L + 1)))
        (LinOrdCommRing.add
           (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ L))
             (LinOrdCommRing.mul (LinOrdCommRing.mul hR hR) (CR.normSq (w 0))))
           (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ L))
             (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w d)) (CR.mul z (w (d + 1))))) 0 L)))
  | 0 => by
    simp only [Nat.pow_zero, sumRange, LinOrdCommRing.zero_add, LinOrdCommRing.mul_zero,
               LinOrdCommRing.add_zero, LinOrdCommRing.ofNat, LinOrdCommRing.one_mul]
    exact LinOrdCommRing.le_refl _
  | L + 1 => by
    have ih := chain_bwd_bound hR z hz w L
    have hstep0 := CR.two_normSq_sub_ge_right (CR.scaleR hR (w L)) (CR.mul z (w (L + 1)))
    rw [CR.normSq_scaleR, CR.normSq_mul] at hstep0
    have hzW := LinOrdCommRing.mul_le_mul_of_nonneg_right hz (CR.normSq_nonneg (w (L + 1)))
    have hstep := LinOrdCommRing.le_trans hzW hstep0
    have hfin := chain_step_algebra L (LinOrdCommRing.mul hR hR)
      (sumRange (fun d => CR.normSq (w d)) 0 L) (CR.normSq (w L)) (CR.normSq (w (L + 1)))
      (CR.normSq (CR.sub (CR.scaleR hR (w L)) (CR.mul z (w (L + 1)))))
      (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w d)) (CR.mul z (w (d + 1))))) 0 L)
      (CR.normSq (w 0))
      (LinOrdCommRing.sq_nonneg hR)
      (sumRange_nonneg _ 0 L (fun _ _ => CR.normSq_nonneg _))
      (CR.normSq_nonneg _) (CR.normSq_nonneg _) hstep
      (by simpa only [sumRange, Nat.zero_add] using ih)
    simpa only [sumRange, Nat.zero_add] using hfin

theorem sumR_eq_sumRange {R : Type} [LinOrdCommRing R] {k : Nat} (f : Fin k → R) (g : Nat → R)
    (h : ∀ j : Fin k, f j = g j.val) :
    sumR f = sumRange g 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumR, sumRange, Nat.zero_add, h (Fin.last k), Fin.val_last]
    rw [ih (fun j => f j.castSucc) (fun j => h j.castSucc)]

theorem sumRange_split {R : Type} [LinOrdCommRing R] (g : Nat → R) (a b : Nat) :
    sumRange g 0 (a + b) = LinOrdCommRing.add (sumRange g 0 a) (sumRange g a b) := by
  induction b with
  | zero => simp [sumRange, LinOrdCommRing.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [sumRange, Nat.zero_add, ih, LinOrdCommRing.add_assoc]

theorem sumRange_shift {R : Type} [LinOrdCommRing R] (g : Nat → R) (a b : Nat) :
    sumRange g a b = sumRange (fun d => g (a + d)) 0 b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [sumRange, Nat.zero_add, ih]

theorem sumRange_rev {R : Type} [LinOrdCommRing R] (g : Nat → R) (a : Nat) : ∀ len : Nat,
    sumRange g a len = sumRange (fun d => g (a + len - 1 - d)) 0 len
  | 0 => rfl
  | len + 1 => by
    rw [sumRange_peel]
    simp only [sumRange]
    have h0 : a + (len + 1) - 1 - 0 = a + len := by omega
    rw [h0, LinOrdCommRing.add_comm (g (a + len))]
    congr 1
    rw [sumRange_rev g a len]
    apply sumRange_congr
    intro d hd
    have he : a + len - 1 - (0 + d) = a + (len + 1) - 1 - (0 + d + 1) := by omega
    rw [he]

theorem ofInt_nonneg {R : Type} [LinOrdCommRing R] {a : Int} (h : 0 ≤ a) :
    LinOrdCommRing.le (LinOrdCommRing.zero (R := R)) (LinOrdCommRing.ofInt a) := by
  cases a with
  | ofNat n => exact LinOrdCommRing.ofNat_nonneg n
  | negSucc _ => omega

theorem ofInt_sub_nat {R : Type} [LinOrdCommRing R] (x y : Nat) :
    LinOrdCommRing.ofInt (R := R) ((x : Int) - (y : Int)) =
    LinOrdCommRing.add (LinOrdCommRing.ofNat x) (LinOrdCommRing.neg (LinOrdCommRing.ofNat y)) := by
  open LinOrdCommRing in
  induction y generalizing x with
  | zero =>
    have heq : (x : Int) - ((0 : Nat) : Int) = Int.ofNat x := rfl
    rw [heq]
    simp only [ofInt, ofNat]
    have hz : neg (zero (R := R)) = zero := neg_eq_of_add_eq_zero (zero_add _)
    rw [hz, add_zero]
  | succ y ih =>
    cases x with
    | zero =>
      have heq : ((0 : Nat) : Int) - ((y + 1 : Nat) : Int) = Int.negSucc y := by
        change (0 : Int) - ((y + 1 : Nat) : Int) = -((y + 1 : Nat) : Int); omega
      rw [heq]
      simp only [ofInt, ofNat, zero_add]
    | succ x =>
      have hstep : ((x + 1 : Nat) : Int) - ((y + 1 : Nat) : Int) = (x : Int) - (y : Int) := by omega
      rw [hstep, ih x]
      simp only [ofNat, neg_add]
      calc
        add (ofNat (R := R) x) (neg (ofNat y))
            = add (add (ofNat x) (neg (ofNat y))) zero := (add_zero _).symm
        _ = add (add (ofNat x) (neg (ofNat y))) (add one (neg one)) := by rw [add_right_neg]
        _ = add (add (ofNat x) one) (add (neg (ofNat y)) (neg one)) := add4_swap _ _ _ _

theorem ofInt_add {R : Type} [LinOrdCommRing R] (a b : Int) :
    LinOrdCommRing.ofInt (R := R) (a + b) =
    LinOrdCommRing.add (LinOrdCommRing.ofInt a) (LinOrdCommRing.ofInt b) := by
  open LinOrdCommRing in
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      have heq : Int.ofNat x + Int.ofNat y = Int.ofNat (x + y) := rfl
      rw [heq]; simp only [ofInt, ofNat_add]
    | negSucc y =>
      have heq : Int.ofNat x + Int.negSucc y = (x : Int) - ((y + 1 : Nat) : Int) := by
        change (x : Int) + -((y + 1 : Nat) : Int) = (x : Int) - ((y + 1 : Nat) : Int); omega
      rw [heq, ofInt_sub_nat x (y + 1)]; rfl
  | negSucc x =>
    cases b with
    | ofNat y =>
      have heq : Int.negSucc x + Int.ofNat y = (y : Int) - ((x + 1 : Nat) : Int) := by
        change -((x + 1 : Nat) : Int) + (y : Int) = (y : Int) - ((x + 1 : Nat) : Int); omega
      rw [heq, ofInt_sub_nat y (x + 1), add_comm]; rfl
    | negSucc y =>
      have heq : Int.negSucc x + Int.negSucc y = Int.negSucc (x + y + 1) := by
        change -((x + 1 : Nat) : Int) + -((y + 1 : Nat) : Int) = -(((x + y + 1) + 1 : Nat) : Int); omega
      rw [heq]; simp only [ofInt]
      have hn : x + y + 1 + 1 = (x + 1) + (y + 1) := by omega
      rw [hn, ofNat_add, neg_add]

theorem ofInt_neg {R : Type} [LinOrdCommRing R] (a : Int) :
    LinOrdCommRing.ofInt (R := R) (-a) = LinOrdCommRing.neg (LinOrdCommRing.ofInt a) := by
  symm
  apply LinOrdCommRing.neg_eq_of_add_eq_zero
  rw [← ofInt_add, Int.add_right_neg]
  rfl

theorem ofInt_mul {R : Type} [LinOrdCommRing R] (a b : Int) :
    LinOrdCommRing.ofInt (R := R) (a * b) =
    LinOrdCommRing.mul (LinOrdCommRing.ofInt a) (LinOrdCommRing.ofInt b) := by
  open LinOrdCommRing in
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      have heq : Int.ofNat x * Int.ofNat y = Int.ofNat (x * y) := by
        change (x : Int) * (y : Int) = ((x * y : Nat) : Int); grind
      rw [heq]; simp only [ofInt, ofNat_mul]
    | negSucc y =>
      have heq : Int.ofNat x * Int.negSucc y = -(Int.ofNat (x * (y + 1))) := by
        change (x : Int) * -((y + 1 : Nat) : Int) = -((x * (y + 1) : Nat) : Int); grind
      rw [heq, ofInt_neg]; simp only [ofInt, ofNat_mul, mul_neg]
  | negSucc x =>
    cases b with
    | ofNat y =>
      have heq : Int.negSucc x * Int.ofNat y = -(Int.ofNat ((x + 1) * y)) := by
        change -((x + 1 : Nat) : Int) * (y : Int) = -(((x + 1) * y : Nat) : Int); grind
      rw [heq, ofInt_neg]; simp only [ofInt, ofNat_mul, neg_mul]
    | negSucc y =>
      have heq : Int.negSucc x * Int.negSucc y = Int.ofNat ((x + 1) * (y + 1)) := by
        change -((x + 1 : Nat) : Int) * -((y + 1 : Nat) : Int) = (((x + 1) * (y + 1) : Nat) : Int); grind
      rw [heq]; simp only [ofInt, ofNat_mul, neg_mul_neg]

theorem ofInt_le_ofInt {R : Type} [LinOrdCommRing R] {a b : Int} (h : a ≤ b) :
    LinOrdCommRing.le (LinOrdCommRing.ofInt (R := R) a) (LinOrdCommRing.ofInt b) := by
  apply LinOrdCommRing.le_of_sub_nonneg
  rw [LinOrdCommRing.sub, ← ofInt_neg, ← ofInt_add]
  exact ofInt_nonneg (by omega)

/-- Explicit uniform spectral lower bound constant for the SU(3) Cyclic-Ring family:
    cMin(m, n, r) = min(q^2, p^2 + r^2), strictly positive whenever m > n > 0 and r > 0. -/
def su3CMin (m n r : Int) : Int :=
  let q := paramQ m n
  let p := paramP m n
  if q * q ≤ p * p + r * r then q * q else p * p + r * r

theorem su3CMin_pos (m n r : Int) (hm : n < m) (hn : 0 < n) (hr : 0 < r) :
    0 < su3CMin m n r := by
  have hq : 0 < paramQ m n := int_diff_sq_pos hm hn
  have hq2 : 0 < paramQ m n * paramQ m n := Int.mul_pos hq hq
  have hp2 : 0 ≤ paramP m n * paramP m n := int_sq_nonneg _
  have hr2 : 0 < r * r := Int.mul_pos hr hr
  unfold su3CMin
  dsimp only
  split <;> omega

theorem su3CMin_le_q2 (m n r : Int) : su3CMin m n r ≤ paramQ m n * paramQ m n := by
  unfold su3CMin; dsimp only; split <;> omega

theorem su3CMin_le_p2r2 (m n r : Int) :
    su3CMin m n r ≤ paramP m n * paramP m n + r * r := by
  unfold su3CMin; dsimp only; split <;> omega

theorem q2_le_h2 (m n : Int) :
    paramQ m n * paramQ m n ≤ paramH m n * paramH m n := by
  have hpy := pythag_identity m n
  have hp2 := int_sq_nonneg (paramP m n)
  omega

/-- UNIVERSAL THEOREM 4 (Global Smoothness / Uniform Strict Positive-Definiteness over ALL R^4):
    For EVERY charge k >= 3, EVERY (m, n, r) with m > n > 0 and r > 0,
    EVERY linearly ordered commutative ring R (including R = Real, Rat, Int!),
    EVERY spacetime point (z1, z2) in C_R^2 = R^4, and EVERY vector v in C_R^k:
      4^(k-3) * h^2 * Q_k(z1, z2, v) >= h^2 * cMin(m, n, r) * ||v||^2
    with h^2 * cMin(m, n, r) > 0 strictly! -/
theorem su3_cyclic_global_smoothness_all_k {R : Type} [LinOrdCommRing R]
    {k : Nat} (hk : 3 ≤ k)
    (m n r : Int) (hm : n < m) (hn : 0 < n) (hr : 0 < r)
    (z1 z2 : CR R) (v : Fin k → CR R) :
    0 < paramH m n * paramH m n * su3CMin m n r ∧
    LinOrdCommRing.le
      (LinOrdCommRing.mul (LinOrdCommRing.ofInt (paramH m n * paramH m n * su3CMin m n r)) (vecNormSq v))
      (LinOrdCommRing.mul (LinOrdCommRing.ofNat (4 ^ (k - 3)))
         (LinOrdCommRing.mul (LinOrdCommRing.ofInt (paramH m n * paramH m n))
                             (su3QuadForm hk m n r z1 z2 v))) := by
  refine ⟨?_, ?_⟩
  · have hh : 0 < paramH m n := by
      unfold paramH
      have hm2 := int_sq_nonneg m
      have hn2 := Int.mul_pos hn hn
      omega
    exact Int.mul_pos (Int.mul_pos hh hh) (su3CMin_pos m n r hm hn hr)
  open LinOrdCommRing in
  let L := k - 3
  let qR : R := ofInt (paramQ m n)
  let pR : R := ofInt (paramP m n)
  let hR : R := ofInt (paramH m n)
  let rR : R := ofInt r
  let q2 : R := mul qR qR
  let p2r2 : R := add (mul pR pR) (mul rR rR)
  let h2 : R := mul hR hR
  let h2r2 : R := add h2 (mul rR rR)
  let cR : R := ofInt (su3CMin m n r)
  have hh2_eq : ofInt (R := R) (paramH m n * paramH m n) = h2 := ofInt_mul _ _
  have hq2_eq : ofInt (R := R) (paramQ m n * paramQ m n) = q2 := ofInt_mul _ _
  have hp2r2_eq : ofInt (R := R) (paramP m n * paramP m n + r * r) = p2r2 := by
    rw [ofInt_add, ofInt_mul, ofInt_mul]
  have hh2_0 : le zero h2 := sq_nonneg hR
  have hq2_0 : le zero q2 := sq_nonneg qR
  have hr2_0 : le zero (mul rR rR) := sq_nonneg rR
  have hp2r2_0 : le zero p2r2 := add_nonneg (sq_nonneg pR) hr2_0
  have hc_le_q2 : le cR q2 := by rw [← hq2_eq]; exact ofInt_le_ofInt (su3CMin_le_q2 m n r)
  have hc_le_p2r2 : le cR p2r2 := by rw [← hp2r2_eq]; exact ofInt_le_ofInt (su3CMin_le_p2r2 m n r)
  have hq2_le_h2 : le q2 h2 := by rw [← hq2_eq, ← hh2_eq]; exact ofInt_le_ofInt (q2_le_h2 m n)
  have hc_le_h2 : le cR h2 := le_trans hc_le_q2 hq2_le_h2
  have h1_le_4L : le (ofNat (R := R) 1) (ofNat (4 ^ L)) :=
    ofNat_le_ofNat (Nat.one_le_pow L 4 (by omega))
  have hj0 : CR.normSq (CR.mul ⟨qR, zero⟩ (v ⟨0, by omega⟩)) =
      mul q2 (CR.normSq (v ⟨0, by omega⟩)) := by
    rw [CR.normSq_mul]; simp only [CR.normSq, mul_zero, add_zero, q2]
  have hj1 : CR.normSq (CR.mul ⟨pR, neg rR⟩ (v ⟨1, by omega⟩)) =
      mul p2r2 (CR.normSq (v ⟨1, by omega⟩)) := by
    rw [CR.normSq_mul]; simp only [CR.normSq, neg_mul_neg, p2r2]
  have hj2 : CR.normSq (CR.mul ⟨neg hR, rR⟩ (v ⟨2, by omega⟩)) =
      mul h2r2 (CR.normSq (v ⟨2, by omega⟩)) := by
    rw [CR.normSq_mul]; simp only [CR.normSq, neg_mul_neg, h2r2, h2]
  let vExt : Nat → CR R := fun j => if hj : j < k then v ⟨j, hj⟩ else CR.zero
  let b1F : Nat → R := fun j =>
    if hj : j < k then
      CR.normSq (CR.sub (CR.scaleR (ofInt (arcA m n r j)) (v (cycNext hk ⟨j, hj⟩)))
                        (CR.mul z1 (v ⟨j, hj⟩)))
    else zero
  have hvn_eq : vecNormSq v =
      add (add (CR.normSq (v ⟨0, by omega⟩)) (CR.normSq (v ⟨1, by omega⟩)))
          (add (CR.normSq (v ⟨2, by omega⟩)) (sumRange (fun d => CR.normSq (vExt (3 + d))) 0 L)) := by
    have hk3 : k = 3 + L := by omega
    have hsr : sumRange (fun j => CR.normSq (vExt j)) 0 k =
               sumRange (fun j => CR.normSq (vExt j)) 0 (3 + L) :=
      congrArg (sumRange (fun j => CR.normSq (vExt j)) 0) hk3
    rw [vecNormSq, sumR_eq_sumRange _ (fun j => CR.normSq (vExt j)) (fun j => by simp [vExt, j.isLt]),
        hsr, sumRange_split _ 3 L, sumRange_shift (fun j => CR.normSq (vExt j)) 3 L]
    simp only [sumRange, zero_add, Nat.zero_add, vExt, (by omega : 0 < k), (by omega : 1 < k),
               (by omega : 2 < k), dite_true]
    rw [add_assoc]
  have hb2_0 : le zero
      (sumR (fun j : Fin k =>
        CR.normSq (CR.sub (CR.scaleR (ofInt (arcB m n r (cycPrev hk j).val)) (v (cycPrev hk j)))
                          (CR.mul z2 (v j))))) :=
    sumR_nonneg _ (fun _ => CR.normSq_nonneg _)
  have hQ_ge :
      le (add (add (mul q2 (CR.normSq (v ⟨0, by omega⟩)))
                (add (mul p2r2 (CR.normSq (v ⟨1, by omega⟩)))
                     (mul h2r2 (CR.normSq (v ⟨2, by omega⟩)))))
              (sumRange b1F 0 k))
         (su3QuadForm hk m n r z1 z2 v) := by
    unfold su3QuadForm
    dsimp only
    rw [hj0, hj1, hj2]
    have hb1_eq :
        sumR (fun j : Fin k =>
          CR.normSq (CR.sub (CR.scaleR (ofInt (arcA m n r j.val)) (v (cycNext hk j)))
                            (CR.mul z1 (v j)))) =
        sumRange b1F 0 k :=
      sumR_eq_sumRange _ b1F (fun j => by simp [b1F, j.isLt])
    rw [hb1_eq]
    have hadd := add_le_add_left (sumRange b1F 0 k) hb2_0
    rw [add_zero] at hadd
    exact add_le_add_left _ hadd
  have hlhs_fac : ofInt (R := R) (paramH m n * paramH m n * su3CMin m n r) = mul h2 cR := by
    rw [ofInt_mul, hh2_eq]
  rw [hlhs_fac, hh2_eq]
  have hlift := mul_le_mul_of_nonneg_left hQ_ge (mul_nonneg (ofNat_nonneg (4 ^ L)) hh2_0)
  rw [mul_assoc (ofNat (4 ^ L)) h2, mul_assoc (ofNat (4 ^ L)) h2] at hlift
  refine le_trans ?_ hlift
  -- Case split on |z1|^2 <= h^2 vs h^2 <= |z1|^2
  cases le_total (CR.normSq z1) h2 with
  | inl hz_le =>
    let w : Nat → CR R := fun d => vExt (2 + d)
    have hchain := chain_fwd_bound hR z1 hz_le w L
    have hchain_h2 := mul_le_mul_of_nonneg_left hchain hh2_0
    have hsumW :
        sumRange (fun d => CR.normSq (w d)) 0 (L + 1) =
        add (CR.normSq (v ⟨2, by omega⟩))
            (sumRange (fun d => CR.normSq (vExt (3 + d))) 0 L) := by
      rw [sumRange_peel]
      simp only [w, vExt, (by omega : 2 + 0 < k), dite_true]
      congr 1
      apply sumRange_congr
      intro d _
      have he : 2 + (0 + d + 1) = 3 + (0 + d) := by omega
      rw [he]
    have hdiff_le_b1 :
        le (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w (d + 1))) (CR.mul z1 (w d)))) 0 L)
           (sumRange b1F 0 k) := by
      have hk_sp : k = (2 + L) + 1 := by omega
      have hsr : sumRange b1F 0 k = sumRange b1F 0 ((2 + L) + 1) := congrArg (sumRange b1F 0) hk_sp
      rw [hsr, sumRange_split b1F (2 + L) 1, sumRange_split b1F 2 L]
      have hb1_nn : ∀ j : Nat, le zero (b1F j) := fun j => by
        simp only [b1F]; by_cases hj : j < k
        · simp only [hj, dite_true]; exact CR.normSq_nonneg _
        · simp only [hj, dite_false]; exact le_refl _
      have h02 : le zero (sumRange b1F 0 2) := sumRange_nonneg b1F 0 2 (fun d _ => hb1_nn _)
      have hlast : le zero (sumRange b1F (2 + L) 1) := sumRange_nonneg b1F (2 + L) 1 (fun d _ => hb1_nn _)
      have hmid_eq :
          sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w (d + 1))) (CR.mul z1 (w d)))) 0 L =
          sumRange b1F 2 L := by
        rw [sumRange_shift b1F 2 L]
        apply sumRange_congr
        intro d hd
        have hlt1 : 2 + (0 + d) < k := by omega
        have hlt2 : 2 + (0 + d + 1) < k := by omega
        have hlt3 : (2 + (0 + d)) + 1 < k := by omega
        simp only [w, vExt, b1F, hlt1, hlt2, dite_true]
        have harc : arcA m n r (2 + (0 + d)) = paramH m n := by
          unfold arcA; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hnxt : cycNext hk ⟨2 + (0 + d), hlt1⟩ = ⟨2 + (0 + d + 1), hlt2⟩ := by
          apply Fin.ext; simp only [cycNext, hlt3, dite_true]; omega
        rw [harc, hnxt]
      rw [hmid_eq]
      have hstep1 := add_le_add_right h02 (sumRange b1F 2 L)
      rw [zero_add] at hstep1
      have hstep2 := add_le_add_left (add (sumRange b1F 0 2) (sumRange b1F 2 L)) hlast
      rw [add_zero] at hstep2
      exact le_trans hstep1 hstep2
    have hv0 :
        le (mul (mul h2 cR) (CR.normSq (v ⟨0, by omega⟩)))
           (mul (ofNat (4 ^ L)) (mul h2 (mul q2 (CR.normSq (v ⟨0, by omega⟩))))) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le_q2 hh2_0) (CR.normSq_nonneg (v ⟨0, by omega⟩))
      have h2' := mul_le_mul_of_nonneg_right h1_le_4L
        (mul_nonneg (mul_nonneg hh2_0 hq2_0) (CR.normSq_nonneg (v ⟨0, by omega⟩)))
      have h1eq : mul (ofNat (R := R) 1) (mul (mul h2 q2) (CR.normSq (v ⟨0, by omega⟩))) =
          mul (mul h2 q2) (CR.normSq (v ⟨0, by omega⟩)) := by simp [ofNat, zero_add, one_mul]
      rw [h1eq] at h2'
      rw [mul_assoc h2 q2] at h2' h1
      exact le_trans h1 h2'
    have hv1 :
        le (mul (mul h2 cR) (CR.normSq (v ⟨1, by omega⟩)))
           (mul (ofNat (4 ^ L)) (mul h2 (mul p2r2 (CR.normSq (v ⟨1, by omega⟩))))) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le_p2r2 hh2_0) (CR.normSq_nonneg (v ⟨1, by omega⟩))
      have h2' := mul_le_mul_of_nonneg_right h1_le_4L
        (mul_nonneg (mul_nonneg hh2_0 hp2r2_0) (CR.normSq_nonneg (v ⟨1, by omega⟩)))
      have h1eq : mul (ofNat (R := R) 1) (mul (mul h2 p2r2) (CR.normSq (v ⟨1, by omega⟩))) =
          mul (mul h2 p2r2) (CR.normSq (v ⟨1, by omega⟩)) := by simp [ofNat, zero_add, one_mul]
      rw [h1eq] at h2'
      rw [mul_assoc h2 p2r2] at h2' h1
      exact le_trans h1 h2'
    have hv2_tail :
        le (mul (mul h2 cR)
              (add (CR.normSq (v ⟨2, by omega⟩))
                   (sumRange (fun d => CR.normSq (vExt (3 + d))) 0 L)))
           (add (mul (ofNat (4 ^ L)) (mul h2 (mul h2r2 (CR.normSq (v ⟨2, by omega⟩)))))
                (mul (ofNat (4 ^ L)) (mul h2 (sumRange b1F 0 k)))) := by
      rw [← hsumW]
      have hsumW0 : le zero (sumRange (fun d => CR.normSq (w d)) 0 (L + 1)) :=
        sumRange_nonneg _ 0 (L + 1) (fun _ _ => CR.normSq_nonneg _)
      have hc_h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le_h2 hh2_0) hsumW0
      rw [mul_assoc h2 h2] at hc_h2
      have hstep_c := le_trans hc_h2 hchain_h2
      rw [left_distrib] at hstep_c
      refine le_trans hstep_c (add_le_add ?_ ?_)
      · have hw0_eq : w 0 = v ⟨2, by omega⟩ := by simp [w, vExt, (by omega : 2 < k)]
        rw [hw0_eq]
        have hh2_le_h2r2 : le h2 h2r2 := by
          have := add_le_add_left h2 hr2_0; rw [add_zero] at this; exact this
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh2_le_h2r2 (CR.normSq_nonneg (v ⟨2, by omega⟩))) hh2_0)
          (ofNat_nonneg (4 ^ L))
        have hre : mul h2 (mul (ofNat (4 ^ L)) (mul h2 (CR.normSq (v ⟨2, by omega⟩)))) =
            mul (ofNat (4 ^ L)) (mul h2 (mul h2 (CR.normSq (v ⟨2, by omega⟩)))) := by
          rw [← mul_assoc h2 (ofNat (4 ^ L)), mul_comm h2 (ofNat (4 ^ L)), mul_assoc]
        rw [hre]; exact hm
      · have hre : mul h2 (mul (ofNat (4 ^ L))
              (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w (d + 1))) (CR.mul z1 (w d)))) 0 L)) =
            mul (ofNat (4 ^ L)) (mul h2
              (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w (d + 1))) (CR.mul z1 (w d)))) 0 L)) := by
          rw [← mul_assoc h2 (ofNat (4 ^ L)), mul_comm h2 (ofNat (4 ^ L)), mul_assoc]
        rw [hre]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le_b1 hh2_0) (ofNat_nonneg _)
    rw [hvn_eq, left_distrib, left_distrib]
    have htot := add_le_add (add_le_add hv0 hv1) hv2_tail
    refine le_trans htot ?_
    rw [left_distrib, left_distrib, left_distrib, left_distrib, left_distrib, left_distrib]
    rw [← add_assoc (add _ _), add_assoc (mul (ofNat (4 ^ L)) (mul h2 (mul q2 _)))]
    exact le_refl _
  | inr hz_ge =>
    let w : Nat → CR R := fun d => if d = 0 then v ⟨0, by omega⟩ else vExt (k - d)
    have hchain := chain_bwd_bound hR z1 hz_ge w L
    have hchain_q2 := mul_le_mul_of_nonneg_left hchain hq2_0
    have hsumW :
        sumRange (fun d => CR.normSq (w d)) 0 (L + 1) =
        add (CR.normSq (v ⟨0, by omega⟩))
            (sumRange (fun d => CR.normSq (vExt (3 + d))) 0 L) := by
      rw [sumRange_peel]
      simp only [w, ite_true]
      congr 1
      rw [← sumRange_shift (fun j => CR.normSq (vExt j)) 3 L,
          sumRange_rev (fun j => CR.normSq (vExt j)) 3 L]
      apply sumRange_congr
      intro d hd
      have hne : 0 + d + 1 ≠ 0 := by omega
      simp only [hne, ite_false]
      have he : k - (0 + d + 1) = 3 + L - 1 - (0 + d) := by omega
      rw [he]
    have hdiff_le_b1 :
        le (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w d)) (CR.mul z1 (w (d + 1))))) 0 L)
           (sumRange b1F 0 k) := by
      have hk_sp : k = 3 + L := by omega
      have hsr : sumRange b1F 0 k = sumRange b1F 0 (3 + L) := congrArg (sumRange b1F 0) hk_sp
      rw [hsr, sumRange_split b1F 3 L]
      have hb1_nn : ∀ j : Nat, le zero (b1F j) := fun j => by
        simp only [b1F]; by_cases hj : j < k
        · simp only [hj, dite_true]; exact CR.normSq_nonneg _
        · simp only [hj, dite_false]; exact le_refl _
      have h03 : le zero (sumRange b1F 0 3) := sumRange_nonneg b1F 0 3 (fun d _ => hb1_nn _)
      have hmid_eq :
          sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w d)) (CR.mul z1 (w (d + 1))))) 0 L =
          sumRange b1F 3 L := by
        rw [sumRange_rev b1F 3 L]
        apply sumRange_congr
        intro d hd
        rw [Nat.zero_add]
        have hidx_eq : 3 + L - 1 - d = k - (d + 1) := by omega
        rw [hidx_eq]
        have hlt : k - (d + 1) < k := by omega
        have hge2_1 : ¬(k - (d + 1) = 0) := by omega
        have hge2_2 : ¬(k - (d + 1) = 1) := by omega
        have harc : arcA m n r (k - (d + 1)) = paramH m n := by
          unfold arcA; rw [ite_eq_right (fun hc => absurd hc hge2_1), ite_eq_right (fun hc => absurd hc hge2_2)]
        have hne1 : d + 1 ≠ 0 := by omega
        simp only [b1F, hlt, dite_true, harc, w, hne1, ite_false, vExt]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [ite_true]
          have hnxt : cycNext hk ⟨k - (0 + 1), hlt⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext
            unfold cycNext
            have hnot : ¬(k - (0 + 1) + 1 < k) := by omega
            simp only [hnot, dite_false]
          rw [hnxt]
        · simp only [hd0, ite_false]
          have hlt0 : k - d < k := by omega
          simp only [hlt0, dite_true]
          have hnxt : cycNext hk ⟨k - (d + 1), hlt⟩ = ⟨k - d, hlt0⟩ := by
            apply Fin.ext; simp only [cycNext]
            have hltn : k - (d + 1) + 1 < k := by omega
            simp only [hltn, dite_true]; omega
          rw [hnxt]
      rw [hmid_eq]
      have hstep1 := add_le_add_right h03 (sumRange b1F 3 L)
      rw [zero_add] at hstep1
      exact hstep1
    have hv1 :
        le (mul (mul h2 cR) (CR.normSq (v ⟨1, by omega⟩)))
           (mul (ofNat (4 ^ L)) (mul h2 (mul p2r2 (CR.normSq (v ⟨1, by omega⟩))))) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le_p2r2 hh2_0) (CR.normSq_nonneg (v ⟨1, by omega⟩))
      have h2' := mul_le_mul_of_nonneg_right h1_le_4L
        (mul_nonneg (mul_nonneg hh2_0 hp2r2_0) (CR.normSq_nonneg (v ⟨1, by omega⟩)))
      have h1eq : mul (ofNat (R := R) 1) (mul (mul h2 p2r2) (CR.normSq (v ⟨1, by omega⟩))) =
          mul (mul h2 p2r2) (CR.normSq (v ⟨1, by omega⟩)) := by simp [ofNat, zero_add, one_mul]
      rw [h1eq] at h2'
      rw [mul_assoc h2 p2r2] at h2' h1
      exact le_trans h1 h2'
    have hv2 :
        le (mul (mul h2 cR) (CR.normSq (v ⟨2, by omega⟩)))
           (mul (ofNat (4 ^ L)) (mul h2 (mul h2r2 (CR.normSq (v ⟨2, by omega⟩))))) := by
      have hh2_le_h2r2 : le h2 h2r2 := by
        have := add_le_add_left h2 hr2_0; rw [add_zero] at this; exact this
      have hc_le_h2r2 : le cR h2r2 := le_trans hc_le_h2 hh2_le_h2r2
      have hh2r2_0 : le zero h2r2 := add_nonneg hh2_0 hr2_0
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le_h2r2 hh2_0) (CR.normSq_nonneg (v ⟨2, by omega⟩))
      have h2' := mul_le_mul_of_nonneg_right h1_le_4L
        (mul_nonneg (mul_nonneg hh2_0 hh2r2_0) (CR.normSq_nonneg (v ⟨2, by omega⟩)))
      have h1eq : mul (ofNat (R := R) 1) (mul (mul h2 h2r2) (CR.normSq (v ⟨2, by omega⟩))) =
          mul (mul h2 h2r2) (CR.normSq (v ⟨2, by omega⟩)) := by simp [ofNat, zero_add, one_mul]
      rw [h1eq] at h2'
      rw [mul_assoc h2 h2r2] at h2' h1
      exact le_trans h1 h2'
    have hv0_tail :
        le (mul (mul h2 cR)
              (add (CR.normSq (v ⟨0, by omega⟩))
                   (sumRange (fun d => CR.normSq (vExt (3 + d))) 0 L)))
           (add (mul (ofNat (4 ^ L)) (mul h2 (mul q2 (CR.normSq (v ⟨0, by omega⟩)))))
                (mul (ofNat (4 ^ L)) (mul h2 (sumRange b1F 0 k)))) := by
      rw [← hsumW]
      have hsumW0 : le zero (sumRange (fun d => CR.normSq (w d)) 0 (L + 1)) :=
        sumRange_nonneg _ 0 (L + 1) (fun _ _ => CR.normSq_nonneg _)
      have hc_q2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le_q2 hh2_0) hsumW0
      have hreL : mul (mul h2 q2) (sumRange (fun d => CR.normSq (w d)) 0 (L + 1)) =
          mul q2 (mul h2 (sumRange (fun d => CR.normSq (w d)) 0 (L + 1))) := by
        rw [mul_comm h2 q2, mul_assoc]
      rw [hreL] at hc_q2
      have hstep_c := le_trans hc_q2 hchain_q2
      rw [left_distrib] at hstep_c
      refine le_trans hstep_c (add_le_add ?_ ?_)
      · have hw0_eq : w 0 = v ⟨0, by omega⟩ := rfl
        rw [hw0_eq]
        have heq :
            mul q2 (mul (ofNat (4 ^ L)) (mul h2 (CR.normSq (v ⟨0, by omega⟩)))) =
            mul (ofNat (4 ^ L)) (mul h2 (mul q2 (CR.normSq (v ⟨0, by omega⟩)))) := by
          rw [← mul_assoc q2 (ofNat (4 ^ L)), mul_comm q2 (ofNat (4 ^ L)), mul_assoc,
              ← mul_assoc q2 h2, mul_comm q2 h2, mul_assoc]
        rw [heq]; exact le_refl _
      · have hdiff0 : le zero
            (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w d)) (CR.mul z1 (w (d + 1))))) 0 L) :=
          sumRange_nonneg _ 0 L (fun _ _ => CR.normSq_nonneg _)
        have hq_h := mul_le_mul_of_nonneg_right hq2_le_h2 (mul_nonneg (ofNat_nonneg (4 ^ L)) hdiff0)
        have hre : mul h2 (mul (ofNat (4 ^ L))
              (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w d)) (CR.mul z1 (w (d + 1))))) 0 L)) =
            mul (ofNat (4 ^ L)) (mul h2
              (sumRange (fun d => CR.normSq (CR.sub (CR.scaleR hR (w d)) (CR.mul z1 (w (d + 1))))) 0 L)) := by
          rw [← mul_assoc h2 (ofNat (4 ^ L)), mul_comm h2 (ofNat (4 ^ L)), mul_assoc]
        rw [hre] at hq_h
        exact le_trans hq_h (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le_b1 hh2_0) (ofNat_nonneg _))
    rw [hvn_eq]
    have hv_rearr :
        add (add (CR.normSq (v ⟨0, by omega⟩)) (CR.normSq (v ⟨1, by omega⟩)))
            (add (CR.normSq (v ⟨2, by omega⟩)) (sumRange (fun d => CR.normSq (vExt (3 + d))) 0 L)) =
        add (add (CR.normSq (v ⟨1, by omega⟩)) (CR.normSq (v ⟨2, by omega⟩)))
            (add (CR.normSq (v ⟨0, by omega⟩)) (sumRange (fun d => CR.normSq (vExt (3 + d))) 0 L)) := by
      rw [add_assoc (CR.normSq (v ⟨0, by omega⟩)), ← add_assoc (CR.normSq (v ⟨1, by omega⟩)),
          add_comm (CR.normSq (v ⟨0, by omega⟩)), add_assoc (add (CR.normSq (v ⟨1, by omega⟩)) _),
          add_comm (sumRange _ 0 L)]
    rw [hv_rearr, left_distrib, left_distrib]
    have htot := add_le_add (add_le_add hv1 hv2) hv0_tail
    refine le_trans htot ?_
    rw [left_distrib, left_distrib, left_distrib, left_distrib, left_distrib, left_distrib]
    rw [← add_assoc (add _ _), add_comm (add (mul (ofNat (4 ^ L)) (mul h2 (mul p2r2 _))) _)]
    exact le_refl _

/-! ## Section 5: Strict Non-'t Hooft, Non-Nilpotent Separated Ring, and Schur-Lemma SU(3) Rank-3 Irreducibility (ALL k >= 3) -/

/-- UNIVERSAL THEOREM 5 (Strict Non-'t Hooft Witness, ALL k >= 3):
    [B1, B2] is strictly nonzero with full SU(3) rank-3 diagonal entries
    (-q^2, -(p^2+r^2), +(h^2+r^2)) for ALL k >= 3 and ALL m > n > 0, r > 0! -/
theorem su3_cyclic_non_thooft_all_k {k : Nat} (hk : 3 ≤ k)
    (m n r : Int) (hm : n < m) (hn : 0 < n) (hr : 0 < r) :
    matComm (su3B1 hk m n r) (su3B2 hk m n r) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ GInt.zero ∧
    matComm (su3B1 hk m n r) (su3B2 hk m n r) ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ GInt.zero ∧
    matComm (su3B1 hk m n r) (su3B2 hk m n r) ⟨2, by omega⟩ ⟨2, by omega⟩ ≠ GInt.zero := by
  have h0 : matComm (su3B1 hk m n r) (su3B2 hk m n r) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      GInt.ofInt (-(paramQ m n * paramQ m n)) := by
    simp only [matComm, matSub]
    rw [su3_B1B2_entry, su3_B2B1_entry]
    have hpv : (cycPrev hk ⟨0, by omega⟩).val = k - 1 := by simp [cycPrev]
    have hge2 : ¬(k - 1 = 0) ∧ ¬(k - 1 = 1) := by omega
    simp only [ite_true, hpv, arcA, arcB, hge2.1, hge2.2, ite_false, paramP, paramQ, paramH]
    apply GInt.ext <;> simp only [GInt.sub, GInt.ofInt] <;> grind
  have h1 : matComm (su3B1 hk m n r) (su3B2 hk m n r) ⟨1, by omega⟩ ⟨1, by omega⟩ =
      GInt.ofInt (-(paramP m n * paramP m n + r * r)) := by
    simp only [matComm, matSub]
    rw [su3_B1B2_entry, su3_B2B1_entry]
    have hpv : (cycPrev hk ⟨1, by omega⟩).val = 0 := by simp [cycPrev]
    simp only [ite_true, hpv, arcA, arcB]
    apply GInt.ext <;> simp only [GInt.sub, GInt.ofInt] <;> grind
  have h2 : matComm (su3B1 hk m n r) (su3B2 hk m n r) ⟨2, by omega⟩ ⟨2, by omega⟩ =
      GInt.ofInt (paramH m n * paramH m n + r * r) := by
    simp only [matComm, matSub]
    rw [su3_B1B2_entry, su3_B2B1_entry]
    have hpv : (cycPrev hk ⟨2, by omega⟩).val = 1 := by simp [cycPrev]
    simp only [ite_true, hpv, arcA, arcB]
    apply GInt.ext <;> simp only [GInt.sub, GInt.ofInt] <;> grind
  rw [h0, h1, h2]
  have hq : 0 < paramQ m n := int_diff_sq_pos hm hn
  have hq2 : 0 < paramQ m n * paramQ m n := Int.mul_pos hq hq
  have hp2 : 0 ≤ paramP m n * paramP m n := int_sq_nonneg _
  have hh2 : 0 ≤ paramH m n * paramH m n := int_sq_nonneg _
  have hr2 : 0 < r * r := Int.mul_pos hr hr
  refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> have hre := congrArg GInt.re hc <;>
    simp only [GInt.ofInt, GInt.zero] at hre <;> omega

/-- Gauge-invariant 3x3 ADHM holonomy observable M0 = J * I (diagonal with 3 explicit eigenvalues). -/
theorem su3_holonomy_M0 {k : Nat} (hk : 3 ≤ k) (m n r : Int) (a b : Fin 3) :
    matMul (su3J hk m n r) (su3I hk m n r) a b =
    if a = b then
      match a.val with
      | 0 => GInt.ofInt (paramQ m n * paramQ m n)
      | 1 => GInt.ofInt (paramP m n * paramP m n + r * r)
      | _ => GInt.ofInt (-(paramH m n * paramH m n + r * r))
    else GInt.zero := by
  simp only [matMul, su3J, su3I]
  let idx : Fin k := ⟨a.val, by have := a.isLt; omega⟩
  rw [sumFin_single idx]
  · simp only [idx, ite_true]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      match a with
      | ⟨0, _⟩ => apply GInt.ext <;> simp [su3Beta, su3Alpha, GInt.mul, GInt.ofInt]
      | ⟨1, _⟩ => apply GInt.ext <;> simp only [su3Beta, su3Alpha, GInt.mul, GInt.ofInt] <;> grind
      | ⟨2, _⟩ => apply GInt.ext <;> simp only [su3Beta, su3Alpha, GInt.mul, GInt.ofInt] <;> grind
    · have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
      simp only [hab, hne, ite_false, GInt.mul_zero]
  · intro t ht
    have hne : t.val ≠ a.val := fun hv => ht (Fin.ext hv)
    simp only [hne, ite_false, GInt.zero_mul]

/-- Gauge-invariant 3x3 ADHM holonomy observable M1 = J * B1 * I. -/
theorem su3_holonomy_M1_entries {k : Nat} (hk : 3 ≤ k) (m n r : Int) :
    let M1 := matMul (su3J hk m n r) (matMul (su3B1 hk m n r) (su3I hk m n r))
    M1 ⟨0, by omega⟩ ⟨0, by omega⟩ = GInt.zero ∧
    M1 ⟨0, by omega⟩ ⟨1, by omega⟩ = GInt.mul (GInt.ofInt (paramQ m n * paramP m n)) ⟨paramP m n, r⟩ ∧
    M1 ⟨0, by omega⟩ ⟨2, by omega⟩ = GInt.zero ∧
    M1 ⟨1, by omega⟩ ⟨0, by omega⟩ = GInt.zero ∧
    M1 ⟨1, by omega⟩ ⟨1, by omega⟩ = GInt.zero ∧
    M1 ⟨1, by omega⟩ ⟨2, by omega⟩ = GInt.mul (GInt.mul ⟨paramP m n, -r⟩ (GInt.ofInt r)) ⟨paramH m n, r⟩ ∧
    M1 ⟨2, by omega⟩ ⟨1, by omega⟩ = GInt.zero ∧
    M1 ⟨2, by omega⟩ ⟨2, by omega⟩ = GInt.zero := by
  have hB1I : ∀ (i : Fin k) (c : Fin 3),
      matMul (su3B1 hk m n r) (su3I hk m n r) i c =
      if (cycNext hk i).val = c.val then
        GInt.mul (GInt.ofInt (arcA m n r i.val)) (su3Alpha m n r c)
      else GInt.zero := by
    intro i c
    simp only [matMul, su3B1, su3I]
    rw [sumFin_single (cycNext hk i)]
    · simp only [ite_true]
      by_cases hc : (cycNext hk i).val = c.val
      · simp [hc]
      · simp [hc, GInt.mul_zero]
    · intro t ht; simp [ht, GInt.zero_mul]
  have hM1 : ∀ (a b : Fin 3),
      matMul (su3J hk m n r) (matMul (su3B1 hk m n r) (su3I hk m n r)) a b =
      if (cycNext hk ⟨a.val, by have := a.isLt; omega⟩).val = b.val then
        GInt.mul (su3Beta m n r a) (GInt.mul (GInt.ofInt (arcA m n r a.val)) (su3Alpha m n r b))
      else GInt.zero := by
    intro a b
    change sumFin (fun t => GInt.mul (su3J hk m n r a t) (matMul (su3B1 hk m n r) (su3I hk m n r) t b)) = _
    rw [sumFin_single ⟨a.val, by have := a.isLt; omega⟩]
    · simp only [su3J, ite_true]
      rw [hB1I]
      split
      · rfl
      · exact GInt.mul_zero _
    · intro t ht
      have hne : t.val ≠ a.val := fun hv => ht (Fin.ext hv)
      simp [su3J, hne, GInt.zero_mul]
  have hn0 : (cycNext hk ⟨0, by omega⟩).val = 1 := by simp [cycNext, (by omega : 0 + 1 < k)]
  have hn1 : (cycNext hk ⟨1, by omega⟩).val = 2 := by simp [cycNext, (by omega : 1 + 1 < k)]
  have hn2 : (cycNext hk ⟨2, by omega⟩).val ≠ 1 ∧ (cycNext hk ⟨2, by omega⟩).val ≠ 2 := by
    unfold cycNext
    by_cases hlt : 2 + 1 < k
    · simp only [hlt, dite_true]; omega
    · simp only [hlt, dite_false]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM1]; simp [hn0]
  · rw [hM1]; simp only [hn0, ite_true, su3Beta, su3Alpha, arcA]
    apply GInt.ext <;> simp only [GInt.mul, GInt.ofInt] <;> grind
  · rw [hM1]; simp [hn0]
  · rw [hM1]; simp [hn1]
  · rw [hM1]; simp [hn1]
  · rw [hM1]; simp only [hn1, ite_true, su3Beta, su3Alpha, arcA]
    apply GInt.ext <;> simp only [GInt.mul, GInt.ofInt] <;> grind
  · rw [hM1]; simp [hn2.1]
  · rw [hM1]; simp [hn2.2]

theorem gint_mul_eq_zero_iff (a b : GInt) :
    GInt.mul a b = GInt.zero → a = GInt.zero ∨ b = GInt.zero := by
  intro h
  have h1 := congrArg GInt.re h
  have h2 := congrArg GInt.im h
  simp only [GInt.mul, GInt.zero] at h1 h2
  have hnorm : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) = 0 := by
    have hid : (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
               (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
               (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) := by grind
    rw [h1, h2] at hid
    omega
  cases Int.mul_eq_zero.mp hnorm with
  | inl ha =>
    left
    have ⟨hre, him⟩ := int_sum_sq_eq_zero ha
    exact GInt.ext hre him
  | inr hb =>
    right
    have ⟨hre, him⟩ := int_sum_sq_eq_zero hb
    exact GInt.ext hre him

/-- UNIVERSAL THEOREM 6 (Schur-Lemma Strict SU(3) Rank-3 Holonomy Irreducibility, ALL k >= 3):
    For EVERY charge k >= 3 and EVERY (m, n, r) with m > n > 0 and r > 0:
    ANY 3x3 matrix P over Z[i] commuting with the gauge-invariant ADHM holonomy generators
    M0 = J * I and M1 = J * B1 * I MUST be a scalar multiple P = c * I_3! -/
theorem su3_cyclic_schur_irreducible_all_k {k : Nat} (hk : 3 ≤ k)
    (m n r : Int) (hm : n < m) (hn : 0 < n) (hr : 0 < r)
    (P : Mat 3 3)
    (hC0 : ∀ a b, matComm P (matMul (su3J hk m n r) (su3I hk m n r)) a b = GInt.zero)
    (hC1 : ∀ a b, matComm P (matMul (su3J hk m n r) (matMul (su3B1 hk m n r) (su3I hk m n r))) a b = GInt.zero) :
    ∃ c : GInt, ∀ a b : Fin 3, P a b = if a = b then c else GInt.zero := by
  let M0 := matMul (su3J hk m n r) (su3I hk m n r)
  let M1 := matMul (su3J hk m n r) (matMul (su3B1 hk m n r) (su3I hk m n r))
  have hmul3 : ∀ (A B : Mat 3 3) (a b : Fin 3),
      matMul A B a b =
      GInt.add (GInt.add (GInt.mul (A a ⟨0, by omega⟩) (B ⟨0, by omega⟩ b))
                         (GInt.mul (A a ⟨1, by omega⟩) (B ⟨1, by omega⟩ b)))
               (GInt.mul (A a ⟨2, by omega⟩) (B ⟨2, by omega⟩ b)) := by
    intro A B a b
    simp [matMul, sumFin, GInt.zero_add]
  have hM0_off : ∀ (x y : Fin 3), x ≠ y → M0 x y = GInt.zero := by
    intro x y hxy; simp only [M0, su3_holonomy_M0, hxy, ite_false]
  have hM0_0 : M0 ⟨0, by omega⟩ ⟨0, by omega⟩ = GInt.ofInt (paramQ m n * paramQ m n) := by
    simp [M0, su3_holonomy_M0]
  have hM0_1 : M0 ⟨1, by omega⟩ ⟨1, by omega⟩ = GInt.ofInt (paramP m n * paramP m n + r * r) := by
    simp [M0, su3_holonomy_M0]
  have hM0_2 : M0 ⟨2, by omega⟩ ⟨2, by omega⟩ = GInt.ofInt (-(paramH m n * paramH m n + r * r)) := by
    simp [M0, su3_holonomy_M0]
  have hsep : ∀ (a b : Fin 3),
      GInt.mul (P a b) (GInt.sub (M0 b b) (M0 a a)) = GInt.zero := by
    intro a b
    have hc := hC0 a b
    simp only [matComm, matSub] at hc
    rw [hmul3 P M0 a b, hmul3 M0 P a b] at hc
    have h01 : M0 ⟨0, by omega⟩ ⟨1, by omega⟩ = GInt.zero := hM0_off _ _ (by intro h; have := congrArg Fin.val h; simp at this)
    have h02 : M0 ⟨0, by omega⟩ ⟨2, by omega⟩ = GInt.zero := hM0_off _ _ (by intro h; have := congrArg Fin.val h; simp at this)
    have h10 : M0 ⟨1, by omega⟩ ⟨0, by omega⟩ = GInt.zero := hM0_off _ _ (by intro h; have := congrArg Fin.val h; simp at this)
    have h12 : M0 ⟨1, by omega⟩ ⟨2, by omega⟩ = GInt.zero := hM0_off _ _ (by intro h; have := congrArg Fin.val h; simp at this)
    have h20 : M0 ⟨2, by omega⟩ ⟨0, by omega⟩ = GInt.zero := hM0_off _ _ (by intro h; have := congrArg Fin.val h; simp at this)
    have h21 : M0 ⟨2, by omega⟩ ⟨1, by omega⟩ = GInt.zero := hM0_off _ _ (by intro h; have := congrArg Fin.val h; simp at this)
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [GInt.sub_self, GInt.mul_zero]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [h01, h21, h02, GInt.mul_zero, GInt.zero_mul, GInt.zero_add, GInt.add_zero] at hc
      exact GInt.comm_sub_factor _ _ _ hc
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simp only [h02, h12, h01, GInt.mul_zero, GInt.zero_mul, GInt.zero_add, GInt.add_zero] at hc
      exact GInt.comm_sub_factor _ _ _ hc
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [h10, h20, h12, GInt.mul_zero, GInt.zero_mul, GInt.zero_add, GInt.add_zero] at hc
      exact GInt.comm_sub_factor _ _ _ hc
    | ⟨1, _⟩, ⟨1, _⟩ => simp [GInt.sub_self, GInt.mul_zero]
    | ⟨1, _⟩, ⟨2, _⟩ =>
      simp only [h02, h12, h10, GInt.mul_zero, GInt.zero_mul, GInt.zero_add, GInt.add_zero] at hc
      exact GInt.comm_sub_factor _ _ _ hc
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp only [h10, h20, h21, GInt.mul_zero, GInt.zero_mul, GInt.zero_add, GInt.add_zero] at hc
      exact GInt.comm_sub_factor _ _ _ hc
    | ⟨2, _⟩, ⟨1, _⟩ =>
      simp only [h01, h21, h20, GInt.mul_zero, GInt.zero_mul, GInt.zero_add, GInt.add_zero] at hc
      exact GInt.comm_sub_factor _ _ _ hc
    | ⟨2, _⟩, ⟨2, _⟩ => simp [GInt.sub_self, GInt.mul_zero]
  have hq : 0 < paramQ m n := int_diff_sq_pos hm hn
  have hq2 : 0 < paramQ m n * paramQ m n := Int.mul_pos hq hq
  have hp : 0 < paramP m n := by
    unfold paramP
    have hm0 : 0 < m := by omega
    have h2m : 0 < 2 * m := by omega
    exact Int.mul_pos h2m hn
  have hp2 : 0 < paramP m n * paramP m n := Int.mul_pos hp hp
  have hh : 0 < paramH m n := by
    unfold paramH
    have hm2 := int_sq_nonneg m
    have hn2 := Int.mul_pos hn hn
    omega
  have hh2 : 0 < paramH m n * paramH m n := Int.mul_pos hh hh
  have hr2 : 0 < r * r := Int.mul_pos hr hr
  have hP02 : P ⟨0, by omega⟩ ⟨2, by omega⟩ = GInt.zero := by
    cases gint_mul_eq_zero_iff _ _ (hsep ⟨0, by omega⟩ ⟨2, by omega⟩) with
    | inl h => exact h
    | inr h =>
      rw [hM0_2, hM0_0] at h
      have hre := congrArg GInt.re h; simp only [GInt.sub, GInt.ofInt, GInt.zero] at hre; omega
  have hP12 : P ⟨1, by omega⟩ ⟨2, by omega⟩ = GInt.zero := by
    cases gint_mul_eq_zero_iff _ _ (hsep ⟨1, by omega⟩ ⟨2, by omega⟩) with
    | inl h => exact h
    | inr h =>
      rw [hM0_2, hM0_1] at h
      have hre := congrArg GInt.re h; simp only [GInt.sub, GInt.ofInt, GInt.zero] at hre; omega
  have hP20 : P ⟨2, by omega⟩ ⟨0, by omega⟩ = GInt.zero := by
    cases gint_mul_eq_zero_iff _ _ (hsep ⟨2, by omega⟩ ⟨0, by omega⟩) with
    | inl h => exact h
    | inr h =>
      rw [hM0_0, hM0_2] at h
      have hre := congrArg GInt.re h; simp only [GInt.sub, GInt.ofInt, GInt.zero] at hre; omega
  have hP21 : P ⟨2, by omega⟩ ⟨1, by omega⟩ = GInt.zero := by
    cases gint_mul_eq_zero_iff _ _ (hsep ⟨2, by omega⟩ ⟨1, by omega⟩) with
    | inl h => exact h
    | inr h =>
      rw [hM0_1, hM0_2] at h
      have hre := congrArg GInt.re h; simp only [GInt.sub, GInt.ofInt, GInt.zero] at hre; omega
  have ⟨h00, h01, h02, h10, h11, h12, h21, h22⟩ := su3_holonomy_M1_entries hk m n r
  have hM1_01_nz : M1 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ GInt.zero := by
    change matMul (su3J hk m n r) (matMul (su3B1 hk m n r) (su3I hk m n r)) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ GInt.zero
    rw [h01]; intro hc
    have hre := congrArg GInt.re hc; simp only [GInt.mul, GInt.ofInt, GInt.zero] at hre
    have hpos := Int.mul_pos (Int.mul_pos hq hp) hp
    omega
  have hM1_12_nz : M1 ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ GInt.zero := by
    change matMul (su3J hk m n r) (matMul (su3B1 hk m n r) (su3I hk m n r)) ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ GInt.zero
    rw [h12]; intro hc
    have hre := congrArg GInt.re hc; simp only [GInt.mul, GInt.ofInt, GInt.zero] at hre
    have hph : 0 < paramP m n * paramH m n := Int.mul_pos hp hh
    have hphr : 0 < (paramP m n * paramH m n + r * r) * r := Int.mul_pos (by omega) hr
    have heq : (paramP m n * r - -r * 0) * paramH m n - (paramP m n * 0 + -r * r) * r =
               (paramP m n * paramH m n + r * r) * r := by grind
    omega
  have hP01 : P ⟨0, by omega⟩ ⟨1, by omega⟩ = GInt.zero := by
    have hc := hC1 ⟨0, by omega⟩ ⟨2, by omega⟩
    simp only [matComm, matSub] at hc
    rw [hmul3 P M1, hmul3 M1 P] at hc
    dsimp only [M1] at hc
    simp only [h02, h22, h00, hP02, hP12, GInt.mul_zero, GInt.zero_mul,
               GInt.zero_add, GInt.add_zero] at hc
    have hz : GInt.mul (P ⟨0, by omega⟩ ⟨1, by omega⟩) (M1 ⟨1, by omega⟩ ⟨2, by omega⟩) = GInt.zero := by
      dsimp only [M1]
      apply GInt.ext <;> have hre := congrArg GInt.re hc <;> have him := congrArg GInt.im hc <;>
        simp only [GInt.sub, GInt.zero] at hre him ⊢ <;> omega
    cases gint_mul_eq_zero_iff _ _ hz with
    | inl h => exact h
    | inr h => exact absurd h hM1_12_nz
  have hP10 : P ⟨1, by omega⟩ ⟨0, by omega⟩ = GInt.zero := by
    have hc := hC1 ⟨0, by omega⟩ ⟨0, by omega⟩
    simp only [matComm, matSub] at hc
    rw [hmul3 P M1, hmul3 M1 P] at hc
    dsimp only [M1] at hc
    simp only [h00, h10, h02, hP02, GInt.mul_zero, GInt.zero_mul,
               GInt.zero_add, GInt.add_zero] at hc
    have hz : GInt.mul (M1 ⟨0, by omega⟩ ⟨1, by omega⟩) (P ⟨1, by omega⟩ ⟨0, by omega⟩) = GInt.zero := by
      dsimp only [M1]
      apply GInt.ext <;> have hre := congrArg GInt.re hc <;> have him := congrArg GInt.im hc <;>
        simp only [GInt.sub, GInt.zero] at hre him ⊢ <;> omega
    cases gint_mul_eq_zero_iff _ _ hz with
    | inl h => exact absurd h hM1_01_nz
    | inr h => exact h
  have hP00_11 : P ⟨0, by omega⟩ ⟨0, by omega⟩ = P ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    have hc := hC1 ⟨0, by omega⟩ ⟨1, by omega⟩
    simp only [matComm, matSub] at hc
    rw [hmul3 P M1, hmul3 M1 P] at hc
    dsimp only [M1] at hc
    simp only [h11, h21, h00, h02, GInt.mul_zero, GInt.zero_mul,
               GInt.zero_add, GInt.add_zero] at hc
    have hz := GInt.sub_mul_factor _ _ _ hc
    cases gint_mul_eq_zero_iff _ _ hz with
    | inl h =>
      apply GInt.ext <;> have hre := congrArg GInt.re h <;> have him := congrArg GInt.im h <;>
        simp only [GInt.sub, GInt.zero] at hre him ⊢ <;> omega
    | inr h => exact absurd h hM1_01_nz
  have hP11_22 : P ⟨1, by omega⟩ ⟨1, by omega⟩ = P ⟨2, by omega⟩ ⟨2, by omega⟩ := by
    have hc := hC1 ⟨1, by omega⟩ ⟨2, by omega⟩
    simp only [matComm, matSub] at hc
    rw [hmul3 P M1, hmul3 M1 P] at hc
    dsimp only [M1] at hc
    simp only [h02, h22, h10, h11, GInt.mul_zero, GInt.zero_mul,
               GInt.zero_add, GInt.add_zero] at hc
    have hz := GInt.sub_mul_factor _ _ _ hc
    cases gint_mul_eq_zero_iff _ _ hz with
    | inl h =>
      apply GInt.ext <;> have hre := congrArg GInt.re h <;> have him := congrArg GInt.im h <;>
        simp only [GInt.sub, GInt.zero] at hre him ⊢ <;> omega
    | inr h => exact absurd h hM1_12_nz
  refine ⟨P ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
  intro a b
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => simp
  | ⟨0, _⟩, ⟨1, _⟩ => rw [ite_eq_right (fun h => absurd (congrArg Fin.val h) (by simp))]; exact hP01
  | ⟨0, _⟩, ⟨2, _⟩ => rw [ite_eq_right (fun h => absurd (congrArg Fin.val h) (by simp))]; exact hP02
  | ⟨1, _⟩, ⟨0, _⟩ => rw [ite_eq_right (fun h => absurd (congrArg Fin.val h) (by simp))]; exact hP10
  | ⟨1, _⟩, ⟨1, _⟩ => simp only [ite_true]; exact hP00_11.symm
  | ⟨1, _⟩, ⟨2, _⟩ => rw [ite_eq_right (fun h => absurd (congrArg Fin.val h) (by simp))]; exact hP12
  | ⟨2, _⟩, ⟨0, _⟩ => rw [ite_eq_right (fun h => absurd (congrArg Fin.val h) (by simp))]; exact hP20
  | ⟨2, _⟩, ⟨1, _⟩ => rw [ite_eq_right (fun h => absurd (congrArg Fin.val h) (by simp))]; exact hP21
  | ⟨2, _⟩, ⟨2, _⟩ => simp only [ite_true]; exact (hP00_11.trans hP11_22).symm

/-- Iterated cyclic shift cycNext^d on Fin k. -/
def cycShift {k : Nat} (hk : 3 ≤ k) : Nat → Fin k → Fin k
  | 0, i => i
  | d + 1, i => cycShift hk d (cycNext hk i)

/-- Product of arcA weights along d consecutive cyclic steps starting at i. -/
def arcAProd {k : Nat} (hk : 3 ≤ k) (m n r : Int) : Nat → Fin k → Int
  | 0, _ => 1
  | d + 1, i => arcA m n r i.val * arcAProd hk m n r d (cycNext hk i)

theorem su3_B1_pow_entry {k : Nat} (hk : 3 ≤ k) (m n r : Int) :
    ∀ (d : Nat) (i j : Fin k),
      matPow (su3B1 hk m n r) d i j =
      if j = cycShift hk d i then GInt.ofInt (arcAProd hk m n r d i) else GInt.zero
  | 0, i, j => by
    simp only [matPow, matId, cycShift, arcAProd]
    by_cases h : i = j
    · subst h; simp [GInt.one, GInt.ofInt]
    · have h' : j ≠ i := fun hc => h hc.symm
      simp [h, h']
  | d + 1, i, j => by
    simp only [matPow, matMul, su3B1]
    rw [sumFin_single (cycNext hk i)]
    · simp only [ite_true, su3_B1_pow_entry hk m n r d, cycShift, arcAProd]
      by_cases hj : j = cycShift hk d (cycNext hk i)
      · simp only [hj, ite_true]
        apply GInt.ext <;> simp [GInt.mul, GInt.ofInt]
      · simp only [hj, ite_false, GInt.mul_zero]
    · intro t ht; simp [ht, GInt.zero_mul]

theorem cycShift_val {k : Nat} (hk : 3 ≤ k) (d : Nat) (i : Fin k) :
    (cycShift hk d i).val = (i.val + d) % k := by
  induction d generalizing i with
  | zero => simp [cycShift, Nat.mod_eq_of_lt i.isLt]
  | succ d ih =>
    simp only [cycShift, ih]
    have hnxt : (cycNext hk i).val = (i.val + 1) % k := by
      unfold cycNext
      split
      · rw [Nat.mod_eq_of_lt (by omega)]
      · have hi := i.isLt
        have heq : i.val + 1 = k := by omega
        rw [heq, Nat.mod_self]
    rw [hnxt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]

theorem arcA_pos (m n r : Int) (hm : n < m) (hn : 0 < n) (hr : 0 < r) (j : Nat) :
    0 < arcA m n r j := by
  unfold arcA paramP paramH
  split
  · have h2m : 0 < 2 * m := by omega
    exact Int.mul_pos h2m hn
  · split
    · exact hr
    · have hm2 := int_sq_nonneg m
      have hn2 := Int.mul_pos hn hn
      omega

theorem arcAProd_pos {k : Nat} (hk : 3 ≤ k) (m n r : Int)
    (hm : n < m) (hn : 0 < n) (hr : 0 < r) :
    ∀ (d : Nat) (i : Fin k), 0 < arcAProd hk m n r d i
  | 0, _ => by simp [arcAProd]
  | d + 1, i => by
    simp only [arcAProd]
    exact Int.mul_pos (arcA_pos m n r hm hn hr i.val) (arcAProd_pos hk m n r hm hn hr d _)

/-- UNIVERSAL THEOREM 7 (Non-Nilpotent Separated k-gon Multi-Instanton Ring, ALL k >= 3):
    For EVERY charge k >= 3 and EVERY (m, n, r) with m > n > 0 and r > 0,
    B1^k is a strictly positive scalar multiple of the identity matrix, so B1 has k distinct
    nonzero eigenvalues on a regular k-gon in C (NOT collapsed at the origin)! -/
theorem su3_cyclic_non_nilpotent_all_k {k : Nat} (hk : 3 ≤ k)
    (m n r : Int) (hm : n < m) (hn : 0 < n) (hr : 0 < r) (i : Fin k) :
    0 < (matPow (su3B1 hk m n r) k i i).re ∧
    (matPow (su3B1 hk m n r) k i i).im = 0 := by
  rw [su3_B1_pow_entry]
  have hcyc : i = cycShift hk k i := by
    apply Fin.ext
    rw [cycShift_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  simp only [← hcyc, ite_true]
  exact ⟨arcAProd_pos hk m n r hm hn hr k i, rfl⟩

/-! ## Section 6: Explicit Concrete Specializations at Charges k = 3, 4, 5 -/

/-- Charge k = 3, 4, 5 bundled full ADHM certification. -/
theorem su3_instanton_k3_k4_k5_certified (m n r : Int) (hm : n < m) (hn : 0 < n) (hr : 0 < r) :
    (∀ i j : Fin 3, adhmComplexRes (su3B1 (k := 3) (by omega) m n r) (su3B2 (by omega) m n r)
        (su3I (by omega) m n r) (su3J (by omega) m n r) i j = GInt.zero) ∧
    (∀ i j : Fin 3, adhmRealRes (su3B1 (k := 3) (by omega) m n r) (su3B2 (by omega) m n r)
        (su3I (by omega) m n r) (su3J (by omega) m n r) i j = GInt.zero) ∧
    (∀ i j : Fin 4, adhmComplexRes (su3B1 (k := 4) (by omega) m n r) (su3B2 (by omega) m n r)
        (su3I (by omega) m n r) (su3J (by omega) m n r) i j = GInt.zero) ∧
    (∀ i j : Fin 4, adhmRealRes (su3B1 (k := 4) (by omega) m n r) (su3B2 (by omega) m n r)
        (su3I (by omega) m n r) (su3J (by omega) m n r) i j = GInt.zero) ∧
    (∀ i j : Fin 5, adhmComplexRes (su3B1 (k := 5) (by omega) m n r) (su3B2 (by omega) m n r)
        (su3I (by omega) m n r) (su3J (by omega) m n r) i j = GInt.zero) ∧
    (∀ i j : Fin 5, adhmRealRes (su3B1 (k := 5) (by omega) m n r) (su3B2 (by omega) m n r)
        (su3I (by omega) m n r) (su3J (by omega) m n r) i j = GInt.zero) ∧
    (0 < su3CMin m n r) :=
  ⟨su3_cyclic_complex_adhm_all_k (by omega) m n r,
   su3_cyclic_real_adhm_all_k (by omega) m n r,
   su3_cyclic_complex_adhm_all_k (by omega) m n r,
   su3_cyclic_real_adhm_all_k (by omega) m n r,
   su3_cyclic_complex_adhm_all_k (by omega) m n r,
   su3_cyclic_real_adhm_all_k (by omega) m n r,
   su3CMin_pos m n r hm hn hr⟩

/-! ## Section 7: Universal All-k (k >= 2) Quaternionic Symplectic Sp(1) ~= SU(2) Multi-Instanton Family -/

def su2B1 (k : Nat) (s : Int) : Mat k k :=
  fun i j => if i = j then GInt.ofInt (s * (i.val : Int)) else GInt.zero

def su2B2 {k : Nat} (L : Int) (u0 w y : Fin k → Int) : Mat k k :=
  fun i j =>
    if i = j then GInt.ofInt (y i)
    else GInt.ofInt ((L * (u0 i * w j - w i * u0 j)) / ((j.val : Int) - (i.val : Int)))

def su2I {k : Nat} (s L : Int) (u0 w : Fin k → Int) : Mat k 2 :=
  fun i c => if c.val = 0 then GInt.ofInt (s * L * u0 i) else GInt.ofInt (w i)

def su2J {k : Nat} (s L : Int) (u0 w : Fin k → Int) : Mat 2 k :=
  fun c j => if c.val = 0 then GInt.ofInt (w j) else GInt.ofInt (-(s * L * u0 j))

theorem int_mul_div_exact {a b d : Int} (hd : d ≠ 0) (hdiv : d ∣ a) :
    d * ((a * b) / d) = a * b := by
  obtain ⟨q, rfl⟩ := hdiv
  have heq : d * q * b = d * (q * b) := by grind
  rw [heq, Int.mul_ediv_cancel_left _ hd]

/-- UNIVERSAL THEOREM 8 (Quaternionic Symplectic Reality of the SU(2) Family, ALL k >= 2):
    B1^T = B1, B2^T = B2, and J = eps * I^T identically! -/
theorem su2_symplectic_reality {k : Nat} (s L : Int) (u0 w y : Fin k → Int)
    (hL : ∀ i j : Fin k, i ≠ j → (((j.val : Int) - (i.val : Int)) ∣ L)) :
    (∀ i j : Fin k, su2B1 k s i j = su2B1 k s j i) ∧
    (∀ i j : Fin k, su2B2 L u0 w y i j = su2B2 L u0 w y j i) ∧
    (∀ j : Fin k, su2J s L u0 w ⟨0, by omega⟩ j = su2I s L u0 w j ⟨1, by omega⟩ ∧
                  su2J s L u0 w ⟨1, by omega⟩ j = GInt.neg (su2I s L u0 w j ⟨0, by omega⟩)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; simp only [su2B1]; by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun hc => h hc.symm; simp [h, h']
  · intro i j; simp only [su2B2]; by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun hc => h hc.symm
      simp only [h, h', ite_false]
      have hd : (j.val : Int) - (i.val : Int) ≠ 0 := fun hc => h (Fin.ext (by omega))
      have hd' : (i.val : Int) - (j.val : Int) ≠ 0 := by omega
      obtain ⟨q1, hq1⟩ := hL i j h
      have hq2 : L = ((i.val : Int) - (j.val : Int)) * (-q1) := by grind
      have hnum1 : L * (u0 i * w j - w i * u0 j) =
          ((j.val : Int) - (i.val : Int)) * (q1 * (u0 i * w j - w i * u0 j)) := by
        rw [hq1]; grind
      have hnum2 : L * (u0 j * w i - w j * u0 i) =
          ((i.val : Int) - (j.val : Int)) * (q1 * (u0 i * w j - w i * u0 j)) := by
        rw [hq2]; grind
      rw [hnum1, hnum2, Int.mul_ediv_cancel_left _ hd, Int.mul_ediv_cancel_left _ hd']
  · intro j
    simp only [su2J, su2I, ite_true]
    constructor
    · rfl
    · apply GInt.ext <;> simp [GInt.neg, GInt.ofInt]

/-- UNIVERSAL THEOREM 9 (Exact Complex & Real ADHM Equations for Symplectic Sp(1) ~= SU(2), ALL k >= 2):
    For EVERY charge k >= 2, ANY gap scale s, ANY L divisible by all (j - i), and ANY framing (u0, w, y):
      [B1, B2] + I * J = 0   AND   [B1, B1^dag] + [B2, B2^dag] + I * I^dag - J^dag * J = 0! -/
theorem su2_symplectic_adhm_all_k {k : Nat} (s L : Int) (u0 w y : Fin k → Int)
    (hL : ∀ i j : Fin k, i ≠ j → (((j.val : Int) - (i.val : Int)) ∣ L)) :
    (∀ i j, adhmComplexRes (su2B1 k s) (su2B2 L u0 w y) (su2I s L u0 w) (su2J s L u0 w) i j = GInt.zero) ∧
    (∀ i j, adhmRealRes (su2B1 k s) (su2B2 L u0 w y) (su2I s L u0 w) (su2J s L u0 w) i j = GInt.zero) := by
  have ⟨hB1sym, hB2sym, _⟩ := su2_symplectic_reality s L u0 w y hL
  constructor
  · intro i j
    simp only [adhmComplexRes, matAdd, matComm, matSub]
    have h12 : matMul (su2B1 k s) (su2B2 L u0 w y) i j =
        GInt.mul (GInt.ofInt (s * (i.val : Int))) (su2B2 L u0 w y i j) := by
      simp only [matMul, su2B1]
      rw [sumFin_single i]
      · simp
      · intro t ht; have hne : i ≠ t := fun hc => ht hc.symm; simp [hne, GInt.zero_mul]
    have h21 : matMul (su2B2 L u0 w y) (su2B1 k s) i j =
        GInt.mul (su2B2 L u0 w y i j) (GInt.ofInt (s * (j.val : Int))) := by
      simp only [matMul, su2B1]
      rw [sumFin_single j]
      · simp
      · intro t ht; simp [ht, GInt.mul_zero]
    have hIJ : matMul (su2I s L u0 w) (su2J s L u0 w) i j =
        GInt.ofInt (s * L * (u0 i * w j - w i * u0 j)) := by
      simp only [matMul, sumFin, su2I, su2J, Fin.val_last, Fin.val_castSucc]
      apply GInt.ext <;> simp only [GInt.add, GInt.mul, GInt.ofInt, GInt.zero] <;> grind
    rw [h12, h21, hIJ]
    by_cases hij : i = j
    · subst hij
      simp only [su2B2, ite_true]
      apply GInt.ext <;> simp only [GInt.add, GInt.sub, GInt.mul, GInt.ofInt, GInt.zero] <;> grind
    · simp only [su2B2, hij, ite_false]
      have hd : (j.val : Int) - (i.val : Int) ≠ 0 := fun hc => hij (Fin.ext (by omega))
      have hex := int_mul_div_exact hd (hL i j hij) (b := u0 i * w j - w i * u0 j)
      apply GInt.ext
      · simp only [GInt.add, GInt.sub, GInt.mul, GInt.ofInt, GInt.zero, Int.mul_zero, Int.sub_zero]
        have hstep : s * (i.val : Int) * (L * (u0 i * w j - w i * u0 j) / ((j.val : Int) - (i.val : Int))) -
                     L * (u0 i * w j - w i * u0 j) / ((j.val : Int) - (i.val : Int)) * (s * (j.val : Int)) =
                     -(s * (((j.val : Int) - (i.val : Int)) *
                       ((L * (u0 i * w j - w i * u0 j)) / ((j.val : Int) - (i.val : Int))))) := by grind
        rw [hstep, hex]; grind
      · simp only [GInt.add, GInt.sub, GInt.mul, GInt.ofInt, GInt.zero]; grind
  · intro i j
    simp only [adhmRealRes, matAdd, matSub, matComm]
    have hB1adj : matAdj (su2B1 k s) = su2B1 k s := by
      funext r t; unfold matAdj; rw [hB1sym t r]; simp only [su2B1]; split <;> simp [GInt.conj, GInt.ofInt, GInt.zero]
    have hB2adj : matAdj (su2B2 L u0 w y) = su2B2 L u0 w y := by
      funext r t; unfold matAdj; rw [hB2sym t r]; simp only [su2B2]; split <;> simp [GInt.conj, GInt.ofInt]
    rw [hB1adj, hB2adj, GInt.sub_self, GInt.sub_self, GInt.add_zero, GInt.zero_add]
    have hII : matMul (su2I s L u0 w) (matAdj (su2I s L u0 w)) i j =
        GInt.ofInt (s * L * u0 i * (s * L * u0 j) + w i * w j) := by
      simp only [matMul, matAdj, sumFin, su2I, Fin.val_last, Fin.val_castSucc]
      apply GInt.ext <;> simp only [GInt.add, GInt.mul, GInt.conj, GInt.ofInt, GInt.zero] <;> grind
    have hJJ : matMul (matAdj (su2J s L u0 w)) (su2J s L u0 w) i j =
        GInt.ofInt (w i * w j + (-(s * L * u0 i)) * (-(s * L * u0 j))) := by
      simp only [matMul, matAdj, sumFin, su2J, Fin.val_last, Fin.val_castSucc]
      apply GInt.ext <;> simp only [GInt.add, GInt.mul, GInt.conj, GInt.ofInt, GInt.zero] <;> grind
    rw [hII, hJJ]
    apply GInt.ext <;> simp only [GInt.sub, GInt.ofInt, GInt.zero] <;> grind

/-- UNIVERSAL THEOREM 10 (Global Zero-Kernel Smoothness of the Symplectic SU(2) Family):
    If s > 0, L > 0, and every framing row has u0(j) != 0 or w(j) != 0,
    then for EVERY z1 in C and EVERY v in C^k, (J v = 0 /\ (B1 - z1) v = 0) ==> v = 0! -/
theorem su2_symplectic_global_smoothness_all_k {k : Nat}
    (s L : Int) (hs : 0 < s) (hL : 0 < L) (u0 w : Fin k → Int)
    (hframe : ∀ j : Fin k, u0 j ≠ 0 ∨ w j ≠ 0)
    (z1 : CR Int) (v : Fin k → CR Int)
    (hJv0 : CR.normSq (sumFin (fun j : Fin k => GInt.mul (GInt.ofInt (w j)) ⟨(v j).re, (v j).im⟩)
              |> fun g => (⟨g.re, g.im⟩ : CR Int)) = 0)
    (hJv1 : CR.normSq (sumFin (fun j : Fin k => GInt.mul (GInt.ofInt (-(s * L * u0 j))) ⟨(v j).re, (v j).im⟩)
              |> fun g => (⟨g.re, g.im⟩ : CR Int)) = 0)
    (hB1v : ∀ j : Fin k,
      CR.normSq (CR.sub (CR.scaleR (s * (j.val : Int)) (v j)) (CR.mul z1 (v j))) = 0) :
    ∀ j : Fin k, v j = CR.zero := by
  have hfac : ∀ j : Fin k, (s * (j.val : Int) = z1.re ∧ z1.im = 0) ∨ v j = CR.zero := by
    intro j
    have h0 := hB1v j
    simp only [CR.normSq, CR.sub, CR.scaleR, CR.mul, LinOrdCommRing.sub,
               LinOrdCommRing.mul, LinOrdCommRing.add, LinOrdCommRing.neg] at h0
    have ⟨hre0, him0⟩ := int_sum_sq_eq_zero h0
    have hprod : ((s * (j.val : Int) - z1.re) * (s * (j.val : Int) - z1.re) + z1.im * z1.im) *
                 ((v j).re * (v j).re + (v j).im * (v j).im) = 0 := by
      have hid : ((s * (j.val : Int) - z1.re) * (v j).re + z1.im * (v j).im) *
                 ((s * (j.val : Int) - z1.re) * (v j).re + z1.im * (v j).im) +
                 ((s * (j.val : Int) - z1.re) * (v j).im - z1.im * (v j).re) *
                 ((s * (j.val : Int) - z1.re) * (v j).im - z1.im * (v j).re) =
                 ((s * (j.val : Int) - z1.re) * (s * (j.val : Int) - z1.re) + z1.im * z1.im) *
                 ((v j).re * (v j).re + (v j).im * (v j).im) := by grind
      have ha : (s * (j.val : Int) - z1.re) * (v j).re + z1.im * (v j).im = 0 := by grind
      have hb : (s * (j.val : Int) - z1.re) * (v j).im - z1.im * (v j).re = 0 := by grind
      rw [ha, hb] at hid; omega
    cases Int.mul_eq_zero.mp hprod with
    | inl h1 =>
      have ⟨h1a, h1b⟩ := int_sum_sq_eq_zero h1
      left; exact ⟨by omega, h1b⟩
    | inr h2 =>
      right
      cases hve : v j with
      | mk vr vi =>
        rw [hve] at h2
        have ⟨hvr, hvi⟩ := int_sum_sq_eq_zero h2
        subst hvr; subst hvi; rfl
  intro j
  cases hfac j with
  | inr hv => exact hv
  | inl hz =>
    have hother : ∀ i : Fin k, i ≠ j → v i = CR.zero := by
      intro i hi
      cases hfac i with
      | inr hvi => exact hvi
      | inl hzi =>
        have heq : s * (i.val : Int) = s * (j.val : Int) := by omega
        have hv_eq := int_mul_cancel_pos hs heq
        exact absurd (Fin.ext (by omega)) hi
    have hs0 : sumFin (fun i : Fin k => GInt.mul (GInt.ofInt (w i)) ⟨(v i).re, (v i).im⟩) =
        GInt.mul (GInt.ofInt (w j)) ⟨(v j).re, (v j).im⟩ := by
      rw [sumFin_single j]
      intro i hi; rw [hother i hi]
      apply GInt.ext <;> simp [GInt.mul, CR.zero, LinOrdCommRing.zero, GInt.zero]
    have hs1 : sumFin (fun i : Fin k => GInt.mul (GInt.ofInt (-(s * L * u0 i))) ⟨(v i).re, (v i).im⟩) =
        GInt.mul (GInt.ofInt (-(s * L * u0 j))) ⟨(v j).re, (v j).im⟩ := by
      rw [sumFin_single j]
      intro i hi; rw [hother i hi]
      apply GInt.ext <;> simp [GInt.mul, CR.zero, LinOrdCommRing.zero, GInt.zero]
    rw [hs0] at hJv0
    rw [hs1] at hJv1
    simp only [CR.normSq, GInt.mul, GInt.ofInt, LinOrdCommRing.add, LinOrdCommRing.mul] at hJv0 hJv1
    cases hve : v j with
    | mk vr vi =>
      rw [hve] at hJv0 hJv1
      have ⟨h0a, h0b⟩ := int_sum_sq_eq_zero hJv0
      have ⟨h1a, h1b⟩ := int_sum_sq_eq_zero hJv1
      have hsL_nz : -(s * L) ≠ 0 := by
        have hp := Int.mul_pos hs hL; omega
      cases hframe j with
      | inl hu =>
        have hcoef : -(s * L * u0 j) ≠ 0 := by
          have heq : -(s * L * u0 j) = -(s * L) * u0 j := by grind
          rw [heq]; exact Int.mul_ne_zero hsL_nz hu
        have hvr : vr = 0 := by
          have : -(s * L * u0 j) * vr = 0 := by grind
          cases Int.mul_eq_zero.mp this with | inl h => exact absurd h hcoef | inr h => exact h
        have hvi : vi = 0 := by
          have : -(s * L * u0 j) * vi = 0 := by grind
          cases Int.mul_eq_zero.mp this with | inl h => exact absurd h hcoef | inr h => exact h
        subst hvr; subst hvi; rfl
      | inr hw =>
        have hvr : vr = 0 := by
          have : w j * vr = 0 := by grind
          cases Int.mul_eq_zero.mp this with | inl h => exact absurd h hw | inr h => exact h
        have hvi : vi = 0 := by
          have : w j * vi = 0 := by grind
          cases Int.mul_eq_zero.mp this with | inl h => exact absurd h hw | inr h => exact h
        subst hvr; subst hvi; rfl

/-! ## Section 8: Five Literal Broken-Model Negative Controls (neg_ctrl_*) -/

/-- NEGATIVE CONTROL 1: Perturbing (B1)_{0,1} from p to p + 1 breaks Complex ADHM [B1, B2] + I*J = 0! -/
theorem neg_ctrl_broken_complex_adhm :
    let hk : 3 ≤ 3 := by omega
    let B1_bad : Mat 3 3 := fun i j =>
      if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ then GInt.ofInt (paramP 2 1 + 1)
      else su3B1 hk 2 1 1 i j
    adhmComplexRes B1_bad (su3B2 hk 2 1 1) (su3I hk 2 1 1) (su3J hk 2 1 1)
      ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ GInt.zero := by
  decide

/-- NEGATIVE CONTROL 2: Perturbing I_{0,0} from q to q + 1 breaks Real ADHM! -/
theorem neg_ctrl_broken_real_adhm :
    let hk : 3 ≤ 3 := by omega
    let I_bad : Mat 3 3 := fun i c =>
      if i = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩ then GInt.ofInt (paramQ 2 1 + 1)
      else su3I hk 2 1 1 i c
    adhmRealRes (su3B1 hk 2 1 1) (su3B2 hk 2 1 1) I_bad (su3J hk 2 1 1)
      ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ GInt.zero := by
  decide

/-- NEGATIVE CONTROL 3: Setting the degenerate boundary modulus m = 1, n = 0, r = 0
    (where q = 1, h = 1 are still nonzero and Complex & Real ADHM STILL hold!)
    destroys global smoothness: at (z1, z2) = (0, 0), the nonzero vector v = (0, 1, 0)
    lies in ker H(0, 0) (su3QuadForm = 0), proving that n > 0 and r > 0 are strictly necessary! -/
theorem neg_ctrl_singular_degenerate_modulus :
    let hk : 3 ≤ 3 := by omega
    let z1 : CR Int := ⟨0, 0⟩
    let z2 : CR Int := ⟨0, 0⟩
    let v : Fin 3 → CR Int := fun j => if j.val = 1 then ⟨1, 0⟩ else ⟨0, 0⟩
    v ⟨1, by omega⟩ ≠ CR.zero ∧
    su3QuadForm (R := Int) hk 1 0 0 z1 z2 v = 0 := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

/-- NEGATIVE CONTROL 4: An explicit reducible SU(2) (+) U(1) embedding (color channel 3 zeroed)
    admits a non-scalar projector P = diag(0, 0, 1) commuting with BOTH J*I and J*B1*I,
    refuting the SU(3) rank-3 irreducibility witness! -/
theorem neg_ctrl_reducible_su2_embedding :
    let hk : 3 ≤ 3 := by omega
    let I_red : Mat 3 3 := fun i c => if c.val = 2 then GInt.zero else su3I hk 2 1 1 i c
    let J_red : Mat 3 3 := fun c j => if c.val = 2 then GInt.zero else su3J hk 2 1 1 c j
    let P : Mat 3 3 := fun a b => if a = ⟨2, by omega⟩ ∧ b = ⟨2, by omega⟩ then GInt.one else GInt.zero
    (∀ a b, matComm P (matMul J_red I_red) a b = GInt.zero) ∧
    (∀ a b, matComm P (matMul J_red (matMul (su3B1 hk 2 1 1) I_red)) a b = GInt.zero) ∧
    (¬ ∃ c : GInt, ∀ a b : Fin 3, P a b = if a = b then c else GInt.zero) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro ⟨c, hc⟩
    have h0 := hc ⟨0, by omega⟩ ⟨0, by omega⟩
    have h2 := hc ⟨2, by omega⟩ ⟨2, by omega⟩
    simp only [ite_true] at h0 h2
    rw [← h0] at h2
    exact absurd h2 (by decide)

/-- NEGATIVE CONTROL 5: Flipping the sign of row 1 of J in the symplectic SU(2) family
    breaks the Complex ADHM equation [B1, B2] + I * J = 0! -/
theorem neg_ctrl_su2_broken_symplectic_sign :
    let u0 : Fin 3 → Int := fun i => (i.val : Int) + 1
    let w  : Fin 3 → Int := fun i => if i.val = 0 then 1 else if i.val = 1 then 3 else 2
    let y  : Fin 3 → Int := fun _ => 0
    let J_bad : Mat 2 3 := fun c j =>
      if c.val = 0 then GInt.ofInt (w j) else GInt.ofInt (2 * u0 j)
    adhmComplexRes (su2B1 3 1) (su2B2 2 u0 w y) (su2I 1 2 u0 w) J_bad
      ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ GInt.zero := by
  decide

end PhysAdhmPdeInstantons
