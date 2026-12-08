/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Standalone Zero-Mathlib Lean 4 Formalization:
  Exact Zero-Float Algebraic & Projective Geometry:
    1. Universal Sylvester Resultants, Bezout Identities & Cubic Discriminants
    2. Universal Projective Geometry: Pappus's Hexagon, Desargues's Perspective
       Triangles & Pascal's 1640 Mystic Hexagram (Stereographic + Homogeneous)
    3. Zero-Mathlib Elementary Number Theory: Euclid's Lemma, Binomial Theorem,
       Fermat's Little Theorem & Quadratic Non-Residuosity of -1 mod p = 3 (mod 4)
    4. Universal Supersingular Elliptic Curve Theorems over F_p:
         - N_p(y^2 = x^3 + A x) = p + 1 for EVERY prime p = 3 (mod 4) and ALL A
         - N_p(y^2 = x^3 + B)   = p + 1 for EVERY prime p = 2 (mod 3) and ALL B
    5. Universal Elliptic Chord-Tangent Closure, Commutativity & Collinearity
    6. Kernel-Verified Hasse-Weil & Gauss/Eisenstein CM Certificates
    7. 18 Formal Broken-Model Negative Controls (neg_ctrl_*)

  Audit guarantees:
    * Zero Mathlib imports (pure Lean 4 core only)
    * Zero sorry, zero native_decide, zero custom axioms
    * Standard core axioms [propext, Classical.choice, Quot.sound] only
    * No deprecated if_pos/if_neg (uses private ite_t/ite_f) and no recursive unfold
    * Clean under `lean -DwarningAsError=true` (Lean 4.32.2 and 4.36.0 compatible)
-/

namespace AlgebraicGeometryResultantHasseLaw

/-! ## Section 0: Core Helpers, Finite Sums & Bijection Invariance (Zero Mathlib) -/

private theorem ite_t {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_f {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Nat`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp only [sumRange, Nat.zero_mul]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Nat.succ_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact (sumRange_const n 0).trans (Nat.mul_zero n)
  | succ k ih =>
    simp only [sumRange]
    rw [ih]
    rw [← sumRange_add]

theorem sumRange_indicator_single (n a : Nat) (ha : a < n) :
    sumRange n (fun i => if i = a then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hka : k = a
    · rw [ite_t hka]
      have hzero : sumRange k (fun i => if i = a then 1 else 0) = 0 := by
        have hc : sumRange k (fun i => if i = a then 1 else 0) = sumRange k (fun _ => 0) :=
          sumRange_congr (fun i hi => ite_f (by omega))
        rw [hc, sumRange_const, Nat.mul_zero]
      omega
    · rw [ite_f hka, ih (by omega)]

theorem sumRange_indicator_zero (n a : Nat) (ha : a ≥ n) :
    sumRange n (fun i => if i = a then 1 else 0) = 0 := by
  have hc : sumRange n (fun i => if i = a then 1 else 0) = sumRange n (fun _ => 0) :=
    sumRange_congr (fun i hi => ite_f (by omega))
  rw [hc, sumRange_const, Nat.mul_zero]

theorem sumRange_indicator_pair (n a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    sumRange n (fun i => if i = a ∨ i = b then 1 else 0) = 2 := by
  have hsplit : sumRange n (fun i => if i = a ∨ i = b then 1 else 0) =
      sumRange n (fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0)) := by
    apply sumRange_congr
    intro i _
    by_cases hia : i = a
    · have hib : i ≠ b := by omega
      rw [ite_t (Or.inl hia), ite_t hia, ite_f hib]
    · by_cases hib : i = b
      · rw [ite_t (Or.inr hib), ite_f hia, ite_t hib]
      · have hnor : ¬ (i = a ∨ i = b) := fun h => h.elim hia hib
        rw [ite_f hnor, ite_f hia, ite_f hib]
  rw [hsplit, sumRange_add, sumRange_indicator_single n a ha, sumRange_indicator_single n b hb]

theorem sumRange_const_mul (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp only [sumRange, Nat.mul_zero]
  | succ k ih =>
    simp only [sumRange]
    rw [ih, Nat.mul_add]

theorem sumRange_bijection (n : Nat) (F : Nat → Nat) (f g : Nat → Nat)
    (hf : ∀ x, x < n → f x < n ∧ g (f x) = x)
    (hg : ∀ y, y < n → g y < n ∧ f (g y) = y) :
    sumRange n (fun x => F (f x)) = sumRange n F := by
  have h1 : sumRange n (fun x => F (f x)) =
      sumRange n (fun x => sumRange n (fun y => if f x = y then F y else 0)) := by
    apply sumRange_congr
    intro x hx
    have hfx : f x < n := (hf x hx).1
    have hmul : sumRange n (fun y => if f x = y then F y else 0) =
        sumRange n (fun y => F (f x) * (if y = f x then 1 else 0)) := by
      apply sumRange_congr
      intro y _
      by_cases hy : y = f x
      · rw [ite_t hy.symm, ite_t hy, hy, Nat.mul_one]
      · have hne : f x ≠ y := fun h => hy h.symm
        rw [ite_f hne, ite_f hy, Nat.mul_zero]
    rw [hmul, sumRange_const_mul, sumRange_indicator_single n (f x) hfx, Nat.mul_one]
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro y hy
  have hgy : g y < n := (hg y hy).1
  have hfgy : f (g y) = y := (hg y hy).2
  have hmul : sumRange n (fun x => if f x = y then F y else 0) =
      sumRange n (fun x => F y * (if x = g y then 1 else 0)) := by
    apply sumRange_congr
    intro x hx
    by_cases hxg : x = g y
    · have hfx : f x = y := by rw [hxg, hfgy]
      rw [ite_t hfx, ite_t hxg, Nat.mul_one]
    · have hfx : f x ≠ y := by
        intro heq
        have := (hf x hx).2
        rw [heq] at this
        exact hxg this.symm
      rw [ite_f hfx, ite_f hxg, Nat.mul_zero]
  rw [hmul, sumRange_const_mul, sumRange_indicator_single n (g y) hgy, Nat.mul_one]

theorem sumRange_mod_congr (n p : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i % p = g i % p) :
    sumRange n f % p = sumRange n g % p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

/-! ## Section 1: Universal Sylvester Resultants, Bezout Identities & Cubic Discriminants -/

def eval1 (a b x : Int) : Int := a * x + b
def eval2 (a b c x : Int) : Int := a * x ^ 2 + b * x + c
def eval3 (a b c d x : Int) : Int := a * x ^ 3 + b * x ^ 2 + c * x + d

def det2 (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

def det3Mat (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22 -
  a01 * det2 a10 a12 a20 a22 +
  a02 * det2 a10 a11 a20 a21

def det3Sub (m : Nat → Nat → Int) (r0 r1 r2 c0 c1 c2 : Nat) : Int :=
  det3Mat (m r0 c0) (m r0 c1) (m r0 c2)
          (m r1 c0) (m r1 c1) (m r1 c2)
          (m r2 c0) (m r2 c1) (m r2 c2)

def det4Sub (m : Nat → Nat → Int) (r0 r1 r2 r3 c0 c1 c2 c3 : Nat) : Int :=
  m r0 c0 * det3Sub m r1 r2 r3 c1 c2 c3 -
  m r0 c1 * det3Sub m r1 r2 r3 c0 c2 c3 +
  m r0 c2 * det3Sub m r1 r2 r3 c0 c1 c3 -
  m r0 c3 * det3Sub m r1 r2 r3 c0 c1 c2

def det4Mat (m : Nat → Nat → Int) : Int :=
  det4Sub m 0 1 2 3 0 1 2 3

def det5Mat (m : Nat → Nat → Int) : Int :=
  m 0 0 * det4Sub m 1 2 3 4 1 2 3 4 -
  m 0 1 * det4Sub m 1 2 3 4 0 2 3 4 +
  m 0 2 * det4Sub m 1 2 3 4 0 1 3 4 -
  m 0 3 * det4Sub m 1 2 3 4 0 1 2 4 +
  m 0 4 * det4Sub m 1 2 3 4 0 1 2 3

/-- Exact 3x3 Sylvester resultant for degree (2,1): `a x^2 + b x + c` and `d x + e`. -/
def res21 (a b c d e : Int) : Int :=
  det3Mat a b c d e 0 0 d e

/-- Exact 4x4 Sylvester resultant for degree (2,2): `a x^2 + b x + c` and `d x^2 + e x + f`. -/
def res22 (a b c d e f : Int) : Int :=
  det4Mat fun r col =>
    match r, col with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c | 0, 3 => 0
    | 1, 0 => 0 | 1, 1 => a | 1, 2 => b | 1, 3 => c
    | 2, 0 => d | 2, 1 => e | 2, 2 => f | 2, 3 => 0
    | 3, 0 => 0 | 3, 1 => d | 3, 2 => e | 3, 3 => f
    | _, _ => 0

/-- Exact 5x5 Sylvester resultant for degree (3,2): `a x^3 + b x^2 + c x + d` and `e x^2 + f x + g`. -/
def res32 (a b c d e f g : Int) : Int :=
  det5Mat fun r col =>
    match r, col with
    | 0, 0 => a | 0, 1 => b | 0, 2 => c | 0, 3 => d | 0, 4 => 0
    | 1, 0 => 0 | 1, 1 => a | 1, 2 => b | 1, 3 => c | 1, 4 => d
    | 2, 0 => e | 2, 1 => f | 2, 2 => g | 2, 3 => 0 | 2, 4 => 0
    | 3, 0 => 0 | 3, 1 => e | 3, 2 => f | 3, 3 => g | 3, 4 => 0
    | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => e | 4, 3 => f | 4, 4 => g
    | _, _ => 0

def cubicDisc (p q : Int) : Int := -(4 * p ^ 3 + 27 * q ^ 2)

theorem res21_closed_form (a b c d e : Int) :
    res21 a b c d e = a * e ^ 2 - b * d * e + c * d ^ 2 := by
  simp only [res21, det3Mat, det2]
  grind

theorem res21_deriv_eq_neg_a_disc (a b c : Int) :
    res21 a b c (2 * a) b = -a * (b ^ 2 - 4 * a * c) := by
  rw [res21_closed_form]
  grind

theorem res21_common_root_zero (a b c d e r : Int)
    (hf : eval2 a b c r = 0) (hg : eval1 d e r = 0) :
    res21 a b c d e = 0 := by
  rw [res21_closed_form]
  simp only [eval2, eval1] at hf hg
  have h1 : (d ^ 2) * (a * r ^ 2 + b * r + c) +
      (a * (e - d * r) - b * d) * (d * r + e) = a * e ^ 2 - b * d * e + c * d ^ 2 := by
    grind
  rw [hf, hg] at h1
  grind

theorem res22_closed_form (a b c d e f : Int) :
    res22 a b c d e f = (a * f - c * d) ^ 2 - (a * e - b * d) * (b * f - c * e) := by
  simp only [res22, det4Mat, det4Sub, det3Sub, det3Mat, det2]
  grind

/-- Universal Bezout identity for degree (2,2): `u(x) f(x) + v(x) g(x) = Res(f, g)`. -/
def bezoutU22 (a b c d e f x : Int) : Int :=
  (d * (a * e - b * d)) * x + (d * (c * d - a * f) + e * (a * e - b * d))

def bezoutV22 (a b c d e f x : Int) : Int :=
  (a * (b * d - a * e)) * x + (a * (a * f - c * d) - b * (a * e - b * d))

theorem res22_bezout_universal (a b c d e f x : Int) :
    bezoutU22 a b c d e f x * eval2 a b c x +
    bezoutV22 a b c d e f x * eval2 d e f x =
    res22 a b c d e f := by
  rw [res22_closed_form]
  simp only [bezoutU22, bezoutV22, eval2]
  grind

theorem res22_common_root_zero (a b c d e f r : Int)
    (hf : eval2 a b c r = 0) (hg : eval2 d e f r = 0) :
    res22 a b c d e f = 0 := by
  have hb := res22_bezout_universal a b c d e f r
  rw [hf, hg] at hb
  grind

theorem res22_swap_symm (a b c d e f : Int) :
    res22 a b c d e f = res22 d e f a b c := by
  rw [res22_closed_form, res22_closed_form]
  grind

/-- Universal depressed cubic Sylvester resultant equals negative discriminant `4 p^3 + 27 q^2`. -/
theorem res32_depressed_cubic_eq (p q : Int) :
    res32 1 0 p q 3 0 p = 4 * p ^ 3 + 27 * q ^ 2 := by
  simp only [res32, det5Mat, det4Sub, det3Sub, det3Mat, det2]
  grind

theorem res32_depressed_cubic_eq_neg_disc (p q : Int) :
    res32 1 0 p q 3 0 p = -cubicDisc p q := by
  rw [res32_depressed_cubic_eq]
  simp only [cubicDisc]
  grind

/-- Universal Bezout identity for `(x^3 + p x + q, 3 x^2 + p)`. -/
theorem cubic_deriv_bezout_universal (p q x : Int) :
    (-18 * p * x + 27 * q) * eval3 1 0 p q x +
    (6 * p * x ^ 2 - 9 * q * x + 4 * p ^ 2) * eval2 3 0 p x =
    4 * p ^ 3 + 27 * q ^ 2 := by
  simp only [eval3, eval2]
  grind

theorem cubic_double_root_disc_zero (p q r : Int)
    (hf : eval3 1 0 p q r = 0) (hfp : eval2 3 0 p r = 0) :
    cubicDisc p q = 0 := by
  have hb := cubic_deriv_bezout_universal p q r
  rw [hf, hfp] at hb
  simp only [cubicDisc]
  grind

private theorem det3Sub_dup_c2 (m : Nat → Nat → Int) (r0 r1 r2 c0 c1 c2 : Nat)
    (h : (∀ r, m r c2 = m r c0) ∨ (∀ r, m r c2 = m r c1)) :
    det3Sub m r0 r1 r2 c0 c1 c2 = 0 := by
  simp only [det3Sub, det3Mat, det2]
  rcases h with h0 | h1
  · rw [h0 r0, h0 r1, h0 r2]; grind
  · rw [h1 r0, h1 r1, h1 r2]; grind

private theorem det4Sub_dup_c3 (m : Nat → Nat → Int) (r0 r1 r2 r3 c0 c1 c2 c3 : Nat)
    (h : (∀ r, m r c3 = m r c0) ∨ (∀ r, m r c3 = m r c1) ∨ (∀ r, m r c3 = m r c2)) :
    det4Sub m r0 r1 r2 r3 c0 c1 c2 c3 = 0 := by
  simp only [det4Sub]
  rcases h with h0 | h1 | h2
  · rw [det3Sub_dup_c2 m r1 r2 r3 c0 c2 c3 (Or.inl h0),
        det3Sub_dup_c2 m r1 r2 r3 c0 c1 c3 (Or.inl h0), h0 r0]
    have hsw : det3Sub m r1 r2 r3 c1 c2 c3 = det3Sub m r1 r2 r3 c0 c1 c2 := by
      simp only [det3Sub, det3Mat, det2]; rw [h0 r1, h0 r2, h0 r3]; grind
    rw [hsw]; grind
  · rw [det3Sub_dup_c2 m r1 r2 r3 c1 c2 c3 (Or.inl h1),
        det3Sub_dup_c2 m r1 r2 r3 c0 c1 c3 (Or.inr h1), h1 r0]
    have hsw : det3Sub m r1 r2 r3 c0 c2 c3 = -det3Sub m r1 r2 r3 c0 c1 c2 := by
      simp only [det3Sub, det3Mat, det2]; rw [h1 r1, h1 r2, h1 r3]; grind
    rw [hsw]; grind
  · rw [det3Sub_dup_c2 m r1 r2 r3 c1 c2 c3 (Or.inr h2),
        det3Sub_dup_c2 m r1 r2 r3 c0 c2 c3 (Or.inr h2), h2 r0]
    have hsw : det3Sub m r1 r2 r3 c0 c1 c3 = det3Sub m r1 r2 r3 c0 c1 c2 := by
      simp only [det3Sub, det3Mat, det2]; rw [h2 r1, h2 r2, h2 r3]
    rw [hsw]; grind

private theorem det3Sub_lin_c2 (m a b : Nat → Nat → Int) (l1 l2 : Int)
    (r0 r1 r2 c0 c1 c2 : Nat)
    (h0 : ∀ r, m r c0 = a r c0 ∧ a r c0 = b r c0)
    (h1 : ∀ r, m r c1 = a r c1 ∧ a r c1 = b r c1)
    (h2 : ∀ r, m r c2 = l1 * a r c2 + l2 * b r c2) :
    det3Sub m r0 r1 r2 c0 c1 c2 =
      l1 * det3Sub a r0 r1 r2 c0 c1 c2 + l2 * det3Sub b r0 r1 r2 c0 c1 c2 := by
  simp only [det3Sub, det3Mat, det2]
  rw [(h0 r0).1, (h0 r1).1, (h0 r2).1, (h1 r0).1, (h1 r1).1, (h1 r2).1,
      h2 r0, h2 r1, h2 r2,
      (h0 r0).2, (h0 r1).2, (h0 r2).2, (h1 r0).2, (h1 r1).2, (h1 r2).2]
  grind

private theorem det4Sub_lin_c3 (m a b : Nat → Nat → Int) (l1 l2 : Int)
    (r0 r1 r2 r3 c0 c1 c2 c3 : Nat)
    (h0 : ∀ r, m r c0 = a r c0 ∧ a r c0 = b r c0)
    (h1 : ∀ r, m r c1 = a r c1 ∧ a r c1 = b r c1)
    (h2 : ∀ r, m r c2 = a r c2 ∧ a r c2 = b r c2)
    (h3 : ∀ r, m r c3 = l1 * a r c3 + l2 * b r c3) :
    det4Sub m r0 r1 r2 r3 c0 c1 c2 c3 =
      l1 * det4Sub a r0 r1 r2 r3 c0 c1 c2 c3 + l2 * det4Sub b r0 r1 r2 r3 c0 c1 c2 c3 := by
  simp only [det4Sub]
  rw [det3Sub_lin_c2 m a b l1 l2 r1 r2 r3 c1 c2 c3 h1 h2 h3,
      det3Sub_lin_c2 m a b l1 l2 r1 r2 r3 c0 c2 c3 h0 h2 h3,
      det3Sub_lin_c2 m a b l1 l2 r1 r2 r3 c0 c1 c3 h0 h1 h3]
  have hd3a : det3Sub m r1 r2 r3 c0 c1 c2 = det3Sub a r1 r2 r3 c0 c1 c2 := by
    simp only [det3Sub, det3Mat, det2]
    rw [(h0 r1).1, (h0 r2).1, (h0 r3).1, (h1 r1).1, (h1 r2).1, (h1 r3).1,
        (h2 r1).1, (h2 r2).1, (h2 r3).1]
  have hd3b : det3Sub a r1 r2 r3 c0 c1 c2 = det3Sub b r1 r2 r3 c0 c1 c2 := by
    simp only [det3Sub, det3Mat, det2]
    rw [(h0 r1).2, (h0 r2).2, (h0 r3).2, (h1 r1).2, (h1 r2).2, (h1 r3).2,
        (h2 r1).2, (h2 r2).2, (h2 r3).2]
  rw [hd3a, hd3b, (h0 r0).1, (h1 r0).1, (h2 r0).1, (h0 r0).2, (h1 r0).2, (h2 r0).2, h3 r0]
  grind

private theorem det5Mat_dup_col4 (m : Nat → Nat → Int)
    (h : (∀ r, m r 4 = m r 0) ∨ (∀ r, m r 4 = m r 1) ∨
         (∀ r, m r 4 = m r 2) ∨ (∀ r, m r 4 = m r 3)) :
    det5Mat m = 0 := by
  simp only [det5Mat]
  rcases h with h0 | h1 | h2 | h3
  · rw [det4Sub_dup_c3 m 1 2 3 4 0 2 3 4 (Or.inl h0),
        det4Sub_dup_c3 m 1 2 3 4 0 1 3 4 (Or.inl h0),
        det4Sub_dup_c3 m 1 2 3 4 0 1 2 4 (Or.inl h0), h0 0]
    have hsw : det4Sub m 1 2 3 4 1 2 3 4 = -det4Sub m 1 2 3 4 0 1 2 3 := by
      simp only [det4Sub, det3Sub, det3Mat, det2]; rw [h0 1, h0 2, h0 3, h0 4]; grind
    rw [hsw]; grind
  · rw [det4Sub_dup_c3 m 1 2 3 4 1 2 3 4 (Or.inl h1),
        det4Sub_dup_c3 m 1 2 3 4 0 1 3 4 (Or.inr (Or.inl h1)),
        det4Sub_dup_c3 m 1 2 3 4 0 1 2 4 (Or.inr (Or.inl h1)), h1 0]
    have hsw : det4Sub m 1 2 3 4 0 2 3 4 = det4Sub m 1 2 3 4 0 1 2 3 := by
      simp only [det4Sub, det3Sub, det3Mat, det2]; rw [h1 1, h1 2, h1 3, h1 4]; grind
    rw [hsw]; grind
  · rw [det4Sub_dup_c3 m 1 2 3 4 1 2 3 4 (Or.inr (Or.inl h2)),
        det4Sub_dup_c3 m 1 2 3 4 0 2 3 4 (Or.inr (Or.inl h2)),
        det4Sub_dup_c3 m 1 2 3 4 0 1 2 4 (Or.inr (Or.inr h2)), h2 0]
    have hsw : det4Sub m 1 2 3 4 0 1 3 4 = -det4Sub m 1 2 3 4 0 1 2 3 := by
      simp only [det4Sub, det3Sub, det3Mat, det2]; rw [h2 1, h2 2, h2 3, h2 4]; grind
    rw [hsw]; grind
  · rw [det4Sub_dup_c3 m 1 2 3 4 1 2 3 4 (Or.inr (Or.inr h3)),
        det4Sub_dup_c3 m 1 2 3 4 0 2 3 4 (Or.inr (Or.inr h3)),
        det4Sub_dup_c3 m 1 2 3 4 0 1 3 4 (Or.inr (Or.inr h3)), h3 0]
    have hsw : det4Sub m 1 2 3 4 0 1 2 4 = det4Sub m 1 2 3 4 0 1 2 3 := by
      simp only [det4Sub, det3Sub, det3Mat, det2]; rw [h3 1, h3 2, h3 3, h3 4]
    rw [hsw]; grind

/-- Universal 5x5 column-dependence theorem: if column 4 is a linear combination of cols 0..3, det5 = 0. -/
theorem det5Mat_col4_linear_dep (m : Nat → Nat → Int) (l0 l1 l2 l3 : Int)
    (h : ∀ r, r < 5 → m r 4 = l0 * m r 0 + l1 * m r 1 + l2 * m r 2 + l3 * m r 3) :
    det5Mat m = 0 := by
  let m0 (r c : Nat) : Int := if c = 4 then m r 0 else m r c
  let m1 (r c : Nat) : Int := if c = 4 then m r 1 else m r c
  let m2 (r c : Nat) : Int := if c = 4 then m r 2 else m r c
  let m3 (r c : Nat) : Int := if c = 4 then m r 3 else m r c
  let m01 (r c : Nat) : Int := if c = 4 then l0 * m r 0 + l1 * m r 1 else m r c
  let m23 (r c : Nat) : Int := if c = 4 then l2 * m r 2 + l3 * m r 3 else m r c
  have hlin : ∀ (A B C : Nat → Nat → Int) (u v : Int),
      (∀ r c, c < 4 → A r c = B r c ∧ B r c = C r c) →
      (∀ r, r < 5 → A r 4 = u * B r 4 + v * C r 4) →
      det5Mat A = u * det5Mat B + v * det5Mat C := by
    intro A B C u v hcol hc4
    simp only [det5Mat]
    have h4ab : det4Sub A 1 2 3 4 0 1 2 3 = det4Sub B 1 2 3 4 0 1 2 3 := by
      simp only [det4Sub, det3Sub, det3Mat, det2]
      have h0 : ∀ r, A r 0 = B r 0 := fun r => (hcol r 0 (by omega)).1
      have h1 : ∀ r, A r 1 = B r 1 := fun r => (hcol r 1 (by omega)).1
      have h2 : ∀ r, A r 2 = B r 2 := fun r => (hcol r 2 (by omega)).1
      have h3 : ∀ r, A r 3 = B r 3 := fun r => (hcol r 3 (by omega)).1
      simp only [h0, h1, h2, h3]
    have h4bc : det4Sub B 1 2 3 4 0 1 2 3 = det4Sub C 1 2 3 4 0 1 2 3 := by
      simp only [det4Sub, det3Sub, det3Mat, det2]
      have h0 : ∀ r, B r 0 = C r 0 := fun r => (hcol r 0 (by omega)).2
      have h1 : ∀ r, B r 1 = C r 1 := fun r => (hcol r 1 (by omega)).2
      have h2 : ∀ r, B r 2 = C r 2 := fun r => (hcol r 2 (by omega)).2
      have h3 : ∀ r, B r 3 = C r 3 := fun r => (hcol r 3 (by omega)).2
      simp only [h0, h1, h2, h3]
    have hlin4 : ∀ c0 c1 c2, c0 < 4 → c1 < 4 → c2 < 4 →
        det4Sub A 1 2 3 4 c0 c1 c2 4 =
        u * det4Sub B 1 2 3 4 c0 c1 c2 4 + v * det4Sub C 1 2 3 4 c0 c1 c2 4 := by
      intro c0 c1 c2 hc0 hc1 hc2
      let A' (r c : Nat) : Int := if r < 5 then A r c else 0
      let B' (r c : Nat) : Int := if r < 5 then B r c else 0
      let C' (r c : Nat) : Int := if r < 5 then C r c else 0
      have hsub := det4Sub_lin_c3 A' B' C' u v 1 2 3 4 c0 c1 c2 4
        (fun r => by
          by_cases hr : r < 5
          · dsimp only [A', B', C']; rw [ite_t hr, ite_t hr, ite_t hr]; exact hcol r c0 hc0
          · dsimp only [A', B', C']; rw [ite_f hr, ite_f hr, ite_f hr]; exact ⟨rfl, rfl⟩)
        (fun r => by
          by_cases hr : r < 5
          · dsimp only [A', B', C']; rw [ite_t hr, ite_t hr, ite_t hr]; exact hcol r c1 hc1
          · dsimp only [A', B', C']; rw [ite_f hr, ite_f hr, ite_f hr]; exact ⟨rfl, rfl⟩)
        (fun r => by
          by_cases hr : r < 5
          · dsimp only [A', B', C']; rw [ite_t hr, ite_t hr, ite_t hr]; exact hcol r c2 hc2
          · dsimp only [A', B', C']; rw [ite_f hr, ite_f hr, ite_f hr]; exact ⟨rfl, rfl⟩)
        (fun r => by
          by_cases hr : r < 5
          · dsimp only [A', B', C']; rw [ite_t hr, ite_t hr, ite_t hr]; exact hc4 r hr
          · dsimp only [A', B', C']; rw [ite_f hr, ite_f hr, ite_f hr]; grind)
      simp only [det4Sub, det3Sub, det3Mat, det2, A', B', C'] at hsub ⊢
      exact hsub
    rw [hlin4 1 2 3 (by omega) (by omega) (by omega),
        hlin4 0 2 3 (by omega) (by omega) (by omega),
        hlin4 0 1 3 (by omega) (by omega) (by omega),
        hlin4 0 1 2 (by omega) (by omega) (by omega),
        h4ab, h4bc,
        (hcol 0 0 (by omega)).1, (hcol 0 1 (by omega)).1, (hcol 0 2 (by omega)).1, (hcol 0 3 (by omega)).1,
        (hcol 0 0 (by omega)).2, (hcol 0 1 (by omega)).2, (hcol 0 2 (by omega)).2, (hcol 0 3 (by omega)).2,
        hc4 0 (by omega)]
    grind
  have hd0 : det5Mat m0 = 0 := det5Mat_dup_col4 m0 (Or.inl (fun r => by dsimp only [m0]; rfl))
  have hd1 : det5Mat m1 = 0 := det5Mat_dup_col4 m1 (Or.inr (Or.inl (fun r => by dsimp only [m1]; rfl)))
  have hd2 : det5Mat m2 = 0 := det5Mat_dup_col4 m2 (Or.inr (Or.inr (Or.inl (fun r => by dsimp only [m2]; rfl))))
  have hd3 : det5Mat m3 = 0 := det5Mat_dup_col4 m3 (Or.inr (Or.inr (Or.inr (fun r => by dsimp only [m3]; rfl))))
  have h01 : det5Mat m01 = l0 * det5Mat m0 + l1 * det5Mat m1 :=
    hlin m01 m0 m1 l0 l1
      (fun r c hc => by
        have hne : c ≠ 4 := by omega
        dsimp only [m01, m0, m1]; rw [ite_f hne, ite_f hne, ite_f hne]; exact ⟨rfl, rfl⟩)
      (fun r _ => by dsimp only [m01, m0, m1]; rfl)
  have h23 : det5Mat m23 = l2 * det5Mat m2 + l3 * det5Mat m3 :=
    hlin m23 m2 m3 l2 l3
      (fun r c hc => by
        have hne : c ≠ 4 := by omega
        dsimp only [m23, m2, m3]; rw [ite_f hne, ite_f hne, ite_f hne]; exact ⟨rfl, rfl⟩)
      (fun r _ => by dsimp only [m23, m2, m3]; rfl)
  have hall : det5Mat m = 1 * det5Mat m01 + 1 * det5Mat m23 :=
    hlin m m01 m23 1 1
      (fun r c hc => by
        have hne : c ≠ 4 := by omega
        dsimp only [m01, m23]; rw [ite_f hne, ite_f hne]; exact ⟨rfl, rfl⟩)
      (fun r hr => by dsimp only [m01, m23]; rw [ite_t rfl, ite_t rfl, h r hr]; grind)
  rw [hall, h01, h23, hd0, hd1, hd2, hd3]
  grind

/-- Universal (3,2) Sylvester common-root vanishing for ALL degree-(3,2) polynomials over Int. -/
theorem res32_common_root_zero (a b c d e f g r : Int)
    (hf : eval3 a b c d r = 0) (hg : eval2 e f g r = 0) :
    res32 a b c d e f g = 0 := by
  simp only [eval3, eval2] at hf hg
  apply det5Mat_col4_linear_dep _ (-(r ^ 4)) (-(r ^ 3)) (-(r ^ 2)) (-r)
  intro row hrow
  match row with
  | 0 => grind
  | 1 => grind
  | 2 => grind
  | 3 => grind
  | 4 => grind
  | n + 5 => omega

theorem weierstrass_cusp_singular : cubicDisc 0 0 = 0 := by decide

theorem weierstrass_node_singular : cubicDisc (-3) 2 = 0 := by decide

/-! ## Section 2: Universal Projective Geometry (`P2` over `Int`): Pappus, Desargues & Pascal -/

structure P2 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def cross (A B : P2) : P2 :=
  ⟨A.y * B.z - A.z * B.y,
   A.z * B.x - A.x * B.z,
   A.x * B.y - A.y * B.x⟩

def dot (A B : P2) : Int :=
  A.x * B.x + A.y * B.y + A.z * B.z

def det3 (A B C : P2) : Int :=
  dot A (cross B C)

def smul (k : Int) (A : P2) : P2 :=
  ⟨k * A.x, k * A.y, k * A.z⟩

def vadd (A B : P2) : P2 :=
  ⟨A.x + B.x, A.y + B.y, A.z + B.z⟩

def vsub (A B : P2) : P2 :=
  ⟨A.x - B.x, A.y - B.y, A.z - B.z⟩

def lincomb (u : Int) (A : P2) (v : Int) (B : P2) : P2 :=
  vadd (smul u A) (smul v B)

def collinear (A B C : P2) : Prop := det3 A B C = 0

def onUnitCircle (P : P2) : Prop := P.x ^ 2 + P.y ^ 2 = P.z ^ 2

theorem cross_anticomm (A B : P2) : cross A B = smul (-1) (cross B A) := by
  cases A; cases B; simp only [cross, smul]; congr 1 <;> grind

theorem cross_self (A : P2) : cross A A = ⟨0, 0, 0⟩ := by
  cases A; simp only [cross]; congr 1 <;> grind

theorem dot_cross_left (A B : P2) : dot A (cross A B) = 0 := by
  cases A; cases B; simp only [dot, cross]; grind

theorem dot_cross_right (A B : P2) : dot B (cross A B) = 0 := by
  cases A; cases B; simp only [dot, cross]; grind

theorem det3_cyclic (A B C : P2) : det3 A B C = det3 B C A := by
  cases A; cases B; cases C; simp only [det3, dot, cross]; grind

theorem det3_swap12 (A B C : P2) : det3 A B C = -det3 B A C := by
  cases A; cases B; cases C; simp only [det3, dot, cross]; grind

theorem det3_smul_left (k : Int) (A B C : P2) :
    det3 (smul k A) B C = k * det3 A B C := by
  cases A; cases B; cases C; simp only [det3, dot, cross, smul]; grind

theorem det3_smul_mid (k : Int) (A B C : P2) :
    det3 A (smul k B) C = k * det3 A B C := by
  cases A; cases B; cases C; simp only [det3, dot, cross, smul]; grind

theorem det3_smul_right (k : Int) (A B C : P2) :
    det3 A B (smul k C) = k * det3 A B C := by
  cases A; cases B; cases C; simp only [det3, dot, cross, smul]; grind

theorem cross_smul_left (k : Int) (A B : P2) :
    cross (smul k A) B = smul k (cross A B) := by
  cases A; cases B; simp only [cross, smul]; congr 1 <;> grind

theorem cross_smul_right (k : Int) (A B : P2) :
    cross A (smul k B) = smul k (cross A B) := by
  cases A; cases B; simp only [cross, smul]; congr 1 <;> grind

theorem det3_lincomb_collinear (u v : Int) (A B : P2) :
    collinear A B (lincomb u A v B) := by
  cases A; cases B; simp only [collinear, det3, dot, cross, lincomb, vadd, smul]; grind

/-- Fundamental projective vector identity: `(A x B) x (C x D) = det(A,B,D)*C - det(A,B,C)*D`. -/
theorem lagrange_triple_cross (A B C D : P2) :
    cross (cross A B) (cross C D) = vsub (smul (det3 A B D) C) (smul (det3 A B C) D) := by
  cases A; cases B; cases C; cases D
  simp only [cross, vsub, smul, det3, dot]
  congr 1 <;> grind

/-- Exact 4-vector span determinant identity in Z^3 (eliminates P0,P1,Q0,Q1 into 4 scalar minors). -/
theorem det3_four_vec_span (P0 P1 Q0 Q1 : P2)
    (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Int) :
    det3 (vadd (lincomb a1 P0 b1 P1) (lincomb c1 Q0 d1 Q1))
         (vadd (lincomb a2 P0 b2 P1) (lincomb c2 Q0 d2 Q1))
         (vadd (lincomb a3 P0 b3 P1) (lincomb c3 Q0 d3 Q1)) =
      det3Mat b1 c1 d1 b2 c2 d2 b3 c3 d3 * det3 P1 Q0 Q1 +
      det3Mat a1 c1 d1 a2 c2 d2 a3 c3 d3 * det3 P0 Q0 Q1 +
      det3Mat a1 b1 d1 a2 b2 d2 a3 b3 d3 * det3 P0 P1 Q1 +
      det3Mat a1 b1 c1 a2 b2 c2 a3 b3 c3 * det3 P0 P1 Q0 := by
  cases P0; cases P1; cases Q0; cases Q1
  simp only [det3, dot, cross, vadd, lincomb, smul, det3Mat, det2]
  grind

private theorem det3_pappus_four_terms (A2 A3 B1 B2 : P2) (l12 m12 l13 m13 l23 m23 : Int) :
    det3 (lincomb l12 A2 m12 B1) (lincomb l13 A3 m13 B1) (lincomb l23 A3 m23 B2) =
      l12 * l13 * m23 * det3 A2 A3 B2 +
      l12 * m13 * l23 * det3 A2 B1 A3 +
      l12 * m13 * m23 * det3 A2 B1 B2 +
      m12 * l13 * m23 * det3 B1 A3 B2 := by
  cases A2; cases A3; cases B1; cases B2
  simp only [det3, dot, cross, lincomb, vadd, smul]
  grind

private theorem pappus_cross_eq_lincomb (P0 P1 Q0 Q1 : P2)
    (ui vi uj vj ri si rj sj : Int) :
    let Ai := lincomb ui P0 vi P1
    let Aj := lincomb uj P0 vj P1
    let Bi := lincomb ri Q0 si Q1
    let Bj := lincomb rj Q0 sj Q1
    let α0 := det3 P0 Q0 Q1
    let α1 := det3 P1 Q0 Q1
    let β0 := det3 P0 P1 Q0
    let β1 := det3 P0 P1 Q1
    let lam := (rj * si - sj * ri) * (ui * α0 + vi * α1)
    let mu  := (ui * vj - vi * uj) * (rj * β0 + sj * β1)
    cross (cross Ai Bj) (cross Aj Bi) = lincomb lam Aj mu Bi := by
  intro Ai Aj Bi Bj α0 α1 β0 β1 lam mu
  rw [lagrange_triple_cross]
  have hd1 : det3 Ai Bj Bi = lam := by
    cases P0; cases P1; cases Q0; cases Q1
    simp only [Ai, Bi, Bj, lam, α0, α1, det3, dot, cross, lincomb, vadd, smul]
    grind
  have hd2 : det3 Ai Bj Aj = -mu := by
    cases P0; cases P1; cases Q0; cases Q1
    simp only [Ai, Aj, Bj, mu, β0, β1, det3, dot, cross, lincomb, vadd, smul]
    grind
  rw [hd1, hd2]
  cases Aj; cases Bi
  simp only [vsub, lincomb, vadd, smul]
  congr 1 <;> grind

/-- **UNIVERSAL PROJECTIVE PAPPUS'S HEXAGON THEOREM (c. 340 AD)**:
    For ANY two lines `span(P0, P1)` and `span(Q0, Q1)` in `P^2` over `Int` and ANY
    arbitrary projective coordinates `(u_i, v_i)`, `(r_i, s_i)` on those lines,
    the three cross-intersections `(A1 x B2) x (A2 x B1)`, `(A1 x B3) x (A3 x B1)`,
    `(A2 x B3) x (A3 x B2)` are ALWAYS collinear (`det3 = 0`). -/
theorem pappus_hexagon_universal (P0 P1 Q0 Q1 : P2)
    (u1 v1 u2 v2 u3 v3 r1 s1 r2 s2 r3 s3 : Int) :
    let A1 := lincomb u1 P0 v1 P1
    let A2 := lincomb u2 P0 v2 P1
    let A3 := lincomb u3 P0 v3 P1
    let B1 := lincomb r1 Q0 s1 Q1
    let B2 := lincomb r2 Q0 s2 Q1
    let B3 := lincomb r3 Q0 s3 Q1
    let X := cross (cross A1 B2) (cross A2 B1)
    let Y := cross (cross A1 B3) (cross A3 B1)
    let Z := cross (cross A2 B3) (cross A3 B2)
    collinear X Y Z := by
  intro A1 A2 A3 B1 B2 B3 X Y Z
  simp only [collinear, X, Y, Z, A1, A2, A3, B1, B2, B3]
  rw [pappus_cross_eq_lincomb P0 P1 Q0 Q1 u1 v1 u2 v2 r1 s1 r2 s2]
  rw [pappus_cross_eq_lincomb P0 P1 Q0 Q1 u1 v1 u3 v3 r1 s1 r3 s3]
  rw [pappus_cross_eq_lincomb P0 P1 Q0 Q1 u2 v2 u3 v3 r2 s2 r3 s3]
  rw [det3_pappus_four_terms]
  have hdA2A3B2 : det3 (lincomb u2 P0 v2 P1) (lincomb u3 P0 v3 P1) (lincomb r2 Q0 s2 Q1) =
      (u2 * v3 - v2 * u3) * (r2 * det3 P0 P1 Q0 + s2 * det3 P0 P1 Q1) := by
    cases P0; cases P1; cases Q0; cases Q1
    simp only [det3, dot, cross, lincomb, vadd, smul]; grind
  have hdA2B1A3 : det3 (lincomb u2 P0 v2 P1) (lincomb r1 Q0 s1 Q1) (lincomb u3 P0 v3 P1) =
      -(u2 * v3 - v2 * u3) * (r1 * det3 P0 P1 Q0 + s1 * det3 P0 P1 Q1) := by
    cases P0; cases P1; cases Q0; cases Q1
    simp only [det3, dot, cross, lincomb, vadd, smul]; grind
  have hdA2B1B2 : det3 (lincomb u2 P0 v2 P1) (lincomb r1 Q0 s1 Q1) (lincomb r2 Q0 s2 Q1) =
      (r1 * s2 - s1 * r2) * (u2 * det3 P0 Q0 Q1 + v2 * det3 P1 Q0 Q1) := by
    cases P0; cases P1; cases Q0; cases Q1
    simp only [det3, dot, cross, lincomb, vadd, smul]; grind
  have hdB1A3B2 : det3 (lincomb r1 Q0 s1 Q1) (lincomb u3 P0 v3 P1) (lincomb r2 Q0 s2 Q1) =
      -(r1 * s2 - s1 * r2) * (u3 * det3 P0 Q0 Q1 + v3 * det3 P1 Q0 Q1) := by
    cases P0; cases P1; cases Q0; cases Q1
    simp only [det3, dot, cross, lincomb, vadd, smul]; grind
  rw [hdA2A3B2, hdA2B1A3, hdA2B1B2, hdB1A3B2]
  generalize det3 P0 Q0 Q1 = α0
  generalize det3 P1 Q0 Q1 = α1
  generalize det3 P0 P1 Q0 = β0
  generalize det3 P0 P1 Q1 = β1
  -- Plucker 3-term identities on line A and line B:
  have hPlA : (u2 * v3 - v2 * u3) * (u1 * α0 + v1 * α1) +
              (u1 * v2 - v1 * u2) * (u3 * α0 + v3 * α1) =
              (u1 * v3 - v1 * u3) * (u2 * α0 + v2 * α1) := by grind
  have hPlB : (r3 * s2 - s3 * r2) * (r1 * β0 + s1 * β1) +
              (r2 * s1 - s2 * r1) * (r3 * β0 + s3 * β1) =
              (r3 * s1 - s3 * r1) * (r2 * β0 + s2 * β1) := by grind
  -- Factor out common scalar (u1*α0+v1*α1)*(u2*v3-v2*u3)*(r2*s1-s2*r1)*(r3*β0+s3*β1):
  have hfac :
      ((r2 * s1 - s2 * r1) * (u1 * α0 + v1 * α1)) *
        ((r3 * s1 - s3 * r1) * (u1 * α0 + v1 * α1)) *
        ((u2 * v3 - v2 * u3) * (r3 * β0 + s3 * β1)) *
        ((u2 * v3 - v2 * u3) * (r2 * β0 + s2 * β1)) +
      ((r2 * s1 - s2 * r1) * (u1 * α0 + v1 * α1)) *
        ((u1 * v3 - v1 * u3) * (r3 * β0 + s3 * β1)) *
        ((r3 * s2 - s3 * r2) * (u2 * α0 + v2 * α1)) *
        (-(u2 * v3 - v2 * u3) * (r1 * β0 + s1 * β1)) +
      ((r2 * s1 - s2 * r1) * (u1 * α0 + v1 * α1)) *
        ((u1 * v3 - v1 * u3) * (r3 * β0 + s3 * β1)) *
        ((u2 * v3 - v2 * u3) * (r3 * β0 + s3 * β1)) *
        ((r1 * s2 - s1 * r2) * (u2 * α0 + v2 * α1)) +
      ((u1 * v2 - v1 * u2) * (r2 * β0 + s2 * β1)) *
        ((r3 * s1 - s3 * r1) * (u1 * α0 + v1 * α1)) *
        ((u2 * v3 - v2 * u3) * (r3 * β0 + s3 * β1)) *
        (-(r1 * s2 - s1 * r2) * (u3 * α0 + v3 * α1)) =
      (r2 * s1 - s2 * r1) * (u1 * α0 + v1 * α1) * (u2 * v3 - v2 * u3) * (r3 * β0 + s3 * β1) *
      (((r3 * s1 - s3 * r1) * (r2 * β0 + s2 * β1)) *
         ((u2 * v3 - v2 * u3) * (u1 * α0 + v1 * α1) +
          (u1 * v2 - v1 * u2) * (u3 * α0 + v3 * α1)) -
       ((u1 * v3 - v1 * u3) * (u2 * α0 + v2 * α1)) *
         ((r3 * s2 - s3 * r2) * (r1 * β0 + s1 * β1) +
          (r2 * s1 - s2 * r1) * (r3 * β0 + s3 * β1))) := by
    have hneg : r1 * s2 - s1 * r2 = -(r2 * s1 - s2 * r1) := by grind
    rw [hneg]
    generalize (r2 * s1 - s2 * r1) = dB21
    generalize (r3 * s1 - s3 * r1) = dB31
    generalize (r3 * s2 - s3 * r2) = dB32
    generalize (u1 * v2 - v1 * u2) = dA12
    generalize (u1 * v3 - v1 * u3) = dA13
    generalize (u2 * v3 - v2 * u3) = dA23
    generalize (u1 * α0 + v1 * α1) = a1
    generalize (u2 * α0 + v2 * α1) = a2
    generalize (u3 * α0 + v3 * α1) = a3
    generalize (r1 * β0 + s1 * β1) = b1
    generalize (r2 * β0 + s2 * β1) = b2
    generalize (r3 * β0 + s3 * β1) = b3
    grind
  rw [hfac, hPlA, hPlB]
  grind

/-- Exact decomposition of a Desargues side-intersection along a perspective pair. -/
private theorem desargues_side_decomp (O D1 D2 : P2)
    (a1 b1 g1 d1 a2 b2 g2 d2 : Int) :
    let A1 := lincomb a1 O b1 D1
    let A2 := lincomb a2 O b2 D2
    let B1 := lincomb g1 O d1 D1
    let B2 := lincomb g2 O d2 D2
    let c1 := a1 * d1 - b1 * g1
    let c2 := a2 * d2 - b2 * g2
    cross (cross A1 A2) (cross B1 B2) =
      smul (det3 O D1 D2) (vsub (smul (b2 * c1) B2) (smul (b1 * c2) B1)) := by
  intro A1 A2 B1 B2 c1 c2
  rw [lagrange_triple_cross]
  have hd1 : det3 A1 A2 B2 = -(b1 * c2) * det3 O D1 D2 := by
    cases O; cases D1; cases D2
    simp only [A1, A2, B2, c2, det3, dot, cross, lincomb, vadd, smul]
    grind
  have hd2 : det3 A1 A2 B1 = -(b2 * c1) * det3 O D1 D2 := by
    cases O; cases D1; cases D2
    simp only [A1, A2, B1, c1, det3, dot, cross, lincomb, vadd, smul]
    grind
  rw [hd1, hd2]
  cases O; cases D1; cases D2
  simp only [B1, B2, vsub, vadd, lincomb, smul]
  congr 1 <;> grind

private theorem det3_cyclic_diff_zero (B1 B2 B3 : P2) (p1 p2 p3 q1 q2 q3 : Int) :
    det3 (vsub (smul (p2 * q1) B2) (smul (p1 * q2) B1))
         (vsub (smul (p3 * q2) B3) (smul (p2 * q3) B2))
         (vsub (smul (p1 * q3) B1) (smul (p3 * q1) B3)) = 0 := by
  cases B1; cases B2; cases B3
  simp only [det3, dot, cross, vsub, smul]
  grind

theorem desargues_perspective_ray_collinear (O D : P2) (a b g d : Int) :
    collinear O (lincomb a O b D) (lincomb g O d D) := by
  cases O; cases D; simp only [collinear, det3, dot, cross, lincomb, vadd, smul]; grind

/-- **UNIVERSAL PROJECTIVE DESARGUES'S THEOREM (1648)**:
    For ANY center `O`, ANY three rays `D1, D2, D3`, and ANY two triangles
    `A_i = a_i O + b_i D_i`, `B_i = g_i O + d_i D_i` perspective from `O`,
    the three intersections of corresponding sides are ALWAYS collinear (`det3 = 0`). -/
theorem desargues_perspective_universal (O D1 D2 D3 : P2)
    (a1 b1 g1 d1 a2 b2 g2 d2 a3 b3 g3 d3 : Int) :
    let A1 := lincomb a1 O b1 D1
    let A2 := lincomb a2 O b2 D2
    let A3 := lincomb a3 O b3 D3
    let B1 := lincomb g1 O d1 D1
    let B2 := lincomb g2 O d2 D2
    let B3 := lincomb g3 O d3 D3
    let P := cross (cross A1 A2) (cross B1 B2)
    let Q := cross (cross A2 A3) (cross B2 B3)
    let R := cross (cross A3 A1) (cross B3 B1)
    collinear P Q R := by
  intro A1 A2 A3 B1 B2 B3 P Q R
  simp only [collinear, P, Q, R, A1, A2, A3, B1, B2, B3]
  rw [desargues_side_decomp O D1 D2 a1 b1 g1 d1 a2 b2 g2 d2]
  rw [desargues_side_decomp O D2 D3 a2 b2 g2 d2 a3 b3 g3 d3]
  rw [desargues_side_decomp O D3 D1 a3 b3 g3 d3 a1 b1 g1 d1]
  rw [det3_smul_left, det3_smul_mid, det3_smul_right]
  rw [det3_cyclic_diff_zero]
  grind

/-- Stereographic rational parameterization of the unit circle `x^2 + y^2 = z^2`. -/
def conicPt (t : Int) : P2 := ⟨1 - t ^ 2, 2 * t, 1 + t ^ 2⟩

def conicLine (a b : Int) : P2 := ⟨1 - a * b, a + b, -(1 + a * b)⟩

/-- Homogeneous rational parameterization covering ALL rational points on `x^2 + y^2 = z^2`. -/
def conicHom (u v : Int) : P2 := ⟨v ^ 2 - u ^ 2, 2 * u * v, v ^ 2 + u ^ 2⟩

def conicLineHom (u1 v1 u2 v2 : Int) : P2 :=
  ⟨v1 * v2 - u1 * u2, u1 * v2 + u2 * v1, -(v1 * v2 + u1 * u2)⟩

theorem conic_stereographic_on_circle (t : Int) : onUnitCircle (conicPt t) := by
  simp only [onUnitCircle, conicPt]; grind

theorem conic_hom_on_circle (u v : Int) : onUnitCircle (conicHom u v) := by
  simp only [onUnitCircle, conicHom]; grind

theorem conic_cross_factor (a b : Int) :
    cross (conicPt a) (conicPt b) = smul (2 * (a - b)) (conicLine a b) := by
  simp only [cross, conicPt, smul, conicLine]
  congr 1 <;> grind

theorem conic_hom_cross_factor (u1 v1 u2 v2 : Int) :
    cross (conicHom u1 v1) (conicHom u2 v2) =
    smul (2 * (u1 * v2 - u2 * v1)) (conicLineHom u1 v1 u2 v2) := by
  simp only [cross, conicHom, smul, conicLineHom]
  congr 1 <;> grind

private theorem pascal_lines_det_zero (t1 t2 t3 t4 t5 t6 : Int) :
    det3 (cross (conicLine t1 t2) (conicLine t4 t5))
         (cross (conicLine t2 t3) (conicLine t5 t6))
         (cross (conicLine t3 t4) (conicLine t6 t1)) = 0 := by
  simp only [det3, dot, cross, conicLine]
  grind

/-- **UNIVERSAL PROJECTIVE PASCAL'S MYSTIC HEXAGRAM THEOREM (1640)** (Stereographic):
    For ALL six arbitrary rational parameters `t1, t2, t3, t4, t5, t6 : Int`, the inscribed
    hexagon `C(t1)...C(t6)` on `x^2 + y^2 = z^2` has collinear opposite-side intersections! -/
theorem pascal_mystic_hexagram_universal (t1 t2 t3 t4 t5 t6 : Int) :
    let V1 := conicPt t1
    let V2 := conicPt t2
    let V3 := conicPt t3
    let V4 := conicPt t4
    let V5 := conicPt t5
    let V6 := conicPt t6
    let P := cross (cross V1 V2) (cross V4 V5)
    let Q := cross (cross V2 V3) (cross V5 V6)
    let R := cross (cross V3 V4) (cross V6 V1)
    collinear P Q R := by
  intro V1 V2 V3 V4 V5 V6 P Q R
  simp only [collinear, P, Q, R, V1, V2, V3, V4, V5, V6]
  rw [conic_cross_factor t1 t2, conic_cross_factor t4 t5]
  rw [conic_cross_factor t2 t3, conic_cross_factor t5 t6]
  rw [conic_cross_factor t3 t4, conic_cross_factor t6 t1]
  rw [cross_smul_left, cross_smul_right, cross_smul_left, cross_smul_right,
      cross_smul_left, cross_smul_right]
  rw [det3_smul_left, det3_smul_left, det3_smul_mid, det3_smul_mid,
      det3_smul_right, det3_smul_right]
  rw [pascal_lines_det_zero]
  grind

private theorem veronese_det_shared (ua va ub vb uc vc ud vd ue ve : Int) :
    det3 ⟨ua * ub, va * ub + vb * ua, va * vb⟩
         ⟨uc * ud, vc * ud + vd * uc, vc * vd⟩
         ⟨ud * ue, vd * ue + ve * ud, vd * ve⟩ =
    (ve * uc - vc * ue) * (va * ud - vd * ua) * (vb * ud - vd * ub) := by
  simp only [det3, dot, cross]; grind

private theorem pascal_hom_lines_det_zero (u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 : Int) :
    det3 (cross (conicLineHom u1 v1 u2 v2) (conicLineHom u4 v4 u5 v5))
         (cross (conicLineHom u2 v2 u3 v3) (conicLineHom u5 v5 u6 v6))
         (cross (conicLineHom u3 v3 u4 v4) (conicLineHom u6 v6 u1 v1)) = 0 := by
  have hM : ∀ A B C : P2,
      -2 * det3 A B C =
      det3 ⟨A.x - A.z, A.y, -(A.x + A.z)⟩
           ⟨B.x - B.z, B.y, -(B.x + B.z)⟩
           ⟨C.x - C.z, C.y, -(C.x + C.z)⟩ := by
    intro A B C; cases A; cases B; cases C; simp only [det3, dot, cross]; grind
  have heq : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : Int,
      let L1 := conicLineHom a1 b1 a2 b2
      let L2 := conicLineHom c1 d1 c2 d2
      let C := cross L1 L2
      (⟨C.x - C.z, C.y, -(C.x + C.z)⟩ : P2) =
      smul (-2) (cross ⟨b1 * b2, a1 * b2 + a2 * b1, a1 * a2⟩
                       ⟨d1 * d2, c1 * d2 + c2 * d1, c1 * c2⟩) := by
    intro a1 b1 a2 b2 c1 d1 c2 d2
    simp only [cross, conicLineHom, smul]
    congr 1 <;> grind
  have hdet_cross : ∀ Q1 Q2 Q3 Q4 Q5 Q6 : P2,
      det3 (cross Q1 Q4) (cross Q2 Q5) (cross Q3 Q6) =
      det3 Q1 Q4 Q5 * det3 Q2 Q3 Q6 - det3 Q1 Q4 Q2 * det3 Q5 Q3 Q6 := by
    intro Q1 Q2 Q3 Q4 Q5 Q6
    cases Q1; cases Q2; cases Q3; cases Q4; cases Q5; cases Q6
    simp only [det3, dot, cross]; grind
  have h0 : det3
      (cross ⟨v1 * v2, u1 * v2 + u2 * v1, u1 * u2⟩ ⟨v4 * v5, u4 * v5 + u5 * v4, u4 * u5⟩)
      (cross ⟨v2 * v3, u2 * v3 + u3 * v2, u2 * u3⟩ ⟨v5 * v6, u5 * v6 + u6 * v5, u5 * u6⟩)
      (cross ⟨v3 * v4, u3 * v4 + u4 * v3, u3 * u4⟩ ⟨v6 * v1, u6 * v1 + u1 * v6, u6 * u1⟩) = 0 := by
    rw [hdet_cross]
    have h1 := veronese_det_shared v1 u1 v2 u2 v4 u4 v5 u5 v6 u6
    have h2 : det3 ⟨v2 * v3, u2 * v3 + u3 * v2, u2 * u3⟩
                   ⟨v3 * v4, u3 * v4 + u4 * v3, u3 * u4⟩
                   ⟨v6 * v1, u6 * v1 + u1 * v6, u6 * u1⟩ =
              (u4 * v2 - u2 * v4) * (u6 * v3 - u3 * v6) * (u1 * v3 - u3 * v1) := by
      rw [det3_cyclic, det3_cyclic]
      exact veronese_det_shared v6 u6 v1 u1 v2 u2 v3 u3 v4 u4
    have h3 : det3 ⟨v1 * v2, u1 * v2 + u2 * v1, u1 * u2⟩
                   ⟨v4 * v5, u4 * v5 + u5 * v4, u4 * u5⟩
                   ⟨v2 * v3, u2 * v3 + u3 * v2, u2 * u3⟩ =
              -((u3 * v1 - u1 * v3) * (u4 * v2 - u2 * v4) * (u5 * v2 - u2 * v5)) := by
      rw [det3_swap12]
      have := veronese_det_shared v4 u4 v5 u5 v1 u1 v2 u2 v3 u3
      rw [this]
    have h4 : det3 ⟨v5 * v6, u5 * v6 + u6 * v5, u5 * u6⟩
                   ⟨v3 * v4, u3 * v4 + u4 * v3, u3 * u4⟩
                   ⟨v6 * v1, u6 * v1 + u1 * v6, u6 * u1⟩ =
              -((u1 * v5 - u5 * v1) * (u3 * v6 - u6 * v3) * (u4 * v6 - u6 * v4)) := by
      rw [det3_swap12]
      have := veronese_det_shared v3 u3 v4 u4 v5 u5 v6 u6 v1 u1
      rw [this]
    rw [h1, h2, h3, h4]
    have s1 : u4 * v6 - u6 * v4 = -(u6 * v4 - u4 * v6) := by grind
    have s2 : u1 * v5 - u5 * v1 = -(u5 * v1 - u1 * v5) := by grind
    have s3 : u5 * v2 - u2 * v5 = -(u2 * v5 - u5 * v2) := by grind
    have s4 : u3 * v6 - u6 * v3 = -(u6 * v3 - u3 * v6) := by grind
    have s5 : u3 * v1 - u1 * v3 = -(u1 * v3 - u3 * v1) := by grind
    rw [s1, s2, s3, s4, s5]
    generalize (u6 * v4 - u4 * v6) = d64
    generalize (u5 * v1 - u1 * v5) = d51
    generalize (u2 * v5 - u5 * v2) = d25
    generalize (u4 * v2 - u2 * v4) = d42
    generalize (u6 * v3 - u3 * v6) = d63
    generalize (u1 * v3 - u3 * v1) = d13
    grind
  have hm := hM (cross (conicLineHom u1 v1 u2 v2) (conicLineHom u4 v4 u5 v5))
                (cross (conicLineHom u2 v2 u3 v3) (conicLineHom u5 v5 u6 v6))
                (cross (conicLineHom u3 v3 u4 v4) (conicLineHom u6 v6 u1 v1))
  rw [heq u1 v1 u2 v2 u4 v4 u5 v5,
      heq u2 v2 u3 v3 u5 v5 u6 v6,
      heq u3 v3 u4 v4 u6 v6 u1 v1,
      det3_smul_left, det3_smul_mid, det3_smul_right, h0] at hm
  omega

/-- **UNIVERSAL HOMOGENEOUS PROJECTIVE PASCAL'S MYSTIC HEXAGRAM THEOREM (1640)**:
    Covers EVERY rational point on `x^2 + y^2 = z^2` (including `(-1, 0, 1)` at `v = 0`). -/
theorem pascal_mystic_hexagram_homogeneous (u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 u6 v6 : Int) :
    let V1 := conicHom u1 v1
    let V2 := conicHom u2 v2
    let V3 := conicHom u3 v3
    let V4 := conicHom u4 v4
    let V5 := conicHom u5 v5
    let V6 := conicHom u6 v6
    let P := cross (cross V1 V2) (cross V4 V5)
    let Q := cross (cross V2 V3) (cross V5 V6)
    let R := cross (cross V3 V4) (cross V6 V1)
    collinear P Q R := by
  intro V1 V2 V3 V4 V5 V6 P Q R
  simp only [collinear, P, Q, R, V1, V2, V3, V4, V5, V6]
  rw [conic_hom_cross_factor u1 v1 u2 v2, conic_hom_cross_factor u4 v4 u5 v5]
  rw [conic_hom_cross_factor u2 v2 u3 v3, conic_hom_cross_factor u5 v5 u6 v6]
  rw [conic_hom_cross_factor u3 v3 u4 v4, conic_hom_cross_factor u6 v6 u1 v1]
  rw [cross_smul_left, cross_smul_right, cross_smul_left, cross_smul_right,
      cross_smul_left, cross_smul_right]
  rw [det3_smul_left, det3_smul_left, det3_smul_mid, det3_smul_mid,
      det3_smul_right, det3_smul_right]
  rw [pascal_hom_lines_det_zero]
  grind

/-! ## Section 3: Zero-Mathlib Elementary Number Theory over `F_p` -/

/-- Primality predicate (standalone zero-Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Bezout's identity for `Nat.gcd` over `Int` (standalone zero-Mathlib). -/
theorem nat_gcd_bezout : ∀ a b : Nat, ∃ u v : Int, (Nat.gcd a b : Int) = u * a + v * b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, 1, ?_⟩
      simp only [Nat.gcd_zero_left]
      omega
    · have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      obtain ⟨u, v, huv⟩ := ih (b % a) hlt a
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hdiv : (b % a : Int) = (b : Int) - (b / a : Int) * (a : Int) := by
        have h : a * (b / a) + b % a = b := Nat.div_add_mod b a
        have hcast : ((a * (b / a) + b % a : Nat) : Int) = (b : Int) := congrArg Nat.cast h
        rw [Int.natCast_add, Int.natCast_mul] at hcast
        grind
      refine ⟨v - u * (b / a : Int), u, ?_⟩
      rw [hgcd, huv]
      have hsub : ((b % a : Nat) : Int) = (b : Int) - (b / a : Int) * (a : Int) := hdiv
      rw [hsub]
      grind

/-- Euclid's Lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg_dvd_p with h1 | h2
  · right
    obtain ⟨u, v, huv⟩ := nat_gcd_bezout p a
    rw [h1] at huv
    obtain ⟨k, hk⟩ := hdvd
    have hb : (b : Int) = (p : Int) * (u * (b : Int) + v * (k : Int)) := by
      have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        have h0 : ((a * b : Nat) : Int) = ((p * k : Nat) : Int) := congrArg Nat.cast hk
        rw [Int.natCast_mul, Int.natCast_mul] at h0
        exact h0
      have h1' : (b : Int) = (u * (p : Int) + v * (a : Int)) * (b : Int) := by
        have : (1 : Int) = u * (p : Int) + v * (a : Int) := huv
        grind
      grind
    have hmod : (b : Int) % (p : Int) = 0 := by
      rw [hb, Int.mul_emod_right]
    have hnat : b % p = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hnat
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem prime_coprime_dvd_of_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (hna : ¬ (p ∣ a)) (hdvd : p ∣ a * b) : p ∣ b := by
  rcases prime_dvd_mul hp hdvd with ha | hb
  · exact absurd ha hna
  · exact hb

/-- Pascal's binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → binom m r = 0 := by
      intro m
      induction m with
      | zero =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' => rfl
      | succ m' ihm =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' =>
          simp only [binom]
          rw [ihm r' (by omega), ihm (r' + 1) (by omega)]
    simp only [binom]
    rw [ih, hgt k (k + 1) (by omega)]

theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem absorption_binom (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [binom, Nat.add_zero, Nat.mul_zero]
  | succ n' ih =>
    cases k with
    | zero =>
      simp only [binom]
      have h1 := ih 0
      simp only [binom, Nat.mul_one] at h1
      omega
    | succ k' =>
      have hL := ih k'
      have hR := ih (k' + 1)
      have hrec : binom (n' + 1 + 1) (k' + 1 + 1) =
          binom (n' + 1) (k' + 1) + binom (n' + 1) (k' + 1 + 1) := rfl
      rw [hrec, Nat.mul_add]
      have hstep : (k' + 1 + 1) * binom (n' + 1) (k' + 1) =
          (k' + 1) * binom (n' + 1) (k' + 1) + binom (n' + 1) (k' + 1) := by
        rw [Nat.add_mul (k' + 1) 1, Nat.one_mul]
      rw [hstep, hL, hR]
      have hsum : (n' + 1) * binom n' k' + binom (n' + 1) (k' + 1) + (n' + 1) * binom n' (k' + 1) =
          (n' + 1) * (binom n' k' + binom n' (k' + 1)) + binom (n' + 1) (k' + 1) := by
        rw [Nat.mul_add]; omega
      rw [hsum]
      have hrec2 : binom (n' + 1) (k' + 1) = binom n' k' + binom n' (k' + 1) := rfl
      rw [← hrec2, Nat.add_mul (n' + 1) 1, Nat.one_mul]

/-- Every interior binomial coefficient `C(p, k)` (`1 ≤ k < p`) is divisible by prime `p`. -/
theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have habs := absorption_binom p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) :=
        ⟨binom p' k', habs⟩
      have hnk : ¬ ((p' + 1) ∣ (k' + 1)) := by
        intro ⟨m, hm⟩
        cases m with
        | zero => simp only [Nat.mul_zero] at hm; omega
        | succ m' =>
          have : (p' + 1) * (m' + 1) ≥ p' + 1 := Nat.le_mul_of_pos_right _ (by omega)
          omega
      exact prime_coprime_dvd_of_dvd_mul hp hnk hdvd

private theorem sumRange_shift_zero (n : Nat) (F : Nat → Nat) :
    sumRange (n + 1) (fun k => if k = 0 then 0 else F (k - 1)) = sumRange n F := by
  induction n with
  | zero => simp only [sumRange]; rfl
  | succ r ihr =>
    have hL : sumRange (r + 1 + 1) (fun k => if k = 0 then 0 else F (k - 1)) =
        sumRange (r + 1) (fun k => if k = 0 then 0 else F (k - 1)) +
        (if r + 1 = 0 then 0 else F (r + 1 - 1)) := rfl
    have hR : sumRange (r + 1) F = sumRange r F + F r := rfl
    rw [hL, hR, ihr, ite_f (by omega)]
    rfl

/-- Binomial expansion `(a + 1)^n = ∑_{k=0}^{n} C(n, k) a^k`. -/
theorem binomial_pow_succ (a n : Nat) :
    (a + 1) ^ n = sumRange (n + 1) (fun k => binom n k * a ^ k) := by
  induction n with
  | zero =>
    simp only [sumRange, binom, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hshift : sumRange (m + 1) (fun k => binom m k * a ^ k) * a =
        sumRange (m + 2) (fun k => if k = 0 then 0 else binom m (k - 1) * a ^ k) := by
      have h0 : sumRange (m + 2) (fun k => if k = 0 then 0 else binom m (k - 1) * a ^ k) =
          sumRange (m + 1) (fun k => binom m k * a ^ (k + 1)) := by
        have hs := sumRange_shift_zero (m + 1) (fun k => binom m k * a ^ (k + 1))
        rw [← hs]
        apply sumRange_congr
        intro k _
        cases k with
        | zero => rfl
        | succ k' =>
          rw [ite_f (by omega), ite_f (by omega)]
          rfl
      rw [h0]
      have hmul : sumRange (m + 1) (fun k => binom m k * a ^ k) * a =
          sumRange (m + 1) (fun k => (binom m k * a ^ k) * a) := by
        clear ih h0
        induction (m + 1) with
        | zero => simp only [sumRange, Nat.zero_mul]
        | succ r ihr =>
          simp only [sumRange]
          rw [Nat.add_mul, ihr]
      rw [hmul]
      apply sumRange_congr
      intro k _
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hpad : sumRange (m + 1) (fun k => binom m k * a ^ k) =
        sumRange (m + 2) (fun k => binom m k * a ^ k) := by
      rw [sumRange_succ (m + 1), binom_gt_zero m (m + 1) (by omega), Nat.zero_mul, Nat.add_zero]
      exact rfl
    rw [hshift, hpad, ← sumRange_add]
    apply sumRange_congr
    intro k _
    cases k with
    | zero =>
      rw [ite_t rfl]
      simp only [binom, Nat.zero_add]
    | succ k' =>
      rw [ite_f (by omega)]
      simp only [binom, Nat.add_sub_cancel, Nat.add_mul]

/-- Freshman's Dream: `(a + 1)^p ≡ a^p + 1 (mod p)` for every prime `p`. -/
theorem freshman_dream_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  rw [binomial_pow_succ]
  have hp_pos : p ≥ 2 := hp.1
  rw [sumRange_succ p]
  rw [binom_self p, Nat.one_mul]
  have hmid : sumRange p (fun k => binom p k * a ^ k) % p = 1 % p := by
    have hp1 : p = (p - 1) + 1 := by omega
    have hsplit : sumRange p (fun k => binom p k * a ^ k) % p =
        sumRange p (fun k => if k = 0 then 1 else 0) % p := by
      apply sumRange_mod_congr
      intro k hk
      cases k with
      | zero =>
        rw [ite_t rfl]
        simp only [binom, Nat.pow_zero, Nat.mul_one]
      | succ k' =>
        rw [ite_f (by omega)]
        have hd : p ∣ binom p (k' + 1) := prime_dvd_binom hp (by omega) hk
        obtain ⟨q, hq⟩ := hd
        rw [hq, Nat.mul_assoc, Nat.mul_mod_right, Nat.zero_mod]
    rw [hsplit, sumRange_indicator_single p 0 (by omega)]
  rw [Nat.add_mod, hmid, ← Nat.add_mod, Nat.add_comm]

/-- **FERMAT'S LITTLE THEOREM (Zero-Mathlib)**: `a^p ≡ a (mod p)` for every prime `p` and all `a`. -/
theorem fermat_little_pow {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp_pos : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (Nat.pos_of_ne_zero hp_pos)]
  | succ k ih =>
    rw [freshman_dream_mod hp k, Nat.add_mod, ih, ← Nat.add_mod]

private theorem nat_sub_mod_eq_zero {p u v : Nat} (hle : v ≤ u) (h : u % p = v % p) :
    (u - v) % p = 0 := by
  have hu := Nat.div_add_mod u p
  have hv := Nat.div_add_mod v p
  have hq : v / p ≤ u / p := Nat.div_le_div_right hle
  have hdiff : u - v = p * (u / p - v / p) := by rw [Nat.mul_sub]; omega
  rw [hdiff, Nat.mul_mod_right]

private theorem nat_add_mod_zero_eq_sub {p u v : Nat} (hp : p > 0) (h : (u + v) % p = 0) :
    u % p = (p - v % p) % p := by
  have h1 : (u % p + v % p) % p = 0 := by rw [← Nat.add_mod, h]
  have hu : u % p < p := Nat.mod_lt u hp
  have hv : v % p < p := Nat.mod_lt v hp
  by_cases hv0 : v % p = 0
  · rw [hv0, Nat.sub_zero, Nat.mod_self]
    rw [hv0, Nat.add_zero, Nat.mod_eq_of_lt hu] at h1
    exact h1
  · have hlt_sub : p - v % p < p := by omega
    rw [Nat.mod_eq_of_lt hlt_sub]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h1
    cases q with
    | zero => omega
    | succ q' =>
      cases q' with
      | zero => rw [Nat.mul_one] at hq; omega
      | succ q'' =>
        have hge : p * (q'' + 2) ≥ p * 2 := Nat.mul_le_mul_left p (by omega)
        have h1' : q'' + 1 + 1 = q'' + 2 := rfl
        rw [h1'] at hq
        omega

/-- **FERMAT'S LITTLE THEOREM (Unit Form)**: `a^(p-1) ≡ 1 (mod p)` whenever `p ∤ a`. -/
theorem fermat_little_unit {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : p ≥ 2 := hp.1
  have hfp := fermat_little_pow hp a
  have hsplit : a ^ p = a * a ^ (p - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv => lhs; rw [hp1]
    rw [Nat.pow_succ, Nat.mul_comm]
  have ha_pos : a ≥ 1 := by
    cases a with
    | zero => exact absurd (Nat.zero_mod p) ha
    | succ _ => omega
  have hpow_ge : a ^ (p - 1) ≥ 1 := Nat.one_le_pow (p - 1) a ha_pos
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hsub : (a * a ^ (p - 1) - a) % p = 0 := by
      have hge : a * a ^ (p - 1) ≥ a := Nat.le_mul_of_pos_right a (by omega)
      have hm1 : (a * a ^ (p - 1)) % p = a % p := by rw [← hsplit]; exact hfp
      exact nat_sub_mod_eq_zero hge hm1
    have hfac : a * (a ^ (p - 1) - 1) = a * a ^ (p - 1) - a := by
      rw [Nat.mul_sub, Nat.mul_one]
    rw [hfac]
    exact Nat.dvd_of_mod_eq_zero hsub
  have hna : ¬ (p ∣ a) := fun h => ha (Nat.mod_eq_zero_of_dvd h)
  have hdvd2 : p ∣ (a ^ (p - 1) - 1) := prime_coprime_dvd_of_dvd_mul hp hna hdvd
  obtain ⟨q, hq⟩ := hdvd2
  have heq : a ^ (p - 1) = p * q + 1 := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Modular arithmetic power rule: `(a % p)^k % p = a^k % p`. -/
theorem mod_pow_eq (a k p : Nat) : (a % p) ^ k % p = a ^ k % p := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem nat_sub_mul_add_sq (a b : Nat) (h : b ≤ a) :
    (a - b) * (a + b) = a * a - b * b := by
  have hle : b * b ≤ a * a := Nat.mul_le_mul h h
  have hcast : (((a - b) * (a + b) : Nat) : Int) = ((a * a - b * b : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_sub h, Int.natCast_add, Int.natCast_sub hle,
        Int.natCast_mul, Int.natCast_mul]
    grind
  omega

/-- **UNIVERSAL QUADRATIC NON-RESIDUOSITY OF `-1` MOD `p ≡ 3 (mod 4)`**:
    For EVERY prime `p ≡ 3 (mod 4)` and EVERY `y : Nat`, `y^2 + 1` is NOT divisible by `p`. -/
theorem neg_one_not_square_mod_3_mod_4 {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3) (y : Nat) :
    (y * y + 1) % p ≠ 0 := by
  intro h0
  have hp3 : p ≥ 3 := by have := hp.1; omega
  have hy_ne : y % p ≠ 0 := by
    intro hy0
    have hmul0 : (y * y) % p = 0 := by rw [Nat.mul_mod, hy0, Nat.mul_zero, Nat.zero_mod]
    have h1 : (y * y + 1) % p = 1 % p := by rw [Nat.add_mod, hmul0, Nat.zero_add, Nat.mod_mod]
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hflt := fermat_little_unit hp hy_ne
  have hm_eq : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  have hodd_pow : ∀ k : Nat, ((y * y) ^ (2 * k + 1) + 1) % p = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one]
      exact h0
    | succ r ihr =>
      have hsq : (y * y) ^ (2 * (r + 1) + 1) = (y * y) ^ (2 * r + 1) * ((y * y) * (y * y)) := by
        have he : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
        rw [he, Nat.pow_add, Nat.pow_two]
      have h1 : (((y : Int) * y + 1)) % (p : Int) = 0 := by
        have hc : (((y * y + 1 : Nat) : Int)) % (p : Int) = (((y * y + 1) % p : Nat) : Int) :=
          (Int.natCast_emod _ _).symm
        rw [h0] at hc
        rw [Int.natCast_add, Int.natCast_mul] at hc
        exact hc
      have h2 : (((y : Int) * y) ^ (2 * r + 1) + 1) % (p : Int) = 0 := by
        have hc : ((((y * y) ^ (2 * r + 1) + 1 : Nat) : Int)) % (p : Int) =
            ((((y * y) ^ (2 * r + 1) + 1) % p : Nat) : Int) := (Int.natCast_emod _ _).symm
        rw [ihr] at hc
        rw [Int.natCast_add, Int.natCast_pow, Int.natCast_mul] at hc
        exact hc
      have h4 : (((y : Int) * y) * ((y : Int) * y) - 1) =
          ((y : Int) * y + 1) * ((y : Int) * y - 1) := by grind
      have h4m : (((y : Int) * y) * ((y : Int) * y) - 1) % (p : Int) = 0 := by
        rw [h4, Int.mul_emod, h1]; simp
      have hstep : (((y : Int) * y) ^ (2 * r + 1) * (((y : Int) * y) * ((y : Int) * y)) + 1) =
          ((y : Int) * y) ^ (2 * r + 1) * (((y : Int) * y) * ((y : Int) * y) - 1) +
          (((y : Int) * y) ^ (2 * r + 1) + 1) := by grind
      have hsm : (((y : Int) * y) ^ (2 * r + 1) * (((y : Int) * y) * ((y : Int) * y)) + 1) % (p : Int) = 0 := by
        rw [hstep, Int.add_emod, Int.mul_emod, h4m, h2]; simp
      have hcast : (((((y * y) ^ (2 * r + 1) * ((y * y) * (y * y)) + 1) % p : Nat) : Int)) = 0 := by
        rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
            Int.natCast_mul, Int.natCast_mul]
        exact hsm
      rw [hsq]
      omega
  have hy_pow : y ^ (p - 1) = (y * y) ^ (2 * (p / 4) + 1) := by
    rw [hm_eq, Nat.pow_mul, Nat.pow_two]
  have hneg := hodd_pow (p / 4)
  rw [← hy_pow] at hneg
  have htwo : 2 % p = 0 := by
    have hadd : (y ^ (p - 1) + 1) % p = (y ^ (p - 1) % p + 1 % p) % p := Nat.add_mod _ _ _
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hflt, h1p, hneg] at hadd
    exact hadd.symm
  have h2p : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
  omega

/-! ## Section 4: Universal Supersingular Elliptic Curve Theorems over `F_p` -/

/-- Number of square roots `y ∈ {0..p-1}` with `y^2 ≡ a (mod p)`. -/
def sqCount (p a : Nat) : Nat :=
  sumRange p (fun y => if (y * y) % p = a % p then 1 else 0)

/-- Affine point count of `y^2 ≡ f(x) (mod p)`. -/
def affCount (p : Nat) (f : Nat → Nat) : Nat :=
  sumRange p (fun x => sqCount p (f x))

/-- Projective point count `|E(F_p)| = affCount + 1` (including point at infinity `O`). -/
def projCount (p : Nat) (f : Nat → Nat) : Nat :=
  affCount p f + 1

theorem sqCount_mod_arg (p a : Nat) : sqCount p (a % p) = sqCount p a := by
  simp only [sqCount, Nat.mod_mod]

/-- Total sum of `sqCount p a` over all `a ∈ {0..p-1}` equals `p`. -/
theorem sum_sqCount_eq_p (p : Nat) (hp : p ≥ 1) :
    sumRange p (fun a => sqCount p a) = p := by
  simp only [sqCount]
  rw [sumRange_swap]
  have hinner : sumRange p (fun y => sumRange p (fun a => if (y * y) % p = a % p then 1 else 0)) =
      sumRange p (fun _ => 1) := by
    apply sumRange_congr
    intro y _
    have hlt : (y * y) % p < p := Nat.mod_lt _ (by omega)
    have hrewrite : sumRange p (fun a => if (y * y) % p = a % p then 1 else 0) =
        sumRange p (fun a => if a = (y * y) % p then 1 else 0) := by
      apply sumRange_congr
      intro a ha
      rw [Nat.mod_eq_of_lt ha]
      by_cases h : a = (y * y) % p
      · rw [ite_t h.symm, ite_t h]
      · have hne : (y * y) % p ≠ a := fun he => h he.symm
        rw [ite_f hne, ite_f h]
    rw [hrewrite, sumRange_indicator_single p ((y * y) % p) hlt]
  rw [hinner, sumRange_const, Nat.mul_one]

/-- Over any prime `p`, `y^2 ≡ 0 (mod p)` has the unique root `y = 0`, so `sqCount p 0 = 1`. -/
theorem sqCount_zero_prime {p : Nat} (hp : IsPrime p) : sqCount p 0 = 1 := by
  have hp2 : p ≥ 2 := hp.1
  simp only [sqCount]
  have hrw : sumRange p (fun y => if (y * y) % p = 0 % p then 1 else 0) =
      sumRange p (fun y => if y = 0 then 1 else 0) := by
    apply sumRange_congr
    intro y hy
    rw [Nat.zero_mod]
    by_cases hy0 : y = 0
    · rw [ite_t (by rw [hy0]; exact Nat.zero_mod p), ite_t hy0]
    · have hne : (y * y) % p ≠ 0 := by
        intro hdiv
        have hd := Nat.dvd_of_mod_eq_zero hdiv
        rcases prime_dvd_mul hp hd with h1 | h1 <;>
        · have hm := Nat.mod_eq_zero_of_dvd h1
          rw [Nat.mod_eq_of_lt hy] at hm
          exact hy0 hm
      rw [ite_f hne, ite_f hy0]
  rw [hrw, sumRange_indicator_single p 0 (by omega)]

/-- Over any odd prime `p`, if `y0^2 ≡ a (mod p)` with `a % p ≠ 0`, then `sqCount p a = 2`. -/
theorem sqCount_eq_two_of_root {p a y0 : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (ha : a % p ≠ 0) (hy0 : (y0 * y0) % p = a % p) :
    sqCount p a = 2 := by
  have hp3 : p ≥ 3 := by have := hp.1; omega
  let r1 := y0 % p
  let r2 := p - r1
  have hr1_lt : r1 < p := Nat.mod_lt y0 (by omega)
  have hr1_ne0 : r1 ≠ 0 := by
    intro h0
    have : (y0 * y0) % p = 0 := by
      rw [Nat.mul_mod, show y0 % p = 0 from h0, Nat.mul_zero, Nat.zero_mod]
    omega
  have hr2_lt : r2 < p := by omega
  have hr12_ne : r1 ≠ r2 := by omega
  have hr1_sq : (r1 * r1) % p = a % p := by
    rw [← hy0, Nat.mul_mod, Nat.mul_mod y0 y0 p]
    simp only [r1, Nat.mod_mod]
  simp only [sqCount]
  have hrw : sumRange p (fun y => if (y * y) % p = a % p then 1 else 0) =
      sumRange p (fun y => if y = r1 ∨ y = r2 then 1 else 0) := by
    apply sumRange_congr
    intro y hy
    by_cases h12 : y = r1 ∨ y = r2
    · rw [ite_t h12]
      have hsq : (y * y) % p = a % p := by
        rcases h12 with h1 | h2
        · rw [h1]; exact hr1_sq
        · rw [h2]
          have hmod : ((p - r1) * (p - r1)) % p = (r1 * r1) % p := by
            have h1' : ((((p - r1) * (p - r1)) % p : Nat) : Int) = (((r1 * r1) % p : Nat) : Int) := by
              rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul,
                  Int.natCast_sub (by omega : r1 ≤ p)]
              have hexp : ((p : Int) - (r1 : Int)) * ((p : Int) - (r1 : Int)) =
                  (p : Int) * ((p : Int) - 2 * (r1 : Int)) + (r1 : Int) * (r1 : Int) := by grind
              rw [hexp, Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod]
            omega
          rw [hmod]; exact hr1_sq
      rw [ite_t hsq]
    · rw [ite_f h12]
      have hne : (y * y) % p ≠ a % p := by
        intro hsq
        rw [← hr1_sq] at hsq
        have hdvd : p ∣ (if y ≥ r1 then y - r1 else r1 - y) * (y + r1) := by
          by_cases hge : y ≥ r1
          · rw [ite_t hge]
            rw [nat_sub_mul_add_sq y r1 hge]
            have hle : r1 * r1 ≤ y * y := Nat.mul_le_mul hge hge
            exact Nat.dvd_of_mod_eq_zero (nat_sub_mod_eq_zero hle hsq)
          · rw [ite_f hge]
            have hlt : y ≤ r1 := by omega
            have hcomm : (r1 - y) * (y + r1) = (r1 - y) * (r1 + y) := by rw [Nat.add_comm]
            rw [hcomm, nat_sub_mul_add_sq r1 y hlt]
            have hle : y * y ≤ r1 * r1 := Nat.mul_le_mul hlt hlt
            exact Nat.dvd_of_mod_eq_zero (nat_sub_mod_eq_zero hle hsq.symm)
        rcases prime_dvd_mul hp hdvd with hdiff | hsum
        · by_cases hge : y ≥ r1
          · rw [ite_t hge] at hdiff
            have hm := Nat.mod_eq_zero_of_dvd hdiff
            rw [Nat.mod_eq_of_lt (by omega)] at hm
            exact h12 (Or.inl (by omega))
          · rw [ite_f hge] at hdiff
            have hm := Nat.mod_eq_zero_of_dvd hdiff
            rw [Nat.mod_eq_of_lt (by omega)] at hm
            exact h12 (Or.inl (by omega))
        · obtain ⟨q, hq⟩ := hsum
          cases q with
          | zero => omega
          | succ q' =>
            cases q' with
            | zero =>
              have h1q : p * 1 = p := Nat.mul_one p
              rw [h1q] at hq
              exact h12 (Or.inr (by omega))
            | succ q'' =>
              have h2p : p * (q'' + 2) ≥ p * 2 := Nat.mul_le_mul_left p (by omega)
              have hq' : y + r1 = p * (q'' + 2) := hq
              omega
      rw [ite_f hne]
  rw [hrw, sumRange_indicator_pair p r1 r2 hr1_lt hr2_lt hr12_ne]

/-- Over any prime `p ≡ 3 (mod 4)`, a nonzero residue `a` and its negation `-a` cannot both be squares. -/
theorem not_both_squares_3_mod_4 {p a y z : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3)
    (ha : a % p ≠ 0) (hy : (y * y) % p = a % p) (hz : (z * z) % p = (p - a % p) % p) :
    False := by
  have hp3 : p ≥ 3 := by have := hp.1; omega
  have hy_ne : y % p ≠ 0 := by
    intro h0
    have : (y * y) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    omega
  -- w = z * y^(p-2) satisfies w^2 ≡ z^2 / y^2 ≡ (-a) / a ≡ -1 (mod p)!
  let w := z * y ^ (p - 2)
  have hw : (w * w + 1) % p = 0 := by
    have hflt := fermat_little_unit hp hy_ne
    have h2 : (w * w) * (y * y) = (z * z) * (y ^ (p - 1) * y ^ (p - 1)) := by
      have hp1 : p - 1 = (p - 2) + 1 := by omega
      have hy1 : y ^ (p - 1) = y ^ (p - 2) * y := by
        conv => lhs; rw [hp1]
        rw [Nat.pow_succ]
      simp only [w]
      rw [hy1]
      grind
    have h_wy : ((w * w) * (y * y) + (y * y)) % p = 0 := by
      have h1 : ((w * w) * (y * y)) % p = (p - a % p) % p := by
        have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h2, Nat.mul_mod, hz, Nat.mul_mod (y ^ (p - 1)), hflt, Nat.mul_one,
            h1p, Nat.mul_one, Nat.mod_mod]
      have hlt : a % p < p := Nat.mod_lt a (by omega)
      have hadd : (p - a % p) % p + a % p = p := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [Nat.add_mod, h1, hy, hadd, Nat.mod_self]
    have hfac : (w * w + 1) * (y * y) = (w * w) * (y * y) + (y * y) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hdvd : p ∣ (w * w + 1) * (y * y) := by
      rw [hfac]; exact Nat.dvd_of_mod_eq_zero h_wy
    have hny2 : ¬ (p ∣ y * y) := by
      intro h; have hm := Nat.mod_eq_zero_of_dvd h; omega
    have hd1 : p ∣ (w * w + 1) := by
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · exact h1
      · exact absurd h2 hny2
    exact Nat.mod_eq_zero_of_dvd hd1
  exact neg_one_not_square_mod_3_mod_4 hp hp4 w hw

/-- Over any prime `p ≡ 3 (mod 4)`, for EVERY residue `a`, `sqCount(p, a) + sqCount(p, -a) = 2`. -/
theorem sqCount_pair_sum_3_mod_4 {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3) (a : Nat) :
    sqCount p a + sqCount p ((p - a % p) % p) = 2 := by
  have hp3 : p ≥ 3 := by have := hp.1; omega
  have hp_odd : p % 2 = 1 := by omega
  by_cases ha : a % p = 0
  · have hneg0 : (p - a % p) % p = 0 := by rw [ha, Nat.sub_zero, Nat.mod_self]
    rw [hneg0, ← sqCount_mod_arg p a, ha, sqCount_zero_prime hp]
  · -- Nonzero a: write p = 4k + 3, m = 2k + 1 = (p-1)/2, e = k + 1.
    -- Then (a^e)^2 = a^(m+1) = a^m * a, and (a^m)^2 = a^(p-1) ≡ 1 (mod p).
    let k := p / 4
    let m := 2 * k + 1
    let e := k + 1
    have h2m : 2 * m = p - 1 := by omega
    have h2e : 2 * e = m + 1 := by omega
    have hflt := fermat_little_unit hp ha
    have ham_sq : (a ^ m * a ^ m) % p = 1 := by
      rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, h2m]; exact hflt
    have ha_pos : a ≥ 1 := by
      cases a with
      | zero => exact absurd (Nat.zero_mod p) ha
      | succ _ => omega
    have ham_ge : a ^ m ≥ 1 := Nat.one_le_pow m a ha_pos
    have hdvd : p ∣ (a ^ m - 1) * (a ^ m + 1) := by
      have hfac : (a ^ m - 1) * (a ^ m + 1) = a ^ m * a ^ m - 1 := by
        have h := nat_sub_mul_add_sq (a ^ m) 1 ham_ge
        simpa only [Nat.mul_one] using h
      rw [hfac]
      have h1le : 1 ≤ a ^ m * a ^ m := Nat.mul_le_mul ham_ge ham_ge
      have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      exact Nat.dvd_of_mod_eq_zero (nat_sub_mod_eq_zero h1le (by rw [ham_sq, h1p]))
    rcases prime_dvd_mul hp hdvd with hm1 | hmp1
    · -- Case 1: a^m ≡ 1 (mod p) => (a^e)^2 ≡ a (mod p)
      have hm1' : a ^ m % p = 1 := by
        obtain ⟨q, hq⟩ := hm1
        have heq : a ^ m = p * q + 1 := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hroot : (a ^ e * a ^ e) % p = a % p := by
        have hpow : a ^ e * a ^ e = a ^ m * a := by
          rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, h2e, Nat.pow_succ]
        rw [hpow, Nat.mul_mod, hm1', Nat.one_mul, Nat.mod_mod]
      have hc1 : sqCount p a = 2 := sqCount_eq_two_of_root hp hp_odd ha hroot
      have hc2 : sqCount p ((p - a % p) % p) = 0 := by
        simp only [sqCount]
        have hz : sumRange p (fun y => if (y * y) % p = ((p - a % p) % p) % p then 1 else 0) =
            sumRange p (fun _ => 0) := by
          apply sumRange_congr
          intro y _
          rw [Nat.mod_mod]
          exact ite_f (fun h => not_both_squares_3_mod_4 hp hp4 ha hroot h)
        rw [hz, sumRange_const, Nat.mul_zero]
      omega
    · -- Case 2: a^m ≡ -1 (mod p) => (a^e)^2 ≡ -a (mod p)
      have hmp1' : (a ^ m + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hmp1
      have hroot : (a ^ e * a ^ e) % p = (p - a % p) % p := by
        have hpow : a ^ e * a ^ e = a ^ m * a := by
          rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, h2e, Nat.pow_succ]
        rw [hpow]
        have hsum : (a ^ m * a + a) % p = 0 := by
          have hfac : a ^ m * a + a = (a ^ m + 1) * a := by rw [Nat.add_mul, Nat.one_mul]
          rw [hfac, Nat.mul_mod, hmp1', Nat.zero_mul, Nat.zero_mod]
        exact nat_add_mod_zero_eq_sub (by omega) hsum
      have hna : ((p - a % p) % p) % p ≠ 0 := by
        have hlt : a % p < p := Nat.mod_lt a (by omega)
        rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      have hc2 : sqCount p ((p - a % p) % p) = 2 :=
        sqCount_eq_two_of_root hp hp_odd hna (by rw [Nat.mod_mod]; exact hroot)
      have hc1 : sqCount p a = 0 := by
        simp only [sqCount]
        have hz : sumRange p (fun y => if (y * y) % p = a % p then 1 else 0) =
            sumRange p (fun _ => 0) := by
          apply sumRange_congr
          intro y _
          exact ite_f (fun h => not_both_squares_3_mod_4 hp hp4 ha h hroot)
        rw [hz, sumRange_const, Nat.mul_zero]
      omega

/-- **UNIVERSAL SUPERSINGULAR ODD-FUNCTION LAW**:
    For EVERY prime `p ≡ 3 (mod 4)` and EVERY function `f` satisfying `f(-x) ≡ -f(x) (mod p)`,
    the projective curve `y^2 = f(x)` has EXACTLY `p + 1` points over `F_p`! -/
theorem supersingular_odd_fn_universal {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3)
    (f : Nat → Nat)
    (hodd : ∀ x, x < p → f ((p - x) % p) % p = (p - f x % p) % p) :
    projCount p f = p + 1 := by
  have hp3 : p ≥ 3 := by have := hp.1; omega
  let neg (x : Nat) : Nat := (p - x) % p
  have hneg_bij : ∀ x, x < p → neg x < p ∧ neg (neg x) = x := by
    intro x hx
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp only [neg, Nat.sub_zero, Nat.mod_self]
    · have h1 : (p - x) % p = p - x := Nat.mod_eq_of_lt (by omega)
      simp only [neg, h1]
      have h2 : p - (p - x) = x := by omega
      rw [h2, Nat.mod_eq_of_lt hx]
  have hbij := sumRange_bijection p (fun x => sqCount p (f x)) neg neg hneg_bij hneg_bij
  have hdouble : affCount p f + affCount p f = 2 * p := by
    simp only [affCount]
    conv => lhs; rhs; rw [← hbij]
    rw [← sumRange_add]
    have hall2 : sumRange p (fun x => sqCount p (f x) + sqCount p (f (neg x))) =
        sumRange p (fun _ => 2) := by
      apply sumRange_congr
      intro x hx
      rw [← sqCount_mod_arg p (f (neg x)), hodd x hx, sqCount_pair_sum_3_mod_4 hp hp4 (f x)]
    rw [hall2, sumRange_const, Nat.mul_comm]
  simp only [projCount]
  omega

/-- **UNIVERSAL SUPERSINGULAR `j = 1728` FAMILY THEOREM**:
    For EVERY prime `p ≡ 3 (mod 4)` and EVERY `A : Nat`,
    `N_p(y^2 = x^3 + A x) = p + 1`! -/
theorem supersingular_j1728_family_universal {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3)
    (A : Nat) :
    projCount p (fun x => x ^ 3 + A * x) = p + 1 := by
  have hp3 : p ≥ 3 := by have := hp.1; omega
  apply supersingular_odd_fn_universal hp hp4
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_pow (by omega : 3 > 0), Nat.mul_zero,
               Nat.add_zero, Nat.zero_mod]
  · have hnx : (p - x) % p = p - x := Nat.mod_eq_of_lt (by omega)
    rw [hnx]
    have hsum : (((p - x) ^ 3 + A * (p - x)) + (x ^ 3 + A * x)) % p = 0 := by
      have hint : (((((p - x) ^ 3 + A * (p - x)) + (x ^ 3 + A * x)) % p : Nat) : Int) = 0 := by
        rw [Int.natCast_emod, Int.natCast_add, Int.natCast_add, Int.natCast_add,
            Int.natCast_pow, Int.natCast_pow, Int.natCast_mul, Int.natCast_mul,
            Int.natCast_sub (by omega : x ≤ p)]
        have hfac : (((p : Int) - x) ^ 3 + (A : Int) * ((p : Int) - x) + ((x : Int) ^ 3 + (A : Int) * x)) =
            (p : Int) * ((p : Int) ^ 2 - 3 * (p : Int) * x + 3 * (x : Int) ^ 2 + (A : Int)) := by grind
        rw [hfac, Int.mul_emod_right]
      omega
    exact nat_add_mod_zero_eq_sub (by omega) hsum

/-- **UNIVERSAL SUPERSINGULAR THEOREM FOR `E_1: y^2 = x^3 + x`**:
    `N_p(y^2 = x^3 + x) = p + 1` for EVERY prime `p ≡ 3 (mod 4)`! -/
theorem supersingular_E1_universal {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3) :
    projCount p (fun x => x ^ 3 + x) = p + 1 := by
  have h := supersingular_j1728_family_universal hp hp4 1
  simp only [Nat.one_mul] at h
  exact h

/-- For EVERY prime `p ≡ 2 (mod 3)`, `x ↦ x^3 mod p` is a bijection on `{0..p-1}`
    with explicit inverse `z ↦ z^((2p-1)/3) mod p`. -/
theorem cube_bijection_2_mod_3 {p : Nat} (hp : IsPrime p) (hp3 : p % 3 = 2) :
    let k := (2 * p - 1) / 3
    let f (x : Nat) : Nat := x ^ 3 % p
    let g (z : Nat) : Nat := z ^ k % p
    (∀ x, x < p → f x < p ∧ g (f x) = x) ∧
    (∀ z, z < p → g z < p ∧ f (g z) = z) := by
  have hp2 : p ≥ 2 := hp.1
  let k := (2 * p - 1) / 3
  have h3k : 3 * k = 2 * (p - 1) + 1 := by omega
  have hpow_id : ∀ x, x < p → x ^ (3 * k) % p = x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [Nat.zero_pow (by omega), Nat.zero_mod]
    · have hxne : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hx]; exact hx0
      have hflt := fermat_little_unit hp hxne
      rw [h3k, Nat.pow_succ, Nat.mul_comm 2 (p - 1), Nat.pow_mul, Nat.mul_mod]
      have hsq : ((x ^ (p - 1)) ^ 2) % p = 1 := by
        have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.pow_two, Nat.mul_mod, hflt, Nat.mul_one, h1p]
      rw [hsq, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_⟩
  · intro x hx
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    dsimp only
    rw [mod_pow_eq, ← Nat.pow_mul]
    exact hpow_id x hx
  · intro z hz
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    dsimp only
    rw [mod_pow_eq, ← Nat.pow_mul, Nat.mul_comm]
    exact hpow_id z hz

/-- **UNIVERSAL SUPERSINGULAR `j = 0` FAMILY THEOREM**:
    For EVERY prime `p ≡ 2 (mod 3)` and EVERY `B : Nat`,
    `N_p(y^2 = x^3 + B) = p + 1`! -/
theorem supersingular_j0_family_universal {p : Nat} (hp : IsPrime p) (hp3 : p % 3 = 2)
    (B : Nat) :
    projCount p (fun x => x ^ 3 + B) = p + 1 := by
  have hp2 : p ≥ 2 := hp.1
  obtain ⟨hfg, hgf⟩ := cube_bijection_2_mod_3 hp hp3
  let k := (2 * p - 1) / 3
  let f (x : Nat) : Nat := (x ^ 3 + B) % p
  let g (z : Nat) : Nat := ((z + (p - B % p)) % p) ^ k % p
  have hshift_back : ∀ x, x < p → ((x ^ 3 + B) % p + (p - B % p)) % p = x ^ 3 % p := by
    intro x _
    have hlt : B % p < p := Nat.mod_lt B (by omega)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdm : p * (B / p) + B % p = B := Nat.div_add_mod B p
    have hms : p * (B / p + 1) = p * (B / p) + p := Nat.mul_succ p (B / p)
    have heq : x ^ 3 + B + (p - B % p) = x ^ 3 + p * (B / p + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_left]
  have hf_ok : ∀ x, x < p → f x < p ∧ g (f x) = x := by
    intro x hx
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    simp only [f, g]
    rw [hshift_back x hx]
    exact (hfg x hx).2
  have hg_ok : ∀ z, z < p → g z < p ∧ f (g z) = z := by
    intro z hz
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    simp only [f, g]
    let w := (z + (p - B % p)) % p
    have hw_lt : w < p := Nat.mod_lt _ (by omega)
    have hw_cube : (w ^ k % p) ^ 3 % p = w := (hgf w hw_lt).2
    rw [Nat.add_mod, hw_cube]
    have hlt : B % p < p := Nat.mod_lt B (by omega)
    change ((z + (p - B % p)) % p + B % p) % p = z
    rw [← Nat.add_mod]
    have hdm : p * (B / p) + B % p = B := Nat.div_add_mod B p
    have hms : p * (B / p + 1) = p * (B / p) + p := Nat.mul_succ p (B / p)
    have heq : z + (p - B % p) + B = z + p * (B / p + 1) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  have haff : affCount p (fun x => x ^ 3 + B) = p := by
    simp only [affCount]
    have hrew : sumRange p (fun x => sqCount p (x ^ 3 + B)) =
        sumRange p (fun x => sqCount p (f x)) := by
      apply sumRange_congr
      intro x _
      exact (sqCount_mod_arg p (x ^ 3 + B)).symm
    rw [hrew, sumRange_bijection p (fun a => sqCount p a) f g hf_ok hg_ok]
    exact sum_sqCount_eq_p p (by omega)
  rw [projCount, haff]

/-- **UNIVERSAL SUPERSINGULAR THEOREM FOR `E_2: y^2 = x^3 + 1`**:
    `N_p(y^2 = x^3 + 1) = p + 1` for EVERY prime `p ≡ 2 (mod 3)`! -/
theorem supersingular_E2_universal {p : Nat} (hp : IsPrime p) (hp3 : p % 3 = 2) :
    projCount p (fun x => x ^ 3 + 1) = p + 1 :=
  supersingular_j0_family_universal hp hp3 1

/-- **UNIVERSAL SUPERSINGULAR THEOREM FOR SECP-STYLE `y^2 = x^3 + 7`**:
    `N_p(y^2 = x^3 + 7) = p + 1` for EVERY prime `p ≡ 2 (mod 3)`! -/
theorem supersingular_secp7_universal {p : Nat} (hp : IsPrime p) (hp3 : p % 3 = 2) :
    projCount p (fun x => x ^ 3 + 7) = p + 1 :=
  supersingular_j0_family_universal hp hp3 7

/-! ## Section 5: Universal Elliptic Curve Chord-Tangent Closure & Algebraic Laws -/

def onEC (A B x y : Int) : Prop := y ^ 2 = x ^ 3 + A * x + B

/-- Cleared-denominator Weierstrass curve membership for `(x_num / d^2, y_num / d^3)`. -/
def onECFrac (A B xNum yNum d : Int) : Prop :=
  yNum ^ 2 = xNum ^ 3 + A * xNum * d ^ 4 + B * d ^ 6

def chordXNum (x1 y1 x2 y2 : Int) : Int :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2

def chordYNum (x1 y1 x2 y2 : Int) : Int :=
  (y2 - y1) * (x1 * (x2 - x1) ^ 2 - chordXNum x1 y1 x2 y2) - y1 * (x2 - x1) ^ 3

def tangentXNum (A x1 y1 : Int) : Int :=
  (3 * x1 ^ 2 + A) ^ 2 - 2 * x1 * (2 * y1) ^ 2

def tangentYNum (A x1 y1 : Int) : Int :=
  (3 * x1 ^ 2 + A) * (x1 * (2 * y1) ^ 2 - tangentXNum A x1 y1) - y1 * (2 * y1) ^ 3

theorem ec_neg_on_curve (A B x y : Int) (h : onEC A B x y) : onEC A B x (-y) := by
  simp only [onEC] at h ⊢; grind

theorem ec_neg_involution (x y : Int) : (-(-y)) = y ∧ x = x := by
  grind

/-- **UNIVERSAL CHORD-ADDITION CLOSURE THEOREM**:
    For ANY Weierstrass curve `y^2 = x^3 + A x + B` and ANY two points `P = (x1, y1)`,
    `Q = (x2, y2)` on `E`, the rational chord sum `P + Q` ALWAYS lies on `E`! -/
theorem ec_chord_closure_universal (A B x1 y1 x2 y2 : Int)
    (h1 : onEC A B x1 y1) (h2 : onEC A B x2 y2) :
    onECFrac A B (chordXNum x1 y1 x2 y2) (chordYNum x1 y1 x2 y2) (x2 - x1) := by
  simp only [onEC] at h1 h2
  simp only [onECFrac, chordXNum, chordYNum]
  have hB : B = y1 ^ 2 - x1 ^ 3 - A * x1 := by grind
  have hAdx : A * (x2 - x1) = (y2 - y1) * (y2 + y1) - (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2) := by
    grind
  rw [hB]
  have hrew : A * ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * (x2 - x1) ^ 4 -
      A * x1 * (x2 - x1) ^ 6 =
      (A * (x2 - x1)) * (((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * (x2 - x1) ^ 3 -
        x1 * (x2 - x1) ^ 5) := by grind
  have hgoal :
      ((y2 - y1) * (x1 * (x2 - x1) ^ 2 - ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2)) -
        y1 * (x2 - x1) ^ 3) ^ 2 =
      ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) ^ 3 +
      (A * ((y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2) * (x2 - x1) ^ 4 - A * x1 * (x2 - x1) ^ 6) +
      (y1 ^ 2 - x1 ^ 3) * (x2 - x1) ^ 6 := by
    rw [hrew, hAdx]
    grind
  grind

/-- **UNIVERSAL TANGENT-DOUBLING CLOSURE THEOREM**:
    For ANY Weierstrass curve `y^2 = x^3 + A x + B` and ANY point `P = (x1, y1)` on `E`,
    the rational tangent double `2P` ALWAYS lies on `E`! -/
theorem ec_tangent_double_closure_universal (A B x1 y1 : Int)
    (h1 : onEC A B x1 y1) :
    onECFrac A B (tangentXNum A x1 y1) (tangentYNum A x1 y1) (2 * y1) := by
  simp only [onEC] at h1
  simp only [onECFrac, tangentXNum, tangentYNum]
  have hB : B = y1 ^ 2 - x1 ^ 3 - A * x1 := by grind
  rw [hB]
  grind

theorem ec_chord_comm_x (x1 y1 x2 y2 : Int) :
    chordXNum x1 y1 x2 y2 = chordXNum x2 y2 x1 y1 := by
  simp only [chordXNum]; grind

theorem ec_chord_comm_y (x1 y1 x2 y2 : Int) :
    chordYNum x1 y1 x2 y2 = -chordYNum x2 y2 x1 y1 := by
  simp only [chordYNum, chordXNum]; grind

theorem ec_chord_collinear_universal (x1 y1 x2 y2 : Int) :
    (x2 - x1) * (chordYNum x1 y1 x2 y2 + y1 * (x2 - x1) ^ 3) =
    (y2 - y1) * (x1 * (x2 - x1) ^ 3 - (x2 - x1) * chordXNum x1 y1 x2 y2) := by
  simp only [chordYNum, chordXNum]; grind

theorem ec_tangent_2torsion_iff (y1 : Int) : 2 * y1 = 0 ↔ y1 = 0 := by
  omega

/-! ## Section 6: Kernel-Verified Hasse-Weil, Gauss/Eisenstein CM & Projective Certificates -/

/-- Exact integer Hasse-Weil bound: `(N_p - (p + 1))^2 ≤ 4 p`. -/
def hasseBound (p np : Nat) : Prop :=
  ((np : Int) - ((p : Int) + 1)) ^ 2 ≤ 4 * (p : Int)

instance (p np : Nat) : Decidable (hasseBound p np) := by
  simp only [hasseBound]; infer_instance

/-- Integer-coefficient Weierstrass projective point count over `F_p` for `y^2 ≡ x^3 + A x + B (mod p)`. -/
def projCountInt (p : Nat) (A B : Int) : Nat :=
  let ap : Nat := ((A % (p : Int) + (p : Int)) % (p : Int)).toNat
  let bp : Nat := ((B % (p : Int) + (p : Int)) % (p : Int)).toNat
  projCount p (fun x => x ^ 3 + ap * x + bp)

theorem hasse_E1_p5_gauss_cm :
    projCount 5 (fun x => x ^ 3 + x) = 4 ∧
    hasseBound 5 4 ∧
    ((5 : Int) + 1 - 4 = 2 * 1) ∧ (1 ^ 2 + 2 ^ 2 = 5) := by decide

theorem hasse_E1_p7_supersingular :
    projCount 7 (fun x => x ^ 3 + x) = 8 ∧ hasseBound 7 8 := by decide

theorem hasse_E1_p11_supersingular :
    projCount 11 (fun x => x ^ 3 + x) = 12 ∧ hasseBound 11 12 := by decide

theorem hasse_E1_p13_gauss_cm :
    projCount 13 (fun x => x ^ 3 + x) = 20 ∧
    hasseBound 13 20 ∧
    ((13 : Int) + 1 - 20 = 2 * (-3)) ∧ ((-3 : Int) ^ 2 + 2 ^ 2 = 13) := by decide

theorem hasse_E1_p17_gauss_cm :
    projCount 17 (fun x => x ^ 3 + x) = 16 ∧
    hasseBound 17 16 ∧
    ((17 : Int) + 1 - 16 = 2 * 1) ∧ (1 ^ 2 + 4 ^ 2 = 17) := by decide

theorem hasse_E2_p5_supersingular :
    projCount 5 (fun x => x ^ 3 + 1) = 6 ∧ hasseBound 5 6 := by decide

theorem hasse_E2_p7_eisenstein_cm :
    projCount 7 (fun x => x ^ 3 + 1) = 12 ∧
    hasseBound 7 12 ∧
    ((7 : Int) + 1 - 12 = -4) ∧ ((-4 : Int) ^ 2 + 3 * 2 ^ 2 = 4 * 7) := by decide

theorem hasse_E2_p11_supersingular :
    projCount 11 (fun x => x ^ 3 + 1) = 12 ∧ hasseBound 11 12 := by decide

theorem hasse_E2_p13_eisenstein_cm :
    projCount 13 (fun x => x ^ 3 + 1) = 12 ∧
    hasseBound 13 12 ∧
    ((13 : Int) + 1 - 12 = 2) ∧ ((2 : Int) ^ 2 + 3 * 4 ^ 2 = 4 * 13) := by decide

theorem hasse_E2_p19_eisenstein_cm :
    projCount 19 (fun x => x ^ 3 + 1) = 12 ∧
    hasseBound 19 12 ∧
    ((19 : Int) + 1 - 12 = 8) ∧ ((8 : Int) ^ 2 + 3 * 2 ^ 2 = 4 * 19) := by decide

theorem hasse_37a1_primes :
    hasseBound 5 (projCountInt 5 (-16) 16) ∧
    hasseBound 7 (projCountInt 7 (-16) 16) ∧
    hasseBound 11 (projCountInt 11 (-16) 16) ∧
    hasseBound 13 (projCountInt 13 (-16) 16) := by decide

theorem hasse_11a1_primes :
    projCountInt 5 (-13392) (-1080432) = 5 ∧
    projCountInt 7 (-13392) (-1080432) = 10 ∧
    projCountInt 13 (-13392) (-1080432) = 10 ∧
    hasseBound 5 5 ∧ hasseBound 7 10 ∧ hasseBound 13 10 := by decide

theorem hasse_389a1_primes :
    hasseBound 5 (projCountInt 5 (-3024) 46224) ∧
    hasseBound 7 (projCountInt 7 (-3024) 46224) ∧
    hasseBound 11 (projCountInt 11 (-3024) 46224) := by decide

theorem hasse_secp7_primes :
    projCount 5 (fun x => x ^ 3 + 7) = 6 ∧
    projCount 11 (fun x => x ^ 3 + 7) = 12 ∧
    hasseBound 13 (projCount 13 (fun x => x ^ 3 + 7)) ∧
    projCount 17 (fun x => x ^ 3 + 7) = 18 := by decide

theorem cert_pascal_pythagorean_hexagram :
    let V1 : P2 := ⟨1, 0, 1⟩
    let V2 : P2 := ⟨3, 4, 5⟩
    let V3 : P2 := ⟨0, 1, 1⟩
    let V4 : P2 := ⟨-3, 4, 5⟩
    let V5 : P2 := ⟨-1, 0, 1⟩
    let V6 : P2 := ⟨5, -12, 13⟩
    onUnitCircle V1 ∧ onUnitCircle V2 ∧ onUnitCircle V3 ∧
    onUnitCircle V4 ∧ onUnitCircle V5 ∧ onUnitCircle V6 ∧
    collinear (cross (cross V1 V2) (cross V4 V5))
              (cross (cross V2 V3) (cross V5 V6))
              (cross (cross V3 V4) (cross V6 V1)) := by
  simp only [onUnitCircle, collinear, det3, dot, cross]
  decide

theorem cert_sylvester_exact_witnesses :
    res22 2 3 1 3 (-1) 2 = 78 ∧
    res32 2 0 (-1) 3 1 1 1 = 31 ∧
    res32 1 (-6) 11 (-6) 1 (-5) 6 = 0 := by decide

/-! ## Section 7: 18 Formal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- NC1: Coprime quadratics `(x^2 + 1, x^2 + 2)` have nonzero resultant (`Res = 1 ≠ 0`). -/
theorem neg_ctrl_coprime_res_nonzero : res22 1 0 1 1 0 2 ≠ 0 := by decide

/-- NC2: Common-root polynomials `(x^3 - 1, x^2 - 1)` cannot have nonzero resultant (`Res = 0`). -/
theorem neg_ctrl_common_root_not_coprime : ¬ (res32 1 0 0 (-1) 1 0 (-1) ≠ 0) := by decide

/-- NC3: Tampered Bezout multiplier (`u0 + 1`) violates `u*f + v*g = Res(f, g)` at `x = 0`. -/
theorem neg_ctrl_bezout_tamper :
    (bezoutU22 1 0 1 1 0 2 0 + 1) * eval2 1 0 1 0 +
    bezoutV22 1 0 1 1 0 2 0 * eval2 1 0 2 0 ≠ res22 1 0 1 1 0 2 := by decide

/-- NC4: Cuspidal cubic `y^2 = x^3` fails elliptic non-singularity (`cubicDisc 0 0 = 0`). -/
theorem neg_ctrl_cusp_singular : ¬ (cubicDisc 0 0 ≠ 0) := by decide

/-- NC5: Nodal cubic `y^2 = x^3 - 3x + 2` fails elliptic non-singularity (`cubicDisc (-3) 2 = 0`). -/
theorem neg_ctrl_node_singular : ¬ (cubicDisc (-3) 2 ≠ 0) := by decide

/-- NC6: Wrong discriminant sign fails `Res(f, f') = -cubicDisc` on `y^2 = x^3 + x`. -/
theorem neg_ctrl_wrong_disc_sign : res32 1 0 1 0 3 0 1 ≠ cubicDisc 1 0 := by decide

/-- NC7: Perturbing Pappus vertex `A3` off line `L_A` breaks Pappus collinearity (`det3 ≠ 0`). -/
theorem neg_ctrl_pappus_perturbed_lineA :
    let A1 : P2 := ⟨1, 1, 2⟩
    let A2 : P2 := ⟨2, 1, 3⟩
    let A3 : P2 := ⟨1, 4, 4⟩
    let B1 : P2 := ⟨2, 3, 2⟩
    let B2 : P2 := ⟨2, 3, 3⟩
    let B3 : P2 := ⟨6, 9, 4⟩
    ¬ collinear (cross (cross A1 B2) (cross A2 B1))
                (cross (cross A1 B3) (cross A3 B1))
                (cross (cross A2 B3) (cross A3 B2)) := by
  simp only [collinear, det3, dot, cross]; decide

/-- NC8: Perturbing Pappus vertex `B2` off line `L_B` breaks Pappus collinearity (`det3 ≠ 0`). -/
theorem neg_ctrl_pappus_perturbed_lineB :
    let A1 : P2 := ⟨1, 1, 2⟩
    let A2 : P2 := ⟨2, 1, 3⟩
    let A3 : P2 := ⟨1, 3, 4⟩
    let B1 : P2 := ⟨2, 3, 2⟩
    let B2 : P2 := ⟨3, 3, 3⟩
    let B3 : P2 := ⟨6, 9, 4⟩
    ¬ collinear (cross (cross A1 B2) (cross A2 B1))
                (cross (cross A1 B3) (cross A3 B1))
                (cross (cross A2 B3) (cross A3 B2)) := by
  simp only [collinear, det3, dot, cross]; decide

/-- NC9: Non-perspective triangles (`B3` perturbed off ray `O-A3`) break Desargues collinearity. -/
theorem neg_ctrl_desargues_non_perspective :
    let A1 : P2 := ⟨2, 1, 1⟩
    let A2 : P2 := ⟨1, 3, 1⟩
    let A3 : P2 := ⟨1, 1, 4⟩
    let B1 : P2 := ⟨3, 2, 2⟩
    let B2 : P2 := ⟨3, 4, 3⟩
    let B3 : P2 := ⟨6, 5, 6⟩
    ¬ collinear (cross (cross A1 A2) (cross B1 B2))
                (cross (cross A2 A3) (cross B2 B3))
                (cross (cross A3 A1) (cross B3 B1)) := by
  simp only [collinear, det3, dot, cross]; decide

/-- NC10: Perturbing 6th Pascal vertex `(5,-12,13) -> (5,-11,13)` off conic breaks collinearity. -/
theorem neg_ctrl_pascal_off_conic_v6 :
    let V1 : P2 := ⟨1, 0, 1⟩
    let V2 : P2 := ⟨3, 4, 5⟩
    let V3 : P2 := ⟨0, 1, 1⟩
    let V4 : P2 := ⟨-3, 4, 5⟩
    let V5 : P2 := ⟨-1, 0, 1⟩
    let V6 : P2 := ⟨5, -11, 13⟩
    ¬ onUnitCircle V6 ∧
    ¬ collinear (cross (cross V1 V2) (cross V4 V5))
                (cross (cross V2 V3) (cross V5 V6))
                (cross (cross V3 V4) (cross V6 V1)) := by
  simp only [onUnitCircle, collinear, det3, dot, cross]; decide

/-- NC11: Perturbing 3rd Pascal vertex `(0,1,1) -> (1,1,1)` off conic breaks collinearity. -/
theorem neg_ctrl_pascal_off_conic_v3 :
    let V1 : P2 := ⟨1, 0, 1⟩
    let V2 : P2 := ⟨3, 4, 5⟩
    let V3 : P2 := ⟨1, 1, 1⟩
    let V4 : P2 := ⟨-3, 4, 5⟩
    let V5 : P2 := ⟨-1, 0, 1⟩
    let V6 : P2 := ⟨5, -12, 13⟩
    ¬ onUnitCircle V3 ∧
    ¬ collinear (cross (cross V1 V2) (cross V4 V5))
                (cross (cross V2 V3) (cross V5 V6))
                (cross (cross V3 V4) (cross V6 V1)) := by
  simp only [onUnitCircle, collinear, det3, dot, cross]; decide

/-- NC12: Fake point count `N_5 = 11` violates Hasse-Weil (`(11 - 6)^2 = 25 > 20`). -/
theorem neg_ctrl_hasse_violated_p5 : ¬ hasseBound 5 11 := by decide

/-- NC13: Fake point count `N_17 = 9` violates Hasse-Weil (`(9 - 18)^2 = 81 > 68`). -/
theorem neg_ctrl_hasse_violated_p17 : ¬ hasseBound 17 9 := by decide

/-- NC14: Supersingular claim `N_p = p + 1` fails on `E_1: y^2 = x^3 + x` at ordinary prime `p = 5`. -/
theorem neg_ctrl_supersingular_fails_E1_p5 :
    projCount 5 (fun x => x ^ 3 + x) ≠ 5 + 1 := by decide

/-- NC15: Supersingular claim `N_p = p + 1` fails on `E_1: y^2 = x^3 + x` at ordinary prime `p = 13`. -/
theorem neg_ctrl_supersingular_fails_E1_p13 :
    projCount 13 (fun x => x ^ 3 + x) ≠ 13 + 1 := by decide

/-- NC16: Supersingular claim `N_p = p + 1` fails on `E_2: y^2 = x^3 + 1` at ordinary prime `p = 7`. -/
theorem neg_ctrl_supersingular_fails_E2_p7 :
    projCount 7 (fun x => x ^ 3 + 1) ≠ 7 + 1 := by decide

/-- NC17: Supersingular claim `N_p = p + 1` fails on `E_2: y^2 = x^3 + 1` at ordinary prime `p = 13`. -/
theorem neg_ctrl_supersingular_fails_E2_p13 :
    projCount 13 (fun x => x ^ 3 + 1) ≠ 13 + 1 := by decide

/-- NC18: Off-curve point `(1, 1)` fails Weierstrass equation `y^2 = x^3 + 2x + 3` over `Int` and `F_17`. -/
theorem neg_ctrl_off_curve_point_F17 :
    ¬ onEC 2 3 1 1 ∧ ((1 * 1) % 17 ≠ (1 ^ 3 + 2 * 1 + 3) % 17) := by
  simp only [onEC]; decide

end AlgebraicGeometryResultantHasseLaw
