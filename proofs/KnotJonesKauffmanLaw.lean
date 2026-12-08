private theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ite_true]
private theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [h, ite_false]

/-
  KnotJonesKauffmanLaw.lean
  Discovery Track 15: Exact Knot Theory & Low-Dimensional Topology
  Standalone zero-Mathlib Lean 4 formalization (0 sorry, 0 native_decide, standard core axioms only).

  Contents:
    Part A: Exact Laurent Polynomial Ring `LPoly` over Int, Ring & Involution Laws,
            Evaluations at t = 1, t = -1, First Derivative at t = 1, Gaussian Integer Z[i] Evaluation at t = i
    Part B: Universal Algebraic Reidemeister I, II, III Invariance & Connected-Sum Multiplicativity
    Part C: Universal Torus Knot T(2, 2m+1) Closed-Form Theorem by Induction for ALL m >= 1
            (Exact Jones Polynomial, V(1)=1, V'(1)=0, |V(-1)|=2m+1, Exact Span=2m+1,
             Non-Triviality, Chirality, and Pairwise Distinction for All m >= 1)
    Part D: Kernel-Verified Exact PD State-Sum Engine & Certified Prime Knot Table
            (0_1, 3_1, 3_1_mirror, 4_1, 5_1, 5_2, 6_1, 6_2, 6_3, 7_1, 8_19 + R1/R2/R3 + Granny/Square)
    Part E: 16 Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_16)
-/

namespace KnotJonesKauffman

/-! ## Part A: Exact Laurent Polynomial Ring over Int -/

/-- A Laurent polynomial in Z[x, x⁻¹] represented as a finite list of `(exponent, coefficient)` pairs. -/
abbrev LPoly := List (Int × Int)

namespace LPoly

def zero : LPoly := []
def one : LPoly := [(0, 1)]
def mono (e c : Int) : LPoly := [(e, c)]

def add (p q : LPoly) : LPoly := p ++ q

def neg (p : LPoly) : LPoly := p.map (fun kv => (kv.1, -kv.2))

def scale (a : Int) (p : LPoly) : LPoly := p.map (fun kv => (kv.1, a * kv.2))

def shift (s : Int) (p : LPoly) : LPoly := p.map (fun kv => (kv.1 + s, kv.2))

def mirror (p : LPoly) : LPoly := p.map (fun kv => (-kv.1, kv.2))

def mul (p q : LPoly) : LPoly :=
  p.flatMap (fun kv1 => q.map (fun kv2 => (kv1.1 + kv2.1, kv1.2 * kv2.2)))

/-- Coefficient of `x^e` in `p`. -/
def coeff (p : LPoly) (e : Int) : Int :=
  p.foldr (fun kv acc => if kv.1 = e then kv.2 + acc else acc) 0

/-- Semantic equality of Laurent polynomials (pointwise equal coefficients). -/
def Eqv (p q : LPoly) : Prop := ∀ e : Int, coeff p e = coeff q e

/-- Evaluate `p(1)`. -/
def evalAtOne (p : LPoly) : Int :=
  p.foldr (fun kv acc => kv.2 + acc) 0

/-- Parity sign `(-1)^e` for integer exponents `e : Int`. -/
def negOnePow (e : Int) : Int :=
  if e % 2 = 0 then 1 else -1

/-- Evaluate `p(-1)`. -/
def evalAtNegOne (p : LPoly) : Int :=
  p.foldr (fun kv acc => negOnePow kv.1 * kv.2 + acc) 0

/-- Evaluate first derivative `p'(1) = ∑ e * c_e`. -/
def evalDerivAtOne (p : LPoly) : Int :=
  p.foldr (fun kv acc => kv.1 * kv.2 + acc) 0

/-- Real part of `i^e` in Z[i]. -/
def iPowRe (e : Int) : Int :=
  let r := e % 4
  if r = 0 then 1 else if r = 2 then -1 else 0

/-- Imaginary part of `i^e` in Z[i]. -/
def iPowIm (e : Int) : Int :=
  let r := e % 4
  if r = 1 then 1 else if r = 3 then -1 else 0

/-- Real part of `p(i) ∈ Z[i]`. -/
def evalAtIRe (p : LPoly) : Int :=
  p.foldr (fun kv acc => iPowRe kv.1 * kv.2 + acc) 0

/-- Imaginary part of `p(i) ∈ Z[i]`. -/
def evalAtIIm (p : LPoly) : Int :=
  p.foldr (fun kv acc => iPowIm kv.1 * kv.2 + acc) 0

/-- Substitute `t^k ↦ A^(-4k)` to convert a Jones polynomial in `t` into a Laurent polynomial in `A`. -/
def substT (p : LPoly) : LPoly :=
  p.map (fun kv => (-4 * kv.1, kv.2))

/-- Insert one `(e, c)` term into a strictly ascending, nonzero-coefficient list. -/
def insertTerm (e c : Int) : LPoly → LPoly
  | [] => if c = 0 then [] else [(e, c)]
  | (k, v) :: rest =>
    if e < k then
      if c = 0 then (k, v) :: rest else (e, c) :: (k, v) :: rest
    else if e = k then
      let s := c + v
      if s = 0 then rest else (k, s) :: rest
    else
      (k, v) :: insertTerm e c rest

/-- Canonical normalized form (strictly ascending exponents, zero coefficients dropped). -/
def norm (p : LPoly) : LPoly :=
  p.foldl (fun acc kv => insertTerm kv.1 kv.2 acc) []

/-- Exact span (max exponent - min exponent) of a normalized Laurent polynomial. -/
def span (p : LPoly) : Nat :=
  match norm p with
  | [] => 0
  | (lo, _) :: rest =>
    let hi := rest.foldl (fun _ kv => kv.1) lo
    (hi - lo).toNat

/-! ### Structural `cons` Lemmas -/

theorem add_nil (q : LPoly) : add [] q = q := rfl
theorem add_cons (x : Int × Int) (p q : LPoly) : add (x :: p) q = x :: add p q := rfl
theorem neg_nil : neg [] = [] := rfl
theorem neg_cons (k c : Int) (p : LPoly) : neg ((k, c) :: p) = (k, -c) :: neg p := rfl
theorem scale_nil (a : Int) : scale a [] = [] := rfl
theorem scale_cons (a k c : Int) (p : LPoly) : scale a ((k, c) :: p) = (k, a * c) :: scale a p := rfl
theorem shift_nil (s : Int) : shift s [] = [] := rfl
theorem shift_cons (s k c : Int) (p : LPoly) : shift s ((k, c) :: p) = (k + s, c) :: shift s p := rfl
theorem mirror_nil : mirror [] = [] := rfl
theorem mirror_cons (k c : Int) (p : LPoly) : mirror ((k, c) :: p) = (-k, c) :: mirror p := rfl
theorem substT_nil : substT [] = [] := rfl
theorem substT_cons (k c : Int) (p : LPoly) : substT ((k, c) :: p) = (-4 * k, c) :: substT p := rfl
theorem mul_nil (q : LPoly) : mul [] q = [] := rfl
theorem mul_cons (k c : Int) (p q : LPoly) :
    mul ((k, c) :: p) q = add (scale c (shift k q)) (mul p q) := by
  simp only [mul, add, scale, shift, List.flatMap_cons]
  congr 1
  induction q with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k2, c2⟩
    simp only [List.map_cons, ih]
    have h : k + k2 = k2 + k := by omega
    rw [h]

/-! ### Core Coefficient & Ring Laws -/

theorem eqv_refl (p : LPoly) : Eqv p p := fun _ => rfl

theorem eqv_symm {p q : LPoly} (h : Eqv p q) : Eqv q p := fun e => (h e).symm

theorem eqv_trans {p q r : LPoly} (h1 : Eqv p q) (h2 : Eqv q r) : Eqv p r :=
  fun e => (h1 e).trans (h2 e)

theorem coeff_nil (e : Int) : coeff [] e = 0 := rfl

theorem coeff_cons (k c : Int) (p : LPoly) (e : Int) :
    coeff ((k, c) :: p) e = (if k = e then c else 0) + coeff p e := by
  simp only [coeff, List.foldr_cons]
  split <;> omega

theorem coeff_zero (e : Int) : coeff zero e = 0 := rfl

theorem coeff_one (e : Int) : coeff one e = if (0 : Int) = e then 1 else 0 := by
  rw [one, coeff_cons, coeff_nil]; omega

theorem coeff_mono (k c e : Int) : coeff (mono k c) e = if k = e then c else 0 := by
  rw [mono, coeff_cons, coeff_nil]; omega

theorem coeff_add (p q : LPoly) (e : Int) : coeff (add p q) e = coeff p e + coeff q e := by
  induction p with
  | nil => rw [add_nil, coeff_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, coeff_cons, coeff_cons, ih]
    omega

theorem coeff_neg (p : LPoly) (e : Int) : coeff (neg p) e = -(coeff p e) := by
  induction p with
  | nil => rw [neg_nil, coeff_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [neg_cons, coeff_cons, coeff_cons, ih]
    split <;> omega

theorem coeff_scale (a : Int) (p : LPoly) (e : Int) : coeff (scale a p) e = a * coeff p e := by
  induction p with
  | nil => rw [scale_nil, coeff_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [scale_cons, coeff_cons, coeff_cons, ih]
    split <;> simp [Int.mul_add]

theorem coeff_shift (s : Int) (p : LPoly) (e : Int) : coeff (shift s p) e = coeff p (e - s) := by
  induction p with
  | nil => rw [shift_nil, coeff_nil, coeff_nil]
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, coeff_cons, coeff_cons, ih]
    by_cases h : k + s = e
    · have h2 : k = e - s := by omega
      rw [ite_t h, ite_t h2]
    · have h2 : k ≠ e - s := by omega
      rw [ite_f h, ite_f h2]

theorem coeff_mirror (p : LPoly) (e : Int) : coeff (mirror p) e = coeff p (-e) := by
  induction p with
  | nil => rw [mirror_nil, coeff_nil, coeff_nil]
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [mirror_cons, coeff_cons, coeff_cons, ih]
    by_cases h : -k = e
    · have h2 : k = -e := by omega
      rw [ite_t h, ite_t h2]
    · have h2 : k ≠ -e := by omega
      rw [ite_f h, ite_f h2]

theorem add_comm_eqv (p q : LPoly) : Eqv (add p q) (add q p) := by
  intro e; rw [coeff_add, coeff_add]; omega

theorem add_assoc_eqv (p q r : LPoly) : Eqv (add (add p q) r) (add p (add q r)) := by
  intro e; simp only [coeff_add]; omega

theorem add_zero_eqv (p : LPoly) : Eqv (add p zero) p := by
  intro e; rw [coeff_add, coeff_zero]; omega

theorem add_neg_eqv (p : LPoly) : Eqv (add p (neg p)) zero := by
  intro e; rw [coeff_add, coeff_neg, coeff_zero]; omega

theorem shift_zero_eqv (p : LPoly) : Eqv (shift 0 p) p := by
  intro e; rw [coeff_shift]; simp

theorem shift_shift_eqv (s t : Int) (p : LPoly) : Eqv (shift s (shift t p)) (shift (s + t) p) := by
  intro e
  rw [coeff_shift, coeff_shift, coeff_shift]
  have h : e - s - t = e - (s + t) := by omega
  rw [h]

theorem shift_add_eqv (s : Int) (p q : LPoly) : Eqv (shift s (add p q)) (add (shift s p) (shift s q)) := by
  intro e
  rw [coeff_shift, coeff_add, coeff_add, coeff_shift, coeff_shift]

theorem mirror_mirror (p : LPoly) : mirror (mirror p) = p := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [mirror_cons, mirror_cons, Int.neg_neg, ih]

theorem mirror_add (p q : LPoly) : mirror (add p q) = add (mirror p) (mirror q) := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, mirror_cons, mirror_cons, add_cons, ih]

theorem mirror_scale (a : Int) (p : LPoly) : mirror (scale a p) = scale a (mirror p) := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [scale_cons, mirror_cons, mirror_cons, scale_cons, ih]

theorem mirror_shift (s : Int) (p : LPoly) : mirror (shift s p) = shift (-s) (mirror p) := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, mirror_cons, mirror_cons, shift_cons, ih]
    have h : -(k + s) = -k + -s := by omega
    rw [h]

theorem mirror_mul (p q : LPoly) : mirror (mul p q) = mul (mirror p) (mirror q) := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k1, c1⟩
    rw [mul_cons, mirror_add, mirror_scale, mirror_shift, ih, mirror_cons, mul_cons]

theorem coeff_mul_cons (k c : Int) (p q : LPoly) (e : Int) :
    coeff (mul ((k, c) :: p) q) e = c * coeff q (e - k) + coeff (mul p q) e := by
  rw [mul_cons, coeff_add, coeff_scale, coeff_shift]

theorem mul_add_eqv (p q r : LPoly) : Eqv (mul p (add q r)) (add (mul p q) (mul p r)) := by
  intro e
  induction p with
  | nil => rw [mul_nil, mul_nil, mul_nil, coeff_add, coeff_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [coeff_mul_cons, coeff_add, coeff_add, coeff_mul_cons, coeff_mul_cons, ih, coeff_add, Int.mul_add]
    omega

theorem add_mul_eqv (p q r : LPoly) : Eqv (mul (add p q) r) (add (mul p r) (mul q r)) := by
  intro e
  induction p with
  | nil => rw [add_nil, mul_nil, coeff_add, coeff_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, coeff_mul_cons, coeff_add, coeff_mul_cons, ih, coeff_add]
    omega

theorem mul_one_left_eqv (p : LPoly) : Eqv (mul one p) p := by
  intro e
  rw [one, coeff_mul_cons, mul_nil, coeff_nil]
  simp

theorem substT_add (p q : LPoly) : substT (add p q) = add (substT p) (substT q) := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, substT_cons, substT_cons, add_cons, ih]

theorem substT_shift (s : Int) (p : LPoly) : substT (shift s p) = shift (-4 * s) (substT p) := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, substT_cons, substT_cons, shift_cons, ih]
    have h : -4 * (k + s) = -4 * k + -4 * s := by omega
    rw [h]

theorem coeff_substT (p : LPoly) (e : Int) :
    coeff (substT p) (-4 * e) = coeff p e := by
  induction p with
  | nil => rw [substT_nil, coeff_nil, coeff_nil]
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [substT_cons, coeff_cons, coeff_cons, ih]
    by_cases h : k = e
    · subst h; simp
    · have h2 : -4 * k ≠ -4 * e := by omega
      simp [h, h2]

theorem coeff_substT_nondiv4 (p : LPoly) (e : Int) (h : e % 4 ≠ 0) :
    coeff (substT p) e = 0 := by
  induction p with
  | nil => rw [substT_nil, coeff_nil]
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [substT_cons, coeff_cons, ih]
    have hne : -4 * k ≠ e := by omega
    simp [hne]

/-! ### Evaluation Homomorphism Theorems (t = 1, t = -1, V'(1), t = i ∈ Z[i]) -/

theorem evalAtOne_nil : evalAtOne [] = 0 := rfl
theorem evalAtOne_cons (k c : Int) (p : LPoly) : evalAtOne ((k, c) :: p) = c + evalAtOne p := rfl

theorem evalAtOne_add (p q : LPoly) : evalAtOne (add p q) = evalAtOne p + evalAtOne q := by
  induction p with
  | nil => rw [add_nil, evalAtOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, evalAtOne_cons, evalAtOne_cons, ih]; omega

theorem evalAtOne_neg (p : LPoly) : evalAtOne (neg p) = -(evalAtOne p) := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [neg_cons, evalAtOne_cons, evalAtOne_cons, ih]; omega

theorem evalAtOne_scale (a : Int) (p : LPoly) : evalAtOne (scale a p) = a * evalAtOne p := by
  induction p with
  | nil => rw [scale_nil, evalAtOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [scale_cons, evalAtOne_cons, evalAtOne_cons, ih, Int.mul_add]

theorem evalAtOne_shift (s : Int) (p : LPoly) : evalAtOne (shift s p) = evalAtOne p := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, evalAtOne_cons, evalAtOne_cons, ih]

theorem evalAtOne_mirror (p : LPoly) : evalAtOne (mirror p) = evalAtOne p := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [mirror_cons, evalAtOne_cons, evalAtOne_cons, ih]

theorem evalAtOne_mul (p q : LPoly) : evalAtOne (mul p q) = evalAtOne p * evalAtOne q := by
  induction p with
  | nil => rw [mul_nil, evalAtOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k1, c1⟩
    rw [mul_cons, evalAtOne_add, evalAtOne_scale, evalAtOne_shift, ih, evalAtOne_cons, Int.add_mul]

theorem negOnePow_add (a b : Int) : negOnePow (a + b) = negOnePow a * negOnePow b := by
  simp only [negOnePow]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
    simp [ha, hb, hab]

theorem negOnePow_neg (a : Int) : negOnePow (-a) = negOnePow a := by
  simp only [negOnePow]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha <;>
    (have hna : (-a) % 2 = a % 2 := by omega) <;>
    simp [ha, hna]

theorem evalAtNegOne_nil : evalAtNegOne [] = 0 := rfl
theorem evalAtNegOne_cons (k c : Int) (p : LPoly) :
    evalAtNegOne ((k, c) :: p) = negOnePow k * c + evalAtNegOne p := rfl

theorem evalAtNegOne_add (p q : LPoly) : evalAtNegOne (add p q) = evalAtNegOne p + evalAtNegOne q := by
  induction p with
  | nil => rw [add_nil, evalAtNegOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, evalAtNegOne_cons, evalAtNegOne_cons, ih]; omega

theorem evalAtNegOne_scale (a : Int) (p : LPoly) :
    evalAtNegOne (scale a p) = a * evalAtNegOne p := by
  induction p with
  | nil => rw [scale_nil, evalAtNegOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [scale_cons, evalAtNegOne_cons, evalAtNegOne_cons, ih, Int.mul_add]
    have h : negOnePow k * (a * c) = a * (negOnePow k * c) := by
      rw [← Int.mul_assoc, Int.mul_comm (negOnePow k) a, Int.mul_assoc]
    rw [h]

theorem evalAtNegOne_shift (s : Int) (p : LPoly) :
    evalAtNegOne (shift s p) = negOnePow s * evalAtNegOne p := by
  induction p with
  | nil => rw [shift_nil, evalAtNegOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, evalAtNegOne_cons, evalAtNegOne_cons, ih, negOnePow_add, Int.mul_add]
    have h : negOnePow k * negOnePow s * c = negOnePow s * (negOnePow k * c) := by
      rw [Int.mul_comm (negOnePow k) (negOnePow s), Int.mul_assoc]
    rw [h]

theorem evalAtNegOne_mirror (p : LPoly) : evalAtNegOne (mirror p) = evalAtNegOne p := by
  induction p with
  | nil => rfl
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [mirror_cons, evalAtNegOne_cons, evalAtNegOne_cons, ih, negOnePow_neg]

theorem evalAtNegOne_mul (p q : LPoly) : evalAtNegOne (mul p q) = evalAtNegOne p * evalAtNegOne q := by
  induction p with
  | nil => rw [mul_nil, evalAtNegOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k1, c1⟩
    rw [mul_cons, evalAtNegOne_add, evalAtNegOne_scale, evalAtNegOne_shift, ih, evalAtNegOne_cons, Int.add_mul]
    have h : c1 * (negOnePow k1 * evalAtNegOne q) = negOnePow k1 * c1 * evalAtNegOne q := by
      rw [← Int.mul_assoc, Int.mul_comm c1 (negOnePow k1)]
    rw [h]

theorem evalDerivAtOne_nil : evalDerivAtOne [] = 0 := rfl
theorem evalDerivAtOne_cons (k c : Int) (p : LPoly) :
    evalDerivAtOne ((k, c) :: p) = k * c + evalDerivAtOne p := rfl

theorem evalDerivAtOne_add (p q : LPoly) :
    evalDerivAtOne (add p q) = evalDerivAtOne p + evalDerivAtOne q := by
  induction p with
  | nil => rw [add_nil, evalDerivAtOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, evalDerivAtOne_cons, evalDerivAtOne_cons, ih]; omega

theorem evalDerivAtOne_scale (a : Int) (p : LPoly) :
    evalDerivAtOne (scale a p) = a * evalDerivAtOne p := by
  induction p with
  | nil => rw [scale_nil, evalDerivAtOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [scale_cons, evalDerivAtOne_cons, evalDerivAtOne_cons, ih, Int.mul_add]
    have h : k * (a * c) = a * (k * c) := by
      rw [← Int.mul_assoc, Int.mul_comm k a, Int.mul_assoc]
    rw [h]

theorem evalDerivAtOne_shift (s : Int) (p : LPoly) :
    evalDerivAtOne (shift s p) = evalDerivAtOne p + s * evalAtOne p := by
  induction p with
  | nil => rw [shift_nil, evalDerivAtOne_nil, evalAtOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, evalDerivAtOne_cons, evalDerivAtOne_cons, evalAtOne_cons, ih, Int.add_mul, Int.mul_add]
    omega

/-- Product rule for first derivative at `t = 1`: `(p * q)'(1) = p'(1)*q(1) + p(1)*q'(1)`. -/
theorem evalDerivAtOne_mul (p q : LPoly) :
    evalDerivAtOne (mul p q) = evalDerivAtOne p * evalAtOne q + evalAtOne p * evalDerivAtOne q := by
  induction p with
  | nil => rw [mul_nil, evalDerivAtOne_nil, evalAtOne_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k1, c1⟩
    rw [mul_cons, evalDerivAtOne_add, evalDerivAtOne_scale, evalDerivAtOne_shift, ih]
    rw [evalDerivAtOne_cons, evalAtOne_cons, Int.mul_add, Int.add_mul, Int.add_mul]
    have h : c1 * (k1 * evalAtOne q) = k1 * c1 * evalAtOne q := by
      rw [← Int.mul_assoc, Int.mul_comm c1 k1]
    rw [h]
    omega

theorem iPow_add_re (a b : Int) :
    iPowRe (a + b) = iPowRe a * iPowRe b - iPowIm a * iPowIm b := by
  simp only [iPowRe, iPowIm]
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    (have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega) <;>
    simp [ha, hb, hab]

theorem iPow_add_im (a b : Int) :
    iPowIm (a + b) = iPowRe a * iPowIm b + iPowIm a * iPowRe b := by
  simp only [iPowRe, iPowIm]
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    (have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega) <;>
    simp [ha, hb, hab]

theorem evalAtIRe_nil : evalAtIRe [] = 0 := rfl
theorem evalAtIRe_cons (k c : Int) (p : LPoly) :
    evalAtIRe ((k, c) :: p) = iPowRe k * c + evalAtIRe p := rfl
theorem evalAtIIm_nil : evalAtIIm [] = 0 := rfl
theorem evalAtIIm_cons (k c : Int) (p : LPoly) :
    evalAtIIm ((k, c) :: p) = iPowIm k * c + evalAtIIm p := rfl

theorem evalAtIRe_add (p q : LPoly) : evalAtIRe (add p q) = evalAtIRe p + evalAtIRe q := by
  induction p with
  | nil => rw [add_nil, evalAtIRe_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, evalAtIRe_cons, evalAtIRe_cons, ih]; omega

theorem evalAtIIm_add (p q : LPoly) : evalAtIIm (add p q) = evalAtIIm p + evalAtIIm q := by
  induction p with
  | nil => rw [add_nil, evalAtIIm_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [add_cons, evalAtIIm_cons, evalAtIIm_cons, ih]; omega

theorem evalAtIRe_scale (a : Int) (p : LPoly) : evalAtIRe (scale a p) = a * evalAtIRe p := by
  induction p with
  | nil => rw [scale_nil, evalAtIRe_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [scale_cons, evalAtIRe_cons, evalAtIRe_cons, ih, Int.mul_add]
    have h : iPowRe k * (a * c) = a * (iPowRe k * c) := by
      rw [← Int.mul_assoc, Int.mul_comm (iPowRe k) a, Int.mul_assoc]
    rw [h]

theorem evalAtIIm_scale (a : Int) (p : LPoly) : evalAtIIm (scale a p) = a * evalAtIIm p := by
  induction p with
  | nil => rw [scale_nil, evalAtIIm_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [scale_cons, evalAtIIm_cons, evalAtIIm_cons, ih, Int.mul_add]
    have h : iPowIm k * (a * c) = a * (iPowIm k * c) := by
      rw [← Int.mul_assoc, Int.mul_comm (iPowIm k) a, Int.mul_assoc]
    rw [h]

theorem evalAtIRe_shift (s : Int) (p : LPoly) :
    evalAtIRe (shift s p) = iPowRe s * evalAtIRe p - iPowIm s * evalAtIIm p := by
  induction p with
  | nil => rw [shift_nil, evalAtIRe_nil, evalAtIIm_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, evalAtIRe_cons, evalAtIRe_cons, evalAtIIm_cons, ih, iPow_add_re, Int.sub_mul,
      Int.mul_add, Int.mul_add]
    have h1 : iPowRe k * iPowRe s * c = iPowRe s * (iPowRe k * c) := by
      rw [Int.mul_comm (iPowRe k) (iPowRe s), Int.mul_assoc]
    have h2 : iPowIm k * iPowIm s * c = iPowIm s * (iPowIm k * c) := by
      rw [Int.mul_comm (iPowIm k) (iPowIm s), Int.mul_assoc]
    rw [h1, h2]
    omega

theorem evalAtIIm_shift (s : Int) (p : LPoly) :
    evalAtIIm (shift s p) = iPowRe s * evalAtIIm p + iPowIm s * evalAtIRe p := by
  induction p with
  | nil => rw [shift_nil, evalAtIRe_nil, evalAtIIm_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k, c⟩
    rw [shift_cons, evalAtIIm_cons, evalAtIIm_cons, evalAtIRe_cons, ih, iPow_add_im, Int.add_mul,
      Int.mul_add, Int.mul_add]
    have h1 : iPowRe k * iPowIm s * c = iPowIm s * (iPowRe k * c) := by
      rw [Int.mul_comm (iPowRe k) (iPowIm s), Int.mul_assoc]
    have h2 : iPowIm k * iPowRe s * c = iPowRe s * (iPowIm k * c) := by
      rw [Int.mul_comm (iPowIm k) (iPowRe s), Int.mul_assoc]
    rw [h1, h2]
    omega

/-- Exact Gaussian-integer Z[i] multiplicativity of `V(i)`: real part. -/
theorem evalAtI_mul_re (p q : LPoly) :
    evalAtIRe (mul p q) = evalAtIRe p * evalAtIRe q - evalAtIIm p * evalAtIIm q := by
  induction p with
  | nil => rw [mul_nil, evalAtIRe_nil, evalAtIIm_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k1, c1⟩
    rw [mul_cons, evalAtIRe_add, evalAtIRe_scale, evalAtIRe_shift, ih]
    rw [evalAtIRe_cons, evalAtIIm_cons, Int.mul_sub, Int.add_mul, Int.add_mul]
    have h1 : c1 * (iPowRe k1 * evalAtIRe q) = iPowRe k1 * c1 * evalAtIRe q := by
      rw [← Int.mul_assoc, Int.mul_comm c1 (iPowRe k1)]
    have h2 : c1 * (iPowIm k1 * evalAtIIm q) = iPowIm k1 * c1 * evalAtIIm q := by
      rw [← Int.mul_assoc, Int.mul_comm c1 (iPowIm k1)]
    rw [h1, h2]
    omega

/-- Exact Gaussian-integer Z[i] multiplicativity of `V(i)`: imaginary part. -/
theorem evalAtI_mul_im (p q : LPoly) :
    evalAtIIm (mul p q) = evalAtIRe p * evalAtIIm q + evalAtIIm p * evalAtIRe q := by
  induction p with
  | nil => rw [mul_nil, evalAtIRe_nil, evalAtIIm_nil]; omega
  | cons kv tl ih =>
    rcases kv with ⟨k1, c1⟩
    rw [mul_cons, evalAtIIm_add, evalAtIIm_scale, evalAtIIm_shift, ih]
    rw [evalAtIRe_cons, evalAtIIm_cons, Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : c1 * (iPowRe k1 * evalAtIIm q) = iPowRe k1 * c1 * evalAtIIm q := by
      rw [← Int.mul_assoc, Int.mul_comm c1 (iPowRe k1)]
    have h2 : c1 * (iPowIm k1 * evalAtIRe q) = iPowIm k1 * c1 * evalAtIRe q := by
      rw [← Int.mul_assoc, Int.mul_comm c1 (iPowIm k1)]
    rw [h1, h2]
    omega

end LPoly

/-! ## Part B: Universal Algebraic Reidemeister I, II, III Invariance & Connected Sums -/

open LPoly

/-- The Kauffman loop value `d = -A^2 - A^(-2)`. -/
def kauffmanD : LPoly := [(-2, -1), (2, -1)]

/-- Writhe normalization factor `(-A^3)^(-w) = (-1)^w * A^(-3w)`. -/
def writheNorm (w : Int) (p : LPoly) : LPoly :=
  scale (negOnePow w) (shift (-3 * w) p)

/-- Local 4-state Kauffman bracket expansion of a Reidemeister II bigon with external tangles `tPar` and `tCap`. -/
def r2Bracket (tPar tCap : LPoly) : LPoly :=
  add (add (shift 2 tCap) tPar) (add (mul kauffmanD tCap) (shift (-2) tCap))

/-- Local 2-state Kauffman bracket of a positive Reidemeister I kink on tangle `t`. -/
def r1PosBracket (t : LPoly) : LPoly :=
  add (shift 1 (mul kauffmanD t)) (shift (-1) t)

/-- Local 2-state Kauffman bracket of a negative Reidemeister I kink on tangle `t`. -/
def r1NegBracket (t : LPoly) : LPoly :=
  add (shift 1 t) (shift (-1) (mul kauffmanD t))

theorem coeff_mul_kauffmanD (p : LPoly) (e : Int) :
    coeff (mul kauffmanD p) e = -(coeff p (e + 2)) - coeff p (e - 2) := by
  rw [kauffmanD, coeff_mul_cons, coeff_mul_cons, mul_nil, coeff_nil]
  have h1 : e - -2 = e + 2 := by omega
  rw [h1]
  omega

/-- Universal Reidemeister II algebraic cancellation: `A^2 + d + A^(-2) = 0`. -/
theorem reidemeister_II_algebraic_cancellation :
    Eqv (add (add [(2, 1)] kauffmanD) [(-2, 1)]) zero := by
  intro e
  rw [kauffmanD, coeff_add, coeff_add, coeff_cons, coeff_nil, coeff_cons, coeff_cons, coeff_nil,
    coeff_cons, coeff_nil, coeff_zero]
  by_cases h1 : (2 : Int) = e
  · subst h1; simp
  · by_cases h2 : (-2 : Int) = e
    · subst h2; simp
    · simp [h1, h2]

/-- Universal Reidemeister II invariance for ALL external tangles `tPar` and `tCap`. -/
theorem reidemeister_II_universal_invariance (tPar tCap : LPoly) :
    Eqv (r2Bracket tPar tCap) tPar := by
  intro e
  rw [r2Bracket, coeff_add, coeff_add, coeff_add, coeff_shift, coeff_shift, coeff_mul_kauffmanD]
  have h1 : e - -2 = e + 2 := by omega
  rw [h1]
  omega

/-- Exact positive Reidemeister I kink factor: `A * d + A^(-1) = -A^3`. -/
theorem reidemeister_I_pos_twist_factor :
    Eqv (add (shift 1 kauffmanD) [(-1, 1)]) [(3, -1)] := by
  intro e
  rw [kauffmanD, coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil, coeff_cons, coeff_nil,
    coeff_cons, coeff_nil]
  by_cases h1 : (-1 : Int) = e
  · subst h1; simp
  · by_cases h2 : (3 : Int) = e
    · subst h2; simp
    · have ha : (-2 : Int) ≠ e - 1 := by omega
      have hb : (2 : Int) ≠ e - 1 := by omega
      simp [h1, h2, ha, hb]

/-- Exact negative Reidemeister I kink factor: `A + A^(-1) * d = -A^(-3)`. -/
theorem reidemeister_I_neg_twist_factor :
    Eqv (add [(1, 1)] (shift (-1) kauffmanD)) [(-3, -1)] := by
  intro e
  rw [kauffmanD, coeff_add, coeff_shift, coeff_cons, coeff_nil, coeff_cons, coeff_cons, coeff_nil,
    coeff_cons, coeff_nil]
  by_cases h1 : (1 : Int) = e
  · subst h1; simp
  · by_cases h2 : (-3 : Int) = e
    · subst h2; simp
    · have ha : (-2 : Int) ≠ e - -1 := by omega
      have hb : (2 : Int) ≠ e - -1 := by omega
      rw [ite_f h1, ite_f h2, ite_f ha, ite_f hb]
      omega

/-- Universal positive Reidemeister I bracket law: `<pos kink(T)> = -A^3 * <T>` for ALL `T`. -/
theorem reidemeister_I_pos_bracket (t : LPoly) :
    Eqv (r1PosBracket t) (scale (-1) (shift 3 t)) := by
  intro e
  rw [r1PosBracket, coeff_add, coeff_shift, coeff_shift, coeff_mul_kauffmanD, coeff_scale, coeff_shift]
  have h1 : e - 1 + 2 = e + 1 := by omega
  have h2 : e - 1 - 2 = e - 3 := by omega
  have h3 : e - -1 = e + 1 := by omega
  rw [h1, h2, h3]
  omega

/-- Universal negative Reidemeister I bracket law: `<neg kink(T)> = -A^(-3) * <T>` for ALL `T`. -/
theorem reidemeister_I_neg_bracket (t : LPoly) :
    Eqv (r1NegBracket t) (scale (-1) (shift (-3) t)) := by
  intro e
  rw [r1NegBracket, coeff_add, coeff_shift, coeff_shift, coeff_mul_kauffmanD, coeff_scale, coeff_shift]
  have h1 : e - -1 + 2 = e + 3 := by omega
  have h2 : e - -1 - 2 = e - 1 := by omega
  have h3 : e - -3 = e + 3 := by omega
  rw [h1, h2, h3]
  omega

/-- Universal writhe-normalized Reidemeister I invariance (positive kink) for ALL `t : LPoly`, `w : Int`. -/
theorem reidemeister_I_pos_writhe_invariance (w : Int) (t : LPoly) :
    Eqv (writheNorm (w + 1) (r1PosBracket t)) (writheNorm w t) := by
  intro e
  rw [writheNorm, writheNorm, coeff_scale, coeff_shift, coeff_scale, coeff_shift]
  rw [reidemeister_I_pos_bracket t (e - -3 * (w + 1)), coeff_scale, coeff_shift]
  have hexp : e - -3 * (w + 1) - 3 = e - -3 * w := by omega
  have hsgn : negOnePow (w + 1) * (-1) = negOnePow w := by
    rw [negOnePow_add]
    have h1 : negOnePow 1 = -1 := by decide
    rw [h1]
    omega
  rw [hexp, ← Int.mul_assoc, hsgn]

/-- Universal writhe-normalized Reidemeister I invariance (negative kink) for ALL `t : LPoly`, `w : Int`. -/
theorem reidemeister_I_neg_writhe_invariance (w : Int) (t : LPoly) :
    Eqv (writheNorm (w - 1) (r1NegBracket t)) (writheNorm w t) := by
  intro e
  rw [writheNorm, writheNorm, coeff_scale, coeff_shift, coeff_scale, coeff_shift]
  rw [reidemeister_I_neg_bracket t (e - -3 * (w - 1)), coeff_scale, coeff_shift]
  have hexp : e - -3 * (w - 1) - -3 = e - -3 * w := by omega
  have hsgn : negOnePow (w - 1) * (-1) = negOnePow w := by
    have hw : w - 1 = w + (-1) := by omega
    rw [hw, negOnePow_add]
    have h1 : negOnePow (-1) = -1 := by decide
    rw [h1]
    omega
  rw [hexp, ← Int.mul_assoc, hsgn]

/-- Universal Reidemeister III invariance via Kauffman's skein + R2 reduction for ALL external tangles. -/
theorem reidemeister_III_skein_invariance (tA tB tCapL tCapR : LPoly) :
    Eqv (add (shift 1 (r2Bracket tA tCapL)) (shift (-1) tB))
        (add (shift 1 (r2Bracket tA tCapR)) (shift (-1) tB)) := by
  intro e
  simp only [coeff_add, coeff_shift]
  rw [reidemeister_II_universal_invariance tA tCapL (e - 1)]
  rw [reidemeister_II_universal_invariance tA tCapR (e - 1)]

/-- Connected-sum multiplicativity of writhe-normalized Kauffman brackets:
    `f_{K1 # K2}(A) = f_{K1}(A) * f_{K2}(A)` for ALL brackets `b1, b2` and writhes `w1, w2`. -/
theorem connected_sum_multiplicativity (w1 w2 : Int) (b1 b2 : LPoly) :
    Eqv (writheNorm (w1 + w2) (mul b1 b2)) (mul (writheNorm w1 b1) (writheNorm w2 b2)) := by
  intro e
  induction b1 with
  | nil =>
    rw [writheNorm, writheNorm, mul_nil, shift_nil, scale_nil, shift_nil, scale_nil, mul_nil]
  | cons kv tl ih =>
    rcases kv with ⟨k1, c1⟩
    rw [writheNorm, coeff_scale, coeff_shift, coeff_mul_cons, Int.mul_add]
    have h_ih : negOnePow (w1 + w2) * coeff (mul tl b2) (e - -3 * (w1 + w2)) =
        coeff (mul (writheNorm w1 tl) (writheNorm w2 b2)) e := by
      have h' := ih
      rw [writheNorm, coeff_scale, coeff_shift] at h'
      exact h'
    rw [h_ih]
    have h_lhs : writheNorm w1 ((k1, c1) :: tl) =
        (k1 + -3 * w1, negOnePow w1 * c1) :: writheNorm w1 tl := by
      rw [writheNorm, shift_cons, scale_cons, writheNorm]
    rw [h_lhs, coeff_mul_cons]
    congr 1
    rw [writheNorm, coeff_scale, coeff_shift, negOnePow_add]
    have hexp : e - -3 * (w1 + w2) - k1 = e - (k1 + -3 * w1) - -3 * w2 := by omega
    rw [hexp]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (negOnePow w2) c1]

/-- Connected sum preserves `V(1) = 1`, `V'(1) = 0`, and multiplies determinants `det(K1 # K2) = det(K1)*det(K2)`. -/
theorem connected_sum_invariants (v1 v2 : LPoly)
    (h1 : evalAtOne v1 = 1) (h2 : evalAtOne v2 = 1)
    (hd1 : evalDerivAtOne v1 = 0) (hd2 : evalDerivAtOne v2 = 0) :
    evalAtOne (mul v1 v2) = 1 ∧
    evalDerivAtOne (mul v1 v2) = 0 ∧
    (evalAtNegOne (mul v1 v2)).natAbs = (evalAtNegOne v1).natAbs * (evalAtNegOne v2).natAbs := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evalAtOne_mul, h1, h2]; rfl
  · rw [evalDerivAtOne_mul, hd1, hd2]; simp
  · rw [evalAtNegOne_mul, Int.natAbs_mul]

/-- Connected sum adds Arf invariants mod 2 via `V(i) ∈ {+1, -1}` in Z[i]. -/
theorem connected_sum_arf_product (v1 v2 : LPoly)
    (him1 : evalAtIIm v1 = 0) (him2 : evalAtIIm v2 = 0) :
    evalAtIIm (mul v1 v2) = 0 ∧ evalAtIRe (mul v1 v2) = evalAtIRe v1 * evalAtIRe v2 := by
  constructor
  · rw [evalAtI_mul_im, him1, him2]; simp
  · rw [evalAtI_mul_re, him1, him2]; simp

/-! ## Part C: Universal Torus Knot T(2, 2m+1) Infinite-Family Theorem (ALL m >= 1) -/

/-- Exact Kauffman bracket of the 2-strand braid closure `T(2, n)` by skein induction:
    `<T(2, 0)> = d`, `<T(2, n+1)> = A <T(2, n)> + A^(-1) (-A^(-3))^n`. -/
def torus2Bracket : Nat → LPoly
  | 0 => kauffmanD
  | n + 1 => add (shift 1 (torus2Bracket n)) [(-3 * (n : Int) - 1, negOnePow (n : Int))]

/-- Exact closed-form Jones polynomial `V_{T(2, 2m+1)}(t)` in `t`:
    `V_{T(2,1)}(t) = 1`, `V_{T(2, 2m+3)}(t) = t * V_{T(2, 2m+1)}(t) + t^(3m+3) - t^(3m+4)`. -/
def torus2Jones : Nat → LPoly
  | 0 => one
  | m + 1 => add (shift 1 (torus2Jones m)) [(3 * (m : Int) + 3, 1), (3 * (m : Int) + 4, -1)]

theorem negOnePow_odd_int (m : Int) : negOnePow (2 * m + 1) = -1 := by
  simp only [negOnePow]
  have h : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [ite_f h]

theorem negOnePow_even_int (m : Int) : negOnePow (2 * m) = 1 := by
  simp only [negOnePow]
  have h : (2 * m) % 2 = 0 := by omega
  rw [ite_t h]

/-- Base case `m = 0`: `<T(2, 1)> = -A^3` (positive kink on unknot). -/
theorem torus2_bracket_1 : Eqv (torus2Bracket 1) [(3, -1)] := by
  intro e
  rw [torus2Bracket, torus2Bracket, kauffmanD, coeff_add, coeff_shift, coeff_cons, coeff_cons,
    coeff_nil, coeff_cons, coeff_nil, coeff_cons, coeff_nil]
  have h0 : negOnePow ((0 : Nat) : Int) = 1 := by decide
  rw [h0]
  by_cases h1 : (-1 : Int) = e
  · subst h1; simp
  · by_cases h2 : (3 : Int) = e
    · subst h2; simp
    · have ha : (-2 : Int) ≠ e - 1 := by omega
      have hb : (2 : Int) ≠ e - 1 := by omega
      have hc : -3 * ((0 : Nat) : Int) - 1 ≠ e := by omega
      rw [ite_f h2, ite_f ha, ite_f hb, ite_f hc]
      omega

/-- Two-step skein recurrence for `<T(2, 2m+3)>` from `<T(2, 2m+1)>`:
    `<T(2, 2m+3)> = A^2 <T(2, 2m+1)> - A^(-6m-3) + A^(-6m-7)`. -/
theorem torus2_bracket_step2 (m : Nat) :
    Eqv (torus2Bracket (2 * m + 3))
        (add (shift 2 (torus2Bracket (2 * m + 1)))
             [(-6 * (m : Int) - 3, -1), (-6 * (m : Int) - 7, 1)]) := by
  intro e
  have hstep : torus2Bracket (2 * m + 3) =
      add (shift 1 (add (shift 1 (torus2Bracket (2 * m + 1)))
        [(-3 * ((2 * m + 1 : Nat) : Int) - 1, negOnePow ((2 * m + 1 : Nat) : Int))]))
        [(-3 * ((2 * m + 2 : Nat) : Int) - 1, negOnePow ((2 * m + 2 : Nat) : Int))] := rfl
  rw [hstep]
  rw [coeff_add, coeff_shift, coeff_add, coeff_shift, coeff_cons, coeff_nil, coeff_cons, coeff_nil]
  rw [coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil]
  have hc1 : ((2 * m + 1 : Nat) : Int) = 2 * (m : Int) + 1 := by omega
  have hc2 : ((2 * m + 2 : Nat) : Int) = 2 * ((m : Int) + 1) := by omega
  rw [hc1, hc2, negOnePow_odd_int (m : Int), negOnePow_even_int ((m : Int) + 1)]
  have e1 : e - 1 - 1 = e - 2 := by omega
  rw [e1]
  have h_eq1 : (-3 * (2 * (m : Int) + 1) - 1 = e - 1) ↔ (-6 * (m : Int) - 3 = e) := by omega
  have h_eq2 : (-3 * (2 * ((m : Int) + 1)) - 1 = e) ↔ (-6 * (m : Int) - 7 = e) := by omega
  by_cases ha : -6 * (m : Int) - 3 = e <;> by_cases hb : -6 * (m : Int) - 7 = e
  · omega
  · have ha' : -3 * (2 * (m : Int) + 1) - 1 = e - 1 := h_eq1.mpr ha
    have hb' : -3 * (2 * ((m : Int) + 1)) - 1 ≠ e := mt h_eq2.mp hb
    simp [ha, hb, ha', hb']
  · have ha' : -3 * (2 * (m : Int) + 1) - 1 ≠ e - 1 := mt h_eq1.mp ha
    have hb' : -3 * (2 * ((m : Int) + 1)) - 1 = e := h_eq2.mpr hb
    simp [ha, hb, ha', hb']
  · have ha' : -3 * (2 * (m : Int) + 1) - 1 ≠ e - 1 := mt h_eq1.mp ha
    have hb' : -3 * (2 * ((m : Int) + 1)) - 1 ≠ e := mt h_eq2.mp hb
    simp [ha, hb, ha', hb']

/-- Universal Torus Knot Closed-Form Theorem:
    For ALL `m : Nat`, the writhe-normalized Kauffman bracket of `T(2, 2m+1)` equals
    `V_{T(2, 2m+1)}(t)` under the Jones substitution `t = A^(-4)`! -/
theorem torus2_jones_closed_form (m : Nat) :
    Eqv (writheNorm (2 * (m : Int) + 1) (torus2Bracket (2 * m + 1)))
        (substT (torus2Jones m)) := by
  induction m with
  | zero =>
    intro e
    rw [writheNorm, coeff_scale, coeff_shift, torus2_bracket_1]
    have hodd0 : negOnePow (2 * ((0 : Nat) : Int) + 1) = -1 := by decide
    rw [hodd0, torus2Jones, one, substT_cons, substT_nil, coeff_cons, coeff_nil, coeff_cons, coeff_nil]
    by_cases h : (0 : Int) = e
    · subst h; simp
    · have h' : (3 : Int) ≠ e - -3 * (2 * ((0 : Nat) : Int) + 1) := by omega
      have h0 : (-4 * (0 : Int)) ≠ e := by omega
      rw [ite_f h', ite_f h0]
      omega
  | succ m ih =>
    intro e
    have h2m3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [h2m3, writheNorm, coeff_scale, coeff_shift, torus2_bracket_step2 m]
    rw [coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil]
    rw [negOnePow_odd_int ((m + 1 : Nat) : Int)]
    have ih_pt := ih (e + 4)
    rw [writheNorm, coeff_scale, coeff_shift, negOnePow_odd_int (m : Int)] at ih_pt
    have hexp : e - -3 * (2 * ((m + 1 : Nat) : Int) + 1) - 2 = e + 4 - -3 * (2 * (m : Int) + 1) := by omega
    rw [hexp]
    rw [torus2Jones, substT_add, substT_shift, substT_cons, substT_cons, substT_nil]
    rw [coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil]
    have he4 : e - -4 * 1 = e + 4 := by omega
    rw [he4, ← ih_pt]
    have h1 : (-6 * (m : Int) - 3 = e - -3 * (2 * ((m + 1 : Nat) : Int) + 1)) ↔
        (-4 * (3 * (m : Int) + 3) = e) := by omega
    have h2 : (-6 * (m : Int) - 7 = e - -3 * (2 * ((m + 1 : Nat) : Int) + 1)) ↔
        (-4 * (3 * (m : Int) + 4) = e) := by omega
    by_cases ha : -4 * (3 * (m : Int) + 3) = e <;> by_cases hb : -4 * (3 * (m : Int) + 4) = e
    · omega
    · have ha' : -6 * (m : Int) - 3 = e - -3 * (2 * ((m + 1 : Nat) : Int) + 1) := h1.mpr ha
      have hb' : -6 * (m : Int) - 7 ≠ e - -3 * (2 * ((m + 1 : Nat) : Int) + 1) := mt h2.mp hb
      rw [ite_t ha, ite_f hb, ite_t ha', ite_f hb']; omega
    · have ha' : -6 * (m : Int) - 3 ≠ e - -3 * (2 * ((m + 1 : Nat) : Int) + 1) := mt h1.mp ha
      have hb' : -6 * (m : Int) - 7 = e - -3 * (2 * ((m + 1 : Nat) : Int) + 1) := h2.mpr hb
      rw [ite_f ha, ite_t hb, ite_f ha', ite_t hb']; omega
    · have ha' : -6 * (m : Int) - 3 ≠ e - -3 * (2 * ((m + 1 : Nat) : Int) + 1) := mt h1.mp ha
      have hb' : -6 * (m : Int) - 7 ≠ e - -3 * (2 * ((m + 1 : Nat) : Int) + 1) := mt h2.mp hb
      rw [ite_f ha, ite_f hb, ite_f ha', ite_f hb']; omega

/-- For ALL `m : Nat`, `V_{T(2, 2m+1)}(1) = 1`. -/
theorem torus2_evalAtOne (m : Nat) : evalAtOne (torus2Jones m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [torus2Jones, evalAtOne_add, evalAtOne_shift, ih, evalAtOne_cons, evalAtOne_cons, evalAtOne_nil]
    omega

/-- For ALL `m : Nat`, `V_{T(2, 2m+1)}'(1) = 0` (universal Jones first-derivative vanishing). -/
theorem torus2_evalDerivAtOne (m : Nat) : evalDerivAtOne (torus2Jones m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [torus2Jones, evalDerivAtOne_add, evalDerivAtOne_shift, ih, torus2_evalAtOne m,
      evalDerivAtOne_cons, evalDerivAtOne_cons, evalDerivAtOne_nil]
    omega

/-- For ALL `m : Nat`, `V_{T(2, 2m+1)}(-1) = (-1)^m * (2m + 1)`. -/
theorem torus2_evalAtNegOne (m : Nat) :
    evalAtNegOne (torus2Jones m) = negOnePow (m : Int) * (2 * (m : Int) + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [torus2Jones, evalAtNegOne_add, evalAtNegOne_shift, ih,
      evalAtNegOne_cons, evalAtNegOne_cons, evalAtNegOne_nil]
    have h1 : negOnePow 1 = -1 := by decide
    have h3 : negOnePow (3 * (m : Int) + 3) = -negOnePow (m : Int) := by
      simp only [negOnePow]
      have hm : (m : Int) % 2 = 0 ∨ (m : Int) % 2 = 1 := by omega
      rcases hm with hm | hm
      · have h3m : (3 * (m : Int) + 3) % 2 ≠ 0 := by omega
        simp [hm, h3m]
      · have h3m : (3 * (m : Int) + 3) % 2 = 0 := by omega
        have hmn : (m : Int) % 2 ≠ 0 := by omega
        simp [hmn, h3m]
    have h4 : negOnePow (3 * (m : Int) + 4) = negOnePow (m : Int) := by
      simp only [negOnePow]
      have hm : (m : Int) % 2 = 0 ∨ (m : Int) % 2 = 1 := by omega
      rcases hm with hm | hm
      · have h4m : (3 * (m : Int) + 4) % 2 = 0 := by omega
        simp [hm, h4m]
      · have h4m : (3 * (m : Int) + 4) % 2 ≠ 0 := by omega
        have hmn : (m : Int) % 2 ≠ 0 := by omega
        simp [hmn, h4m]
    have hs : negOnePow ((m + 1 : Nat) : Int) = -negOnePow (m : Int) := by
      have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hm1, negOnePow_add, h1]
      omega
    rw [h1, h3, h4, hs]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast]
    have hpm : negOnePow (m : Int) = 1 ∨ negOnePow (m : Int) = -1 := by
      simp only [negOnePow]; split <;> simp
    rcases hpm with hpm | hpm <;> rw [hpm] <;> omega

/-- Universal Torus Knot Determinant Theorem: `det(T(2, 2m+1)) = |V(-1)| = 2m + 1` for ALL `m : Nat`. -/
theorem torus2_determinant (m : Nat) :
    (evalAtNegOne (torus2Jones m)).natAbs = 2 * m + 1 := by
  rw [torus2_evalAtNegOne m, Int.natAbs_mul]
  have h1 : (negOnePow (m : Int)).natAbs = 1 := by
    simp only [negOnePow]; split <;> decide
  rw [h1, Nat.one_mul]
  omega

/-- Lower support bound: `coeff (V_{T(2, 2m+1)}) e = 0` for all `e < m`. -/
theorem torus2_coeff_lt_min (m : Nat) (e : Int) (h : e < (m : Int)) :
    coeff (torus2Jones m) e = 0 := by
  induction m generalizing e with
  | zero =>
    rw [torus2Jones, coeff_one]
    have hne : (0 : Int) ≠ e := by omega
    simp [hne]
  | succ m ih =>
    rw [torus2Jones, coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil]
    have hprev := ih (e - 1) (by omega)
    have hne1 : 3 * (m : Int) + 3 ≠ e := by omega
    have hne2 : 3 * (m : Int) + 4 ≠ e := by omega
    rw [hprev]
    simp [hne1, hne2]

/-- Upper support bound: `coeff (V_{T(2, 2m+1)}) e = 0` for all `e > 3m + 1`. -/
theorem torus2_coeff_gt_max (m : Nat) (e : Int) (h : e > 3 * (m : Int) + 1) :
    coeff (torus2Jones m) e = 0 := by
  induction m generalizing e with
  | zero =>
    rw [torus2Jones, coeff_one]
    have hne : (0 : Int) ≠ e := by omega
    simp [hne]
  | succ m ih =>
    rw [torus2Jones, coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil]
    have hprev := ih (e - 1) (by omega)
    have hne1 : 3 * (m : Int) + 3 ≠ e := by omega
    have hne2 : 3 * (m : Int) + 4 ≠ e := by omega
    rw [hprev]
    simp [hne1, hne2]

/-- Exact minimum-degree leading coefficient: `coeff (V_{T(2, 2m+1)}) m = 1` for ALL `m : Nat`. -/
theorem torus2_coeff_min (m : Nat) : coeff (torus2Jones m) (m : Int) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [torus2Jones, coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil]
    have hsub : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
    have hne1 : 3 * (m : Int) + 3 ≠ ((m + 1 : Nat) : Int) := by omega
    have hne2 : 3 * (m : Int) + 4 ≠ ((m + 1 : Nat) : Int) := by omega
    rw [hsub, ih, ite_f hne1, ite_f hne2]
    omega

/-- Exact maximum-degree leading coefficient: `coeff (V_{T(2, 2m+1)}) (3m + 1) = -1` for ALL `m >= 1`. -/
theorem torus2_coeff_max (m : Nat) (hm : 1 ≤ m) :
    coeff (torus2Jones m) (3 * (m : Int) + 1) = -1 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [torus2Jones, coeff_add, coeff_shift, coeff_cons, coeff_cons, coeff_nil]
    have hgt : 3 * ((k + 1 : Nat) : Int) + 1 - 1 > 3 * (k : Int) + 1 := by omega
    have hprev := torus2_coeff_gt_max k (3 * ((k + 1 : Nat) : Int) + 1 - 1) hgt
    have hne1 : 3 * (k : Int) + 3 ≠ 3 * ((k + 1 : Nat) : Int) + 1 := by omega
    have heq2 : 3 * (k : Int) + 4 = 3 * ((k + 1 : Nat) : Int) + 1 := by omega
    rw [hprev, ite_f hne1, ite_t heq2]
    omega

/-- Universal Torus Knot Span Theorem:
    For ALL `m >= 1`, `V_{T(2, 2m+1)}` has exact minimum degree `m`, exact maximum degree `3m + 1`,
    and exact span `(3m + 1) - m = 2m + 1` (matching crossing number `2m + 1`). -/
theorem torus2_exact_span (m : Nat) (hm : 1 ≤ m) :
    coeff (torus2Jones m) (m : Int) ≠ 0 ∧
    coeff (torus2Jones m) (3 * (m : Int) + 1) ≠ 0 ∧
    (∀ e : Int, e < (m : Int) → coeff (torus2Jones m) e = 0) ∧
    (∀ e : Int, e > 3 * (m : Int) + 1 → coeff (torus2Jones m) e = 0) ∧
    (3 * (m : Int) + 1) - (m : Int) = 2 * (m : Int) + 1 := by
  refine ⟨?_, ?_, torus2_coeff_lt_min m, torus2_coeff_gt_max m, by omega⟩
  · rw [torus2_coeff_min m]; decide
  · rw [torus2_coeff_max m hm]; decide

/-- Universal Torus Knot Non-Triviality Theorem: `T(2, 2m+1)` is NON-TRIVIAL for ALL `m >= 1`. -/
theorem torus2_nontrivial (m : Nat) (hm : 1 ≤ m) :
    ¬ Eqv (torus2Jones m) one := by
  intro heqv
  have h1 := heqv (m : Int)
  rw [torus2_coeff_min m, coeff_one] at h1
  have hne : (0 : Int) ≠ (m : Int) := by omega
  simp [hne] at h1

/-- Universal Torus Knot Chirality Theorem: `T(2, 2m+1)` is CHIRAL (`V(t) ≠ V(t⁻¹)`) for ALL `m >= 1`. -/
theorem torus2_chiral (m : Nat) (hm : 1 ≤ m) :
    ¬ Eqv (torus2Jones m) (mirror (torus2Jones m)) := by
  intro heqv
  have h1 := heqv (m : Int)
  rw [torus2_coeff_min m, coeff_mirror] at h1
  have hlt : -(m : Int) < (m : Int) := by omega
  rw [torus2_coeff_lt_min m (-(m : Int)) hlt] at h1
  exact absurd h1 (by decide)

/-- Universal Torus Knot Pairwise Distinction Theorem:
    Distinct `T(2, 2m1+1)` and `T(2, 2m2+1)` have distinct Jones polynomials for ALL `m1 ≠ m2`. -/
theorem torus2_pairwise_distinct (m1 m2 : Nat) (hne : m1 ≠ m2) :
    ¬ Eqv (torus2Jones m1) (torus2Jones m2) := by
  intro heqv
  have hlt_or : m1 < m2 ∨ m2 < m1 := by omega
  rcases hlt_or with hlt | hlt
  · have h := heqv (m1 : Int)
    rw [torus2_coeff_min m1, torus2_coeff_lt_min m2 (m1 : Int) (by omega)] at h
    exact absurd h (by decide)
  · have h := heqv (m2 : Int)
    rw [torus2_coeff_min m2, torus2_coeff_lt_min m1 (m2 : Int) (by omega)] at h
    exact absurd h (by decide)

/-! ## Part D: Kernel-Verified Exact PD State-Sum Engine & Prime Knot Table -/

/-- A single 0-indexed Planar Diagram crossing `(a, b, c, d)` in CCW order. -/
structure Crossing where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq

/-- Lookup slot `s ∈ {0,1,2,3}` of a crossing. -/
def Crossing.slot (x : Crossing) : Nat → Nat
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => x.d

/-- Safe list indexing without `Array`/`Fin` kernel overhead. -/
def listGetD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

/-- Flatten a PD into its `4c` arc IDs (indexed by half-edge `h = 4*ci + sl`). -/
def flattenPD : List Crossing → List Nat
  | [] => []
  | cr :: rest => cr.a :: cr.b :: cr.c :: cr.d :: flattenPD rest

/-- Find the twin half-edge `h' ≠ selfH` with arc ID `targetArc` in flattened list `arcs`. -/
def findTwinAux (targetArc selfH : Nat) : Nat → List Nat → Nat
  | _, [] => selfH
  | idx, a :: rest =>
    if idx != selfH && a == targetArc then idx
    else findTwinAux targetArc selfH (idx + 1) rest

/-- Build the twin half-edge list of length `4 * pd.length`. -/
def buildTwinList (pd : List Crossing) : List Nat :=
  let arcs := flattenPD pd
  let rec go (idx : Nat) : List Nat → List Nat
    | [] => []
    | a :: rest => findTwinAux a idx 0 arcs :: go (idx + 1) rest
  go 0 arcs

/-- Partner half-edge inside the same crossing under bit `b` (0 = A-smoothing, 1 = B-smoothing). -/
def smoothPartner (state h : Nat) : Nat :=
  let ci := h / 4
  let sl := h % 4
  let base := 4 * ci
  if (state >>> ci) &&& 1 == 0 then
    match sl with
    | 0 => base + 1
    | 1 => base
    | 2 => base + 3
    | _ => base + 2
  else
    match sl with
    | 0 => base + 3
    | 3 => base
    | 1 => base + 2
    | _ => base + 1

/-- Follow one closed loop in the smoothed 2-regular graph, marking visited half-edges in a `Nat` bitmask. -/
def traceLoop (twins : List Nat) (state cur vis : Nat) : Nat → Nat
  | 0 => vis
  | fuel + 1 =>
    if (vis >>> cur) &&& 1 == 1 then vis
    else
      let vis1 := vis ||| (1 <<< cur)
      let p := smoothPartner state cur
      let vis2 := vis1 ||| (1 <<< p)
      let nxt := listGetD twins p p
      traceLoop twins state nxt vis2 fuel

/-- Count exact number of closed loops for smoothing bitmask `state`. -/
def countLoopsAux (twins : List Nat) (nh state : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | h + 1, vis, acc =>
    if (vis >>> h) &&& 1 == 1 then
      countLoopsAux twins nh state h vis acc
    else
      let vis' := traceLoop twins state h vis nh
      countLoopsAux twins nh state h vis' (acc + 1)

def countLoops (twins : List Nat) (nh state : Nat) : Nat :=
  countLoopsAux twins nh state nh 0 0

/-- Precompute normalized powers `d^k = (-A^2 - A^(-2))^k` as a `List LPoly`. -/
def dPowNorm : Nat → LPoly
  | 0 => [(0, 1)]
  | k + 1 => norm (mul kauffmanD (dPowNorm k))

def buildDTable (maxK : Nat) : List LPoly :=
  let rec go : Nat → List LPoly
    | 0 => []
    | k + 1 => go k ++ [dPowNorm k]
  go maxK

/-- Structurally-recursive linear-time merge of two strictly ascending normalized Laurent polynomials. -/
def mergeSortedAux : Nat → LPoly → LPoly → LPoly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (e1, c1) :: p', (e2, c2) :: q' =>
    if e1 < e2 then
      (e1, c1) :: mergeSortedAux fuel p' ((e2, c2) :: q')
    else if e2 < e1 then
      (e2, c2) :: mergeSortedAux fuel ((e1, c1) :: p') q'
    else
      let s := c1 + c2
      if s == 0 then mergeSortedAux fuel p' q' else (e1, s) :: mergeSortedAux fuel p' q'

def mergeSorted (p q : LPoly) : LPoly :=
  mergeSortedAux (p.length + q.length + 1) p q

/-- Binary-tree divide-and-conquer state-sum of depth `nc <= 8` (O(nc) WHNF stack depth!). -/
def evalStatesTree (twins : List Nat) (nh : Nat) (dTable : List LPoly) :
    Nat → Nat → Int → LPoly
  | 0, state, sh =>
    let loops := countLoops twins nh state
    let dPoly := listGetD dTable (loops - 1) []
    dPoly.map (fun kv => (kv.1 + sh, kv.2))
  | rem + 1, state, sh =>
    let bit := 1 <<< rem
    let left := evalStatesTree twins nh dTable rem state (sh + 1)
    let right := evalStatesTree twins nh dTable rem (state ||| bit) (sh - 1)
    mergeSorted left right

/-- Exact `2^c` Kauffman bracket state-sum directly from a Planar Diagram `pd`. -/
def pdKauffmanBracket (pd : List Crossing) : LPoly :=
  let nc := pd.length
  if nc == 0 then [(0, 1)]
  else
    let twins := buildTwinList pd
    let dTable := buildDTable (nc + 2)
    evalStatesTree twins (4 * nc) dTable nc 0 0

/-- Writhe-normalized Jones polynomial in `t` (`A = t^(-1/4)`) directly from `pd` and writhe `w`. -/
def pdJones (pd : List Crossing) (w : Int) : LPoly :=
  let brk := pdKauffmanBracket pd
  let sgn := negOnePow w
  let sh := -3 * w
  norm (brk.map (fun kv => (-(kv.1 + sh) / 4, sgn * kv.2)))

/-! ### Explicit 0-Indexed PD Codes for Flagship Prime Knots & Reidemeister Diagrams -/

def pd_0_1 : List Crossing := []
def pd_3_1 : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,0,3,5⟩]
def pd_3_1_mirror : List Crossing := [⟨0,1,2,3⟩, ⟨3,2,4,5⟩, ⟨5,4,1,0⟩]
def pd_4_1 : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,6⟩, ⟨6,7,3,2⟩, ⟨7,5,4,0⟩]
def pd_5_1 : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,6,7,5⟩, ⟨6,8,9,7⟩, ⟨8,0,3,9⟩]
def pd_5_2 : List Crossing := [⟨2,1,0,3⟩, ⟨1,2,5,4⟩, ⟨7,6,4,5⟩, ⟨8,7,3,9⟩, ⟨6,8,9,0⟩]
def pd_6_1 : List Crossing := [⟨2,3,0,1⟩, ⟨1,4,5,2⟩, ⟨7,5,4,6⟩, ⟨6,8,9,7⟩, ⟨10,11,3,9⟩, ⟨11,10,8,0⟩]
def pd_6_2 : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,6,7,5⟩, ⟨6,8,9,10⟩, ⟨10,11,3,7⟩, ⟨11,9,8,0⟩]
def pd_6_3 : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,6,7,8⟩, ⟨8,9,3,5⟩, ⟨9,7,10,11⟩, ⟨11,10,6,0⟩]
def pd_7_1 : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,6,7,5⟩, ⟨6,8,9,7⟩, ⟨8,10,11,9⟩, ⟨10,12,13,11⟩, ⟨12,0,3,13⟩]
def pd_8_19 : List Crossing :=
  [⟨0,1,2,3⟩, ⟨4,5,6,1⟩, ⟨6,7,8,2⟩, ⟨5,9,10,7⟩, ⟨10,11,12,8⟩, ⟨9,13,14,11⟩, ⟨14,15,3,12⟩, ⟨13,4,0,15⟩]

def pd_R1_pos_0_1 : List Crossing := [⟨0,0,1,1⟩]
def pd_R1_neg_0_1 : List Crossing := [⟨0,1,1,0⟩]
def pd_R2_bulge_3_1 : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,6,7,5⟩, ⟨6,8,9,7⟩, ⟨9,8,0,3⟩]
def pd_R3_slide_A : List Crossing := [⟨0,1,2,3⟩, ⟨4,5,6,1⟩, ⟨6,7,3,2⟩, ⟨5,4,0,7⟩]
def pd_R3_slide_B : List Crossing := [⟨0,1,2,3⟩, ⟨2,4,5,5⟩, ⟨1,6,7,4⟩, ⟨6,0,3,7⟩]
def pd_3_1_granny : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,6,3,5⟩, ⟨7,8,9,6⟩, ⟨8,10,11,9⟩, ⟨10,7,0,11⟩]
def pd_3_1_square : List Crossing := [⟨0,1,2,3⟩, ⟨1,4,5,2⟩, ⟨4,6,3,5⟩, ⟨6,7,8,9⟩, ⟨9,8,10,11⟩, ⟨11,10,7,0⟩]

/-! ### Kernel-Verified Exact Jones Polynomial Theorems from PD State-Sums -/

theorem pd_0_1_jones : pdJones pd_0_1 0 = [(0, 1)] := rfl

theorem pd_3_1_jones : pdJones pd_3_1 3 = [(1, 1), (3, 1), (4, -1)] := rfl

theorem pd_3_1_mirror_jones : pdJones pd_3_1_mirror (-3) = [(-4, -1), (-3, 1), (-1, 1)] := rfl

theorem pd_4_1_jones : pdJones pd_4_1 0 = [(-2, 1), (-1, -1), (0, 1), (1, -1), (2, 1)] := rfl

theorem pd_5_1_jones : pdJones pd_5_1 5 = [(2, 1), (4, 1), (5, -1), (6, 1), (7, -1)] := rfl

theorem pd_5_2_jones : pdJones pd_5_2 5 = [(1, 1), (2, -1), (3, 2), (4, -1), (5, 1), (6, -1)] := rfl

theorem pd_6_1_jones :
    pdJones pd_6_1 (-2) = [(-4, 1), (-3, -1), (-2, 1), (-1, -2), (0, 2), (1, -1), (2, 1)] := rfl

theorem pd_6_2_jones :
    pdJones pd_6_2 2 = [(-1, 1), (0, -1), (1, 2), (2, -2), (3, 2), (4, -2), (5, 1)] := rfl

theorem pd_6_3_jones :
    pdJones pd_6_3 0 = [(-3, -1), (-2, 2), (-1, -2), (0, 3), (1, -2), (2, 2), (3, -1)] := rfl

theorem pd_7_1_jones :
    pdJones pd_7_1 7 = [(3, 1), (5, 1), (6, -1), (7, 1), (8, -1), (9, 1), (10, -1)] := rfl

theorem pd_8_19_jones : pdJones pd_8_19 8 = [(3, 1), (5, 1), (8, -1)] := rfl

/-! ### Concrete PD Reidemeister I, II, III & Connected-Sum Verification -/

theorem pd_R1_pos_unknot_eq_0_1 : pdJones pd_R1_pos_0_1 1 = pdJones pd_0_1 0 := rfl

theorem pd_R1_neg_unknot_eq_0_1 : pdJones pd_R1_neg_0_1 (-1) = pdJones pd_0_1 0 := rfl

theorem pd_R2_bulge_3_1_eq_3_1 : pdJones pd_R2_bulge_3_1 3 = pdJones pd_3_1 3 := rfl

theorem pd_R3_slide_A_eq_B :
    pdJones pd_R3_slide_A 4 = pdJones pd_R3_slide_B 4 ∧
    pdJones pd_R3_slide_A 4 = pdJones pd_3_1 3 := ⟨rfl, rfl⟩

theorem pd_granny_eq_square_product :
    pdJones pd_3_1_granny 6 = norm (mul (pdJones pd_3_1 3) (pdJones pd_3_1 3)) := rfl

theorem pd_square_eq_mirror_product :
    pdJones pd_3_1_square 0 = norm (mul (pdJones pd_3_1 3) (pdJones pd_3_1_mirror (-3))) := rfl

/-! ### Agreement Between PD State-Sum Engine and Universal Torus Knot Family T(2, 2m+1) -/

theorem pd_3_1_eq_torus2_1 : pdJones pd_3_1 3 = norm (torus2Jones 1) := rfl

theorem pd_5_1_eq_torus2_2 : pdJones pd_5_1 5 = norm (torus2Jones 2) := rfl

theorem pd_7_1_eq_torus2_3 : pdJones pd_7_1 7 = norm (torus2Jones 3) := rfl

/-! ### Certified Knot Distinction, Chirality, Amphicheirality & Non-Alternating Span Drop -/

theorem knot_3_1_nontrivial : pdJones pd_3_1 3 ≠ pdJones pd_0_1 0 := by
  rw [pd_3_1_jones, pd_0_1_jones]; decide

theorem knot_4_1_nontrivial : pdJones pd_4_1 0 ≠ pdJones pd_0_1 0 := by
  rw [pd_4_1_jones, pd_0_1_jones]; decide

theorem knot_3_1_ne_4_1 : pdJones pd_3_1 3 ≠ pdJones pd_4_1 0 := by
  rw [pd_3_1_jones, pd_4_1_jones]; decide

theorem knot_3_1_chiral :
    norm (mirror (pdJones pd_3_1 3)) = pdJones pd_3_1_mirror (-3) ∧
    pdJones pd_3_1 3 ≠ pdJones pd_3_1_mirror (-3) := by
  rw [pd_3_1_jones, pd_3_1_mirror_jones]
  exact ⟨rfl, by decide⟩

theorem knot_4_1_amphicheiral : norm (mirror (pdJones pd_4_1 0)) = pdJones pd_4_1 0 := by
  rw [pd_4_1_jones]; rfl

theorem knot_6_3_amphicheiral : norm (mirror (pdJones pd_6_3 0)) = pdJones pd_6_3 0 := by
  rw [pd_6_3_jones]; rfl

theorem knot_5_1_ne_5_2 : pdJones pd_5_1 5 ≠ pdJones pd_5_2 5 := by
  rw [pd_5_1_jones, pd_5_2_jones]; decide

theorem knot_6_1_ne_6_2 : pdJones pd_6_1 (-2) ≠ pdJones pd_6_2 2 := by
  rw [pd_6_1_jones, pd_6_2_jones]; decide

theorem knot_8_19_nonalternating_span_drop :
    span (pdJones pd_8_19 8) = 5 ∧ span (pdJones pd_8_19 8) < pd_8_19.length := by
  rw [pd_8_19_jones]; exact ⟨rfl, by decide⟩

theorem knot_determinants_certified :
    (evalAtNegOne (pdJones pd_3_1 3)).natAbs = 3 ∧
    (evalAtNegOne (pdJones pd_4_1 0)).natAbs = 5 ∧
    (evalAtNegOne (pdJones pd_5_1 5)).natAbs = 5 ∧
    (evalAtNegOne (pdJones pd_5_2 5)).natAbs = 7 ∧
    (evalAtNegOne (pdJones pd_6_1 (-2))).natAbs = 9 ∧
    (evalAtNegOne (pdJones pd_6_2 2)).natAbs = 11 ∧
    (evalAtNegOne (pdJones pd_6_3 0)).natAbs = 13 ∧
    (evalAtNegOne (pdJones pd_7_1 7)).natAbs = 7 ∧
    (evalAtNegOne (pdJones pd_8_19 8)).natAbs = 3 := by
  rw [pd_3_1_jones, pd_4_1_jones, pd_5_1_jones, pd_5_2_jones, pd_6_1_jones,
    pd_6_2_jones, pd_6_3_jones, pd_7_1_jones, pd_8_19_jones]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem knot_arf_and_v1_certified :
    evalAtOne (pdJones pd_3_1 3) = 1 ∧ evalAtIRe (pdJones pd_3_1 3) = -1 ∧ evalAtIIm (pdJones pd_3_1 3) = 0 ∧
    evalAtOne (pdJones pd_4_1 0) = 1 ∧ evalAtIRe (pdJones pd_4_1 0) = -1 ∧ evalAtIIm (pdJones pd_4_1 0) = 0 ∧
    evalAtOne (pdJones pd_5_2 5) = 1 ∧ evalAtIRe (pdJones pd_5_2 5) = 1 ∧ evalAtIIm (pdJones pd_5_2 5) = 0 ∧
    evalAtOne (pdJones pd_8_19 8) = 1 ∧ evalAtIRe (pdJones pd_8_19 8) = -1 ∧ evalAtIIm (pdJones pd_8_19 8) = 0 := by
  rw [pd_3_1_jones, pd_4_1_jones, pd_5_2_jones, pd_8_19_jones]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part E: 16 Broken-Model Negative Controls (`neg_ctrl_01` .. `neg_ctrl_16`) -/

/-- NC01: Perturbed loop value `d' = -A^2 - A^(-2) + 1` breaks Reidemeister II cancellation. -/
theorem neg_ctrl_01_wrong_d_plus1_breaks_R2 :
    ¬ Eqv (add (add [(2, 1)] [(-2, -1), (0, 1), (2, -1)]) [(-2, 1)]) zero := by
  intro h
  have h0 := h 0
  simp [coeff_add, coeff_cons, coeff_nil, coeff_zero] at h0

/-- NC02: Positive loop value `d' = A^2 + A^(-2)` breaks Reidemeister II cancellation. -/
theorem neg_ctrl_02_wrong_d_sign_breaks_R2 :
    ¬ Eqv (add (add [(2, 1)] [(-2, 1), (2, 1)]) [(-2, 1)]) zero := by
  intro h
  have h2 := h 2
  simp [coeff_add, coeff_cons, coeff_nil, coeff_zero] at h2

/-- NC03: Omitting writhe normalization breaks Reidemeister I invariance on a positive kink. -/
theorem neg_ctrl_03_missing_writhe_breaks_R1 :
    ¬ Eqv (r1PosBracket one) one := by
  intro h
  have h0 := h 0
  rw [reidemeister_I_pos_bracket one 0] at h0
  simp [one, coeff_scale, coeff_shift, coeff_cons, coeff_nil] at h0

/-- NC04: Using `+w` instead of `-w` in writhe normalization breaks Reidemeister I invariance. -/
theorem neg_ctrl_04_wrong_writhe_sign_breaks_R1 :
    ¬ Eqv (writheNorm (-1) (r1PosBracket one)) one := by
  intro h
  have h0 := h 0
  rw [writheNorm, coeff_scale, coeff_shift, reidemeister_I_pos_bracket one (0 - -3 * -1)] at h0
  simp [one, coeff_scale, coeff_shift, coeff_cons, coeff_nil] at h0

/-- NC05: Switching one crossing in the trefoil `3_1` PD collapses it to the unknot `0_1`. -/
theorem neg_ctrl_05_flip_one_crossing_unknots_3_1 :
    let pd_flipped : List Crossing := [⟨0,3,2,1⟩, ⟨1,4,5,2⟩, ⟨4,0,3,5⟩]
    pdJones pd_flipped 1 = pdJones pd_0_1 0 ∧ pdJones pd_flipped 1 ≠ pdJones pd_3_1 3 := by
  dsimp only
  have h1 : pdJones [⟨0,3,2,1⟩, ⟨1,4,5,2⟩, ⟨4,0,3,5⟩] 1 = [(0, 1)] := rfl
  rw [h1, pd_0_1_jones, pd_3_1_jones]
  exact ⟨rfl, by decide⟩

/-- NC06: Trefoil `3_1` refutes amphicheirality (`V_{3_1} ≠ mirror(V_{3_1})`). -/
theorem neg_ctrl_06_chiral_3_1_refutes_amphicheirality :
    ¬ Eqv (pdJones pd_3_1 3) (mirror (pdJones pd_3_1 3)) := by
  intro h
  have h1 := h 1
  rw [pd_3_1_jones, coeff_mirror] at h1
  simp [coeff_cons, coeff_nil] at h1

/-- NC07: Non-alternating `8_19` (`T(3,4)`) refutes the alternating law `span(V) = c` (`5 < 8`). -/
theorem neg_ctrl_07_nonalternating_8_19_refutes_span_eq_c :
    span (pdJones pd_8_19 8) ≠ pd_8_19.length := by
  rw [pd_8_19_jones]; decide

/-- NC08: Perturbing one coefficient of `V_{3_1}` breaks `V(1) = 1`. -/
theorem neg_ctrl_08_perturbed_V_breaks_evalAtOne :
    evalAtOne (add (pdJones pd_3_1 3) [(1, 1)]) ≠ 1 := by
  rw [pd_3_1_jones]; decide

/-- NC09: Adding `+t - t^2` to `V_{4_1}` preserves `V(1) = 1` yet breaks `V'(1) = 0`. -/
theorem neg_ctrl_09_perturbed_V_keeps_V1_breaks_Vprime1 :
    let bad := add (pdJones pd_4_1 0) [(1, 1), (2, -1)]
    evalAtOne bad = 1 ∧ evalDerivAtOne bad ≠ 0 := by
  dsimp only
  rw [pd_4_1_jones]
  exact ⟨rfl, by decide⟩

/-- NC10: Knot determinant alone fails to separate `4_1` and `5_1` (both `det = 5`), while Jones separates them. -/
theorem neg_ctrl_10_det_alone_fails_4_1_vs_5_1 :
    (evalAtNegOne (pdJones pd_4_1 0)).natAbs = (evalAtNegOne (pdJones pd_5_1 5)).natAbs ∧
    pdJones pd_4_1 0 ≠ pdJones pd_5_1 5 := by
  rw [pd_4_1_jones, pd_5_1_jones]
  exact ⟨rfl, by decide⟩

/-- NC11: Determinant and Arf together fail to separate `3_1` and `8_19` (both `det = 3`, `V(i) = -1`),
    while the Jones polynomial separates them. -/
theorem neg_ctrl_11_det_and_arf_fail_3_1_vs_8_19 :
    (evalAtNegOne (pdJones pd_3_1 3)).natAbs = (evalAtNegOne (pdJones pd_8_19 8)).natAbs ∧
    evalAtIRe (pdJones pd_3_1 3) = evalAtIRe (pdJones pd_8_19 8) ∧
    pdJones pd_3_1 3 ≠ pdJones pd_8_19 8 := by
  rw [pd_3_1_jones, pd_8_19_jones]
  exact ⟨rfl, rfl, by decide⟩

/-- NC12: Granny (`3_1 # 3_1`) and Square (`3_1 # 3_1_mirror`) share `det = 9`,
    yet Jones separates them (Granny chiral vs Square amphicheiral). -/
theorem neg_ctrl_12_granny_vs_square_same_det :
    (evalAtNegOne (pdJones pd_3_1_granny 6)).natAbs = 9 ∧
    (evalAtNegOne (pdJones pd_3_1_square 0)).natAbs = 9 ∧
    pdJones pd_3_1_granny 6 ≠ pdJones pd_3_1_square 0 ∧
    norm (mirror (pdJones pd_3_1_square 0)) = pdJones pd_3_1_square 0 ∧
    norm (mirror (pdJones pd_3_1_granny 6)) ≠ pdJones pd_3_1_granny 6 := by
  rw [pd_granny_eq_square_product, pd_square_eq_mirror_product, pd_3_1_jones, pd_3_1_mirror_jones]
  exact ⟨rfl, rfl, by decide, rfl, by decide⟩

/-- NC13: Off-by-one torus formula `-t^5 + t^2 - t^3 + t^4` fails `V(1) = 1` (evaluates to 0). -/
theorem neg_ctrl_13_off_by_one_torus_formula_fails :
    let badTorus1 : LPoly := [(2, 1), (3, -1), (4, 1), (5, -1)]
    evalAtOne badTorus1 = 0 ∧ ¬ Eqv badTorus1 (torus2Jones 1) := by
  constructor
  · rfl
  · intro h
    have h1 := h 1
    simp [torus2Jones, one, add, shift, coeff_cons, coeff_nil] at h1

/-- NC14: 2-component Hopf link `T(2, 2)` is not a 1-component knot: its writhe-normalized
    Kauffman bracket has non-zero coefficient at `A^(-2)` (`-2 % 4 ≠ 0`). -/
theorem neg_ctrl_14_hopf_link_not_div4_knot :
    coeff (writheNorm 2 (torus2Bracket 2)) (-2) = -1 ∧ ((-2 : Int) % 4 ≠ 0) := by
  constructor
  · decide
  · omega

/-- NC15: Fake polynomial `t + t^2 - t^3` satisfies `V(1) = 1` yet violates `Im(V(i)) = 0`. -/
theorem neg_ctrl_15_fake_poly_breaks_real_V_at_i :
    let fake : LPoly := [(1, 1), (2, 1), (3, -1)]
    evalAtOne fake = 1 ∧ evalAtIIm fake ≠ 0 := ⟨rfl, by decide⟩

/-- NC16: Additive connected sum `V_{3_1} + V_{3_1}` violates `V(1) = 1`, refuting additivity. -/
theorem neg_ctrl_16_additive_connected_sum_refuted :
    evalAtOne (add (pdJones pd_3_1 3) (pdJones pd_3_1 3)) = 2 ∧
    evalAtOne (add (pdJones pd_3_1 3) (pdJones pd_3_1 3)) ≠ 1 := by
  rw [pd_3_1_jones]
  exact ⟨rfl, by decide⟩

end KnotJonesKauffman
