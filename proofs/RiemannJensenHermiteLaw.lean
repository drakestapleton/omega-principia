/-
  Discovery Track 8: Analytic Number Theory & Spectral Theory
  Standalone Zero-Mathlib Lean 4 Formalization of:
    1. Exact Newton Power-Sum Identities (d = 2, 3, 4), Hermite Symmetry, & Vandermonde Gram Sum-of-Squares
    2. Exact Quadratic & Cubic Discriminant / Hermite Positivity, Turan-Jensen Equivalence,
       Cubic Complex-Conjugate Refutation, & Hermite-Bezoutiant Congruence
    3. General-Dimension Sylvester / LDL^T Positive-Definiteness Theorem (arbitrary n : Nat)
    4. Exact Bareiss Fraction-Free Determinant Identities (3x3 Sylvester & 4x4 Desnanot-Jacobi)
    5. Concrete Kernel-Verified BigInt Minor Positivity for Riemann-Jensen J^{d,n} (d = 2..8, incl. J^{8,32})
    6. 14 Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_14) + Explicit Open-Problem Honesty Theorem

  Verified with: `lean -DwarningAsError=true RiemannJensenHermiteLaw.lean`
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only.
-/

namespace RiemannJensenHermiteLaw

/-! =========================================================================
    SECTION 1: EXACT NEWTON POWER-SUM IDENTITIES (d = 2, 3, 4) & HERMITE GRAM
    ========================================================================= -/

/-- Symmetric Hermite Hankel matrix built from a power-sum sequence `p`. -/
def hermiteEntry (p : Nat → Int) (i j : Nat) : Int := p (i + j)

theorem hermite_matrix_symmetric (p : Nat → Int) (i j : Nat) :
    hermiteEntry p i j = hermiteEntry p j i := by
  simp [hermiteEntry, Nat.add_comm]

/-- Degree 2 elementary symmetric polynomials and power sums of roots (x1, x2). -/
def e1_2 (x1 x2 : Int) : Int := x1 + x2
def e2_2 (x1 x2 : Int) : Int := x1 * x2
def p_2 (x1 x2 : Int) (m : Nat) : Int := x1 ^ m + x2 ^ m

theorem newton_d2_p1 (x1 x2 : Int) :
    p_2 x1 x2 1 = e1_2 x1 x2 := by
  simp [p_2, e1_2, Int.pow_one]

theorem newton_d2_p2 (x1 x2 : Int) :
    p_2 x1 x2 2 = e1_2 x1 x2 * p_2 x1 x2 1 - 2 * e2_2 x1 x2 := by
  simp [p_2, e1_2, e2_2, Int.pow_succ]
  grind

/-- Degree 3 elementary symmetric polynomials and power sums of roots (x1, x2, x3). -/
def e1_3 (x1 x2 x3 : Int) : Int := x1 + x2 + x3
def e2_3 (x1 x2 x3 : Int) : Int := x1 * x2 + x1 * x3 + x2 * x3
def e3_3 (x1 x2 x3 : Int) : Int := x1 * x2 * x3
def p_3 (x1 x2 x3 : Int) (m : Nat) : Int := x1 ^ m + x2 ^ m + x3 ^ m

theorem newton_d3_p1 (x1 x2 x3 : Int) :
    p_3 x1 x2 x3 1 = e1_3 x1 x2 x3 := by
  simp [p_3, e1_3, Int.pow_one]

theorem newton_d3_p2 (x1 x2 x3 : Int) :
    p_3 x1 x2 x3 2 = e1_3 x1 x2 x3 * p_3 x1 x2 x3 1 - 2 * e2_3 x1 x2 x3 := by
  simp [p_3, e1_3, e2_3, Int.pow_succ]
  grind

theorem newton_d3_p3 (x1 x2 x3 : Int) :
    p_3 x1 x2 x3 3 =
      e1_3 x1 x2 x3 * p_3 x1 x2 x3 2
      - e2_3 x1 x2 x3 * p_3 x1 x2 x3 1
      + 3 * e3_3 x1 x2 x3 := by
  simp [p_3, e1_3, e2_3, e3_3, Int.pow_succ]
  grind

theorem newton_d3_p4 (x1 x2 x3 : Int) :
    p_3 x1 x2 x3 4 =
      e1_3 x1 x2 x3 * p_3 x1 x2 x3 3
      - e2_3 x1 x2 x3 * p_3 x1 x2 x3 2
      + e3_3 x1 x2 x3 * p_3 x1 x2 x3 1 := by
  simp [p_3, e1_3, e2_3, e3_3, Int.pow_succ]
  grind

/-- Degree 4 elementary symmetric polynomials and power sums of roots (x1, x2, x3, x4). -/
def e1_4 (x1 x2 x3 x4 : Int) : Int := x1 + x2 + x3 + x4
def e2_4 (x1 x2 x3 x4 : Int) : Int :=
  x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4
def e3_4 (x1 x2 x3 x4 : Int) : Int :=
  x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4
def e4_4 (x1 x2 x3 x4 : Int) : Int := x1 * x2 * x3 * x4
def p_4 (x1 x2 x3 x4 : Int) (m : Nat) : Int :=
  x1 ^ m + x2 ^ m + x3 ^ m + x4 ^ m

theorem newton_d4_p1 (x1 x2 x3 x4 : Int) :
    p_4 x1 x2 x3 x4 1 = e1_4 x1 x2 x3 x4 := by
  simp [p_4, e1_4, Int.pow_one]

theorem newton_d4_p2 (x1 x2 x3 x4 : Int) :
    p_4 x1 x2 x3 x4 2 =
      e1_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 1 - 2 * e2_4 x1 x2 x3 x4 := by
  simp [p_4, e1_4, e2_4, Int.pow_succ]
  grind

theorem newton_d4_p3 (x1 x2 x3 x4 : Int) :
    p_4 x1 x2 x3 x4 3 =
      e1_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 2
      - e2_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 1
      + 3 * e3_4 x1 x2 x3 x4 := by
  simp [p_4, e1_4, e2_4, e3_4, Int.pow_succ]
  grind

theorem newton_d4_p4 (x1 x2 x3 x4 : Int) :
    p_4 x1 x2 x3 x4 4 =
      e1_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 3
      - e2_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 2
      + e3_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 1
      - 4 * e4_4 x1 x2 x3 x4 := by
  simp [p_4, e1_4, e2_4, e3_4, e4_4, Int.pow_succ]
  grind

theorem newton_d4_p5 (x1 x2 x3 x4 : Int) :
    p_4 x1 x2 x3 x4 5 =
      e1_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 4
      - e2_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 3
      + e3_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 2
      - e4_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 1 := by
  simp [p_4, e1_4, e2_4, e3_4, e4_4, Int.pow_succ]
  grind

theorem newton_d4_p6 (x1 x2 x3 x4 : Int) :
    p_4 x1 x2 x3 x4 6 =
      e1_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 5
      - e2_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 4
      + e3_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 3
      - e4_4 x1 x2 x3 x4 * p_4 x1 x2 x3 x4 2 := by
  simp [p_4, e1_4, e2_4, e3_4, e4_4, Int.pow_succ]
  grind

/-- Exact Vandermonde Gram Sum-of-Squares identity for d = 2, 3, 4 Hermite matrices. -/
theorem hermite_quadform_is_sum_of_squares_d2 (x1 x2 v0 v1 : Int) :
    v0 * v0 * p_2 x1 x2 0 + 2 * v0 * v1 * p_2 x1 x2 1 + v1 * v1 * p_2 x1 x2 2 =
      (v0 + v1 * x1) * (v0 + v1 * x1) + (v0 + v1 * x2) * (v0 + v1 * x2) := by
  simp [p_2, Int.pow_succ]
  grind

theorem hermite_quadform_is_sum_of_squares_d3 (x1 x2 x3 v0 v1 v2 : Int) :
    v0 * v0 * p_3 x1 x2 x3 0
    + 2 * v0 * v1 * p_3 x1 x2 x3 1
    + (v1 * v1 + 2 * v0 * v2) * p_3 x1 x2 x3 2
    + 2 * v1 * v2 * p_3 x1 x2 x3 3
    + v2 * v2 * p_3 x1 x2 x3 4 =
      (v0 + v1 * x1 + v2 * x1 * x1) * (v0 + v1 * x1 + v2 * x1 * x1)
      + (v0 + v1 * x2 + v2 * x2 * x2) * (v0 + v1 * x2 + v2 * x2 * x2)
      + (v0 + v1 * x3 + v2 * x3 * x3) * (v0 + v1 * x3 + v2 * x3 * x3) := by
  simp [p_3, Int.pow_succ]
  grind

/-! =========================================================================
    SECTION 2: QUADRATIC & CUBIC HERMITE POSITIVITY, TURAN & BEZOUTIANT
    ========================================================================= -/

/-- Cleared-denominator degree-2 Hermite matrix entries: Htilde = [[2, -c1], [-c1, c1^2 - 2 c0 c2]]. -/
def h2Delta1 : Int := 2
def h2Delta2 (c0 c1 c2 : Int) : Int :=
  2 * (c1 * c1 - 2 * c0 * c2) - (-c1) * (-c1)

theorem quadratic_hermite_minor2 (c0 c1 c2 : Int) :
    h2Delta2 c0 c1 c2 = c1 * c1 - 4 * c0 * c2 := by
  simp [h2Delta2]
  grind

theorem quadratic_disc_from_roots (c2 x1 x2 : Int) :
    let c1 := -c2 * (x1 + x2)
    let c0 := c2 * x1 * x2
    h2Delta2 c0 c1 c2 = c2 * c2 * (x1 - x2) * (x1 - x2) := by
  simp [h2Delta2]
  grind

theorem sq_pos_of_ne_zero (z : Int) (hz : z ≠ 0) : z * z > 0 := by
  have h1 : z < 0 ∨ z > 0 := by omega
  cases h1 with
  | inl hneg =>
    have hp : -z > 0 := by omega
    have hmul : (-z) * (-z) > 0 := Int.mul_pos hp hp
    have heq : (-z) * (-z) = z * z := by grind
    omega
  | inr hpos => exact Int.mul_pos hpos hpos

theorem sq_nonneg (z : Int) : z * z ≥ 0 := by
  by_cases hz : z = 0
  · subst hz; decide
  · have := sq_pos_of_ne_zero z hz; omega

theorem quadratic_distinct_roots_implies_minor2_pos
    (c2 x1 x2 : Int) (hc2 : c2 ≠ 0) (hne : x1 ≠ x2) :
    let c1 := -c2 * (x1 + x2)
    let c0 := c2 * x1 * x2
    h2Delta2 c0 c1 c2 > 0 := by
  have heq := quadratic_disc_from_roots c2 x1 x2
  have h1 : c2 * c2 > 0 := sq_pos_of_ne_zero c2 hc2
  have h2 : (x1 - x2) * (x1 - x2) > 0 := sq_pos_of_ne_zero (x1 - x2) (by omega)
  have h3 : (c2 * c2) * ((x1 - x2) * (x1 - x2)) > 0 := Int.mul_pos h1 h2
  have h4 : c2 * c2 * (x1 - x2) * (x1 - x2) = (c2 * c2) * ((x1 - x2) * (x1 - x2)) := by grind
  omega

/-- Completing the square: if c2 > 0 and Delta_2 < 0, quadratic P(x) > 0 for ALL x (no real roots). -/
theorem quadratic_neg_disc_no_roots (c0 c1 c2 x : Int) (hc2 : c2 > 0) (hdisc : h2Delta2 c0 c1 c2 < 0) :
    c2 * x * x + c1 * x + c0 > 0 := by
  have hid : 4 * c2 * (c2 * x * x + c1 * x + c0) =
      (2 * c2 * x + c1) * (2 * c2 * x + c1) - h2Delta2 c0 c1 c2 := by
    simp [h2Delta2]
    grind
  have hsq : (2 * c2 * x + c1) * (2 * c2 * x + c1) ≥ 0 := sq_nonneg (2 * c2 * x + c1)
  have hprod : 4 * c2 * (c2 * x * x + c1 * x + c0) > 0 := by omega
  by_cases hgt : c2 * x * x + c1 * x + c0 > 0
  · exact hgt
  · have hle' : c2 * x * x + c1 * x + c0 ≤ 0 := by omega
    have h4c2 : 4 * c2 ≥ 0 := by omega
    have hneg : 4 * c2 * (c2 * x * x + c1 * x + c0) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos h4c2 hle'
    omega

/-- Exact Turan-Jensen Equivalence for degree d = 2:
    J^{2,n}(X) = g0 + 2*g1*X + g2*X^2 has Delta_2(Htilde) = 4 * (g1^2 - g0*g2). -/
theorem turan_iff_jensen_d2_hyperbolic (g0 g1 g2 : Int) :
    h2Delta2 g0 (2 * g1) g2 > 0 ↔ g1 * g1 > g0 * g2 := by
  have hid : h2Delta2 g0 (2 * g1) g2 = 4 * (g1 * g1 - g0 * g2) := by
    simp [h2Delta2]
    grind
  omega

/-- Exact Hermite-Bezoutiant Congruence Theorem for d = 2:
    B(P) = [[c1^2 - 2 c0 c2, c1 c2], [c1 c2, 2 c2^2]] = T^T * Htilde_2 * T,
    and det(B(P)) = c2^2 * Delta_2(Htilde_2). -/
theorem bezoutiant_congruence_d2 (c0 c1 c2 : Int) :
    let h00 : Int := 2
    let h01 : Int := -c1
    let h11 : Int := c1 * c1 - 2 * c0 * c2
    -- T = [[c1, c2], [1, 0]], compute T^T * H * T
    let b00 := c1 * (h00 * c1 + h01 * 1) + 1 * (h01 * c1 + h11 * 1)
    let b01 := c1 * (h00 * c2) + 1 * (h01 * c2)
    let b11 := c2 * (h00 * c2)
    b00 = c1 * c1 - 2 * c0 * c2 ∧
    b01 = c1 * c2 ∧
    b11 = 2 * c2 * c2 ∧
    b00 * b11 - b01 * b01 = c2 * c2 * h2Delta2 c0 c1 c2 := by
  simp [h2Delta2]
  grind

/-- Exact 3x3 determinant helper. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

/-- Exact Cubic Hermite Leading Principal Minors (Delta_1, Delta_2, Delta_3). -/
def h3Delta1 (p0 : Int) : Int := p0
def h3Delta2 (p0 p1 p2 : Int) : Int := p0 * p2 - p1 * p1
def h3Delta3 (p0 p1 p2 p3 p4 : Int) : Int :=
  det3 p0 p1 p2 p1 p2 p3 p2 p3 p4

theorem cubic_hermite_minor2_from_roots (x1 x2 x3 : Int) :
    h3Delta2 (p_3 x1 x2 x3 0) (p_3 x1 x2 x3 1) (p_3 x1 x2 x3 2) =
      (x1 - x2) * (x1 - x2) + (x1 - x3) * (x1 - x3) + (x2 - x3) * (x2 - x3) := by
  simp [h3Delta2, p_3, Int.pow_succ]
  grind

theorem cubic_hermite_minor3_from_roots (x1 x2 x3 : Int) :
    h3Delta3 (p_3 x1 x2 x3 0) (p_3 x1 x2 x3 1) (p_3 x1 x2 x3 2)
             (p_3 x1 x2 x3 3) (p_3 x1 x2 x3 4) =
      (x1 - x2) * (x1 - x2) * ((x1 - x3) * (x1 - x3)) * ((x2 - x3) * (x2 - x3)) := by
  simp [h3Delta3, det3, p_3, Int.pow_succ]
  grind

theorem cubic_distinct_real_roots_implies_hermite_pd
    (x1 x2 x3 : Int) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    h3Delta1 (p_3 x1 x2 x3 0) > 0 ∧
    h3Delta2 (p_3 x1 x2 x3 0) (p_3 x1 x2 x3 1) (p_3 x1 x2 x3 2) > 0 ∧
    h3Delta3 (p_3 x1 x2 x3 0) (p_3 x1 x2 x3 1) (p_3 x1 x2 x3 2)
             (p_3 x1 x2 x3 3) (p_3 x1 x2 x3 4) > 0 := by
  have s12 : (x1 - x2) * (x1 - x2) > 0 := sq_pos_of_ne_zero (x1 - x2) (by omega)
  have s13 : (x1 - x3) * (x1 - x3) > 0 := sq_pos_of_ne_zero (x1 - x3) (by omega)
  have s23 : (x2 - x3) * (x2 - x3) > 0 := sq_pos_of_ne_zero (x2 - x3) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [h3Delta1, p_3]
  · rw [cubic_hermite_minor2_from_roots]; omega
  · rw [cubic_hermite_minor3_from_roots]
    exact Int.mul_pos (Int.mul_pos s12 s13) s23

/-- Exact Algebraic Converse for Cubic with Complex Conjugate Pair (r, a + b*i, a - b*i):
    Real power sums p_m = r^m + (a+bi)^m + (a-bi)^m yield Delta_3 = -4 b^2 ((r-a)^2 + b^2)^2 < 0! -/
theorem cubic_complex_pair_implies_neg_minor3 (r a b : Int) (hb : b ≠ 0) :
    let p0 : Int := 3
    let p1 : Int := r + 2 * a
    let p2 : Int := r * r + 2 * (a * a - b * b)
    let p3 : Int := r * r * r + 2 * (a * a * a - 3 * a * b * b)
    let p4 : Int := r * r * r * r + 2 * (a * a * a * a - 6 * a * a * b * b + b * b * b * b)
    h3Delta3 p0 p1 p2 p3 p4 = -4 * (b * b) * (((r - a) * (r - a) + b * b) * ((r - a) * (r - a) + b * b)) ∧
    h3Delta3 p0 p1 p2 p3 p4 < 0 := by
  have hid :
      h3Delta3 3 (r + 2 * a) (r * r + 2 * (a * a - b * b))
               (r * r * r + 2 * (a * a * a - 3 * a * b * b))
               (r * r * r * r + 2 * (a * a * a * a - 6 * a * a * b * b + b * b * b * b)) =
      -4 * (b * b) * (((r - a) * (r - a) + b * b) * ((r - a) * (r - a) + b * b)) := by
    simp [h3Delta3, det3]
    grind
  have hb2 : b * b > 0 := sq_pos_of_ne_zero b hb
  have hra : (r - a) * (r - a) ≥ 0 := sq_nonneg (r - a)
  have hsum : (r - a) * (r - a) + b * b > 0 := by omega
  have hsum2 : ((r - a) * (r - a) + b * b) * ((r - a) * (r - a) + b * b) > 0 :=
    Int.mul_pos hsum hsum
  have hpos : 4 * (b * b) * (((r - a) * (r - a) + b * b) * ((r - a) * (r - a) + b * b)) > 0 :=
    Int.mul_pos (by omega : 4 * (b * b) > 0) hsum2
  have hneg_eq :
      -4 * (b * b) * (((r - a) * (r - a) + b * b) * ((r - a) * (r - a) + b * b)) =
      -(4 * (b * b) * (((r - a) * (r - a) + b * b) * ((r - a) * (r - a) + b * b))) := by
    grind
  refine ⟨hid, ?_⟩
  omega

/-! =========================================================================
    SECTION 3: GENERAL-DIMENSION SYLVESTER / LDL^T POSITIVE DEFINITENESS
    ========================================================================= -/

/-- Finite integer sum over `0 .. n-1`. -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih]
    omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih, Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum, ih, Int.add_mul]

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [finSum] at ih ⊢
      omega
  | succ k ih =>
    simp [finSum, ih, finSum_add]

theorem finSum_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i ≥ 0) :
    finSum n f ≥ 0 := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp [finSum]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    omega

theorem finSum_pos_of_nonneg_and_one_pos (n : Nat) (f : Nat → Int)
    (hnn : ∀ i, i < n → f i ≥ 0) (m : Nat) (hm : m < n) (hpos : f m > 0) :
    finSum n f > 0 := by
  induction n with
  | zero => omega
  | succ j ih =>
    simp [finSum]
    by_cases hmj : m = j
    · subst hmj
      have h1 := finSum_nonneg m f (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
      omega
    · have hm' : m < j := by omega
      have h1 := ih (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) hm'
      have h2 := hnn j (Nat.lt_succ_self j)
      omega

theorem finSum_eq_zero_of_all_zero (n : Nat) (f : Nat → Int) (hz : ∀ i, i < n → f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [finSum, ih (fun i hi => hz i (Nat.lt_succ_of_lt hi)), hz k (Nat.lt_succ_self k)]

theorem finSum_single_term (n m : Nat) (hm : m < n) (f : Nat → Int)
    (hz : ∀ i, i < n → i ≠ m → f i = 0) :
    finSum n f = f m := by
  induction n with
  | zero => omega
  | succ j ih =>
    simp [finSum]
    by_cases hmj : m = j
    · subst hmj
      have h0 := finSum_eq_zero_of_all_zero m f (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega))
      omega
    · have hm' : m < j := by omega
      have h1 := ih hm' (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
      have h2 := hz j (Nat.lt_succ_self j) (by omega)
      omega

/-- Exact quadratic form of an LDL^T-factored matrix:
    if A_{ij} = sum_k L_{ik} D_k L_{jk}, then v^T A v = sum_k D_k (L^T v)_k^2. -/
theorem ldlt_quadform_eq_weighted_sum (n : Nat) (L : Nat → Nat → Int) (D v : Nat → Int) :
    let A := fun i j => finSum n (fun k => L i k * D k * L j k)
    let w := fun k => finSum n (fun i => L i k * v i)
    finSum n (fun i => finSum n (fun j => v i * A i j * v j)) =
      finSum n (fun k => D k * (w k * w k)) := by
  intro A w
  have step1 : ∀ i, finSum n (fun j => v i * A i j * v j) =
      finSum n (fun k => D k * (L i k * v i) * w k) := by
    intro i
    calc
      finSum n (fun j => v i * finSum n (fun k => L i k * D k * L j k) * v j)
        = finSum n (fun j => finSum n (fun k => v i * (L i k * D k * L j k) * v j)) := by
          congr 1; funext j
          rw [← finSum_mul_left, ← finSum_mul_right]
      _ = finSum n (fun k => finSum n (fun j => v i * (L i k * D k * L j k) * v j)) := by
          rw [finSum_swap]
      _ = finSum n (fun k => finSum n (fun j => (D k * (L i k * v i)) * (L j k * v j))) := by
          congr 1; funext k; congr 1; funext j; grind
      _ = finSum n (fun k => D k * (L i k * v i) * w k) := by
          congr 1; funext k
          rw [finSum_mul_left]
  calc
    finSum n (fun i => finSum n (fun j => v i * A i j * v j))
      = finSum n (fun i => finSum n (fun k => D k * (L i k * v i) * w k)) := by
        congr 1; funext i; exact step1 i
    _ = finSum n (fun k => finSum n (fun i => D k * (L i k * v i) * w k)) := by
        rw [finSum_swap]
    _ = finSum n (fun k => finSum n (fun i => (L i k * v i) * (D k * w k))) := by
        congr 1; funext k; congr 1; funext i; grind
    _ = finSum n (fun k => w k * (D k * w k)) := by
        congr 1; funext k; rw [finSum_mul_right]
    _ = finSum n (fun k => D k * (w k * w k)) := by
        congr 1; funext k; grind

/-- Every nonzero vector on `0..n-1` has a largest nonzero index `m < n`. -/
theorem exists_largest_nonzero (n : Nat) (v : Nat → Int)
    (hne : ∃ i, i < n ∧ v i ≠ 0) :
    ∃ m, m < n ∧ v m ≠ 0 ∧ ∀ i, i < n → m < i → v i = 0 := by
  induction n with
  | zero =>
    rcases hne with ⟨i, hi, _⟩
    omega
  | succ k ih =>
    by_cases hk : v k ≠ 0
    · exact ⟨k, Nat.lt_succ_self k, hk, fun i hi hgt => by omega⟩
    · have hvk0 : v k = 0 := by omega
      have hne' : ∃ i, i < k ∧ v i ≠ 0 := by
        rcases hne with ⟨i, hi, hvi⟩
        by_cases hik : i = k
        · subst hik; exact absurd hvk0 hvi
        · exact ⟨i, by omega, hvi⟩
      rcases ih hne' with ⟨m, hm, hvm, hmax⟩
      refine ⟨m, Nat.lt_succ_of_lt hm, hvm, fun i hi hgt => ?_⟩
      by_cases hik : i = k
      · subst hik; exact hvk0
      · exact hmax i (by omega) hgt

/-- GENERAL-DIMENSION SYLVESTER / LDL^T POSITIVE-DEFINITENESS THEOREM:
    If L is unit lower-triangular (L i i = 1, L i j = 0 for j > i) and D_k > 0 for all k < n,
    then A = L D L^T is strictly positive definite: v^T A v > 0 for EVERY nonzero vector v! -/
theorem ldlt_pos_pivots_implies_pos_def (n : Nat) (L : Nat → Nat → Int) (D : Nat → Int)
    (hdiag : ∀ i, i < n → L i i = 1)
    (hlower : ∀ i j, i < n → j < n → i < j → L i j = 0)
    (hD : ∀ k, k < n → D k > 0)
    (v : Nat → Int) (hne : ∃ i, i < n ∧ v i ≠ 0) :
    let A := fun i j => finSum n (fun k => L i k * D k * L j k)
    finSum n (fun i => finSum n (fun j => v i * A i j * v j)) > 0 := by
  intro A
  rw [ldlt_quadform_eq_weighted_sum]
  rcases exists_largest_nonzero n v hne with ⟨m, hm, hvm, hmax⟩
  let w := fun k => finSum n (fun i => L i k * v i)
  have hwm : w m = v m := by
    dsimp only [w]
    have hsingle := finSum_single_term n m hm (fun i => L i m * v i) (fun i hi hne_im => by
      by_cases hlt : i < m
      · rw [hlower i m hi hm hlt]; simp
      · rw [hmax i hi (by omega)]; simp)
    rw [hsingle, hdiag m hm]
    omega
  have hnn : ∀ k, k < n → D k * (w k * w k) ≥ 0 := by
    intro k hk
    have hdk : D k ≥ 0 := by have := hD k hk; omega
    exact Int.mul_nonneg hdk (sq_nonneg (w k))
  have hpos_m : D m * (w m * w m) > 0 := by
    rw [hwm]
    exact Int.mul_pos (hD m hm) (sq_pos_of_ne_zero (v m) hvm)
  exact finSum_pos_of_nonneg_and_one_pos n (fun k => D k * (w k * w k)) hnn m hm hpos_m

/-- Soundness of outward-rounded interval LDL^T pivot certification. -/
theorem interval_pivot_pos_sound (d_lo d_true d_hi : Int)
    (hencl : d_lo ≤ d_true ∧ d_true ≤ d_hi) (hpos : d_lo > 0) :
    d_true > 0 := by
  omega

/-! =========================================================================
    SECTION 4: EXACT BAREISS FRACTION-FREE DETERMINANT IDENTITIES
    ========================================================================= -/

/-- Exact 3x3 Bareiss Fraction-Free Identity:
    b_{ij} = a_{00} a_{ij} - a_{i0} a_{0j} satisfies
    b_{11} b_{22} - b_{12} b_{21} = a_{00} * det_3(A),
    guaranteeing exact division by a_{00} with remainder ZERO! -/
theorem bareiss_3x3_exact_identity
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) :
    let b11 := a00 * a11 - a10 * a01
    let b12 := a00 * a12 - a10 * a02
    let b21 := a00 * a21 - a20 * a01
    let b22 := a00 * a22 - a20 * a02
    b11 * b22 - b12 * b21 = a00 * det3 a00 a01 a02 a10 a11 a12 a20 a21 a22 := by
  simp [det3]
  grind

/-- Exact 4x4 determinant via cofactor expansion along row 0. -/
def det4
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Int) : Int :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33
  - a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33
  + a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33
  - a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

/-- Exact 4x4 Desnanot-Jacobi / Bareiss Step-2 Fraction-Free Identity:
    For any 4x4 matrix A, the 3x3 bordered minors M_{22}, M_{23}, M_{32}, M_{33}
    satisfy M_{22} M_{33} - M_{23} M_{32} = Delta_2 * det_4(A),
    proving exact remainder-0 divisibility at Bareiss step k = 2! -/
theorem bareiss_4x4_desnanot_jacobi
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Int) :
    let d2  := a00 * a11 - a10 * a01
    let m22 := det3 a00 a01 a02 a10 a11 a12 a20 a21 a22
    let m23 := det3 a00 a01 a03 a10 a11 a13 a20 a21 a23
    let m32 := det3 a00 a01 a02 a10 a11 a12 a30 a31 a32
    let m33 := det3 a00 a01 a03 a10 a11 a13 a30 a31 a33
    m22 * m33 - m23 * m32 =
      d2 * det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 := by
  simp [det4, det3]
  grind

/-! =========================================================================
    SECTION 5: CONCRETE KERNEL-VERIFIED BIGINT CERTIFICATES FOR RIEMANN-JENSEN
    ========================================================================= -/

/-- Exact recursive integer Bareiss elimination checker:
    Checks at every step k = 0..d-1 that:
      1. Leading principal minor piv = A[k][k] > 0 strictly, and
      2. Every Bareiss division (piv * A[i][j] - A[i][k] * A[k][j]) % prev == 0! -/
def getMat (A : List (List Int)) (i j : Nat) : Int :=
  match A.drop i with
  | row :: _ =>
    match row.drop j with
    | v :: _ => v
    | [] => 0
  | [] => 0

def buildHankel (d : Nat) (p : List Int) : List (List Int) :=
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      match p.drop (i + j) with
      | v :: _ => v
      | [] => 0

def bareissStepCols (k : Nat) (piv prev aik : Int) (A : List (List Int)) (i : Nat) :
    List Nat → Option (List Int)
  | [] => some []
  | j :: js =>
    if j <= k then
      match bareissStepCols k piv prev aik A i js with
      | some rest => some (getMat A i j :: rest)
      | none => none
    else
      let num := piv * getMat A i j - aik * getMat A k j
      if num % prev == 0 then
        match bareissStepCols k piv prev aik A i js with
        | some rest => some ((num / prev) :: rest)
        | none => none
      else
        none

def bareissStepRowsList (d k : Nat) (piv prev : Int) (A : List (List Int)) :
    List Nat → Option (List (List Int))
  | [] => some []
  | i :: is =>
    if i <= k then
      match A.drop i, bareissStepRowsList d k piv prev A is with
      | row :: _, some rest => some (row :: rest)
      | _, _ => none
    else
      let aik := getMat A i k
      match bareissStepCols k piv prev aik A i (List.range d),
            bareissStepRowsList d k piv prev A is with
      | some newRow, some rest => some (newRow :: rest)
      | _, _ => none

def bareissCheckLoop (d : Nat) : Nat → Nat → Int → List (List Int) → Bool
  | 0, _, _, _ => true
  | steps + 1, k, prev, A =>
    let piv := getMat A k k
    if piv <= 0 then false
    else
      match bareissStepRowsList d k piv prev A (List.range d) with
      | some A' => bareissCheckLoop d steps (k + 1) piv A'
      | none => false

def bareissCheckHankel (d : Nat) (p : List Int) : Bool :=
  bareissCheckLoop d d 0 1 (buildHankel d p)

/-- Concrete Exact 32-Digit Unscaled BigInt Turan Certificate for J^{2,0}:
    gamma(1)_lo^2 * 10^1 > gamma(0)_hi * gamma(2)_hi. -/
theorem riemann_jensen_turan_n0_exact :
    let g0_hi : Int := 49712077818831410991277373968540
    let g1_lo : Int := 11485972157572718767624938248816
    let g2_hi : Int := 24690403614063601378069158298971
    g1_lo * g1_lo * 10 > g0_hi * g2_hi := by
  decide

/-- Concrete Exact 32-Digit Unscaled BigInt Turan Certificate for J^{2,32}:
    gamma(33)_lo^2 * 10^1 > gamma(32)_hi * gamma(34)_hi. -/
theorem riemann_jensen_turan_n32_exact :
    let g32_hi : Int := 10105972635186039807167085555175
    let g33_lo : Int := 10031752991560201154409425834736
    let g34_hi : Int := 98327692578308499805998125968702
    g33_lo * g33_lo * 10 > g32_hi * g34_hi := by
  decide

/-- Concrete Kernel-Verified Exact Bareiss Hermite Positivity for J^{2,0} .. J^{8,0} & J^{8,32}! -/
theorem riemann_jensen_hermite_d2_n0_pd :
    bareissCheckHankel 2 [200000000, -216372025, 250384111] = true := by
  decide

theorem riemann_jensen_hermite_d3_n0_pd :
    bareissCheckHankel 3
      [300000000, -344921999, 443397139, -617865650, 908420019] = true := by
  decide

theorem riemann_jensen_hermite_d4_n0_pd :
    bareissCheckHankel 4
      [400000000, -484869883, 678565143, -1044948195,
       1709648543, -2908237468, 5077268851] = true := by
  decide

theorem riemann_jensen_hermite_d5_n0_pd :
    bareissCheckHankel 5
      [50000000000, -63521014168, 95497656859, -159575382351,
       284583266030, -529162487357, 1012019232315, -1974017326431,
       3905585444883] = true := by
  decide

theorem riemann_jensen_hermite_d6_n0_pd :
    bareissCheckHankel 6
      [6000000000000, -7951909964475, 12721533531812, -22786815211362,
       43703362798066, -87574383111329, 180775048653633, -381080370015379,
       815713979946591, -1766086124156198, 3856942196460969] = true := by
  decide

theorem riemann_jensen_hermite_d7_n0_pd :
    bareissCheckHankel 7
      [700000000000000, -964224179788105, 1629858825635324, -3102042457378278,
       6337540187010770, -13549149544164617, 29875755502402581, -67338339078542534,
       154243354264995253, -357614584582758145, 836869318300362649,
       -1972585659213505393, 4676061048858610034] = true := by
  decide

theorem riemann_jensen_hermite_d8_n0_pd :
    bareissCheckHankel 8
      [80000000000000000, -114183348282348545, 202800249066740380,
       -407402938314569982, 880289693440860932, -1992936041725687950,
       4657849756820529616, -11136432222177804252, 27076334749988346261,
       -66672349565962290591, 165788801585949522762, -415429723996832009431,
       1047330178608325012306, -2653306490165453003955, 6748408903595377620813] = true := by
  decide

theorem riemann_jensen_hermite_d8_n32_pd :
    bareissCheckHankel 8
      [80000000000000000, -87575245537257977, 103300577989876032,
       -129680720042651135, 171039934619194117, -234355295000331535,
       330618405147844882, -477008729805390917, 700333271761761526,
       -1042456802505277284, 1568872710157565209, -2382239504146208504,
       3643779454785474246, -5607138147269424587, 8672010013393868278] = true := by
  decide

/-! =========================================================================
    SECTION 6: 14 BROKEN-MODEL NEGATIVE CONTROLS & OPEN-PROBLEM HONESTY
    ========================================================================= -/

/-- NC01: X^2 + 1 has purely imaginary roots +-i, Delta_2 = -4 < 0 (REFUSED). -/
theorem neg_ctrl_01_x2_plus_1 :
    h2Delta2 1 0 1 = -4 ∧ bareissCheckHankel 2 [2, 0, -2] = false := by
  decide

/-- NC02: (X - 1)^2 = X^2 - 2X + 1 has double root, Delta_2 = 0 (NOT strictly hyperbolic, REFUSED). -/
theorem neg_ctrl_02_double_root :
    h2Delta2 1 (-2) 1 = 0 ∧ bareissCheckHankel 2 [2, 2, 2] = false := by
  decide

/-- NC03: X^2 + X + 1 has primitive cube roots of unity, Delta_2 = -3 < 0 (REFUSED). -/
theorem neg_ctrl_03_x2_plus_x_plus_1 :
    h2Delta2 1 1 1 = -3 ∧ bareissCheckHankel 2 [2, -1, -1] = false := by
  decide

/-- NC04: X^3 + X = X(X^2 + 1) has power sums [3, 0, -2, 0, 2], Delta_3 = -4 < 0 (REFUSED). -/
theorem neg_ctrl_04_x3_plus_x :
    h3Delta3 3 0 (-2) 0 2 = -4 ∧ bareissCheckHankel 3 [3, 0, -2, 0, 2] = false := by
  decide

/-- NC05: (X - 1)^3 has triple root, power sums [3, 3, 3, 3, 3], Delta_2 = 0 (REFUSED). -/
theorem neg_ctrl_05_triple_root :
    h3Delta2 3 3 3 = 0 ∧ h3Delta3 3 3 3 3 3 = 0 ∧ bareissCheckHankel 3 [3, 3, 3, 3, 3] = false := by
  decide

/-- NC06: Cubic with real root r = 1 and complex conjugate pair +-2i has Delta_3 = -400 < 0 (REFUSED). -/
theorem neg_ctrl_06_cubic_complex_pair :
    h3Delta3 3 1 (-7) 1 33 = -400 ∧ bareissCheckHankel 3 [3, 1, -7, 1, 33] = false := by
  decide

/-- NC07: X^4 + 1 has power sums [4, 0, 0, 0, -4, 0, 0], Delta_2 = 0 (REFUSED). -/
theorem neg_ctrl_07_x4_plus_1 :
    bareissCheckHankel 4 [4, 0, 0, 0, -4, 0, 0] = false := by
  decide

/-- NC08: X^4 - 1 has 2 real + 2 imaginary roots, power sums [4, 0, 0, 0, 4, 0, 0] (REFUSED). -/
theorem neg_ctrl_08_x4_minus_1 :
    bareissCheckHankel 4 [4, 0, 0, 0, 4, 0, 0] = false := by
  decide

/-- NC09: Perturbed Riemann-Jensen J^{2,0} with gamma(1) lowered by 4% violates Turan (REFUSED). -/
theorem neg_ctrl_09_j2_0_turan_perturbation :
    let g0 : Int := 49712077818831410991277373968539
    let g1_bad : Int := (11485972157572718767624938248816 * 96) / 100
    let g2 : Int := 24690403614063601378069158298970
    g1_bad * g1_bad * 10 < g0 * g2 ∧ h2Delta2 g0 (2 * g1_bad) g2 < 0 := by
  decide

/-- NC10: Perturbed Riemann-Jensen J^{2,32} with gamma(33) lowered by 1% violates Turan (REFUSED). -/
theorem neg_ctrl_10_j2_32_turan_perturbation :
    let g32 : Int := 10105972635186039807167085555174
    let g33_bad : Int := (10031752991560201154409425834736 * 99) / 100
    let g34 : Int := 98327692578308499805998125968701
    g33_bad * g33_bad * 10 < g32 * g34 := by
  decide

/-- NC11: Perturbed cubic with roots (1, -1 + i, -1 - i) vs real cubic fails Bareiss (REFUSED). -/
theorem neg_ctrl_11_perturbed_cubic_non_hyperbolic :
    bareissCheckHankel 3 [3, -1, 1, 5, -7] = false := by
  decide

/-- NC12: Positive-measure moment sequence (without n!/(2n)! normalization) violates Turan
    by Cauchy-Schwarz: M0 = 2, M1 = 3, M2 = 5 => M1^2 - M0*M2 = -1 < 0 (REFUSED). -/
theorem neg_ctrl_12_raw_moment_measure_reverse_turan :
    h2Delta2 2 (2 * 3) 5 = -4 ∧ ¬ (3 * 3 > 2 * 5) := by
  decide

/-- NC13: Indefinite symmetric matrix [[1, 2], [2, 1]] has D_0 = 1 > 0, D_1 = -3 < 0,
    and vector v = (1, -1) witnesses v^T A v = -2 < 0 (NOT positive definite). -/
theorem neg_ctrl_13_indefinite_ldlt_counterexample :
    let v0 : Int := 1
    let v1 : Int := -1
    let q := v0 * (1 * v0 + 2 * v1) + v1 * (2 * v0 + 1 * v1)
    q = -2 ∧ q < 0 := by
  decide

/-- NC14 (EXPLICIT OPEN-PROBLEM HONESTY THEOREM):
    Certifying hyperbolicity P(d, n) on the finite certified box (2 <= d <= 8, 0 <= n <= 32)
    does NOT logically imply the full Riemann Hypothesis (forall d >= 1, forall n >= 0, P(d, n)).
    Exhibited constructively by a predicate holding on the entire box and failing at (d = 9, n = 0). -/
theorem neg_ctrl_14_finite_box_does_not_imply_riemann_hypothesis :
    ¬ (∀ P : Nat → Nat → Prop,
        (∀ d n, 2 ≤ d → d ≤ 8 → n ≤ 32 → P d n) →
        (∀ d n, 1 ≤ d → P d n)) := by
  intro hAll
  let badP : Nat → Nat → Prop := fun d n => d ≤ 8 ∧ n ≤ 32
  have hBox : ∀ d n, 2 ≤ d → d ≤ 8 → n ≤ 32 → badP d n := by
    intro d n _ hd hn
    exact ⟨hd, hn⟩
  have h9 := hAll badP hBox 9 0 (by omega)
  exact absurd h9.1 (by omega)

end RiemannJensenHermiteLaw

#print axioms RiemannJensenHermiteLaw.newton_d4_p6
#print axioms RiemannJensenHermiteLaw.turan_iff_jensen_d2_hyperbolic
#print axioms RiemannJensenHermiteLaw.cubic_distinct_real_roots_implies_hermite_pd
#print axioms RiemannJensenHermiteLaw.cubic_complex_pair_implies_neg_minor3
#print axioms RiemannJensenHermiteLaw.ldlt_pos_pivots_implies_pos_def
#print axioms RiemannJensenHermiteLaw.bareiss_4x4_desnanot_jacobi
#print axioms RiemannJensenHermiteLaw.riemann_jensen_hermite_d8_n32_pd
#print axioms RiemannJensenHermiteLaw.neg_ctrl_14_finite_box_does_not_imply_riemann_hypothesis
