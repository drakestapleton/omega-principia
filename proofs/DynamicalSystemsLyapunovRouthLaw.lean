/-
  DynamicalSystemsLyapunovRouthLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Dynamical Systems,
  Stability Theory, and Differential Equations:
    1. Elementary Integer & 2x2 Matrix/Quadratic-Form Foundations (Sylvester PD,
       Cayley-Hamilton, Symmetrized Determinant Identity, Adjoint-Trace Positivity)
    2. Universal Routh-Hurwitz Stability Criterion (Degrees 2, 3, 4, 5), Exact Factored
       Determinant Identities & Universal Hopf Bifurcation Boundary (Delta_2 = 0, Delta_3 = 0)
    3. Universal Continuous 2x2 Algebraic Lyapunov Equation (A^T P + P A = -Q):
       Closed-Form Solution, Positive Definiteness, Uniqueness, Full Converse & Iff
       Equivalence with Hurwitz Stability, plus 3x3 Companion Witness
    4. Universal Discrete Jury-Schur Stability (Degrees 2 & 3), Exact Mobius-Bilinear
       Bridge to Routh-Hurwitz, and Universal 2x2 Discrete Stein Equation (A^T P A - P = -Q)
       Full Iff Equivalence with Schur Stability
    5. Nonlinear Polynomial Lyapunov Functions, Gradient Flows & LaSalle Invariance:
       Duffing Oscillator, Lienard Systems, Van der Pol Sign-Change, Cubic Feedback
       Stabilization, and 2D Quartic Gradient Flows
    6. Universal Lorenz System Global Absorbing-Ellipsoid Trapping-Region Proof
       (for ALL sigma, r, b > 0, plus exact rational b = bn/bd and classic (10, 28, 8/3))
    7. Conservative First Integrals (Poisson Brackets, Duffing, 2-DOF Henon-Heiles,
       2D & 3D Lotka-Volterra), 2D Trace-Det 9-Regime Phase Portrait Classification,
       and Universal Kahan-Hirota 2D Lotka-Volterra Exact Rational Step Invariance
       & Exact Time-Reversibility
    8. 20 Formal Broken-Model Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_20_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace DynamicalSystemsLyapunovRouth

/-! =========================================================================
    SECTION 1: Elementary Integer & 2x2 Matrix / Quadratic-Form Foundations
    ========================================================================= -/

/-- Non-negativity of every integer square. -/
theorem int_sq_nonneg (a : Int) : a * a ≥ 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

/-- Strict positivity of the square of a nonzero integer. -/
theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : a * a > 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · exact Int.mul_pos_of_neg_of_neg hneg hneg
  · exact False.elim (ha hz)
  · exact Int.mul_pos hpos hpos

/-- An integer square vanishes iff the integer vanishes. -/
theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h; rw [h]; omega

/-- Sum of two squares is strictly positive if either term is nonzero. -/
theorem int_sum_sq_pos_of_ne_zero {a b : Int} (h : a ≠ 0 ∨ b ≠ 0) : a * a + b * b > 0 := by
  have ha := int_sq_nonneg a
  have hb := int_sq_nonneg b
  rcases h with ha0 | hb0
  · have h1 := int_sq_pos_of_ne_zero ha0; omega
  · have h2 := int_sq_pos_of_ne_zero hb0; omega

/-- If `a > 0` and `a * b > 0`, then `b > 0`. -/
theorem int_pos_of_mul_pos_left {a b : Int} (ha : a > 0) (hab : a * b > 0) : b > 0 := by
  rcases Int.lt_trichotomy b 0 with hneg | hz | hpos
  · have h := Int.mul_neg_of_pos_of_neg ha hneg; omega
  · subst hz; simp at hab
  · exact hpos

/-- If `a > 0` and `a * b < 0`, then `b < 0`. -/
theorem int_neg_of_mul_neg_left {a b : Int} (ha : a > 0) (hab : a * b < 0) : b < 0 := by
  rcases Int.lt_trichotomy b 0 with hneg | hz | hpos
  · exact hneg
  · subst hz; simp at hab
  · have h := Int.mul_pos ha hpos; omega

/-- If two integers have strictly positive sum and strictly positive product, both are positive. -/
theorem int_pos_and_pos_of_sum_and_mul_pos {a b : Int} (hsum : a + b > 0) (hmul : a * b > 0) :
    a > 0 ∧ b > 0 := by
  rcases Int.lt_trichotomy a 0 with haneg | haz | hapos
  · rcases Int.lt_trichotomy b 0 with hbneg | hbz | hbpos
    · omega
    · subst hbz; simp at hmul
    · have h := Int.mul_neg_of_neg_of_pos haneg hbpos; omega
  · subst haz; simp at hmul
  · exact ⟨hapos, int_pos_of_mul_pos_left hapos hmul⟩

/-- Product of two non-negative integers is non-negative. -/
theorem int_mul_nonneg {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · omega
  · subst hz; omega
  · rcases Int.lt_trichotomy b 0 with hbneg | hbz | hbpos
    · omega
    · subst hbz; omega
    · have h := Int.mul_pos hpos hbpos; omega

/-- General 2x2 integer matrix. -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

/-- Symmetric 2x2 integer matrix `[p11, p12; p12, p22]`. -/
structure Sym2 where
  p11 : Int
  p12 : Int
  p22 : Int
  deriving DecidableEq, Repr

def sym2ToMat (P : Sym2) : Mat2 := ⟨P.p11, P.p12, P.p12, P.p22⟩
def m2Zero : Mat2 := ⟨0, 0, 0, 0⟩
def m2Id : Mat2 := ⟨1, 0, 0, 1⟩
def m2Add (A B : Mat2) : Mat2 := ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩
def m2Sub (A B : Mat2) : Mat2 := ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩
def m2Neg (A : Mat2) : Mat2 := ⟨-A.a11, -A.a12, -A.a21, -A.a22⟩
def m2Scale (k : Int) (A : Mat2) : Mat2 := ⟨k * A.a11, k * A.a12, k * A.a21, k * A.a22⟩
def m2Trans (A : Mat2) : Mat2 := ⟨A.a11, A.a21, A.a12, A.a22⟩
def m2Mul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩
def m2Tr (A : Mat2) : Int := A.a11 + A.a22
def m2Det (A : Mat2) : Int := A.a11 * A.a22 - A.a12 * A.a21
def m2Adj (A : Mat2) : Mat2 := ⟨A.a22, -A.a12, -A.a21, A.a11⟩

def sym2Det (P : Sym2) : Int := P.p11 * P.p22 - P.p12 * P.p12
def sym2Quad (P : Sym2) (x y : Int) : Int := P.p11 * x * x + 2 * P.p12 * x * y + P.p22 * y * y
def sym2PD (P : Sym2) : Prop := P.p11 > 0 ∧ sym2Det P > 0
def sym2PSD (P : Sym2) : Prop := P.p11 ≥ 0 ∧ P.p22 ≥ 0 ∧ sym2Det P ≥ 0

/-- Extensionality for `Mat2`. -/
theorem mat2_ext {A B : Mat2}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp only [Mat2.mk.injEq]; exact ⟨h11, h12, h21, h22⟩

/-- Every positive-definite 2x2 symmetric matrix has strictly positive `(2,2)` entry. -/
theorem sym2PD_p22_pos {P : Sym2} (hP : sym2PD P) : P.p22 > 0 := by
  rcases hP with ⟨hp11, hdet⟩
  have hsq := int_sq_nonneg P.p12
  have hprod : P.p11 * P.p22 > 0 := by unfold sym2Det at hdet; omega
  exact int_pos_of_mul_pos_left hp11 hprod

/-- Completion-of-squares identity for any 2x2 quadratic form. -/
theorem sym2Quad_mul_p11_eq (P : Sym2) (x y : Int) :
    P.p11 * sym2Quad P x y =
      (P.p11 * x + P.p12 * y) * (P.p11 * x + P.p12 * y) + sym2Det P * (y * y) := by
  unfold sym2Quad sym2Det; grind

/-- Universal Sylvester PD theorem: `sym2PD P` implies `x^T P x > 0` for every nonzero `(x, y)`. -/
theorem sym2PD_quad_pos {P : Sym2} (hP : sym2PD P) {x y : Int} (hxy : x ≠ 0 ∨ y ≠ 0) :
    sym2Quad P x y > 0 := by
  have hid := sym2Quad_mul_p11_eq P x y
  rcases hP with ⟨hp11, hdet⟩
  have hsq1 := int_sq_nonneg (P.p11 * x + P.p12 * y)
  have hsqy := int_sq_nonneg y
  have hmul_pos : P.p11 * sym2Quad P x y > 0 := by
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by rcases hxy with h1 | h2; exact h1; exact False.elim (h2 rfl)
      have hpx : P.p11 * x ≠ 0 := by
        intro h0
        rcases Int.mul_eq_zero.mp h0 with h1 | h2
        · omega
        · exact hx h2
      have hpos := int_sq_pos_of_ne_zero hpx
      simp at hid
      omega
    · have hy2 := int_sq_pos_of_ne_zero hy
      have hd := Int.mul_pos hdet hy2
      omega
  exact int_pos_of_mul_pos_left hp11 hmul_pos

/-- Universal non-negativity of a positive-definite 2x2 quadratic form. -/
theorem sym2PD_quad_nonneg {P : Sym2} (hP : sym2PD P) (x y : Int) : sym2Quad P x y ≥ 0 := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨hx, hy⟩; subst hx; subst hy; unfold sym2Quad; omega
  · have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_cases hx : x = 0
      · right; intro hy; exact h ⟨hx, hy⟩
      · left; exact hx
    have hpos := sym2PD_quad_pos hP hne; omega

/-- Non-negativity of any PSD 2x2 quadratic form. -/
theorem sym2PSD_quad_nonneg {P : Sym2} (hP : sym2PSD P) (x y : Int) : sym2Quad P x y ≥ 0 := by
  rcases hP with ⟨hp11, hp22, hdet⟩
  by_cases h0 : P.p11 = 0
  · have h12 : P.p12 = 0 := by
      unfold sym2Det at hdet
      rw [h0] at hdet
      have hsq := int_sq_nonneg P.p12
      have hsq0 : P.p12 * P.p12 = 0 := by omega
      exact (int_sq_eq_zero_iff P.p12).mp hsq0
    unfold sym2Quad
    rw [h0, h12]
    have hy2 := int_sq_nonneg y
    have hpy := int_mul_nonneg hp22 hy2
    have e : P.p22 * y * y = P.p22 * (y * y) := by grind
    omega
  · have hp11_pos : P.p11 > 0 := by omega
    have hid := sym2Quad_mul_p11_eq P x y
    have hsq1 := int_sq_nonneg (P.p11 * x + P.p12 * y)
    have hsqy := int_sq_nonneg y
    have hterm := int_mul_nonneg hdet hsqy
    have hprod : P.p11 * sym2Quad P x y ≥ 0 := by omega
    rcases Int.lt_trichotomy (sym2Quad P x y) 0 with hneg | hz | hpos
    · have hbad := Int.mul_neg_of_pos_of_neg hp11_pos hneg; omega
    · omega
    · omega

/-- Multiplicativity of the 2x2 determinant. -/
theorem m2Det_mul (A B : Mat2) : m2Det (m2Mul A B) = m2Det A * m2Det B := by
  unfold m2Det m2Mul; grind

/-- 2x2 Cayley-Hamilton identity in adjoint form: `A * (A - tr(A) I) = -det(A) I`. -/
theorem m2_cayley_hamilton_adj (A : Mat2) :
    m2Mul A (m2Sub A (m2Scale (m2Tr A) m2Id)) = m2Scale (-m2Det A) m2Id := by
  apply mat2_ext <;> (unfold m2Mul m2Sub m2Scale m2Tr m2Det m2Id; grind)

/-- Fundamental symmetrized-determinant identity: `det(M^T + M) = 4 det(M) - (m12 - m21)^2`. -/
theorem m2_det_sym_part (M : Mat2) :
    m2Det (m2Add (m2Trans M) M) = 4 * m2Det M - (M.a12 - M.a21) * (M.a12 - M.a21) := by
  unfold m2Det m2Add m2Trans; grind

/-- Universal positivity of `tr(adj(P) * Q)` for positive-definite `P` and `Q`. -/
theorem m2_tr_adj_mul_pos {P Q : Sym2} (hP : sym2PD P) (hQ : sym2PD Q) :
    m2Tr (m2Mul (m2Adj (sym2ToMat P)) (sym2ToMat Q)) > 0 := by
  have hq : sym2Quad Q (-P.p12) P.p11 > 0 := by
    apply sym2PD_quad_pos hQ
    right; exact Int.ne_of_gt hP.1
  have hid :
      P.p11 * m2Tr (m2Mul (m2Adj (sym2ToMat P)) (sym2ToMat Q)) =
        sym2Det P * Q.p11 + sym2Quad Q (-P.p12) P.p11 := by
    unfold m2Tr m2Mul m2Adj sym2ToMat sym2Det sym2Quad; grind
  have h1 := Int.mul_pos hP.2 hQ.1
  have hprod : P.p11 * m2Tr (m2Mul (m2Adj (sym2ToMat P)) (sym2ToMat Q)) > 0 := by omega
  exact int_pos_of_mul_pos_left hP.1 hprod

/-- Universal non-negativity of `tr(adj(Q) * R)` for `Q` PD and `R` PSD. -/
theorem m2_tr_adj_mul_nonneg {Q R : Sym2} (hQ : sym2PD Q) (hR : sym2PSD R) :
    m2Tr (m2Mul (m2Adj (sym2ToMat Q)) (sym2ToMat R)) ≥ 0 := by
  have hr : sym2Quad R (-Q.p12) Q.p11 ≥ 0 := sym2PSD_quad_nonneg hR (-Q.p12) Q.p11
  have hid :
      Q.p11 * m2Tr (m2Mul (m2Adj (sym2ToMat Q)) (sym2ToMat R)) =
        sym2Det Q * R.p11 + sym2Quad R (-Q.p12) Q.p11 := by
    unfold m2Tr m2Mul m2Adj sym2ToMat sym2Det sym2Quad; grind
  have hdq := hQ.2
  have h1 := int_mul_nonneg (by omega : sym2Det Q ≥ 0) hR.1
  have hprod : Q.p11 * m2Tr (m2Mul (m2Adj (sym2ToMat Q)) (sym2ToMat R)) ≥ 0 := by omega
  rcases Int.lt_trichotomy (m2Tr (m2Mul (m2Adj (sym2ToMat Q)) (sym2ToMat R))) 0 with hneg | hz | hpos
  · have hbad := Int.mul_neg_of_pos_of_neg hQ.1 hneg; omega
  · omega
  · omega

/-- Determinant of a sum of two symmetric 2x2 matrices: `det(Q + R) = det(Q) + det(R) + tr(adj(Q) R)`. -/
theorem m2_det_add_sym (Q R : Sym2) :
    m2Det (m2Add (sym2ToMat Q) (sym2ToMat R)) =
      sym2Det Q + sym2Det R + m2Tr (m2Mul (m2Adj (sym2ToMat Q)) (sym2ToMat R)) := by
  unfold m2Det m2Add sym2ToMat sym2Det m2Tr m2Mul m2Adj; grind

/-- Strict determinant monotonicity: `Q ≻ 0` and `R ⪰ 0` implies `det(Q + R) > det(R)`. -/
theorem m2_det_add_pd_psd {Q R : Sym2} (hQ : sym2PD Q) (hR : sym2PSD R) :
    m2Det (m2Add (sym2ToMat Q) (sym2ToMat R)) > sym2Det R := by
  rw [m2_det_add_sym Q R]
  have htr := m2_tr_adj_mul_nonneg hQ hR
  have hdq := hQ.2
  omega

/-- Congruence of a PD matrix `M^T P M` is symmetric and PSD. -/
def sym2Congruence (M : Mat2) (P : Sym2) : Sym2 :=
  let r00 := M.a11 * P.p11 + M.a21 * P.p12
  let r01 := M.a11 * P.p12 + M.a21 * P.p22
  let r10 := M.a12 * P.p11 + M.a22 * P.p12
  let r11 := M.a12 * P.p12 + M.a22 * P.p22
  ⟨r00 * M.a11 + r01 * M.a21, r00 * M.a12 + r01 * M.a22, r10 * M.a12 + r11 * M.a22⟩

theorem sym2Congruence_eq_mat (M : Mat2) (P : Sym2) :
    sym2ToMat (sym2Congruence M P) = m2Mul (m2Trans M) (m2Mul (sym2ToMat P) M) := by
  apply mat2_ext <;> (unfold sym2ToMat sym2Congruence m2Mul m2Trans; grind)

theorem sym2Congruence_det (M : Mat2) (P : Sym2) :
    sym2Det (sym2Congruence M P) = m2Det M * m2Det M * sym2Det P := by
  unfold sym2Det sym2Congruence m2Det; grind

theorem sym2Congruence_psd (M : Mat2) {P : Sym2} (hP : sym2PD P) :
    sym2PSD (sym2Congruence M P) := by
  refine ⟨?_, ?_, ?_⟩
  · have hq := sym2PD_quad_nonneg hP M.a11 M.a21
    have hid : (sym2Congruence M P).p11 = sym2Quad P M.a11 M.a21 := by
      unfold sym2Congruence sym2Quad; grind
    omega
  · have hq := sym2PD_quad_nonneg hP M.a12 M.a22
    have hid : (sym2Congruence M P).p22 = sym2Quad P M.a12 M.a22 := by
      unfold sym2Congruence sym2Quad; grind
    omega
  · rw [sym2Congruence_det]
    have hdp := hP.2
    exact int_mul_nonneg (int_sq_nonneg (m2Det M)) (by omega : sym2Det P ≥ 0)

/-! =========================================================================
    SECTION 2: Universal Routh-Hurwitz Stability (Deg 2..5) & Hopf Boundary
    ========================================================================= -/

def rh2 (a0 a1 a2 : Int) : Prop := a0 > 0 ∧ a1 > 0 ∧ a2 > 0

def rh3Delta2 (a0 a1 a2 a3 : Int) : Int := a1 * a2 - a0 * a3
def rh3 (a0 a1 a2 a3 : Int) : Prop :=
  a0 > 0 ∧ a1 > 0 ∧ a2 > 0 ∧ a3 > 0 ∧ rh3Delta2 a0 a1 a2 a3 > 0

def rh4Delta3 (a0 a1 a2 a3 a4 : Int) : Int :=
  a3 * rh3Delta2 a0 a1 a2 a3 - a1 * a1 * a4
def rh4 (a0 a1 a2 a3 a4 : Int) : Prop :=
  a0 > 0 ∧ a1 > 0 ∧ a2 > 0 ∧ a3 > 0 ∧ a4 > 0 ∧
  rh3Delta2 a0 a1 a2 a3 > 0 ∧ rh4Delta3 a0 a1 a2 a3 a4 > 0

def rh5D12 (a0 a1 a2 a3 : Int) : Int := a1 * a2 - a0 * a3
def rh5D14 (a0 a1 a4 a5 : Int) : Int := a1 * a4 - a0 * a5
def rh5Delta3 (a0 a1 a2 a3 a4 a5 : Int) : Int :=
  a3 * rh5D12 a0 a1 a2 a3 - a1 * rh5D14 a0 a1 a4 a5
def rh5Delta4 (a0 a1 a2 a3 a4 a5 : Int) : Int :=
  a4 * rh5Delta3 a0 a1 a2 a3 a4 a5 -
    a5 * (a2 * rh5D12 a0 a1 a2 a3 - a0 * rh5D14 a0 a1 a4 a5)
def rh5 (a0 a1 a2 a3 a4 a5 : Int) : Prop :=
  a0 > 0 ∧ a1 > 0 ∧ a2 > 0 ∧ a3 > 0 ∧ a4 > 0 ∧ a5 > 0 ∧
  rh5D12 a0 a1 a2 a3 > 0 ∧ rh5Delta3 a0 a1 a2 a3 a4 a5 > 0 ∧
  rh5Delta4 a0 a1 a2 a3 a4 a5 > 0

/-- Degree-2 Routh-Hurwitz for two negative real roots `(s + r1)(s + r2)`. -/
theorem rh2_of_real_roots {r1 r2 : Int} (h1 : r1 > 0) (h2 : r2 > 0) :
    rh2 1 (r1 + r2) (r1 * r2) := by
  exact ⟨by omega, by omega, Int.mul_pos h1 h2⟩

/-- Degree-2 Routh-Hurwitz for complex-conjugate pair `(s + al)^2 + be^2` with `al > 0`. -/
theorem rh2_of_complex_pair {al be : Int} (hal : al > 0) :
    rh2 1 (2 * al) (al * al + be * be) := by
  have ha := int_sq_pos_of_ne_zero (Int.ne_of_gt hal)
  have hb := int_sq_nonneg be
  exact ⟨by omega, by omega, by omega⟩

/-- Positive scaling preserves degree-2 Routh-Hurwitz stability. -/
theorem rh2_scaled_pos {sc a0 a1 a2 : Int} (hsc : sc > 0) (h : rh2 a0 a1 a2) :
    rh2 (sc * a0) (sc * a1) (sc * a2) := by
  exact ⟨Int.mul_pos hsc h.1, Int.mul_pos hsc h.2.1, Int.mul_pos hsc h.2.2⟩

/-- Degree-2 Hurwitz polynomial has no non-negative real root. -/
theorem rh2_no_nonneg_real_root {a0 a1 a2 x : Int} (h : rh2 a0 a1 a2) (hx : x ≥ 0) :
    a0 * x * x + a1 * x + a2 > 0 := by
  rcases h with ⟨ha0, ha1, ha2⟩
  have h1 := int_mul_nonneg (by omega : a0 ≥ 0) (int_sq_nonneg x)
  have h2 := int_mul_nonneg (by omega : a1 ≥ 0) hx
  have hassoc : a0 * x * x = a0 * (x * x) := by grind
  omega

/-- Exact degree-3 Hurwitz minor identity for `sc * (s + r)((s + al)^2 + be^2)`. -/
theorem rh3_delta2_complex_factor_id (sc r al be : Int) :
    let q := al * al + be * be
    rh3Delta2 sc (sc * (r + 2 * al)) (sc * (2 * r * al + q)) (sc * r * q) =
      2 * al * (sc * sc) * ((r + al) * (r + al) + be * be) := by
  unfold rh3Delta2; grind

/-- Universal sufficiency: `sc * (s + r)((s + al)^2 + be^2)` is degree-3 Hurwitz for `sc, r, al > 0`. -/
theorem rh3_of_complex_factor {sc r al be : Int} (hsc : sc > 0) (hr : r > 0) (hal : al > 0) :
    let q := al * al + be * be
    rh3 sc (sc * (r + 2 * al)) (sc * (2 * r * al + q)) (sc * r * q) := by
  intro q
  have hq : q > 0 := by
    have ha := int_sq_pos_of_ne_zero (Int.ne_of_gt hal)
    have hb := int_sq_nonneg be
    omega
  have ha1 : sc * (r + 2 * al) > 0 := Int.mul_pos hsc (by omega)
  have hra : r * al > 0 := Int.mul_pos hr hal
  have h2ra : 2 * r * al = 2 * (r * al) := by grind
  have ha2 : sc * (2 * r * al + q) > 0 := Int.mul_pos hsc (by omega)
  have ha3 : sc * r * q > 0 := Int.mul_pos (Int.mul_pos hsc hr) hq
  have hd2 : rh3Delta2 sc (sc * (r + 2 * al)) (sc * (2 * r * al + q)) (sc * r * q) > 0 := by
    rw [rh3_delta2_complex_factor_id sc r al be]
    have hsc2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hsc)
    have hra2 := int_sq_pos_of_ne_zero (by omega : r + al ≠ 0)
    have hbe2 := int_sq_nonneg be
    exact Int.mul_pos (Int.mul_pos (by omega : 2 * al > 0) hsc2) (by omega)
  exact ⟨hsc, ha1, ha2, ha3, hd2⟩

/-- Exact degree-3 Hurwitz minor identity for three real roots `sc * (s + r1)(s + r2)(s + r3)`. -/
theorem rh3_delta2_real_factor_id (sc r1 r2 r3 : Int) :
    rh3Delta2 sc (sc * (r1 + r2 + r3)) (sc * (r1 * r2 + r2 * r3 + r3 * r1)) (sc * (r1 * r2 * r3)) =
      (sc * sc) * (r1 + r2) * (r2 + r3) * (r3 + r1) := by
  unfold rh3Delta2; grind

/-- Universal sufficiency: three strictly negative real roots imply degree-3 Routh-Hurwitz. -/
theorem rh3_of_three_real_roots {sc r1 r2 r3 : Int}
    (hsc : sc > 0) (h1 : r1 > 0) (h2 : r2 > 0) (h3 : r3 > 0) :
    rh3 sc (sc * (r1 + r2 + r3)) (sc * (r1 * r2 + r2 * r3 + r3 * r1)) (sc * (r1 * r2 * r3)) := by
  have hp12 := Int.mul_pos h1 h2
  have hp23 := Int.mul_pos h2 h3
  have hp31 := Int.mul_pos h3 h1
  have hp123 := Int.mul_pos hp12 h3
  have hd2 : rh3Delta2 sc (sc * (r1 + r2 + r3)) (sc * (r1 * r2 + r2 * r3 + r3 * r1)) (sc * (r1 * r2 * r3)) > 0 := by
    rw [rh3_delta2_real_factor_id]
    have hsc2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hsc)
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos hsc2 (by omega : r1 + r2 > 0)) (by omega : r2 + r3 > 0))
      (by omega : r3 + r1 > 0)
  exact ⟨hsc, Int.mul_pos hsc (by omega), Int.mul_pos hsc (by omega), Int.mul_pos hsc hp123, hd2⟩

/-- Universal necessity & sufficiency on factored complex cubic: `Delta_2 > 0 ↔ al > 0` (when `be ≠ 0`). -/
theorem rh3_complex_factor_delta2_pos_iff {sc r al be : Int} (hsc : sc > 0) (hbe : be ≠ 0) :
    let q := al * al + be * be
    rh3Delta2 sc (sc * (r + 2 * al)) (sc * (2 * r * al + q)) (sc * r * q) > 0 ↔ al > 0 := by
  intro q
  rw [rh3_delta2_complex_factor_id]
  have hsc2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hsc)
  have hbe2 := int_sq_pos_of_ne_zero hbe
  have hra2 := int_sq_nonneg (r + al)
  have hpos_fac : (sc * sc) * ((r + al) * (r + al) + be * be) > 0 :=
    Int.mul_pos hsc2 (by omega)
  constructor
  · intro h
    have hre : ((sc * sc) * ((r + al) * (r + al) + be * be)) * (2 * al) > 0 := by grind
    have h2al := int_pos_of_mul_pos_left hpos_fac hre
    omega
  · intro hal
    have hprod := Int.mul_pos (by omega : 2 * al > 0) hpos_fac
    grind

/-- Every degree-3 Hurwitz polynomial is strictly positive on `x ≥ 0`. -/
theorem rh3_no_nonneg_real_root {a0 a1 a2 a3 x : Int} (h : rh3 a0 a1 a2 a3) (hx : x ≥ 0) :
    a0 * x * x * x + a1 * x * x + a2 * x + a3 > 0 := by
  rcases h with ⟨ha0, ha1, ha2, ha3, _⟩
  have hx2 := int_sq_nonneg x
  have hx3 := int_mul_nonneg hx2 hx
  have t0 := int_mul_nonneg (by omega : a0 ≥ 0) hx3
  have t1 := int_mul_nonneg (by omega : a1 ≥ 0) hx2
  have t2 := int_mul_nonneg (by omega : a2 ≥ 0) hx
  have e0 : a0 * x * x * x = a0 * (x * x * x) := by grind
  have e1 : a1 * x * x = a1 * (x * x) := by grind
  omega

/-- Universal Hopf Bifurcation Factorization Theorem (Degree 3):
    `Delta_2 = 0` iff `a0 * P(s) = (a0 s + a1)(a0 s^2 + a2)` identically for all `s`. -/
theorem hopf3_delta2_zero_iff_factorization (a0 a1 a2 a3 : Int) :
    rh3Delta2 a0 a1 a2 a3 = 0 ↔
      ∀ s : Int, a0 * (a0 * s * s * s + a1 * s * s + a2 * s + a3) =
        (a0 * s + a1) * (a0 * s * s + a2) := by
  unfold rh3Delta2
  constructor
  · intro h s; grind
  · intro h
    have h0 := h 0
    grind

/-- Universal Hopf Pure-Imaginary Root Equivalence (Degree 3):
    When `a0 * w^2 = a2` (`a0 > 0`), `Re(P(i w)) = a3 - a1 w^2 = 0` iff `Delta_2 = 0`. -/
theorem hopf3_pure_imag_root_iff {a0 a1 a2 a3 w : Int}
    (ha0 : a0 > 0) (hw : a0 * (w * w) = a2) :
    (a3 - a1 * (w * w) = 0) ↔ rh3Delta2 a0 a1 a2 a3 = 0 := by
  unfold rh3Delta2
  constructor
  · intro h
    have hm : a0 * (a3 - a1 * (w * w)) = 0 := by rw [h]; omega
    grind
  · intro h
    have hm : a0 * (a3 - a1 * (w * w)) = 0 := by grind
    rcases Int.mul_eq_zero.mp hm with h0 | h1
    · omega
    · exact h1

/-- Factored Hopf polynomial `sc * (s + r)(s^2 + w^2)` lies strictly on the Hopf boundary `Delta_2 = 0`. -/
theorem hopf3_of_factored_imag (sc r w : Int) :
    let w2 := w * w
    rh3Delta2 sc (sc * r) (sc * w2) (sc * r * w2) = 0 ∧
    (sc * r * w2 - (sc * r) * w2 = 0) ∧
    (sc * w2 - sc * w2 = 0) := by
  unfold rh3Delta2; refine ⟨by grind, by grind, by grind⟩

/-- Exact sign-crossing of `Delta_2` across the Hopf boundary `al = 0`. -/
theorem hopf3_sign_crossing {sc r al be : Int} (hsc : sc > 0) (hbe : be ≠ 0) (hal : al < 0) :
    let q := al * al + be * be
    rh3Delta2 sc (sc * (r + 2 * al)) (sc * (2 * r * al + q)) (sc * r * q) < 0 := by
  intro q
  rw [rh3_delta2_complex_factor_id]
  have hsc2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hsc)
  have hbe2 := int_sq_pos_of_ne_zero hbe
  have hra2 := int_sq_nonneg (r + al)
  have hpos_fac : (sc * sc) * ((r + al) * (r + al) + be * be) > 0 := Int.mul_pos hsc2 (by omega)
  have hneg := Int.mul_neg_of_neg_of_pos (by omega : 2 * al < 0) hpos_fac
  grind

/-- Exact degree-4 `Delta_2` identity for `(s^2 + p1 s + q1)(s^2 + p2 s + q2)`. -/
theorem rh4_delta2_pair_id (p1 q1 p2 q2 : Int) :
    rh3Delta2 1 (p1 + p2) (q1 + q2 + p1 * p2) (p1 * q2 + p2 * q1) =
      p1 * q1 + p2 * q2 + p1 * p2 * (p1 + p2) := by
  unfold rh3Delta2; grind

/-- Exact degree-4 `Delta_3` master identity for `(s^2 + p1 s + q1)(s^2 + p2 s + q2)`. -/
theorem rh4_delta3_pair_id (p1 q1 p2 q2 : Int) :
    rh4Delta3 1 (p1 + p2) (q1 + q2 + p1 * p2) (p1 * q2 + p2 * q1) (q1 * q2) =
      p1 * p2 * ((q1 - q2) * (q1 - q2) + (p1 + p2) * (p1 * q2 + p2 * q1)) := by
  unfold rh4Delta3 rh3Delta2; grind

/-- Universal sufficiency: product of ANY two Hurwitz quadratics satisfies degree-4 Routh-Hurwitz. -/
theorem rh4_of_two_hurwitz_quadratics {p1 q1 p2 q2 : Int}
    (hp1 : p1 > 0) (hq1 : q1 > 0) (hp2 : p2 > 0) (hq2 : q2 > 0) :
    rh4 1 (p1 + p2) (q1 + q2 + p1 * p2) (p1 * q2 + p2 * q1) (q1 * q2) := by
  have hp1p2 := Int.mul_pos hp1 hp2
  have hp1q1 := Int.mul_pos hp1 hq1
  have hp2q2 := Int.mul_pos hp2 hq2
  have hp1q2 := Int.mul_pos hp1 hq2
  have hp2q1 := Int.mul_pos hp2 hq1
  have hq1q2 := Int.mul_pos hq1 hq2
  have hd2 : rh3Delta2 1 (p1 + p2) (q1 + q2 + p1 * p2) (p1 * q2 + p2 * q1) > 0 := by
    rw [rh4_delta2_pair_id]
    have h3 := Int.mul_pos hp1p2 (by omega : p1 + p2 > 0)
    omega
  have hd3 : rh4Delta3 1 (p1 + p2) (q1 + q2 + p1 * p2) (p1 * q2 + p2 * q1) (q1 * q2) > 0 := by
    rw [rh4_delta3_pair_id]
    have hsq := int_sq_nonneg (q1 - q2)
    have htrm := Int.mul_pos (by omega : p1 + p2 > 0) (by omega : p1 * q2 + p2 * q1 > 0)
    exact Int.mul_pos hp1p2 (by omega)
  exact ⟨by omega, by omega, by omega, by omega, hq1q2, hd2, hd3⟩

/-- Universal sufficiency: four strictly negative real roots satisfy degree-4 Routh-Hurwitz. -/
theorem rh4_of_four_real_roots {r1 r2 r3 r4 : Int}
    (h1 : r1 > 0) (h2 : r2 > 0) (h3 : r3 > 0) (h4 : r4 > 0) :
    rh4 1 ((r1 + r2) + (r3 + r4))
      (r1 * r2 + r3 * r4 + (r1 + r2) * (r3 + r4))
      ((r1 + r2) * (r3 * r4) + (r3 + r4) * (r1 * r2))
      ((r1 * r2) * (r3 * r4)) :=
  rh4_of_two_hurwitz_quadratics (by omega) (Int.mul_pos h1 h2) (by omega) (Int.mul_pos h3 h4)

/-- Degree-4 Hopf boundary: `(s^2 + p s + q)(s^2 + w^2)` has `Delta_3 = 0`, `Delta_2 > 0`, `P(i w) = 0`. -/
theorem hopf4_delta3_zero_of_imag_factor {p q w : Int} (hp : p > 0) (hq : q > 0) :
    let w2 := w * w
    rh4Delta3 1 p (q + w2) (p * w2) (q * w2) = 0 ∧
    rh3Delta2 1 p (q + w2) (p * w2) > 0 ∧
    (1 * (w2 * w2) - (q + w2) * w2 + q * w2 = 0) := by
  intro w2
  refine ⟨?_, ?_, ?_⟩
  · unfold rh4Delta3 rh3Delta2; grind
  · have hid : rh3Delta2 1 p (q + w2) (p * w2) = p * q := by unfold rh3Delta2; grind
    rw [hid]; exact Int.mul_pos hp hq
  · grind

/-- Universal Degree-4 Hopf Equivalence: when `a1 * w^2 = a3` (`a1 > 0`),
    `Re(P(i w)) = a0 w^4 - a2 w^2 + a4 = 0` iff `Delta_3 = 0`. -/
theorem hopf4_delta3_zero_iff_imag_root {a0 a1 a2 a3 a4 w : Int}
    (ha1 : a1 > 0) (hw : a1 * (w * w) = a3) :
    (a0 * (w * w) * (w * w) - a2 * (w * w) + a4 = 0) ↔ rh4Delta3 a0 a1 a2 a3 a4 = 0 := by
  unfold rh4Delta3 rh3Delta2
  have ha1sq : a1 * a1 > 0 := int_sq_pos_of_ne_zero (Int.ne_of_gt ha1)
  have hkey :
      (a1 * a1) * (a0 * (w * w) * (w * w) - a2 * (w * w) + a4) =
        -(a3 * (a1 * a2 - a0 * a3) - a1 * a1 * a4) := by grind
  constructor
  · intro h
    rw [h] at hkey; omega
  · intro h
    have h0 : (a1 * a1) * (a0 * (w * w) * (w * w) - a2 * (w * w) + a4) = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with hbad | hok
    · omega
    · exact hok

/-- Degree-5 Hurwitz determinant witness for `(s + 1)^5 = s^5 + 5 s^4 + 10 s^3 + 10 s^2 + 5 s + 1`:
    all Hurwitz minors strictly positive and `Delta_4 = 1024`. -/
theorem rh5_s_plus_1_pow5_witness :
    rh5 1 5 10 10 5 1 ∧ rh5Delta4 1 5 10 10 5 1 = 1024 := by
  unfold rh5 rh5Delta4 rh5Delta3 rh5D12 rh5D14
  omega

/-- Exact 4x4 Hurwitz cofactor expansion equivalence for `rh5Delta4`. -/
theorem rh5_delta4_cofactor_eq (a0 a1 a2 a3 a4 a5 : Int) :
    rh5Delta4 a0 a1 a2 a3 a4 a5 =
      a4 * (a1 * (a2 * a3 - a1 * a4) - a0 * (a3 * a3 - a1 * a5)) -
      a5 * (a1 * (a2 * a2 - a0 * a4) - a0 * (a2 * a3 - a0 * a5)) := by
  unfold rh5Delta4 rh5Delta3 rh5D12 rh5D14; grind

/-! =========================================================================
    SECTION 3: Universal Continuous 2x2 Algebraic Lyapunov Equation
    ========================================================================= -/

/-- Exact closed-form 2x2 Lyapunov solution `P_scaled = det(A) Q + (A - tr(A) I)^T Q (A - tr(A) I)`. -/
def lyap2ClosedForm (A : Mat2) (Q : Sym2) : Sym2 :=
  let B : Mat2 := ⟨-A.a22, A.a12, A.a21, -A.a11⟩
  let C := sym2Congruence B Q
  let d := m2Det A
  ⟨d * Q.p11 + C.p11, d * Q.p12 + C.p12, d * Q.p22 + C.p22⟩

/-- Universal Algebraic Lyapunov Matrix Identity:
    `A^T P + P A = 2 * tr(A) * det(A) * Q` for EVERY 2x2 matrix `A` and symmetric `Q`. -/
theorem lyap2_closed_form_eq (A : Mat2) (Q : Sym2) :
    let P := sym2ToMat (lyap2ClosedForm A Q)
    m2Add (m2Mul (m2Trans A) P) (m2Mul P A) =
      m2Scale (2 * m2Tr A * m2Det A) (sym2ToMat Q) := by
  apply mat2_ext <;> (unfold lyap2ClosedForm sym2Congruence sym2ToMat m2Add m2Mul m2Trans m2Scale m2Tr m2Det; grind)

/-- Exact quadratic-form decomposition of `lyap2ClosedForm A Q`. -/
theorem lyap2_closed_form_quad_decomp (A : Mat2) (Q : Sym2) (x y : Int) :
    sym2Quad (lyap2ClosedForm A Q) x y =
      m2Det A * sym2Quad Q x y + sym2Quad Q (-A.a22 * x + A.a12 * y) (A.a21 * x - A.a11 * y) := by
  unfold lyap2ClosedForm sym2Congruence sym2Quad m2Det; grind

/-- Universal positive-definiteness of `lyap2ClosedForm A Q` whenever `det(A) > 0` and `Q ≻ 0`. -/
theorem lyap2_closed_form_pd {A : Mat2} {Q : Sym2} (hdet : m2Det A > 0) (hQ : sym2PD Q) :
    sym2PD (lyap2ClosedForm A Q) := by
  let B : Mat2 := ⟨-A.a22, A.a12, A.a21, -A.a11⟩
  let C := sym2Congruence B Q
  have hC : sym2PSD C := sym2Congruence_psd B hQ
  have hdQ : sym2PD ⟨m2Det A * Q.p11, m2Det A * Q.p12, m2Det A * Q.p22⟩ := by
    refine ⟨Int.mul_pos hdet hQ.1, ?_⟩
    have hid : sym2Det ⟨m2Det A * Q.p11, m2Det A * Q.p12, m2Det A * Q.p22⟩ =
        (m2Det A * m2Det A) * sym2Det Q := by unfold sym2Det; grind
    rw [hid]
    exact Int.mul_pos (int_sq_pos_of_ne_zero (Int.ne_of_gt hdet)) hQ.2
  refine ⟨?_, ?_⟩
  · have h1 : (lyap2ClosedForm A Q).p11 = m2Det A * Q.p11 + C.p11 := rfl
    have hc1 := hC.1
    have hq1 : m2Det A * Q.p11 > 0 := Int.mul_pos hdet hQ.1
    omega
  · have hsum : sym2ToMat (lyap2ClosedForm A Q) =
        m2Add (sym2ToMat ⟨m2Det A * Q.p11, m2Det A * Q.p12, m2Det A * Q.p22⟩) (sym2ToMat C) := by
      apply mat2_ext <;> (unfold lyap2ClosedForm sym2ToMat m2Add; rfl)
    have hdet_eq : sym2Det (lyap2ClosedForm A Q) = m2Det (sym2ToMat (lyap2ClosedForm A Q)) := by
      unfold sym2Det m2Det sym2ToMat; rfl
    rw [hdet_eq, hsum]
    have hgt := m2_det_add_pd_psd hdQ hC
    have hc_det := hC.2.2
    omega

/-- Exact Lyapunov orbital derivative `Vdot(x) = 2 x^T P (Ax)` along `xdot = A x`. -/
def lyap2Vdot (A : Mat2) (P : Sym2) (x y : Int) : Int :=
  let ax := A.a11 * x + A.a12 * y
  let ay := A.a21 * x + A.a22 * y
  let px := P.p11 * x + P.p12 * y
  let py := P.p12 * x + P.p22 * y
  2 * (px * ax + py * ay)

/-- Exact orbital derivative identity for `lyap2ClosedForm A Q`. -/
theorem lyap2_closed_form_vdot_eq (A : Mat2) (Q : Sym2) (x y : Int) :
    lyap2Vdot A (lyap2ClosedForm A Q) x y = 2 * m2Tr A * m2Det A * sym2Quad Q x y := by
  unfold lyap2Vdot lyap2ClosedForm sym2Congruence sym2Quad m2Tr m2Det; grind

/-- Strict global Lyapunov decay `Vdot(x) < 0` for all `x ≠ 0` when `tr(A) < 0, det(A) > 0, Q ≻ 0`. -/
theorem lyap2_closed_form_vdot_neg {A : Mat2} {Q : Sym2}
    (htr : m2Tr A < 0) (hdet : m2Det A > 0) (hQ : sym2PD Q)
    {x y : Int} (hxy : x ≠ 0 ∨ y ≠ 0) :
    lyap2Vdot A (lyap2ClosedForm A Q) x y < 0 := by
  rw [lyap2_closed_form_vdot_eq]
  have hq := sym2PD_quad_pos hQ hxy
  have hneg := Int.mul_neg_of_neg_of_pos (by omega : 2 * m2Tr A < 0) hdet
  exact Int.mul_neg_of_neg_of_pos hneg hq

/-- Universal Converse Part 1: `A^T P + P A = -Q` with `P ≻ 0, Q ≻ 0` implies `tr(A) < 0`. -/
theorem lyap2_converse_tr_neg {A : Mat2} {P Q : Sym2}
    (hP : sym2PD P) (hQ : sym2PD Q)
    (heq : m2Add (m2Mul (m2Trans A) (sym2ToMat P)) (m2Mul (sym2ToMat P) A) = m2Neg (sym2ToMat Q)) :
    m2Tr A < 0 := by
  have htr_id :
      m2Tr (m2Mul (m2Adj (sym2ToMat P))
        (m2Add (m2Mul (m2Trans A) (sym2ToMat P)) (m2Mul (sym2ToMat P) A))) =
      2 * sym2Det P * m2Tr A := by
    unfold m2Tr m2Mul m2Adj m2Add m2Trans sym2ToMat sym2Det; grind
  have htr_rhs :
      m2Tr (m2Mul (m2Adj (sym2ToMat P)) (m2Neg (sym2ToMat Q))) =
      -m2Tr (m2Mul (m2Adj (sym2ToMat P)) (sym2ToMat Q)) := by
    unfold m2Tr m2Mul m2Adj m2Neg sym2ToMat; grind
  rw [heq, htr_rhs] at htr_id
  have hpos := m2_tr_adj_mul_pos hP hQ
  have hprod_neg : (2 * sym2Det P) * m2Tr A < 0 := by omega
  exact int_neg_of_mul_neg_left (by have := hP.2; omega) hprod_neg

/-- Universal Converse Part 2: `A^T P + P A = -Q` with `P ≻ 0, Q ≻ 0` implies `det(A) > 0`. -/
theorem lyap2_converse_det_pos {A : Mat2} {P Q : Sym2}
    (hP : sym2PD P) (hQ : sym2PD Q)
    (heq : m2Add (m2Mul (m2Trans A) (sym2ToMat P)) (m2Mul (sym2ToMat P) A) = m2Neg (sym2ToMat Q)) :
    m2Det A > 0 := by
  let M := m2Mul (sym2ToMat P) A
  have hsym : m2Add (m2Trans M) M = m2Neg (sym2ToMat Q) := by
    have ht : m2Trans M = m2Mul (m2Trans A) (sym2ToMat P) := by
      apply mat2_ext <;> (unfold M m2Trans m2Mul sym2ToMat; grind)
    rw [ht]; exact heq
  have hdet_lhs := m2_det_sym_part M
  rw [hsym] at hdet_lhs
  have hdet_neg : m2Det (m2Neg (sym2ToMat Q)) = sym2Det Q := by
    unfold m2Det m2Neg sym2ToMat sym2Det; grind
  have hdet_M : m2Det M = sym2Det P * m2Det A := by
    unfold M
    rw [m2Det_mul]
    unfold m2Det sym2ToMat sym2Det; rfl
  rw [hdet_neg, hdet_M] at hdet_lhs
  have hsq := int_sq_nonneg (M.a12 - M.a21)
  have hqdet := hQ.2
  have hprod_pos : (4 * sym2Det P) * m2Det A > 0 := by
    have hassoc : 4 * (sym2Det P * m2Det A) = (4 * sym2Det P) * m2Det A := by grind
    omega
  exact int_pos_of_mul_pos_left (by have := hP.2; omega) hprod_pos

/-- Universal 2x2 Lyapunov-Hurwitz Bi-Implication Theorem:
    There exist `P ≻ 0, Q ≻ 0` with `A^T P + P A = -Q` iff `tr(A) < 0 ∧ det(A) > 0`. -/
theorem lyap2_iff_hurwitz (A : Mat2) :
    (∃ P Q : Sym2, sym2PD P ∧ sym2PD Q ∧
      m2Add (m2Mul (m2Trans A) (sym2ToMat P)) (m2Mul (sym2ToMat P) A) = m2Neg (sym2ToMat Q)) ↔
    (m2Tr A < 0 ∧ m2Det A > 0) := by
  constructor
  · rintro ⟨P, Q, hP, hQ, heq⟩
    exact ⟨lyap2_converse_tr_neg hP hQ heq, lyap2_converse_det_pos hP hQ heq⟩
  · rintro ⟨htr, hdet⟩
    let Q0 : Sym2 := ⟨1, 0, 1⟩
    have hQ0 : sym2PD Q0 := by dsimp only [Q0]; unfold sym2PD sym2Det; dsimp; omega
    let k : Int := -2 * m2Tr A * m2Det A
    have h2tr : -2 * m2Tr A > 0 := by omega
    have hk : k > 0 := Int.mul_pos h2tr hdet
    let Q : Sym2 := ⟨k, 0, k⟩
    have hQ : sym2PD Q := by
      refine ⟨hk, ?_⟩
      dsimp only [Q]
      unfold sym2Det
      dsimp
      have hk2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hk)
      omega
    refine ⟨lyap2ClosedForm A Q0, Q, lyap2_closed_form_pd hdet hQ0, hQ, ?_⟩
    have heq := lyap2_closed_form_eq A Q0
    rw [heq]
    apply mat2_ext <;> (unfold m2Scale m2Neg sym2ToMat Q0 Q k; grind)

/-- Uniqueness of the 2x2 Lyapunov solution: for Hurwitz `A`, `A^T X + X A = 0` forces `X = 0`. -/
theorem lyap2_unique_zero_hom {A : Mat2} {X : Sym2}
    (htr : m2Tr A < 0) (hdet : m2Det A > 0)
    (heq : m2Add (m2Mul (m2Trans A) (sym2ToMat X)) (m2Mul (sym2ToMat X) A) = m2Zero) :
    X.p11 = 0 ∧ X.p12 = 0 ∧ X.p22 = 0 := by
  have h11 : 2 * (A.a11 * X.p11 + A.a21 * X.p12) = 0 := by
    have h := congrArg Mat2.a11 heq
    unfold m2Add m2Mul m2Trans sym2ToMat m2Zero at h; grind
  have h12 : A.a11 * X.p12 + A.a21 * X.p22 + A.a12 * X.p11 + A.a22 * X.p12 = 0 := by
    have h := congrArg Mat2.a12 heq
    unfold m2Add m2Mul m2Trans sym2ToMat m2Zero at h; grind
  have h22 : 2 * (A.a12 * X.p12 + A.a22 * X.p22) = 0 := by
    have h := congrArg Mat2.a22 heq
    unfold m2Add m2Mul m2Trans sym2ToMat m2Zero at h; grind
  have hdet_sys : m2Tr A * m2Det A ≠ 0 := by
    have hneg := Int.mul_neg_of_neg_of_pos htr hdet; omega
  have hx11 : (m2Tr A * m2Det A) * X.p11 = 0 := by unfold m2Tr m2Det; grind
  have hx12 : (m2Tr A * m2Det A) * X.p12 = 0 := by unfold m2Tr m2Det; grind
  have hx22 : (m2Tr A * m2Det A) * X.p22 = 0 := by unfold m2Tr m2Det; grind
  refine ⟨?_, ?_, ?_⟩
  · rcases Int.mul_eq_zero.mp hx11 with h0 | h1; exact False.elim (hdet_sys h0); exact h1
  · rcases Int.mul_eq_zero.mp hx12 with h0 | h1; exact False.elim (hdet_sys h0); exact h1
  · rcases Int.mul_eq_zero.mp hx22 with h0 | h1; exact False.elim (hdet_sys h0); exact h1

/-- Exact 3x3 Algebraic Lyapunov Witness for the companion of `(s+1)(s^2+2s+5) = s^3 + 3s^2 + 7s + 5`
    with `Q = I_3`, reduced denominator `D = 160`, verified entrywise residual = 0 and Sylvester PD minors. -/
theorem lyap3_companion_witness_s3_3_7_5 :
    let d : Int := 160
    let p00 : Int := 357; let p01 : Int := 263; let p02 : Int := 16
    let p11 : Int := 432; let p12 : Int := 49; let p22 : Int := 43
    -- Entrywise A^T P + P A + D * I_3 = 0 for A = [[0,1,0],[0,0,1],[-5,-7,-3]]
    (-5 * p02 - 5 * p02 + d = 0) ∧
    (p00 - 7 * p02 - 5 * p12 = 0) ∧
    (p01 - 3 * p02 - 5 * p22 = 0) ∧
    (2 * (p01 - 7 * p12) + d = 0) ∧
    (p11 - 3 * p12 + p02 - 7 * p22 = 0) ∧
    (2 * (p12 - 3 * p22) + d = 0) ∧
    -- Sylvester leading principal minors M1, M2, M3 > 0
    (p00 > 0) ∧
    (p00 * p11 - p01 * p01 > 0) ∧
    (p00 * (p11 * p22 - p12 * p12) - p01 * (p01 * p22 - p12 * p02) + p02 * (p01 * p12 - p11 * p02) > 0) := by
  decide

/-! =========================================================================
    SECTION 4: Universal Discrete Jury-Schur Stability & 2x2 Stein Theorem
    ========================================================================= -/

def jury2 (a0 a1 a2 : Int) : Prop :=
  a0 > 0 ∧ a0 + a1 + a2 > 0 ∧ a0 - a1 + a2 > 0 ∧ a0 - a2 > 0

def jury3 (a0 a1 a2 a3 : Int) : Prop :=
  a0 > 0 ∧
  a0 + a1 + a2 + a3 > 0 ∧
  a0 - a1 + a2 - a3 > 0 ∧
  a0 - a3 > 0 ∧ a0 + a3 > 0 ∧
  (a0 * a0 - a3 * a3) - (a0 * a2 - a3 * a1) > 0 ∧
  (a0 * a0 - a3 * a3) + (a0 * a2 - a3 * a1) > 0

/-- Degree-2 Jury-Schur implies `a0 + a2 > 0`. -/
theorem jury2_implies_a0_plus_a2_pos {a0 a1 a2 : Int} (h : jury2 a0 a1 a2) : a0 + a2 > 0 := by
  rcases h with ⟨_, h1, h2, _⟩; omega

/-- Universal Degree-2 Jury-Schur sufficiency for two real roots inside the unit disk (`|r1|, |r2| < s`). -/
theorem jury2_of_real_roots {s r1 r2 : Int}
    (hs : s > 0) (h1l : -s < r1) (h1u : r1 < s) (h2l : -s < r2) (h2u : r2 < s) :
    jury2 (s * s) (-s * (r1 + r2)) (r1 * r2) := by
  have hs2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hs)
  have hp1 : s * s + (-s * (r1 + r2)) + r1 * r2 = (s - r1) * (s - r2) := by grind
  have hpm1 : s * s - (-s * (r1 + r2)) + r1 * r2 = (s + r1) * (s + r2) := by grind
  have hr1_sq : r1 * r1 < s * s := by
    have h := Int.mul_pos (by omega : s - r1 > 0) (by omega : s + r1 > 0); grind
  have hr2_sq : r2 * r2 < s * s := by
    have h := Int.mul_pos (by omega : s - r2 > 0) (by omega : s + r2 > 0); grind
  have hdiff : s * s - r1 * r2 > 0 := by
    have hsq := int_sq_nonneg (r1 - r2)
    have hsum : (s * s - r1 * r1) + (s * s - r2 * r2) > 0 := by omega
    grind
  refine ⟨hs2, ?_, ?_, hdiff⟩
  · rw [hp1]; exact Int.mul_pos (by omega) (by omega)
  · rw [hpm1]; exact Int.mul_pos (by omega) (by omega)

/-- Universal Degree-2 Jury-Schur sufficiency for complex-conjugate roots inside unit disk (`al^2 + be^2 < s^2`). -/
theorem jury2_of_complex_roots {s al be : Int}
    (hs : s > 0) (hmod : al * al + be * be < s * s) :
    jury2 (s * s) (-2 * s * al) (al * al + be * be) := by
  have hs2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hs)
  have hbe2 := int_sq_nonneg be
  have hal2 : al * al < s * s := by omega
  have hal_bd : -s < al ∧ al < s := by
    constructor
    · by_cases hneg : al ≤ -s
      · have h2 : (-al) * (-al) ≥ s * s := by
          have := int_mul_nonneg (by omega : -al - s ≥ 0) (by omega : -al + s ≥ 0); grind
        grind
      · omega
    · by_cases hpos : al ≥ s
      · have h2 : al * al ≥ s * s := by
          have := int_mul_nonneg (by omega : al - s ≥ 0) (by omega : al + s ≥ 0); grind
        grind
      · omega
  have hp1 : s * s + (-2 * s * al) + (al * al + be * be) = (s - al) * (s - al) + be * be := by grind
  have hpm1 : s * s - (-2 * s * al) + (al * al + be * be) = (s + al) * (s + al) + be * be := by grind
  refine ⟨hs2, ?_, ?_, by omega⟩
  · rw [hp1]
    have h1 := int_sq_pos_of_ne_zero (by omega : s - al ≠ 0)
    omega
  · rw [hpm1]
    have h1 := int_sq_pos_of_ne_zero (by omega : s + al ≠ 0)
    omega

/-- Universal Degree-2 Mobius-Bilinear Equivalence:
    `jury2 a0 a1 a2 ↔ rh2 (a0 + a1 + a2) (2 * (a0 - a2)) (a0 - a1 + a2)`. -/
theorem jury2_iff_mobius_rh2 (a0 a1 a2 : Int) :
    jury2 a0 a1 a2 ↔ rh2 (a0 + a1 + a2) (2 * (a0 - a2)) (a0 - a1 + a2) := by
  unfold jury2 rh2
  constructor
  · intro ⟨_, h1, h2, h3⟩; exact ⟨h1, by omega, h2⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3, by omega⟩

/-- Exact Degree-3 Mobius-Bilinear `Delta_2` Bridge Identity:
    `rh3Delta2(Mobius(p)) = 8 * (a0^2 - a3^2 - a0 * a2 + a1 * a3)`. -/
theorem jury3_mobius_delta2_id (a0 a1 a2 a3 : Int) :
    rh3Delta2 (a0 + a1 + a2 + a3) (3 * a0 + a1 - a2 - 3 * a3)
      (3 * a0 - a1 - a2 + 3 * a3) (a0 - a1 + a2 - a3) =
      8 * (a0 * a0 - a3 * a3 - a0 * a2 + a1 * a3) := by
  unfold rh3Delta2; grind

/-- Universal Degree-3 Mobius-Routh-Hurwitz implies Jury-Schur Stability. -/
theorem jury3_of_mobius_rh3 {a0 a1 a2 a3 : Int}
    (h : rh3 (a0 + a1 + a2 + a3) (3 * a0 + a1 - a2 - 3 * a3)
             (3 * a0 - a1 - a2 + 3 * a3) (a0 - a1 + a2 - a3)) :
    jury3 a0 a1 a2 a3 := by
  rcases h with ⟨hb0, hb1, hb2, hb3, hd2⟩
  rw [jury3_mobius_delta2_id] at hd2
  have ha0 : a0 > 0 := by omega
  have ha0_sub_a3 : a0 - a3 > 0 := by omega
  have ha0_add_a3 : a0 + a3 > 0 := by omega
  have hcond4_neg : (a0 * a0 - a3 * a3) - (a0 * a2 - a3 * a1) > 0 := by grind
  have hcond4_pos : (a0 * a0 - a3 * a3) + (a0 * a2 - a3 * a1) > 0 := by
    have hid :
        8 * ((a0 * a0 - a3 * a3) + (a0 * a2 - a3 * a1)) =
          (a0 + a1 + a2 + a3) * (3 * a0 + a1 - a2 - 3 * a3) +
          2 * ((a0 + a1 + a2 + a3) * (a0 - a1 + a2 - a3)) +
          (3 * a0 - a1 - a2 + 3 * a3) * (a0 - a1 + a2 - a3) := by grind
    have p1 := Int.mul_pos hb0 hb1
    have p2 := Int.mul_pos hb0 hb3
    have p3 := Int.mul_pos hb2 hb3
    omega
  exact ⟨ha0, hb0, hb3, ha0_sub_a3, ha0_add_a3, hcond4_neg, hcond4_pos⟩

/-- Exact closed-form 2x2 Discrete Stein / Lyapunov solution for `A = M / s`:
    `P_stein = (s^2 (s^2 + det) - (s^2 - det) tr^2) Q - det tr (M^T Q + Q M) + (s^2 + det) M^T Q M`. -/
def stein2ClosedForm (M : Mat2) (s : Int) (Q : Sym2) : Sym2 :=
  let s2 := s * s
  let tr := m2Tr M
  let dt := m2Det M
  let cq := s2 * (s2 + dt) - (s2 - dt) * (tr * tr)
  let cu := -(dt * tr)
  let cv := s2 + dt
  let mq := m2Mul (m2Trans M) (sym2ToMat Q)
  let u11 := 2 * mq.a11
  let u12 := mq.a12 + mq.a21
  let u22 := 2 * mq.a22
  let V := sym2Congruence M Q
  ⟨cq * Q.p11 + cu * u11 + cv * V.p11,
   cq * Q.p12 + cu * u12 + cv * V.p12,
   cq * Q.p22 + cu * u22 + cv * V.p22⟩

/-- Exact homogenized Stein denominator `D_stein(M, s) = (s^2 - det)((s^2 + det)^2 - s^2 tr^2)`. -/
def stein2Denom (M : Mat2) (s : Int) : Int :=
  let s2 := s * s
  let tr := m2Tr M
  let dt := m2Det M
  (s2 - dt) * ((s2 + dt) * (s2 + dt) - s2 * (tr * tr))

/-- Universal 2x2 Discrete Stein Matrix Identity:
    `s^2 P_stein - M^T P_stein M = D_stein(M, s) * Q` for EVERY `M`, `s`, symmetric `Q`. -/
theorem stein2_closed_form_eq (M : Mat2) (s : Int) (Q : Sym2) :
    let P := sym2ToMat (stein2ClosedForm M s Q)
    m2Sub (m2Scale (s * s) P) (m2Mul (m2Trans M) (m2Mul P M)) =
      m2Scale (stein2Denom M s) (sym2ToMat Q) := by
  apply mat2_ext <;> (unfold stein2ClosedForm stein2Denom sym2Congruence sym2ToMat m2Sub m2Scale m2Mul m2Trans m2Tr m2Det; grind)

/-- Exact completion-of-squares quadratic identity proving `P_stein ≻ 0` directly from Jury-Schur! -/
theorem stein2_closed_form_quad_id (M : Mat2) (s : Int) (Q : Sym2) (x y : Int) :
    let s2 := s * s
    let tr := m2Tr M
    let dt := m2Det M
    let vx := (s2 + dt) * (M.a11 * x + M.a12 * y) - dt * tr * x
    let vy := (s2 + dt) * (M.a21 * x + M.a22 * y) - dt * tr * y
    (s2 + dt) * sym2Quad (stein2ClosedForm M s Q) x y =
      sym2Quad Q vx vy + s2 * ((s2 + dt) * (s2 + dt) - s2 * (tr * tr)) * sym2Quad Q x y := by
  unfold stein2ClosedForm sym2Congruence sym2Quad sym2ToMat m2Mul m2Trans m2Tr m2Det; grind

/-- Exact factorization of the Jury-Schur quadratic factor `(s^2 + dt)^2 - s^2 tr^2`. -/
theorem stein2_jury_factor_eq (M : Mat2) (s : Int) :
    let s2 := s * s
    let tr := m2Tr M
    let dt := m2Det M
    (s2 + dt) * (s2 + dt) - s2 * (tr * tr) = (s2 - s * tr + dt) * (s2 + s * tr + dt) := by
  grind

/-- Positivity of `stein2Denom M s` under degree-2 Jury-Schur conditions. -/
theorem stein2_denom_pos {M : Mat2} {s : Int}
    (hJ : jury2 (s * s) (-s * m2Tr M) (m2Det M)) : stein2Denom M s > 0 := by
  rcases hJ with ⟨_, hp1, hpm1, hdiff⟩
  unfold stein2Denom
  have hfac := stein2_jury_factor_eq M s
  have he1 : s * s - s * m2Tr M + m2Det M > 0 := by grind
  have he2 : s * s + s * m2Tr M + m2Det M > 0 := by grind
  have hprod : (s * s - s * m2Tr M + m2Det M) * (s * s + s * m2Tr M + m2Det M) > 0 :=
    Int.mul_pos he1 he2
  have hpos2 : (s * s + m2Det M) * (s * s + m2Det M) - s * s * (m2Tr M * m2Tr M) > 0 := by
    grind
  exact Int.mul_pos hdiff hpos2

/-- Universal positive-definiteness of `stein2ClosedForm M s Q` under Jury-Schur stability. -/
theorem stein2_closed_form_pd {M : Mat2} {s : Int} {Q : Sym2}
    (hJ : jury2 (s * s) (-s * m2Tr M) (m2Det M)) (hQ : sym2PD Q) :
    sym2PD (stein2ClosedForm M s Q) := by
  have hs2 := hJ.1
  have hsp : s * s + m2Det M > 0 := jury2_implies_a0_plus_a2_pos hJ
  have hfac := stein2_jury_factor_eq M s
  have hJprod : (s * s + m2Det M) * (s * s + m2Det M) - s * s * (m2Tr M * m2Tr M) > 0 := by
    have he1 : s * s - s * m2Tr M + m2Det M > 0 := by have := hJ.2.1; grind
    have he2 : s * s + s * m2Tr M + m2Det M > 0 := by have := hJ.2.2.1; grind
    have h1 := Int.mul_pos he1 he2
    grind
  -- First prove p11 > 0 via x = 1, y = 0 in stein2_closed_form_quad_id
  have hp11 : (stein2ClosedForm M s Q).p11 > 0 := by
    have hid := stein2_closed_form_quad_id M s Q 1 0
    have hq1 : sym2Quad (stein2ClosedForm M s Q) 1 0 = (stein2ClosedForm M s Q).p11 := by
      unfold sym2Quad; grind
    rw [hq1] at hid
    have hqv := sym2PD_quad_nonneg hQ ((s * s + m2Det M) * (M.a11 * 1 + M.a12 * 0) - m2Det M * m2Tr M * 1)
                                     ((s * s + m2Det M) * (M.a21 * 1 + M.a22 * 0) - m2Det M * m2Tr M * 0)
    have hq0 : sym2Quad Q 1 0 > 0 := sym2PD_quad_pos hQ (Or.inl (by omega))
    have hterm := Int.mul_pos (Int.mul_pos hs2 hJprod) hq0
    have hprod : (s * s + m2Det M) * (stein2ClosedForm M s Q).p11 > 0 := by omega
    exact int_pos_of_mul_pos_left hsp hprod
  -- Now prove sym2Det P > 0 via the quadratic form at (-p12, p11)
  have hdet : sym2Det (stein2ClosedForm M s Q) > 0 := by
    let P := stein2ClosedForm M s Q
    have hid := stein2_closed_form_quad_id M s Q (-P.p12) P.p11
    have hquad_det : P.p11 * sym2Quad P (-P.p12) P.p11 = sym2Det P * (P.p11 * P.p11) := by
      have h := sym2Quad_mul_p11_eq P (-P.p12) P.p11
      have hz : P.p11 * (-P.p12) + P.p12 * P.p11 = 0 := by grind
      rw [hz] at h; simp at h; exact h
    have hq_nonneg := sym2PD_quad_nonneg hQ
      ((s * s + m2Det M) * (M.a11 * (-P.p12) + M.a12 * P.p11) - m2Det M * m2Tr M * (-P.p12))
      ((s * s + m2Det M) * (M.a21 * (-P.p12) + M.a22 * P.p11) - m2Det M * m2Tr M * P.p11)
    have hq_pos : sym2Quad Q (-P.p12) P.p11 > 0 := sym2PD_quad_pos hQ (Or.inr (Int.ne_of_gt hp11))
    have hterm := Int.mul_pos (Int.mul_pos hs2 hJprod) hq_pos
    have hidP : (s * s + m2Det M) * sym2Quad P (-P.p12) P.p11 =
        sym2Quad Q ((s * s + m2Det M) * (M.a11 * (-P.p12) + M.a12 * P.p11) - m2Det M * m2Tr M * (-P.p12))
                   ((s * s + m2Det M) * (M.a21 * (-P.p12) + M.a22 * P.p11) - m2Det M * m2Tr M * P.p11) +
        s * s * ((s * s + m2Det M) * (s * s + m2Det M) - s * s * (m2Tr M * m2Tr M)) * sym2Quad Q (-P.p12) P.p11 := hid
    have hqp_pos : sym2Quad P (-P.p12) P.p11 > 0 :=
      int_pos_of_mul_pos_left hsp (by omega : (s * s + m2Det M) * sym2Quad P (-P.p12) P.p11 > 0)
    have hprod_pos : sym2Det P * (P.p11 * P.p11) > 0 := by
      rw [← hquad_det]; exact Int.mul_pos hp11 hqp_pos
    have hp11_sq := int_sq_pos_of_ne_zero (Int.ne_of_gt hp11)
    have hcomm : (P.p11 * P.p11) * sym2Det P > 0 := by grind
    exact int_pos_of_mul_pos_left hp11_sq hcomm
  exact ⟨hp11, hdet⟩

/-- Discrete Lyapunov energy decay: `s^2 (x^T P x) > (M x)^T P (M x)` for all `x ≠ 0`. -/
theorem stein2_energy_decay {M : Mat2} {s : Int} {P Q : Sym2}
    (hQ : sym2PD Q)
    (heq : m2Sub (m2Scale (s * s) (sym2ToMat P)) (m2Mul (m2Trans M) (m2Mul (sym2ToMat P) M)) = sym2ToMat Q)
    {x y : Int} (hxy : x ≠ 0 ∨ y ≠ 0) :
    s * s * sym2Quad P x y > sym2Quad P (M.a11 * x + M.a12 * y) (M.a21 * x + M.a22 * y) := by
  have h11 := congrArg Mat2.a11 heq
  have h12 := congrArg Mat2.a12 heq
  have h22 := congrArg Mat2.a22 heq
  have hid :
      s * s * sym2Quad P x y - sym2Quad P (M.a11 * x + M.a12 * y) (M.a21 * x + M.a22 * y) =
        sym2Quad Q x y := by
    unfold m2Sub m2Scale m2Mul m2Trans sym2ToMat at h11 h12 h22
    unfold sym2Quad; grind
  have hq := sym2PD_quad_pos hQ hxy
  omega

/-- Universal Discrete Stein Converse Part 1: `s^2 P - M^T P M = Q` (`P, Q ≻ 0`) implies `det(M)^2 < s^4`. -/
theorem stein2_converse_det_sq_lt {M : Mat2} {s : Int} {P Q : Sym2}
    (hP : sym2PD P) (hQ : sym2PD Q)
    (heq : m2Sub (m2Scale (s * s) (sym2ToMat P)) (m2Mul (m2Trans M) (m2Mul (sym2ToMat P) M)) = sym2ToMat Q) :
    m2Det M * m2Det M < (s * s) * (s * s) := by
  let R := sym2Congruence M P
  have hR : sym2PSD R := sym2Congruence_psd M hP
  have hsum : m2Scale (s * s) (sym2ToMat P) = m2Add (sym2ToMat Q) (sym2ToMat R) := by
    rw [sym2Congruence_eq_mat]
    apply mat2_ext
    · have h := congrArg Mat2.a11 heq
      unfold m2Sub m2Scale m2Mul m2Trans sym2ToMat at h
      unfold m2Scale m2Add m2Mul m2Trans sym2ToMat; dsimp at h ⊢; omega
    · have h := congrArg Mat2.a12 heq
      unfold m2Sub m2Scale m2Mul m2Trans sym2ToMat at h
      unfold m2Scale m2Add m2Mul m2Trans sym2ToMat; dsimp at h ⊢; omega
    · have h := congrArg Mat2.a21 heq
      unfold m2Sub m2Scale m2Mul m2Trans sym2ToMat at h
      unfold m2Scale m2Add m2Mul m2Trans sym2ToMat; dsimp at h ⊢; omega
    · have h := congrArg Mat2.a22 heq
      unfold m2Sub m2Scale m2Mul m2Trans sym2ToMat at h
      unfold m2Scale m2Add m2Mul m2Trans sym2ToMat; dsimp at h ⊢; omega
  have hgt := m2_det_add_pd_psd hQ hR
  rw [← hsum, sym2Congruence_det] at hgt
  have hdet_sc : m2Det (m2Scale (s * s) (sym2ToMat P)) = (s * s) * (s * s) * sym2Det P := by
    unfold m2Det m2Scale sym2ToMat sym2Det; grind
  rw [hdet_sc] at hgt
  have hdiff : sym2Det P * ((s * s) * (s * s) - m2Det M * m2Det M) > 0 := by grind
  have hpos := int_pos_of_mul_pos_left hP.2 hdiff
  omega

/-- Universal Discrete Stein Converse Part 2 (Cayley-Symmetrization Trick!):
    `s^2 P - M^T P M = Q` (`P, Q ≻ 0`) implies `(s^2 - s tr + det)(s^2 + s tr + det) > 0`. -/
theorem stein2_converse_cayley_prod {M : Mat2} {s : Int} {P Q : Sym2}
    (hP : sym2PD P) (hQ : sym2PD Q)
    (heq : m2Sub (m2Scale (s * s) (sym2ToMat P)) (m2Mul (m2Trans M) (m2Mul (sym2ToMat P) M)) = sym2ToMat Q) :
    (s * s - s * m2Tr M + m2Det M) * (s * s + s * m2Tr M + m2Det M) > 0 := by
  let sI := m2Scale s m2Id
  let Mp := m2Add sI M
  let Mm := m2Sub sI M
  let X := m2Mul (m2Trans Mp) (m2Mul (sym2ToMat P) Mm)
  have hsym : m2Add (m2Trans X) X = m2Scale 2 (sym2ToMat Q) := by
    have h11 := congrArg Mat2.a11 heq
    have h12 := congrArg Mat2.a12 heq
    have h21 := congrArg Mat2.a21 heq
    have h22 := congrArg Mat2.a22 heq
    unfold m2Sub m2Scale m2Mul m2Trans sym2ToMat at h11 h12 h21 h22
    apply mat2_ext <;> (unfold X Mp Mm sI m2Add m2Sub m2Scale m2Id m2Mul m2Trans sym2ToMat; grind)
  have hdetX := m2_det_sym_part X
  rw [hsym] at hdetX
  have hdet2Q : m2Det (m2Scale 2 (sym2ToMat Q)) = 4 * sym2Det Q := by
    unfold m2Det m2Scale sym2ToMat sym2Det; grind
  have hdet_prod : m2Det X = (s * s + s * m2Tr M + m2Det M) * sym2Det P * (s * s - s * m2Tr M + m2Det M) := by
    have h1 : m2Det X = m2Det (m2Trans Mp) * (sym2Det P * m2Det Mm) := by
      unfold X
      rw [m2Det_mul, m2Det_mul]
      have hp : m2Det (sym2ToMat P) = sym2Det P := by unfold m2Det sym2ToMat sym2Det; rfl
      rw [hp]
    have hmp : m2Det (m2Trans Mp) = s * s + s * m2Tr M + m2Det M := by
      unfold Mp sI m2Det m2Trans m2Add m2Scale m2Id m2Tr; grind
    have hmm : m2Det Mm = s * s - s * m2Tr M + m2Det M := by
      unfold Mm sI m2Det m2Sub m2Scale m2Id m2Tr; grind
    rw [h1, hmp, hmm]; grind
  rw [hdet2Q, hdet_prod] at hdetX
  have hsq := int_sq_nonneg (X.a12 - X.a21)
  have hqdet := hQ.2
  have hpos : (4 * sym2Det P) * ((s * s - s * m2Tr M + m2Det M) * (s * s + s * m2Tr M + m2Det M)) > 0 := by
    grind
  exact int_pos_of_mul_pos_left (by have := hP.2; omega) hpos

/-- Universal 2x2 Discrete Stein-Jury Bi-Implication Theorem:
    For `s > 0`, there exist `P ≻ 0, Q ≻ 0` solving `s^2 P - M^T P M = Q`
    iff `M / s` satisfies the degree-2 Jury-Schur conditions! -/
theorem stein2_iff_jury (M : Mat2) {s : Int} (hs : s > 0) :
    (∃ P Q : Sym2, sym2PD P ∧ sym2PD Q ∧
      m2Sub (m2Scale (s * s) (sym2ToMat P)) (m2Mul (m2Trans M) (m2Mul (sym2ToMat P) M)) = sym2ToMat Q) ↔
    jury2 (s * s) (-s * m2Tr M) (m2Det M) := by
  have hs2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hs)
  constructor
  · rintro ⟨P, Q, hP, hQ, heq⟩
    have hdsq := stein2_converse_det_sq_lt hP hQ heq
    have hprod := stein2_converse_cayley_prod hP hQ heq
    -- From det^2 < s^4 and s^2 > 0, deduce -s^2 < det < s^2
    have hdiff_pos : s * s - m2Det M > 0 := by
      by_cases hle : s * s ≤ m2Det M
      · have h2 : m2Det M * m2Det M ≥ (s * s) * (s * s) := by
          have := int_mul_nonneg (by omega : m2Det M - s * s ≥ 0) (by omega : m2Det M + s * s ≥ 0); grind
        omega
      · omega
    have hsum_pos : s * s + m2Det M > 0 := by
      by_cases hle : m2Det M ≤ -(s * s)
      · have h2 : m2Det M * m2Det M ≥ (s * s) * (s * s) := by
          have := int_mul_nonneg (by omega : -m2Det M - s * s ≥ 0) (by omega : -m2Det M + s * s ≥ 0); grind
        omega
      · omega
    have hboth := int_pos_and_pos_of_sum_and_mul_pos
      (by omega : (s * s - s * m2Tr M + m2Det M) + (s * s + s * m2Tr M + m2Det M) > 0) hprod
    exact ⟨hs2, by have := hboth.1; grind, by have := hboth.2; grind, hdiff_pos⟩
  · intro hJ
    let Q0 : Sym2 := ⟨1, 0, 1⟩
    have hQ0 : sym2PD Q0 := by dsimp only [Q0]; unfold sym2PD sym2Det; dsimp; omega
    let D := stein2Denom M s
    have hD : D > 0 := stein2_denom_pos hJ
    let Q : Sym2 := ⟨D, 0, D⟩
    have hQ : sym2PD Q := by
      refine ⟨hD, ?_⟩
      dsimp only [Q]
      unfold sym2Det
      dsimp
      have hd2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hD)
      omega
    refine ⟨stein2ClosedForm M s Q0, Q, stein2_closed_form_pd hJ hQ0, hQ, ?_⟩
    have heq := stein2_closed_form_eq M s Q0
    rw [heq]
    apply mat2_ext <;> (unfold m2Scale sym2ToMat Q0 Q D; grind)

/-! =========================================================================
    SECTION 5: Nonlinear Polynomial Lyapunov Functions, Gradient Flows & LaSalle
    ========================================================================= -/

def duffingV4 (al be x y : Int) : Int := 2 * y * y + 2 * al * x * x + be * x * x * x * x
def duffingYdot (c al be x y : Int) : Int := -c * y - al * x - be * x * x * x
def duffingV4dot (c al be x y : Int) : Int :=
  (4 * al * x + 4 * be * x * x * x) * y + (4 * y) * duffingYdot c al be x y

/-- Non-negativity of the Duffing Lyapunov energy `V4` for hardening spring (`al ≥ 0, be ≥ 0`). -/
theorem duffing_V4_nonneg {al be : Int} (hal : al ≥ 0) (hbe : be ≥ 0) (x y : Int) :
    duffingV4 al be x y ≥ 0 := by
  unfold duffingV4
  have hy2 := int_sq_nonneg y
  have hx2 := int_sq_nonneg x
  have hx4 := int_sq_nonneg (x * x)
  have t1 := int_mul_nonneg hal hx2
  have t2 := int_mul_nonneg hbe hx4
  have e0 : 2 * y * y = 2 * (y * y) := by grind
  have e1 : 2 * al * x * x = 2 * (al * (x * x)) := by grind
  have e2 : be * x * x * x * x = be * ((x * x) * (x * x)) := by grind
  omega

/-- Strict positivity of `V4(x, y)` away from the origin for `al > 0, be ≥ 0`. -/
theorem duffing_V4_pos_of_ne_zero {al be x y : Int}
    (hal : al > 0) (hbe : be ≥ 0) (hxy : x ≠ 0 ∨ y ≠ 0) :
    duffingV4 al be x y > 0 := by
  unfold duffingV4
  have hy2 := int_sq_nonneg y
  have hx2 := int_sq_nonneg x
  have hx4 := int_sq_nonneg (x * x)
  have t2 := int_mul_nonneg hbe hx4
  have e0 : 2 * y * y = 2 * (y * y) := by grind
  have e1 : 2 * al * x * x = 2 * (al * (x * x)) := by grind
  have e2 : be * x * x * x * x = be * ((x * x) * (x * x)) := by grind
  rcases hxy with hx | hy
  · have hx2p := int_sq_pos_of_ne_zero hx
    have t1 := Int.mul_pos hal hx2p
    omega
  · have hy2p := int_sq_pos_of_ne_zero hy
    have t1 := int_mul_nonneg (by omega : al ≥ 0) hx2
    omega

/-- `V4(x, y) = 0 ↔ x = 0 ∧ y = 0` for `al > 0, be ≥ 0`. -/
theorem duffing_V4_zero_iff {al be x y : Int} (hal : al > 0) (hbe : be ≥ 0) :
    duffingV4 al be x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hz
    by_cases h : x = 0 ∧ y = 0
    · exact h
    · have hne : x ≠ 0 ∨ y ≠ 0 := by
        by_cases hx : x = 0
        · right; intro hy; exact h ⟨hx, hy⟩
        · left; exact hx
      have hpos := duffing_V4_pos_of_ne_zero hal hbe hne
      omega
  · rintro ⟨hx, hy⟩; subst hx; subst hy; unfold duffingV4; omega

/-- Exact universal algebraic Lie derivative of the Duffing oscillator: `V4dot = -4 c y^2`. -/
theorem duffing_V4_dot_eq (c al be x y : Int) :
    duffingV4dot c al be x y = -4 * c * (y * y) := by
  unfold duffingV4dot duffingYdot; grind

/-- Universal Lyapunov decay `V4dot ≤ 0` for non-negative damping `c ≥ 0`. -/
theorem duffing_V4_dot_nonpos {c : Int} (hc : c ≥ 0) (al be x y : Int) :
    duffingV4dot c al be x y ≤ 0 := by
  rw [duffing_V4_dot_eq]
  have hy2 := int_sq_nonneg y
  have hcy := int_mul_nonneg hc hy2
  have e : -4 * c * (y * y) = -(4 * (c * (y * y))) := by grind
  omega

/-- Universal LaSalle Invariance Principle for the damped Duffing oscillator:
    When `c > 0, al > 0, be ≥ 0`, the ONLY invariant set inside `{V4dot = 0}` is `(0, 0)`. -/
theorem duffing_lasalle_invariant_origin {c al be x y : Int}
    (hc : c > 0) (hal : al > 0) (hbe : be ≥ 0) :
    (duffingV4dot c al be x y = 0 ∧ duffingYdot c al be x y = 0) ↔ (x = 0 ∧ y = 0) := by
  constructor
  · rintro ⟨hvd, hyd⟩
    rw [duffing_V4_dot_eq] at hvd
    have hy2z : y * y = 0 := by
      have h1 : (-4 * c) * (y * y) = 0 := by grind
      rcases Int.mul_eq_zero.mp h1 with hbad | hok
      · omega
      · exact hok
    have hy : y = 0 := (int_sq_eq_zero_iff y).mp hy2z
    subst hy
    unfold duffingYdot at hyd
    have hfac : x * (al + be * (x * x)) = 0 := by grind
    have hpos : al + be * (x * x) > 0 := by
      have t := int_mul_nonneg hbe (int_sq_nonneg x); omega
    rcases Int.mul_eq_zero.mp hfac with hx | hbad
    · exact ⟨hx, rfl⟩
    · omega
  · rintro ⟨hx, hy⟩; subst hx; subst hy; unfold duffingV4dot duffingYdot; omega

/-- Exact double-well Duffing equilibria at `x ∈ {-k, 0, k}` when `al = -k^2 * be`. -/
theorem duffing_double_well_equilibria (c be k : Int) :
    duffingYdot c (-(k * k) * be) be 0 0 = 0 ∧
    duffingYdot c (-(k * k) * be) be k 0 = 0 ∧
    duffingYdot c (-(k * k) * be) be (-k) 0 = 0 := by
  unfold duffingYdot; refine ⟨by grind, by grind, by grind⟩

/-- Exact Lie derivative of the damped Lienard system `xdot = y, ydot = -(c0 + c2 x^2) y - (k1 x + k3 x^3)`. -/
def lienardV4dot (c0 c2 k1 k3 x y : Int) : Int :=
  let fx := c0 + c2 * x * x
  let gx := k1 * x + k3 * x * x * x
  (4 * gx) * y + (4 * y) * (-fx * y - gx)

theorem lienard_V4_dot_eq (c0 c2 k1 k3 x y : Int) :
    lienardV4dot c0 c2 k1 k3 x y = -4 * (c0 + c2 * (x * x)) * (y * y) := by
  unfold lienardV4dot; grind

theorem lienard_V4_dot_nonpos {c0 c2 : Int} (hc0 : c0 ≥ 0) (hc2 : c2 ≥ 0) (k1 k3 x y : Int) :
    lienardV4dot c0 c2 k1 k3 x y ≤ 0 := by
  rw [lienard_V4_dot_eq]
  have hfx : c0 + c2 * (x * x) ≥ 0 := by
    have t := int_mul_nonneg hc2 (int_sq_nonneg x); omega
  have hprod := int_mul_nonneg hfx (int_sq_nonneg y)
  have e : -4 * (c0 + c2 * (x * x)) * (y * y) = -(4 * ((c0 + c2 * (x * x)) * (y * y))) := by grind
  omega

/-- Cleared-denominator Van der Pol radial energy derivative: `d^2 V2dot = 2 mu (d^2 - x^2) y^2`. -/
def vdpV2dotScaled (mu d x y : Int) : Int :=
  (2 * d * d * x) * y + (2 * y) * (mu * (d * d - x * x) * y - d * d * x)

theorem vdp_V2_dot_eq (mu d x y : Int) :
    vdpV2dotScaled mu d x y = 2 * mu * (d * d - x * x) * (y * y) := by
  unfold vdpV2dotScaled; grind

/-- Van der Pol energy pumping strictly inside `|x| < |d|` (`x^2 < d^2`, `y ≠ 0`, `mu > 0`). -/
theorem vdp_energy_pump_inside {mu d x y : Int} (hmu : mu > 0) (hin : x * x < d * d) (hy : y ≠ 0) :
    vdpV2dotScaled mu d x y > 0 := by
  rw [vdp_V2_dot_eq]
  exact Int.mul_pos (Int.mul_pos (by omega : 2 * mu > 0) (by omega : d * d - x * x > 0))
    (int_sq_pos_of_ne_zero hy)

/-- Van der Pol energy dissipation strictly outside `|x| > |d|` (`x^2 > d^2`, `y ≠ 0`, `mu > 0`). -/
theorem vdp_energy_dissipate_outside {mu d x y : Int} (hmu : mu > 0) (hout : x * x > d * d) (hy : y ≠ 0) :
    vdpV2dotScaled mu d x y < 0 := by
  rw [vdp_V2_dot_eq]
  have hneg := Int.mul_neg_of_pos_of_neg (by omega : 2 * mu > 0) (by omega : d * d - x * x < 0)
  exact Int.mul_neg_of_neg_of_pos hneg (int_sq_pos_of_ne_zero hy)

/-- Nonlinear cubic feedback stabilization `xdot = -k1 x^3 + y, ydot = -x - k2 y^3`:
    globally asymptotically stable despite trace-zero linearization! -/
def cubicFbVdot (k1 k2 x y : Int) : Int :=
  2 * x * (-k1 * x * x * x + y) + 2 * y * (-x - k2 * y * y * y)

theorem cubic_fb_V_dot_eq (k1 k2 x y : Int) :
    cubicFbVdot k1 k2 x y = -2 * k1 * ((x * x) * (x * x)) - 2 * k2 * ((y * y) * (y * y)) := by
  unfold cubicFbVdot; grind

theorem cubic_fb_global_strict_decay {k1 k2 x y : Int}
    (hk1 : k1 > 0) (hk2 : k2 > 0) (hxy : x ≠ 0 ∨ y ≠ 0) :
    cubicFbVdot k1 k2 x y < 0 := by
  rw [cubic_fb_V_dot_eq]
  have hx4 := int_sq_nonneg (x * x)
  have hy4 := int_sq_nonneg (y * y)
  have t1 := int_mul_nonneg (by omega : 2 * k1 ≥ 0) hx4
  have t2 := int_mul_nonneg (by omega : 2 * k2 ≥ 0) hy4
  rcases hxy with hx | hy
  · have hx4p := int_sq_pos_of_ne_zero (Int.ne_of_gt (int_sq_pos_of_ne_zero hx))
    have s1 := Int.mul_pos (by omega : 2 * k1 > 0) hx4p
    have e1 : -2 * k1 * ((x * x) * (x * x)) = -(2 * k1 * ((x * x) * (x * x))) := by grind
    have e2 : -2 * k2 * ((y * y) * (y * y)) = -(2 * k2 * ((y * y) * (y * y))) := by grind
    omega
  · have hy4p := int_sq_pos_of_ne_zero (Int.ne_of_gt (int_sq_pos_of_ne_zero hy))
    have s2 := Int.mul_pos (by omega : 2 * k2 > 0) hy4p
    have e1 : -2 * k1 * ((x * x) * (x * x)) = -(2 * k1 * ((x * x) * (x * x))) := by grind
    have e2 : -2 * k2 * ((y * y) * (y * y)) = -(2 * k2 * ((y * y) * (y * y))) := by grind
    omega

/-- Gradient flow `xdot = -gx, ydot = -gy` monotonically dissipates potential `Phi`. -/
def gradFlowDot (gx gy : Int) : Int := gx * (-gx) + gy * (-gy)

theorem gradient_flow_dot_nonpos (gx gy : Int) : gradFlowDot gx gy ≤ 0 := by
  unfold gradFlowDot
  have h1 := int_sq_nonneg gx
  have h2 := int_sq_nonneg gy
  have e : gx * (-gx) + gy * (-gy) = -(gx * gx + gy * gy) := by grind
  omega

theorem gradient_flow_dot_zero_iff_eq (gx gy : Int) :
    gradFlowDot gx gy = 0 ↔ gx = 0 ∧ gy = 0 := by
  unfold gradFlowDot
  have h1 := int_sq_nonneg gx
  have h2 := int_sq_nonneg gy
  have e : gx * (-gx) + gy * (-gy) = -(gx * gx + gy * gy) := by grind
  constructor
  · intro hz
    have h1z : gx * gx = 0 := by omega
    have h2z : gy * gy = 0 := by omega
    exact ⟨(int_sq_eq_zero_iff gx).mp h1z, (int_sq_eq_zero_iff gy).mp h2z⟩
  · rintro ⟨h1z, h2z⟩; subst h1z; subst h2z; omega

/-! =========================================================================
    SECTION 6: Universal Lorenz Global Absorbing-Ellipsoid Trapping Region
    ========================================================================= -/

/-- Shifted Lorenz Lyapunov function `V(x, y, z) = r x^2 + sig y^2 + sig (z - 2r)^2`. -/
def lorenzV (sig r x y z : Int) : Int :=
  r * x * x + sig * y * y + sig * (z - 2 * r) * (z - 2 * r)

/-- Exact Lorenz Lie derivative `Vdot = V_x xdot + V_y ydot + V_z zdot`. -/
def lorenzVdot (sig r b x y z : Int) : Int :=
  let xdot := sig * (y - x)
  let ydot := r * x - y - x * z
  let zdot := x * y - b * z
  (2 * r * x) * xdot + (2 * sig * y) * ydot + (2 * sig * (z - 2 * r)) * zdot

/-- Explicit Lorenz trapping ellipsoid quadratic `Q_trap(x, y, z) = r x^2 + y^2 + b (z - r)^2`. -/
def lorenzTrapQuad (r b x y z : Int) : Int :=
  r * x * x + y * y + b * (z - r) * (z - r)

/-- Non-negativity of the Lorenz Lyapunov function `V` for `sig > 0, r > 0`. -/
theorem lorenz_V_nonneg {sig r : Int} (hs : sig > 0) (hr : r > 0) (x y z : Int) :
    lorenzV sig r x y z ≥ 0 := by
  unfold lorenzV
  have t1 := int_mul_nonneg (by omega : r ≥ 0) (int_sq_nonneg x)
  have t2 := int_mul_nonneg (by omega : sig ≥ 0) (int_sq_nonneg y)
  have t3 := int_mul_nonneg (by omega : sig ≥ 0) (int_sq_nonneg (z - 2 * r))
  have e1 : r * x * x = r * (x * x) := by grind
  have e2 : sig * y * y = sig * (y * y) := by grind
  have e3 : sig * (z - 2 * r) * (z - 2 * r) = sig * ((z - 2 * r) * (z - 2 * r)) := by grind
  omega

/-- `lorenzV sig r x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 2 * r` for `sig > 0, r > 0`. -/
theorem lorenz_V_zero_iff {sig r x y z : Int} (hs : sig > 0) (hr : r > 0) :
    lorenzV sig r x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 2 * r := by
  unfold lorenzV
  have t1 := int_mul_nonneg (by omega : r ≥ 0) (int_sq_nonneg x)
  have t2 := int_mul_nonneg (by omega : sig ≥ 0) (int_sq_nonneg y)
  have t3 := int_mul_nonneg (by omega : sig ≥ 0) (int_sq_nonneg (z - 2 * r))
  have e1 : r * x * x = r * (x * x) := by grind
  have e2 : sig * y * y = sig * (y * y) := by grind
  have e3 : sig * (z - 2 * r) * (z - 2 * r) = sig * ((z - 2 * r) * (z - 2 * r)) := by grind
  constructor
  · intro hz
    have h1 : r * (x * x) = 0 := by omega
    have h2 : sig * (y * y) = 0 := by omega
    have h3 : sig * ((z - 2 * r) * (z - 2 * r)) = 0 := by omega
    have hx : x = 0 := by
      rcases Int.mul_eq_zero.mp h1 with hbad | hok; omega; exact (int_sq_eq_zero_iff x).mp hok
    have hy : y = 0 := by
      rcases Int.mul_eq_zero.mp h2 with hbad | hok; omega; exact (int_sq_eq_zero_iff y).mp hok
    have hz0 : z - 2 * r = 0 := by
      rcases Int.mul_eq_zero.mp h3 with hbad | hok; omega; exact (int_sq_eq_zero_iff (z - 2 * r)).mp hok
    exact ⟨hx, hy, by omega⟩
  · rintro ⟨hx, hy, hzr⟩; subst hx; subst hy; rw [hzr]; grind

/-- UNIVERSAL LORENZ MASTER IDENTITY:
    All nonlinear cross terms `xy` and `xyz` cancel identically, yielding:
    `Vdot(x, y, z) = -2 * sig * (r x^2 + y^2 + b (z - r)^2 - b r^2)`. -/
theorem lorenz_V_dot_master_id (sig r b x y z : Int) :
    lorenzVdot sig r b x y z = -2 * sig * (lorenzTrapQuad r b x y z - b * (r * r)) := by
  unfold lorenzVdot lorenzTrapQuad; grind

/-- UNIVERSAL LORENZ TRAPPING ELLIPSOID THEOREM:
    For ALL `sig > 0, r > 0, b > 0`, EVERY point outside the explicit ellipsoid
    `r x^2 + y^2 + b (z - r)^2 > b r^2` satisfies strictly negative `Vdot(x, y, z) < 0`! -/
theorem lorenz_trapping_ellipsoid_strict_decay {sig r b x y z : Int}
    (hs : sig > 0) (hout : lorenzTrapQuad r b x y z > b * (r * r)) :
    lorenzVdot sig r b x y z < 0 := by
  rw [lorenz_V_dot_master_id]
  exact Int.mul_neg_of_neg_of_pos (by omega : -2 * sig < 0) (by omega)

/-- Elementary shifted-square bound `(z - 2r)^2 ≤ 2 (z - r)^2 + 2 r^2`. -/
theorem lorenz_z_shift_ineq (r z : Int) :
    (z - 2 * r) * (z - 2 * r) ≤ 2 * ((z - r) * (z - r)) + 2 * (r * r) := by
  have hz2 := int_sq_nonneg z
  have hid : 2 * ((z - r) * (z - r)) + 2 * (r * r) - (z - 2 * r) * (z - 2 * r) = z * z := by grind
  omega

/-- Exact level-set comparison bound:
    `b * V(x,y,z) ≤ M * Q_trap(x,y,z) + 2 b sig r^2` for `M = max(b, max(sig * b, 2 * sig))`. -/
def lorenzAbsorbM (sig b : Int) : Int := max b (max (sig * b) (2 * sig))

theorem lorenz_V_ellipsoid_comparison {sig r b : Int}
    (hs : sig > 0) (hr : r > 0) (hb : b > 0) (x y z : Int) :
    let M := lorenzAbsorbM sig b
    b * lorenzV sig r x y z ≤ M * lorenzTrapQuad r b x y z + 2 * b * sig * (r * r) := by
  intro M
  have hMb : b ≤ M := by unfold M lorenzAbsorbM; omega
  have hMsb : sig * b ≤ M := by unfold M lorenzAbsorbM; omega
  have hM2s : 2 * sig ≤ M := by unfold M lorenzAbsorbM; omega
  have hrx2 : r * (x * x) ≥ 0 := int_mul_nonneg (by omega : r ≥ 0) (int_sq_nonneg x)
  have hy2 : y * y ≥ 0 := int_sq_nonneg y
  have hbzr : b * ((z - r) * (z - r)) ≥ 0 := int_mul_nonneg (by omega : b ≥ 0) (int_sq_nonneg (z - r))
  have h1 : b * (r * (x * x)) ≤ M * (r * (x * x)) := by
    have := int_mul_nonneg (by omega : M - b ≥ 0) hrx2; grind
  have h2 : (sig * b) * (y * y) ≤ M * (y * y) := by
    have := int_mul_nonneg (by omega : M - sig * b ≥ 0) hy2; grind
  have h3 : (2 * sig) * (b * ((z - r) * (z - r))) ≤ M * (b * ((z - r) * (z - r))) := by
    have := int_mul_nonneg (by omega : M - 2 * sig ≥ 0) hbzr; grind
  have hshift := lorenz_z_shift_ineq r z
  have hsb_pos : b * sig > 0 := Int.mul_pos hb hs
  have h4 : (b * sig) * ((z - 2 * r) * (z - 2 * r)) ≤
      (b * sig) * (2 * ((z - r) * (z - r)) + 2 * (r * r)) := by
    have := int_mul_nonneg (by omega : b * sig ≥ 0)
      (by omega : 2 * ((z - r) * (z - r)) + 2 * (r * r) - (z - 2 * r) * (z - 2 * r) ≥ 0)
    grind
  unfold lorenzV lorenzTrapQuad
  grind

/-- UNIVERSAL LORENZ GLOBAL ABSORBING BALL THEOREM:
    For ALL `sig > 0, r > 0, b > 0`, outside the compact level set
    `V(x, y, z) ≤ (M + 2 sig) * r^2`, we have strictly `Vdot(x, y, z) < 0`!
    Thus `{V ≤ (M + 2 sig) r^2}` is globally absorbing and positively invariant! -/
theorem lorenz_global_absorbing_ball {sig r b x y z : Int}
    (hs : sig > 0) (hr : r > 0) (hb : b > 0)
    (hV : lorenzV sig r x y z > (lorenzAbsorbM sig b + 2 * sig) * (r * r)) :
    lorenzVdot sig r b x y z < 0 := by
  have hcomp := lorenz_V_ellipsoid_comparison hs hr hb x y z
  have hMpos : lorenzAbsorbM sig b > 0 := by unfold lorenzAbsorbM; omega
  have hbV : b * lorenzV sig r x y z > b * ((lorenzAbsorbM sig b + 2 * sig) * (r * r)) := by
    have := Int.mul_pos hb (by omega : lorenzV sig r x y z - (lorenzAbsorbM sig b + 2 * sig) * (r * r) > 0)
    grind
  have hMgt : lorenzAbsorbM sig b * (lorenzTrapQuad r b x y z - b * (r * r)) > 0 := by grind
  have hout : lorenzTrapQuad r b x y z - b * (r * r) > 0 := int_pos_of_mul_pos_left hMpos hMgt
  exact lorenz_trapping_ellipsoid_strict_decay hs (by omega)

/-- Cleared-denominator rational-`b` Lorenz master identity (`b = bn / bd`, covering classic `b = 8/3`). -/
def lorenzVdotRat (sig r bn bd x y z : Int) : Int :=
  let xdot := sig * (y - x)
  let ydot := r * x - y - x * z
  let bd_zdot := bd * x * y - bn * z
  bd * ((2 * r * x) * xdot + (2 * sig * y) * ydot) + (2 * sig * (z - 2 * r)) * bd_zdot

theorem lorenz_rational_b_master_id (sig r bn bd x y z : Int) :
    lorenzVdotRat sig r bn bd x y z =
      -2 * sig * (bd * r * (x * x) + bd * (y * y) + bn * ((z - r) * (z - r)) - bn * (r * r)) := by
  unfold lorenzVdotRat; grind

/-- Classic chaotic Lorenz parameters `(sig = 10, r = 28, b = 8/3)`:
    strict decay outside the exact ellipsoid `84 x^2 + 3 y^2 + 8 (z - 28)^2 > 6272`. -/
theorem lorenz_classic_10_28_8_3_trapping {x y z : Int}
    (hout : 84 * (x * x) + 3 * (y * y) + 8 * ((z - 28) * (z - 28)) > 6272) :
    lorenzVdotRat 10 28 8 3 x y z < 0 := by
  rw [lorenz_rational_b_master_id]; omega

/-- Exact Lorenz equilibria: origin `(0, 0, 0)` and symmetric butterfly wings `(±c, ±c, r - 1)`
    whenever `b * (r - 1) = c^2`. -/
theorem lorenz_origin_and_butterfly_equilibria {sig r b c : Int} (hc : b * (r - 1) = c * c) :
    (sig * (0 - 0) = 0 ∧ r * 0 - 0 - 0 * 0 = 0 ∧ 0 * 0 - b * 0 = 0) ∧
    (sig * (c - c) = 0 ∧ r * c - c - c * (r - 1) = 0 ∧ c * c - b * (r - 1) = 0) ∧
    (sig * (-c - (-c)) = 0 ∧ r * (-c) - (-c) - (-c) * (r - 1) = 0 ∧ (-c) * (-c) - b * (r - 1) = 0) := by
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind⟩⟩

/-! =========================================================================
    SECTION 7: Conservative Integrals, Trace-Det & Kahan-Hirota 2D LV
    ========================================================================= -/

def poisson2 (fq fp gq gp : Int) : Int := fq * gp - fp * gq

theorem poisson2_antisym (fq fp gq gp : Int) :
    poisson2 fq fp gq gp + poisson2 gq gp fq fp = 0 := by
  unfold poisson2; grind

theorem poisson2_self_zero (hq hp : Int) : poisson2 hq hp hq hp = 0 := by
  unfold poisson2; grind

theorem poisson2_bilinear_left (a b f1q f1p f2q f2p gq gp : Int) :
    poisson2 (a * f1q + b * f2q) (a * f1p + b * f2p) gq gp =
      a * poisson2 f1q f1p gq gp + b * poisson2 f2q f2p gq gp := by
  unfold poisson2; grind

/-- Undamped Duffing Hamiltonian energy conservation `Hdot = 0`. -/
theorem hamilton_duffing_conserved (al be q p : Int) :
    duffingV4dot 0 al be q p = 0 := by
  rw [duffing_V4_dot_eq]; omega

/-- 2-DOF Henon-Heiles Hamiltonian conservation `d(6 H)/dt = 0`. -/
theorem hamilton_henon_heiles_conserved (q1 p1 q2 p2 : Int) :
    let hq1 := 6 * q1 + 12 * q1 * q2
    let hq2 := 6 * q2 + 6 * q1 * q1 - 6 * q2 * q2
    let hp1 := 6 * p1
    let hp2 := 6 * p2
    hq1 * hp1 + hq2 * hp2 + hp1 * (-hq1) + hp2 * (-hq2) = 0 := by
  grind

/-- 2D Lotka-Volterra exact integrating-factor conservation `(c x - d)(a - b y) + (b y - a)(c x - d) = 0`. -/
theorem lv2d_integrating_factor_conserved (a b c d x y : Int) :
    (c * x - d) * (a - b * y) + (b * y - a) * (c * x - d) = 0 := by
  grind

/-- 3-species Rock-Paper-Scissors Lotka-Volterra: exact conservation of total population `x + y + z`. -/
theorem lv3d_rps_sum_conserved (x y z : Int) :
    x * (y - z) + y * (z - x) + z * (x - y) = 0 := by
  grind

/-- 3-species Rock-Paper-Scissors Lotka-Volterra: exact conservation of cubic Casimir `x * y * z`. -/
theorem lv3d_rps_prod_conserved (x y z : Int) :
    (x * (y - z)) * y * z + x * (y * (z - x)) * z + x * y * (z * (x - y)) = 0 := by
  grind

/-- Exhaustive 9-regime 2D linear phase-portrait classification. -/
inductive PhaseRegime where
  | saddle
  | degenerate
  | stableNode
  | stableImproper
  | stableSpiral
  | center
  | unstableSpiral
  | unstableImproper
  | unstableNode
  deriving DecidableEq, Repr

def classifyTraceDet (A : Mat2) : PhaseRegime :=
  let tr := m2Tr A
  let dt := m2Det A
  if dt < 0 then PhaseRegime.saddle
  else if dt = 0 then PhaseRegime.degenerate
  else
    let disc := tr * tr - 4 * dt
    if tr < 0 then
      if disc > 0 then PhaseRegime.stableNode
      else if disc = 0 then PhaseRegime.stableImproper
      else PhaseRegime.stableSpiral
    else if tr = 0 then PhaseRegime.center
    else
      if disc < 0 then PhaseRegime.unstableSpiral
      else if disc = 0 then PhaseRegime.unstableImproper
      else PhaseRegime.unstableNode

def isStableRegime (r : PhaseRegime) : Prop :=
  r = PhaseRegime.stableNode ∨ r = PhaseRegime.stableImproper ∨ r = PhaseRegime.stableSpiral

/-- Every saddle (`det < 0`) automatically has strictly positive discriminant `tr^2 - 4 det > 0`. -/
theorem trace_det_saddle_disc_pos {A : Mat2} (h : m2Det A < 0) :
    m2Tr A * m2Tr A - 4 * m2Det A > 0 := by
  have hsq := int_sq_nonneg (m2Tr A); omega

/-- Every center (`det > 0, tr = 0`) automatically has strictly negative discriminant. -/
theorem trace_det_center_disc_neg {A : Mat2} (hd : m2Det A > 0) (ht : m2Tr A = 0) :
    m2Tr A * m2Tr A - 4 * m2Det A < 0 := by
  rw [ht]; omega

/-- Universal Phase-Portrait Hurwitz Equivalence:
    `classifyTraceDet A` is a stable regime iff `tr(A) < 0 ∧ det(A) > 0`. -/
theorem trace_det_stable_iff_hurwitz (A : Mat2) :
    isStableRegime (classifyTraceDet A) ↔ (m2Tr A < 0 ∧ m2Det A > 0) := by
  dsimp only [isStableRegime, classifyTraceDet]
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · split
        · simp; omega
        · split <;> (simp; omega)
      · split
        · simp; omega
        · split
          · simp; omega
          · split <;> (simp; omega)

/-- Universal Center Invariant Ellipse Theorem:
    For EVERY trace-zero matrix `[a, b; c, -a]`, `H(x,y) = c x^2 - 2 a x y - b y^2` has `Hdot = 0`. -/
theorem trace_det_center_ellipse_conserved (a b c x y : Int) :
    let xdot := a * x + b * y
    let ydot := c * x - a * y
    (2 * c * x - 2 * a * y) * xdot + (-2 * a * x - 2 * b * y) * ydot = 0 := by
  grind

/-- Every trace-zero center (`det = -a^2 - bc > 0`) with `c > 0` has a strictly PD invariant ellipse! -/
theorem trace_det_center_ellipse_pd {a b c : Int} (hc : c > 0) (hdet : -a * a - b * c > 0) :
    sym2PD ⟨c, -a, -b⟩ := by
  refine ⟨hc, ?_⟩
  unfold sym2Det; grind

/-- Universal Kahan-Hirota 2D Lotka-Volterra Bilinear Discretization (cleared denominators):
    Forward step for `H(x, y) = x y (c - x - y)` with half-step `e = h / 2`. -/
def khA11 (c e x y : Int) : Int := 1 + c * e - 2 * e * (x + y)
def khA12 (e x : Int) : Int := -2 * e * x
def khA21 (e y : Int) : Int := 2 * e * y
def khA22 (c e x y : Int) : Int := 1 - c * e + 2 * e * (x + y)
def khDet (c e x y : Int) : Int := khA11 c e x y * khA22 c e x y - khA12 e x * khA21 e y
def khNx (c e x y : Int) : Int :=
  (1 - c * e) * x * khA22 c e x y - khA12 e x * ((1 + c * e) * y)
def khNy (c e x y : Int) : Int :=
  khA11 c e x y * ((1 + c * e) * y) - (1 - c * e) * x * khA21 e y

/-- Exact determinant formula of the Kahan-Hirota linear system `det(I - e J Hess(H))`. -/
theorem kh_lv_det_identity (c e x y : Int) :
    khDet c e x y = 1 - (e * e) * ((c - 2 * x - 2 * y) * (c - 2 * x - 2 * y) - 4 * x * y) := by
  unfold khDet khA11 khA12 khA21 khA22; grind

/-- UNIVERSAL KAHAN-HIROTA 2D LOTKA-VOLTERRA EXACT RATIONAL MODIFIED FIRST INTEGRAL INVARIANCE:
    For EVERY `c, e, x, y ∈ Int`, the cleared-denominator modified Hamiltonian
    `H_tilde(x, y) = x y (c - x - y) / (1 - e^2 ((c - 2x - 2y)^2 - 4xy))`
    is BIT-EXACTLY preserved by one Kahan-Hirota step `(x', y') = (Nx/D, Ny/D)`! -/
theorem kh_lv_modified_integral_invariance (c e x y : Int) :
    let D := khDet c e x y
    let Nx := khNx c e x y
    let Ny := khNy c e x y
    let Nz := c * D - Nx - Ny
    let D_next_num := D * D - (e * e) * ((c * D - 2 * Nx - 2 * Ny) * (c * D - 2 * Nx - 2 * Ny) - 4 * Nx * Ny)
    Nx * Ny * Nz = x * y * (c - x - y) * D_next_num := by
  intro D Nx Ny Nz D_next_num
  let z := c - x - y
  let Fx := 1 + 2 * e * (y - z) + e * e * ((y + z) * (y + z) - x * x)
  let Fy := 1 + 2 * e * (z - x) + e * e * ((z + x) * (z + x) - y * y)
  let Fz := 1 + 2 * e * (x - y) + e * e * ((x + y) * (x + y) - z * z)
  have hD : D = 1 - (e * e) * ((c - 2 * x - 2 * y) * (c - 2 * x - 2 * y) - 4 * x * y) :=
    kh_lv_det_identity c e x y
  have hNx : Nx = x * Fx := by
    unfold Nx Fx z khNx khA22 khA12; grind
  have hNy : Ny = y * Fy := by
    unfold Ny Fy z khNy khA11 khA21; grind
  have hNz : Nz = z * Fz := by
    unfold Nz Fz; rw [hD, hNx, hNy]; unfold Fx Fy z; grind
  have hDnext : D_next_num = Fx * Fy * Fz := by
    unfold D_next_num
    rw [hD, hNx, hNy]
    unfold Fx Fy Fz z
    grind
  rw [hNx, hNy, hNz, hDnext]
  unfold z
  grind

/-- UNIVERSAL KAHAN-HIROTA TIME-REVERSIBILITY THEOREM:
    Applying the backward step `(-e)` to `(Nx / D, Ny / D)` recovers `(x, y)` identically! -/
theorem kh_lv_step_reversible (c e x y : Int) :
    let D := khDet c e x y
    let Nx := khNx c e x y
    let Ny := khNy c e x y
    let b11 := D - c * e * D + 2 * e * (Nx + Ny)
    let b12 := 2 * e * Nx
    let b21 := -2 * e * Ny
    let b22 := D + c * e * D - 2 * e * (Nx + Ny)
    let D2 := b11 * b22 - b12 * b21
    let Nx2 := (1 + c * e) * Nx * b22 - b12 * ((1 - c * e) * Ny)
    let Ny2 := b11 * ((1 - c * e) * Ny) - (1 + c * e) * Nx * b21
    Nx2 = x * D2 ∧ Ny2 = y * D2 := by
  intro D Nx Ny b11 b12 b21 b22 D2 Nx2 Ny2
  have hsys1 : khA11 c e x y * Nx + khA12 e x * Ny = D * ((1 - c * e) * x) := by
    unfold D Nx Ny khDet khNx khNy; grind
  have hsys2 : khA21 e y * Nx + khA22 c e x y * Ny = D * ((1 + c * e) * y) := by
    unfold D Nx Ny khDet khNx khNy; grind
  have hbil1 : b11 * x + b12 * y = (1 + c * e) * Nx := by
    have hdiff : b11 * x + b12 * y - (1 + c * e) * Nx =
        D * ((1 - c * e) * x) - (khA11 c e x y * Nx + khA12 e x * Ny) := by
      unfold b11 b12 khA11 khA12; grind
    rw [hsys1] at hdiff; omega
  have hbil2 : b21 * x + b22 * y = (1 - c * e) * Ny := by
    have hdiff : b21 * x + b22 * y - (1 - c * e) * Ny =
        D * ((1 + c * e) * y) - (khA21 e y * Nx + khA22 c e x y * Ny) := by
      unfold b21 b22 khA21 khA22; grind
    rw [hsys2] at hdiff; omega
  constructor
  · unfold Nx2 D2; rw [← hbil1, ← hbil2]; grind
  · unfold Ny2 D2; rw [← hbil1, ← hbil2]; grind

/-! =========================================================================
    SECTION 8: 20 Formal Broken-Model Negative Controls (`neg_ctrl_01`..`20`)
    ========================================================================= -/

/-- NC01: Classic Routh-Hurwitz trap `s^3 + s^2 + s + 2` has all `a_i > 0` yet fails `rh3`. -/
theorem neg_ctrl_01_rh3_all_pos_fails_delta2 :
    (1 > 0 ∧ 1 > 0 ∧ 1 > 0 ∧ 2 > 0) ∧ ¬ rh3 1 1 1 2 := by
  refine ⟨by omega, ?_⟩
  intro h; unfold rh3 rh3Delta2 at h; omega

/-- NC02: Degree-4 `s^4 + s^3 + 2 s^2 + 3 s + 2` has all `a_i > 0` yet fails `Delta_2 > 0`. -/
theorem neg_ctrl_02_rh4_fails_delta2 : ¬ rh4 1 1 2 3 2 := by
  intro h; unfold rh4 rh3Delta2 at h; omega

/-- NC03: Subtle degree-4 trap `s^4 + 2 s^3 + 3 s^2 + 4 s + 5` passes `Delta_2 > 0` yet fails `Delta_3 > 0`. -/
theorem neg_ctrl_03_rh4_delta2_pos_fails_delta3 :
    rh3Delta2 1 2 3 4 > 0 ∧ ¬ rh4 1 2 3 4 5 := by
  refine ⟨by unfold rh3Delta2; omega, ?_⟩
  intro h; unfold rh4 rh4Delta3 rh3Delta2 at h; omega

/-- NC04: Subtle degree-5 trap `s^5 + 2 s^4 + 3 s^3 + 4 s^2 + 5 s + 2` passes `Delta_2 > 0` yet fails `Delta_3 > 0`. -/
theorem neg_ctrl_04_rh5_delta2_pos_fails_delta3 :
    rh5D12 1 2 3 4 > 0 ∧ ¬ rh5 1 2 3 4 5 2 := by
  refine ⟨by unfold rh5D12; omega, ?_⟩
  intro h; unfold rh5 rh5Delta3 rh5D12 rh5D14 at h; omega

/-- NC05: Hopf boundary `s^3 + 2 s^2 + 4 s + 8 = (s+2)(s^2+4)` has `Delta_2 = 0` and is NOT strictly Hurwitz. -/
theorem neg_ctrl_05_hopf_not_strictly_hurwitz :
    rh3Delta2 1 2 4 8 = 0 ∧ ¬ rh3 1 2 4 8 := by
  refine ⟨by unfold rh3Delta2; omega, ?_⟩
  intro h; unfold rh3 rh3Delta2 at h; omega

/-- NC06: Universal negative control — no cubic with a non-negative real root `r ≥ 0` can satisfy `rh3`. -/
theorem neg_ctrl_06_rh3_nonneg_root_refutes_hurwitz {a0 a1 a2 a3 r : Int}
    (hr : r ≥ 0) (hroot : a0 * r * r * r + a1 * r * r + a2 * r + a3 = 0) :
    ¬ rh3 a0 a1 a2 a3 := by
  intro h
  have hpos := rh3_no_nonneg_real_root h hr
  omega

/-- NC07: Universal negative control — no 2x2 matrix with `tr(A) ≥ 0` admits `P ≻ 0, Q ≻ 0` solving `A^T P + P A = -Q`. -/
theorem neg_ctrl_07_lyap2_nonneg_trace_no_pd_sol {A : Mat2} (htr : m2Tr A ≥ 0) :
    ¬ ∃ P Q : Sym2, sym2PD P ∧ sym2PD Q ∧
      m2Add (m2Mul (m2Trans A) (sym2ToMat P)) (m2Mul (sym2ToMat P) A) = m2Neg (sym2ToMat Q) := by
  intro hex
  have h := (lyap2_iff_hurwitz A).mp hex
  omega

/-- NC08: Universal negative control — no 2x2 matrix with `det(A) ≤ 0` (saddle/degenerate) admits a PD Lyapunov solution. -/
theorem neg_ctrl_08_lyap2_nonpos_det_no_pd_sol {A : Mat2} (hdet : m2Det A ≤ 0) :
    ¬ ∃ P Q : Sym2, sym2PD P ∧ sym2PD Q ∧
      m2Add (m2Mul (m2Trans A) (sym2ToMat P)) (m2Mul (sym2ToMat P) A) = m2Neg (sym2ToMat Q) := by
  intro hex
  have h := (lyap2_iff_hurwitz A).mp hex
  omega

/-- NC09: Tampering `P.p11` by `+1` breaks the exact 2x2 Lyapunov equation for `A = diag(-2, -3)`. -/
theorem neg_ctrl_09_lyap2_tampered_P_fails_eq :
    let A : Mat2 := ⟨-2, 0, 0, -3⟩
    let Q : Sym2 := ⟨60, 0, 60⟩
    let P0 := lyap2ClosedForm A ⟨1, 0, 1⟩
    let Pbad : Sym2 := ⟨P0.p11 + 1, P0.p12, P0.p22⟩
    m2Add (m2Mul (m2Trans A) (sym2ToMat Pbad)) (m2Mul (sym2ToMat Pbad) A) ≠ m2Neg (sym2ToMat Q) := by
  decide

/-- NC10: Exact 3x3 Lyapunov solution `P` for unstable companion `s^3 + s^2 + s + 2` fails Sylvester PD (`p00 = -13 < 0`). -/
theorem neg_ctrl_10_lyap3_unstable_companion_not_pd :
    let d : Int := 4
    let p00 : Int := -13; let p01 : Int := -9; let p02 : Int := 1
    let p11 : Int := -13; let p12 : Int := -7; let p22 : Int := -5
    (-2 * p02 - 2 * p02 + d = 0) ∧
    (p00 - p02 - 2 * p12 = 0) ∧
    (p01 - p02 - 2 * p22 = 0) ∧
    (2 * (p01 - p12) + d = 0) ∧
    (p11 - p12 + p02 - p22 = 0) ∧
    (2 * (p12 - p22) + d = 0) ∧
    ¬ (p00 > 0) := by
  decide

/-- NC11: Discrete degree-2 `4 z^2 + 3 z + 5` passes `p(1) > 0, p(-1) > 0` yet fails Jury `|a2| < a0`. -/
theorem neg_ctrl_11_jury2_root_outside_unit_circle :
    (4 + 3 + 5 > 0 ∧ 4 - 3 + 5 > 0) ∧ ¬ jury2 4 3 5 := by
  refine ⟨by omega, ?_⟩
  intro h; unfold jury2 at h; omega

/-- NC12: Discrete degree-2 `2 z^2 - 5 z + 1` passes `|a2| < a0` yet fails `p(1) > 0`. -/
theorem neg_ctrl_12_jury2_fails_p1 : (2 - 1 > 0) ∧ ¬ jury2 2 (-5) 1 := by
  refine ⟨by omega, ?_⟩
  intro h; unfold jury2 at h; omega

/-- NC13: Subtle discrete degree-3 `4 z^3 + z^2 + 3 z + 3` passes the first 3 Jury tests and fails ONLY the 4th! -/
theorem neg_ctrl_13_jury3_only_fourth_cond_fails :
    (4 + 1 + 3 + 3 > 0 ∧ 4 - 1 + 3 - 3 > 0 ∧ 4 - 3 > 0 ∧ 4 + 3 > 0) ∧ ¬ jury3 4 1 3 3 := by
  refine ⟨by omega, ?_⟩
  intro h; unfold jury3 at h; omega

/-- NC14: Discrete Stein-unstable matrix `M = diag(3, 1), s = 2` (`rho = 3/2 > 1`) admits NO PD Stein solution. -/
theorem neg_ctrl_14_stein2_unstable_no_pd_sol :
    let M : Mat2 := ⟨3, 0, 0, 1⟩
    ¬ ∃ P Q : Sym2, sym2PD P ∧ sym2PD Q ∧
      m2Sub (m2Scale 4 (sym2ToMat P)) (m2Mul (m2Trans M) (m2Mul (sym2ToMat P) M)) = sym2ToMat Q := by
  intro M hex
  have hJ := (stein2_iff_jury M (by omega : (2 : Int) > 0)).mp hex
  dsimp only [M] at hJ
  unfold jury2 m2Tr m2Det at hJ
  dsimp at hJ
  omega

/-- NC15: Negative-damping Duffing oscillator (`c < 0, y ≠ 0`) violates Lyapunov decay (`V4dot > 0`). -/
theorem neg_ctrl_15_duffing_neg_damping_energy_grows {c al be x y : Int}
    (hc : c < 0) (hy : y ≠ 0) : ¬ (duffingV4dot c al be x y ≤ 0) := by
  rw [duffing_V4_dot_eq]
  have hpos := Int.mul_pos (by omega : -4 * c > 0) (int_sq_pos_of_ne_zero hy)
  omega

/-- NC16: Van der Pol inside unit strip (`x = 1/2, y = 1, mu = 2`) pumps energy and refutes origin decay. -/
theorem neg_ctrl_16_vdp_origin_not_lyapunov_decay :
    ¬ (vdpV2dotScaled 2 2 1 1 ≤ 0) := by
  have hpos := vdp_energy_pump_inside (by omega : (2 : Int) > 0) (by decide : (1 : Int) * 1 < 2 * 2) (by decide : (1 : Int) ≠ 0)
  omega

/-- NC17: Lorenz INSIDE the trapping ellipsoid at `(0, 0, r)` has strictly positive `Vdot = 2 sig b r^2 > 0`. -/
theorem neg_ctrl_17_lorenz_inside_ellipsoid_grows {sig r b : Int}
    (hs : sig > 0) (hr : r > 0) (hb : b > 0) :
    ¬ (lorenzVdot sig r b 0 0 r ≤ 0) := by
  rw [lorenz_V_dot_master_id]
  unfold lorenzTrapQuad
  have hr2 := int_sq_pos_of_ne_zero (Int.ne_of_gt hr)
  have hpos := Int.mul_pos (by omega : 2 * sig > 0) (Int.mul_pos hb hr2)
  have hid : -2 * sig * (r * 0 * 0 + 0 * 0 + b * (r - r) * (r - r) - b * (r * r)) =
      2 * sig * (b * (r * r)) := by grind
  omega

/-- NC18: Lorenz with sign-flipped `sig < 0` outside the ellipsoid has strictly positive `Vdot > 0`. -/
theorem neg_ctrl_18_lorenz_neg_sigma_outside_grows {sig r b x y z : Int}
    (hs : sig < 0) (hout : lorenzTrapQuad r b x y z > b * (r * r)) :
    ¬ (lorenzVdot sig r b x y z ≤ 0) := by
  rw [lorenz_V_dot_master_id]
  have hpos := Int.mul_pos (by omega : -2 * sig > 0) (by omega : lorenzTrapQuad r b x y z - b * (r * r) > 0)
  omega

/-- NC19: Explicit forward Euler step on 2D Lotka-Volterra (`(1/5, 2/5) -> (1/5, 14/25)`, `h = 2`)
    breaks the exact Kahan-Hirota modified first integral `H_tilde`. -/
theorem neg_ctrl_19_euler_breaks_kahan_hirota_integral :
    -- At (1/5, 2/5) with eps=1: H_tilde = 1/40.
    -- At Euler image (1/5, 14/25) = (5/25, 14/25), s=25, x=5, y=14, z=6:
    -- Num = 5*14*6 = 420, Den = 25*(625 - ((25-10-28)^2 - 4*5*14)) = 25*(625 - (169 - 280)) = 25*736 = 18400
    -- Cross-product check: 420 * 40 ≠ 1 * 18400
    let s : Int := 25; let x : Int := 5; let y : Int := 14
    let num := x * y * (s - x - y)
    let den := s * (s * s - ((s - 2 * x - 2 * y) * (s - 2 * x - 2 * y) - 4 * x * y))
    num * 40 ≠ 1 * den := by
  omega

/-- NC20: Non-trace-zero 2x2 matrix (`tr ≠ 0`) cannot be classified as a Center! -/
theorem neg_ctrl_20_nonzero_trace_not_center {A : Mat2} (htr : m2Tr A ≠ 0) :
    classifyTraceDet A ≠ PhaseRegime.center := by
  intro heq
  dsimp only [classifyTraceDet] at heq
  repeat (first | split at heq | exact PhaseRegime.noConfusion heq | exact htr ‹_›)

end DynamicalSystemsLyapunovRouth
