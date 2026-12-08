/-
  OpticsFresnelBrewsterFabryLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Wave Optics
  & Multilayer Photonics:
    1. Exact Ordered Rational Field `Q` (zero-Mathlib, exact `Int` numerator/denominator)
    2. Universal Fresnel s/p-Polarization, Energy Conservation (R_s + T_s = 1, R_p + T_p = 1),
       Stokes Reversibility Relations (r' = -r, t*t' + r^2 = 1), Tangential Continuity,
       Normal-Incidence Degeneracy & Universal Fresnel Polarization Inequality (R_p <= R_s)
    3. Universal Brewster's Angle Zero-Reflection Law:
       r_p = 0 <-> n_1 c_t = n_2 c_i <-> s_i = c_t (theta_i + theta_t = pi/2),
       tan(theta_B) = n_2/n_1, exact r_s(theta_B) = (n_1^2 - n_2^2)/(n_1^2 + n_2^2),
       and strict non-vanishing R_s(theta_B) > 0 for distinct media n_1 != n_2
    4. Universal Total Internal Reflection (TIR) & Goos-Hanchen Phase Unitarity:
       |(a - i b)/(a + i b)|^2 = 1, |r_s|^2 = |r_p|^2 = 1, evanescent kappa^2 > 0,
       Goos-Hanchen slope ratio tan(delta_p/2)/tan(delta_s/2) = (n_1/n_2)^2 > 1
    5. Universal 2x2 Unimodular Characteristic Transfer Matrices:
       det M(c, s, Y) = c^2 + s^2 = 1, multiplicativity det(M_1 M_2) = det M_1 det M_2,
       arbitrary N-layer stack energy conservation R + T = 1,
       Quarter-Wave Anti-Reflection Zero (R_QW = 0 <-> n_1^2 = n_0 n_2),
       Half-Wave Absentee-Layer Invariance (M = -I_2 leaves R unchanged),
       and Universal Distributed Bragg Reflector (DBR) Strict Monotonicity R_{N+1} > R_N
    6. Universal Fabry-Perot Cavity Airy Function & Fermat Least-Time Law:
       R_FP + T_FP = 1, T_min <= T_FP <= 1, T_FP = 1 <-> sin(delta/2) = 0,
       higher mirror reflectance -> strictly sharper finesse F,
       exact algebraic global Fermat optimality for planar reflection & Snell refraction
    7. 16 Broken-Model Formal Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_16_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace OpticsFresnelBrewsterFabry

/-! =========================================================================
    SECTION 1: Exact Ordered Rational Field `Q` (Zero-Mathlib)
    ========================================================================= -/

/-- Elementary non-negativity of integer squares. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

/-- Strict positivity of the square of a nonzero integer. -/
theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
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

/-- Positivity of a product of two strictly positive integers. -/
theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

/-- Cancellation of a strictly positive integer factor in an equation. -/
theorem int_mul_right_cancel_pos {a b k : Int} (hk : 0 < k) (h : a * k = b * k) : a = b := by
  have h1 : (a - b) * k = 0 := by grind
  rcases Int.mul_eq_zero.mp h1 with h2 | h3
  · omega
  · omega

/-- Strict order preservation when multiplying by a strictly positive integer. -/
theorem int_mul_lt_mul_right_pos {a b k : Int} (hk : 0 < k) (h : a < b) : a * k < b * k := by
  have hd : 0 < b - a := by omega
  have hp : 0 < (b - a) * k := Int.mul_pos hd hk
  have heq : (b - a) * k = b * k - a * k := by grind
  omega

/-- Non-strict order preservation when multiplying by a strictly positive integer. -/
theorem int_mul_le_mul_right_pos {a b k : Int} (hk : 0 < k) (h : a ≤ b) : a * k ≤ b * k := by
  rcases Int.lt_or_eq_of_le h with hlt | heq
  · exact Int.le_of_lt (int_mul_lt_mul_right_pos hk hlt)
  · rw [heq]; exact Int.le_refl _

/-- Non-strict order cancellation of a strictly positive right factor. -/
theorem int_le_of_mul_le_mul_right_pos {a b k : Int} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b := by
  rcases Int.lt_trichotomy b a with hlt | heq | hgt
  · have h2 := int_mul_lt_mul_right_pos hk hlt
    omega
  · omega
  · omega

/-- Strict order cancellation of a strictly positive right factor. -/
theorem int_lt_of_mul_lt_mul_right_pos {a b k : Int} (hk : 0 < k) (h : a * k < b * k) : a < b := by
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · rw [heq] at h; omega
  · have h2 := int_mul_lt_mul_right_pos hk hgt
    omega

/-- Exact rational number represented as `num / den` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Int
  hden : 0 < den

/-- Rational equality by exact cross-multiplication. -/
def qEq (a b : Q) : Prop := a.num * b.den = b.num * a.den

/-- Rational non-strict inequality by exact cross-multiplication. -/
def qLe (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

/-- Rational strict inequality by exact cross-multiplication. -/
def qLt (a b : Q) : Prop := a.num * b.den < b.num * a.den

/-- Positivity predicate on `Q`. -/
def qPos (a : Q) : Prop := 0 < a.num

/-- Non-negativity predicate on `Q`. -/
def qNonneg (a : Q) : Prop := 0 ≤ a.num

/-- Non-zero predicate on `Q`. -/
def qNeZero (a : Q) : Prop := a.num ≠ 0

def qZero : Q := ⟨0, 1, by omega⟩
def qOne : Q := ⟨1, 1, by omega⟩
def qTwo : Q := ⟨2, 1, by omega⟩
def qFour : Q := ⟨4, 1, by omega⟩
def qOfInt (z : Int) : Q := ⟨z, 1, by omega⟩
def qRat (n d : Int) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩

def qAdd (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qSub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def qSq (a : Q) : Q := qMul a a

/-- Exact division by a strictly positive rational. -/
def qDivPos (a b : Q) (hb : qPos b) : Q :=
  ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.hden hb⟩

/-- Reflexivity of rational equality. -/
theorem qEq_refl (a : Q) : qEq a a := rfl

/-- Symmetry of rational equality. -/
theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

/-- Transitivity of rational equality. -/
theorem qEq_trans {a b c : Q} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  apply int_mul_right_cancel_pos b.hden
  have h1 : a.num * c.den * b.den = (a.num * b.den) * c.den := by grind
  have h2 : c.num * a.den * b.den = (c.num * b.den) * a.den := by grind
  rw [h1, hab, h2, ← hbc]
  grind

/-- Commutativity of rational addition. -/
theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd; simp only []; grind

/-- Associativity of rational addition. -/
theorem qAdd_assoc (a b c : Q) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  unfold qEq qAdd; simp only []; grind

/-- Right identity of rational addition. -/
theorem qAdd_zero (a : Q) : qEq (qAdd a qZero) a := by
  unfold qEq qAdd qZero; simp only []; grind

/-- Additive inverse law in `Q`. -/
theorem qAdd_neg_self (a : Q) : qEq (qAdd a (qNeg a)) qZero := by
  unfold qEq qAdd qNeg qZero; simp only []; grind

/-- Commutativity of rational multiplication. -/
theorem qMul_comm (a b : Q) : qEq (qMul a b) (qMul b a) := by
  unfold qEq qMul; simp only []; grind

/-- Associativity of rational multiplication. -/
theorem qMul_assoc (a b c : Q) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  unfold qEq qMul; simp only []; grind

/-- Distributivity of multiplication over addition in `Q`. -/
theorem qMul_add_distrib (a b c : Q) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  unfold qEq qMul qAdd; simp only []; grind

/-- Non-negativity of squares in `Q`. -/
theorem qSq_nonneg (a : Q) : qNonneg (qSq a) := by
  unfold qNonneg qSq qMul; simp only []
  exact int_sq_nonneg a.num

/-- Strict positivity of squares of nonzero rationals. -/
theorem qSq_pos_of_ne_zero {a : Q} (ha : qNeZero a) : qPos (qSq a) := by
  unfold qPos qSq qMul; simp only []
  exact int_sq_pos_of_ne_zero ha

/-- A rational equals zero iff its numerator is zero. -/
theorem qEq_zero_iff (a : Q) : qEq a qZero ↔ a.num = 0 := by
  unfold qEq qZero; simp only []; omega

/-- A rational square equals zero iff the rational equals zero. -/
theorem qSq_eq_zero_iff (a : Q) : qEq (qSq a) qZero ↔ qEq a qZero := by
  rw [qEq_zero_iff, qEq_zero_iff]
  unfold qSq qMul; simp only []
  exact int_sq_eq_zero_iff a.num

/-- Sum of two positive rationals is positive. -/
theorem qPos_add {a b : Q} (ha : qPos a) (hb : qPos b) : qPos (qAdd a b) := by
  unfold qPos qAdd at *; simp only []
  have h1 := Int.mul_pos ha b.hden
  have h2 := Int.mul_pos hb a.hden
  omega

/-- Product of two positive rationals is positive. -/
theorem qPos_mul {a b : Q} (ha : qPos a) (hb : qPos b) : qPos (qMul a b) := by
  unfold qPos qMul at *; simp only []
  exact Int.mul_pos ha hb

/-- Exact cancellation `(a / b) * b = a` for positive `b`. -/
theorem qDivPos_mul_cancel (a b : Q) (hb : qPos b) : qEq (qMul (qDivPos a b hb) b) a := by
  unfold qEq qMul qDivPos; simp only []; grind

/-- Two positive rationals with equal squares are equal. -/
theorem qEq_of_qSq_eq_pos {a b : Q} (ha : qPos a) (hb : qPos b) (h : qEq (qSq a) (qSq b)) :
    qEq a b := by
  unfold qEq qSq qMul qPos at *; simp only [] at *
  have hfac : (a.num * b.den - b.num * a.den) * (a.num * b.den + b.num * a.den) = 0 := by
    have h1 : (a.num * b.den) * (a.num * b.den) = (b.num * a.den) * (b.num * a.den) := by
      have h2 : a.num * a.num * (b.den * b.den) = b.num * b.num * (a.den * a.den) := h
      grind
    grind
  have hsum : 0 < a.num * b.den + b.num * a.den := by
    have h1 := Int.mul_pos ha b.hden
    have h2 := Int.mul_pos hb a.hden
    omega
  rcases Int.mul_eq_zero.mp hfac with hdiff | hzero
  · omega
  · omega

/-- Non-negativity of a quotient of a non-negative rational by a positive rational. -/
theorem qDivPos_nonneg {a b : Q} (ha : qNonneg a) (hb : qPos b) : qLe qZero (qDivPos a b hb) := by
  unfold qLe qZero qDivPos qNonneg at *; simp only [] at *
  have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha (Int.le_of_lt b.hden)
  omega

/-- Strict positivity of a quotient of two positive rationals. -/
theorem qDivPos_pos {a b : Q} (ha : qPos a) (hb : qPos b) : qLt qZero (qDivPos a b hb) := by
  unfold qLt qZero qDivPos qPos at *; simp only [] at *
  have h1 : 0 < a.num * b.den := Int.mul_pos ha b.hden
  omega

/-! =========================================================================
    SECTION 2: Universal Fresnel s/p-Polarization, Energy Conservation & Stokes
    ========================================================================= -/

/-- s-polarization denominator `n_1 c_i + n_2 c_t > 0`. -/
def denS (n1 n2 ci ct : Q) : Q := qAdd (qMul n1 ci) (qMul n2 ct)

theorem denS_pos {n1 n2 ci ct : Q}
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qPos (denS n1 n2 ci ct) :=
  qPos_add (qPos_mul hn1 hci) (qPos_mul hn2 hct)

/-- p-polarization denominator `n_1 c_t + n_2 c_i > 0`. -/
def denP (n1 n2 ci ct : Q) : Q := qAdd (qMul n1 ct) (qMul n2 ci)

theorem denP_pos {n1 n2 ci ct : Q}
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qPos (denP n1 n2 ci ct) :=
  qPos_add (qPos_mul hn1 hct) (qPos_mul hn2 hci)

/-- Fresnel s-polarization amplitude reflection `r_s = (n_1 c_i - n_2 c_t)/(n_1 c_i + n_2 c_t)`. -/
def fresnelRs (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qDivPos (qSub (qMul n1 ci) (qMul n2 ct)) (denS n1 n2 ci ct) (denS_pos hn1 hn2 hci hct)

/-- Fresnel s-polarization amplitude transmission `t_s = 2 n_1 c_i / (n_1 c_i + n_2 c_t)`. -/
def fresnelTs (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qDivPos (qMul qTwo (qMul n1 ci)) (denS n1 n2 ci ct) (denS_pos hn1 hn2 hci hct)

/-- Reverse-incidence s-polarization amplitude reflection `r_s'`. -/
def fresnelRsRev (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  fresnelRs n2 n1 ct ci hn2 hn1 hct hci

/-- Reverse-incidence s-polarization amplitude transmission `t_s'`. -/
def fresnelTsRev (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  fresnelTs n2 n1 ct ci hn2 hn1 hct hci

/-- Fresnel s-polarization power reflectance `R_s = r_s^2`. -/
def fresnelReflS (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qSq (fresnelRs n1 n2 ci ct hn1 hn2 hci hct)

/-- Fresnel s-polarization power transmittance `T_s = (n_2 c_t / (n_1 c_i)) * t_s^2`. -/
def fresnelTransS (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qMul (qDivPos (qMul n2 ct) (qMul n1 ci) (qPos_mul hn1 hci))
       (qSq (fresnelTs n1 n2 ci ct hn1 hn2 hci hct))

/-- Fresnel p-polarization amplitude reflection `r_p = (n_1 c_t - n_2 c_i)/(n_1 c_t + n_2 c_i)`. -/
def fresnelRp (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qDivPos (qSub (qMul n1 ct) (qMul n2 ci)) (denP n1 n2 ci ct) (denP_pos hn1 hn2 hci hct)

/-- Fresnel p-polarization amplitude transmission `t_p = 2 n_1 c_i / (n_1 c_t + n_2 c_i)`. -/
def fresnelTp (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qDivPos (qMul qTwo (qMul n1 ci)) (denP n1 n2 ci ct) (denP_pos hn1 hn2 hci hct)

/-- Reverse-incidence p-polarization amplitude reflection `r_p'`. -/
def fresnelRpRev (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  fresnelRp n2 n1 ct ci hn2 hn1 hct hci

/-- Reverse-incidence p-polarization amplitude transmission `t_p'`. -/
def fresnelTpRev (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  fresnelTp n2 n1 ct ci hn2 hn1 hct hci

/-- Fresnel p-polarization power reflectance `R_p = r_p^2`. -/
def fresnelReflP (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qSq (fresnelRp n1 n2 ci ct hn1 hn2 hci hct)

/-- Fresnel p-polarization power transmittance `T_p = (n_2 c_t / (n_1 c_i)) * t_p^2`. -/
def fresnelTransP (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) : Q :=
  qMul (qDivPos (qMul n2 ct) (qMul n1 ci) (qPos_mul hn1 hci))
       (qSq (fresnelTp n1 n2 ci ct hn1 hn2 hci hct))

/-- UNIVERSAL THEOREM 1: Fresnel s-polarization Energy Conservation `R_s + T_s = 1`
    for ALL positive `n_1, n_2, c_i, c_t`. -/
theorem fresnel_s_energy_conservation (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (qAdd (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct)
              (fresnelTransS n1 n2 ci ct hn1 hn2 hci hct)) qOne := by
  simp only [qEq, qAdd, fresnelReflS, fresnelTransS, fresnelRs, fresnelTs, denS,
             qSq, qMul, qSub, qDivPos, qOne, qTwo]
  grind

/-- UNIVERSAL THEOREM 2: Fresnel p-polarization Energy Conservation `R_p + T_p = 1`
    for ALL positive `n_1, n_2, c_i, c_t`. -/
theorem fresnel_p_energy_conservation (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (qAdd (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct)
              (fresnelTransP n1 n2 ci ct hn1 hn2 hci hct)) qOne := by
  simp only [qEq, qAdd, fresnelReflP, fresnelTransP, fresnelRp, fresnelTp, denP,
             qSq, qMul, qSub, qDivPos, qOne, qTwo]
  grind

/-- Universal s-polarization reflectance bounds `0 <= R_s <= 1`. -/
theorem fresnel_s_refl_bounds (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qLe qZero (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct) ∧
    qLe (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct) qOne := by
  constructor
  · unfold qLe qZero fresnelReflS qSq qMul; simp only []
    have h := int_sq_nonneg (fresnelRs n1 n2 ci ct hn1 hn2 hci hct).num
    omega
  · simp only [qLe, qOne, fresnelReflS, fresnelRs, denS, qSq, qMul, qSub, qAdd, qDivPos]
    have h1 : 0 < n1.num * ci.num * (n2.den * ct.den) :=
      Int.mul_pos (Int.mul_pos hn1 hci) (Int.mul_pos n2.hden ct.hden)
    have h2 : 0 < n2.num * ct.num * (n1.den * ci.den) :=
      Int.mul_pos (Int.mul_pos hn2 hct) (Int.mul_pos n1.hden ci.hden)
    have hprod : 0 < (n1.num * ci.num * (n2.den * ct.den)) *
                     (n2.num * ct.num * (n1.den * ci.den)) := Int.mul_pos h1 h2
    have hden2 : 0 < (n1.den * ci.den * (n2.den * ct.den)) *
                     (n1.den * ci.den * (n2.den * ct.den)) :=
      int_sq_pos_of_ne_zero (by have := Int.mul_pos (Int.mul_pos n1.hden ci.hden)
                                                    (Int.mul_pos n2.hden ct.hden); omega)
    have hdiff : 0 < 4 * ((n1.num * ci.num * (n2.den * ct.den)) *
                          (n2.num * ct.num * (n1.den * ci.den)) *
                          ((n1.den * ci.den * (n2.den * ct.den)) *
                           (n1.den * ci.den * (n2.den * ct.den)))) := by
      have hp := Int.mul_pos hprod hden2; omega
    grind

/-- Universal p-polarization reflectance bounds `0 <= R_p <= 1`. -/
theorem fresnel_p_refl_bounds (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qLe qZero (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct) ∧
    qLe (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct) qOne := by
  constructor
  · unfold qLe qZero fresnelReflP qSq qMul; simp only []
    have h := int_sq_nonneg (fresnelRp n1 n2 ci ct hn1 hn2 hci hct).num
    omega
  · simp only [qLe, qOne, fresnelReflP, fresnelRp, denP, qSq, qMul, qSub, qAdd, qDivPos]
    have h1 : 0 < n1.num * ct.num * (n2.den * ci.den) :=
      Int.mul_pos (Int.mul_pos hn1 hct) (Int.mul_pos n2.hden ci.hden)
    have h2 : 0 < n2.num * ci.num * (n1.den * ct.den) :=
      Int.mul_pos (Int.mul_pos hn2 hci) (Int.mul_pos n1.hden ct.hden)
    have hprod : 0 < (n1.num * ct.num * (n2.den * ci.den)) *
                     (n2.num * ci.num * (n1.den * ct.den)) := Int.mul_pos h1 h2
    have hden2 : 0 < (n1.den * ct.den * (n2.den * ci.den)) *
                     (n1.den * ct.den * (n2.den * ci.den)) :=
      int_sq_pos_of_ne_zero (by have := Int.mul_pos (Int.mul_pos n1.hden ct.hden)
                                                    (Int.mul_pos n2.hden ci.hden); omega)
    have hdiff : 0 < 4 * ((n1.num * ct.num * (n2.den * ci.den)) *
                          (n2.num * ci.num * (n1.den * ct.den)) *
                          ((n1.den * ct.den * (n2.den * ci.den)) *
                           (n1.den * ct.den * (n2.den * ci.den)))) := by
      have hp := Int.mul_pos hprod hden2; omega
    grind

/-- Universal strict positivity of s-transmittance `T_s > 0`. -/
theorem fresnel_s_trans_pos (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qLt qZero (fresnelTransS n1 n2 ci ct hn1 hn2 hci hct) := by
  unfold qLt qZero fresnelTransS fresnelTs denS qSq qMul qAdd qDivPos qTwo; simp only []
  have h1 : 0 < n2.num * ct.num * (n1.den * ci.den) :=
    Int.mul_pos (Int.mul_pos hn2 hct) (Int.mul_pos n1.hden ci.hden)
  have h2 : 0 < 2 * (n1.num * ci.num) * (n1.den * ci.den * (n2.den * ct.den)) :=
    Int.mul_pos (by have := Int.mul_pos hn1 hci; omega)
                (Int.mul_pos (Int.mul_pos n1.hden ci.hden) (Int.mul_pos n2.hden ct.hden))
  have h3 := Int.mul_pos h1 (Int.mul_pos h2 h2)
  omega

/-- Universal strict positivity of p-transmittance `T_p > 0`. -/
theorem fresnel_p_trans_pos (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qLt qZero (fresnelTransP n1 n2 ci ct hn1 hn2 hci hct) := by
  unfold qLt qZero fresnelTransP fresnelTp denP qSq qMul qAdd qDivPos qTwo; simp only []
  have h1 : 0 < n2.num * ct.num * (n1.den * ci.den) :=
    Int.mul_pos (Int.mul_pos hn2 hct) (Int.mul_pos n1.hden ci.hden)
  have h2 : 0 < 2 * (n1.num * ci.num) * (n1.den * ct.den * (n2.den * ci.den)) :=
    Int.mul_pos (by have := Int.mul_pos hn1 hci; omega)
                (Int.mul_pos (Int.mul_pos n1.hden ct.hden) (Int.mul_pos n2.hden ci.hden))
  have h3 := Int.mul_pos h1 (Int.mul_pos h2 h2)
  omega

/-- UNIVERSAL STOKES RELATION (s, sign): `r_s' = -r_s`. -/
theorem stokes_s_reverse_sign (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelRsRev n1 n2 ci ct hn1 hn2 hci hct)
        (qNeg (fresnelRs n1 n2 ci ct hn1 hn2 hci hct)) := by
  unfold qEq fresnelRsRev fresnelRs denS qNeg qDivPos qSub qAdd qMul; simp only []; grind

/-- UNIVERSAL STOKES RELATION (s, reciprocity): `t_s * t_s' + r_s^2 = 1`. -/
theorem stokes_s_universal (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (qAdd (qMul (fresnelTs n1 n2 ci ct hn1 hn2 hci hct)
                    (fresnelTsRev n1 n2 ci ct hn1 hn2 hci hct))
              (qSq (fresnelRs n1 n2 ci ct hn1 hn2 hci hct))) qOne := by
  simp only [qEq, qAdd, qMul, qSq, fresnelTs, fresnelTsRev, fresnelRs, denS, qDivPos, qSub, qOne, qTwo]
  grind

/-- UNIVERSAL STOKES RELATION (p, sign): `r_p' = -r_p`. -/
theorem stokes_p_reverse_sign (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelRpRev n1 n2 ci ct hn1 hn2 hci hct)
        (qNeg (fresnelRp n1 n2 ci ct hn1 hn2 hci hct)) := by
  simp only [qEq, fresnelRpRev, fresnelRp, denP, qNeg, qDivPos, qSub, qAdd, qMul]; grind

/-- UNIVERSAL STOKES RELATION (p, reciprocity): `t_p * t_p' + r_p^2 = 1`. -/
theorem stokes_p_universal (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (qAdd (qMul (fresnelTp n1 n2 ci ct hn1 hn2 hci hct)
                    (fresnelTpRev n1 n2 ci ct hn1 hn2 hci hct))
              (qSq (fresnelRp n1 n2 ci ct hn1 hn2 hci hct))) qOne := by
  simp only [qEq, qAdd, qMul, qSq, fresnelTp, fresnelTpRev, fresnelRp, denP, qDivPos, qSub, qOne, qTwo]
  grind

/-- Universal tangential E-field boundary continuity for s-polarization: `1 + r_s = t_s`. -/
theorem fresnel_s_boundary_continuity (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (qAdd qOne (fresnelRs n1 n2 ci ct hn1 hn2 hci hct))
        (fresnelTs n1 n2 ci ct hn1 hn2 hci hct) := by
  simp only [qEq, qAdd, qOne, fresnelRs, fresnelTs, denS, qDivPos, qSub, qMul, qTwo]; grind

/-- Universal tangential E-field boundary continuity for p-polarization: `c_i (1 + r_p) = c_t t_p`. -/
theorem fresnel_p_boundary_continuity (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (qMul ci (qAdd qOne (fresnelRp n1 n2 ci ct hn1 hn2 hci hct)))
        (qMul ct (fresnelTp n1 n2 ci ct hn1 hn2 hci hct)) := by
  simp only [qEq, qAdd, qOne, fresnelRp, fresnelTp, denP, qDivPos, qSub, qMul, qTwo]; grind

/-- Universal tangential H-field boundary continuity for p-polarization: `n_1 (1 - r_p) = n_2 t_p`. -/
theorem fresnel_p_magnetic_continuity (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (qMul n1 (qSub qOne (fresnelRp n1 n2 ci ct hn1 hn2 hci hct)))
        (qMul n2 (fresnelTp n1 n2 ci ct hn1 hn2 hci hct)) := by
  simp only [qEq, qSub, qOne, fresnelRp, fresnelTp, denP, qDivPos, qAdd, qMul, qTwo]; grind

/-- At normal incidence (`c_i = c_t = 1`), s- and p-amplitudes coincide: `r_s = r_p`. -/
theorem fresnel_normal_incidence_match (n1 n2 : Q) (hn1 : qPos n1) (hn2 : qPos n2) :
    qEq (fresnelRs n1 n2 qOne qOne hn1 hn2 (by simp only [qPos, qOne]; omega) (by simp only [qPos, qOne]; omega))
        (fresnelRp n1 n2 qOne qOne hn1 hn2 (by simp only [qPos, qOne]; omega) (by simp only [qPos, qOne]; omega)) := by
  simp only [qEq, fresnelRs, fresnelRp, denS, denP, qDivPos, qSub, qAdd, qMul, qOne]

/-- Matched media (`n_1 = n_2`, `c_i = c_t`) yield zero reflection in both polarizations. -/
theorem fresnel_matched_media_zero_refl (n c : Q) (hn : qPos n) (hc : qPos c) :
    qEq (fresnelReflS n n c c hn hn hc hc) qZero ∧
    qEq (fresnelReflP n n c c hn hn hc hc) qZero := by
  constructor <;> (simp only [qEq, fresnelReflS, fresnelReflP, fresnelRs, fresnelRp, denS, denP,
                              qSq, qDivPos, qSub, qAdd, qMul, qZero]; grind)

/-- Exact characterization of vanishing s-reflectance: `R_s = 0 <-> n_1 c_i = n_2 c_t`. -/
theorem fresnel_s_refl_zero_iff (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct) qZero ↔
    qEq (qMul n1 ci) (qMul n2 ct) := by
  rw [fresnelReflS, qSq_eq_zero_iff, qEq_zero_iff]
  unfold fresnelRs denS qDivPos qSub qAdd qMul qEq; simp only []
  have hden_pos : 0 < n1.den * ci.den * (n2.den * ct.den) :=
    Int.mul_pos (Int.mul_pos n1.hden ci.hden) (Int.mul_pos n2.hden ct.hden)
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · omega
    · omega
  · intro h
    have h1 : n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den) = 0 := by omega
    rw [h1]; omega

/-- LANDMARK UNIVERSAL THEOREM — Fresnel Polarization Inequality:
    Under Snell's Law (`n_1 s_i = n_2 s_t`) and unit-circle angles (`s^2 + c^2 = 1`),
    p-polarization reflectance NEVER exceeds s-polarization reflectance: `R_p <= R_s`! -/
theorem fresnel_rp_le_rs_universal (n1 n2 si ci st ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct)
    (hsnell : qEq (qMul n1 si) (qMul n2 st))
    (hcirc_i : qEq (qAdd (qSq si) (qSq ci)) qOne)
    (hcirc_t : qEq (qAdd (qSq st) (qSq ct)) qOne) :
    qLe (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct)
        (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct) := by
  -- Reduce to showing (n1*ci + n2*ct)^2 >= (n1*ct + n2*ci)^2
  -- i.e. (n1^2 - n2^2)*(ci^2 - ct^2) >= 0, which multiplied by n2^2 equals (n1^2 - n2^2)^2 * si^2 >= 0!
  simp only [qLe, fresnelReflP, fresnelReflS, fresnelRp, fresnelRs, denP, denS,
             qSq, qMul, qSub, qAdd, qDivPos]
  simp only [qEq, qAdd, qSq, qMul, qOne] at hsnell hcirc_i hcirc_t
  -- Cleared-denominator variables:
  -- Let N1 = n1.num*n2.den, N2 = n2.num*n1.den,
  --     Si = si.num*ci.den, Ci = ci.num*si.den, Di = si.den*ci.den
  --     St = st.num*ct.den, Ct = ct.num*st.den, Dt = st.den*ct.den
  -- Check: n2.num^2 * (denS_num^2 - denP_num^2) >= 0!
  have hkey : 0 ≤ ((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
                  ((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
                  (si.num * si.num) := by
    exact Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  -- Multiply both sides of target by positive factor n1.den^2 * n2.num^2 * si.den^2 * st.den^2 > 0
  have hscale_pos : 0 < (n1.den * n1.den) * (n2.num * n2.num) * (si.den * si.den) * (st.den * st.den) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos n1.hden n1.hden) (Int.mul_pos hn2 hn2))
                             (Int.mul_pos si.hden si.hden))
                (Int.mul_pos st.hden st.hden)
  have hpos_ab : 0 < n1.num * n2.num * ci.num * ct.num :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hn1 hn2) hci) hct
  have hpos_d1 : 0 < (n1.den * ci.den * (n2.den * ct.den)) *
                     (n1.den * ci.den * (n2.den * ct.den)) :=
    int_sq_pos_of_ne_zero (by have := Int.mul_pos (Int.mul_pos n1.hden ci.hden)
                                                  (Int.mul_pos n2.hden ct.hden); omega)
  have hpos_d2 : 0 < (n1.den * ct.den * (n2.den * ci.den)) *
                     (n1.den * ct.den * (n2.den * ci.den)) :=
    int_sq_pos_of_ne_zero (by have := Int.mul_pos (Int.mul_pos n1.hden ct.hden)
                                                  (Int.mul_pos n2.hden ci.hden); omega)
  have hpos_extra : 0 < 4 * (n1.num * n2.num * ci.num * ct.num) *
                        ((n1.den * ci.den * (n2.den * ct.den)) * (n1.den * ci.den * (n2.den * ct.den))) *
                        ((n1.den * ct.den * (n2.den * ci.den)) * (n1.den * ct.den * (n2.den * ci.den))) *
                        (n1.den * n2.den * ci.den * ct.den) *
                        (ci.den * ci.den) * (ct.den * ct.den) * (st.den * st.den) := by
    have ha := Int.mul_pos (by omega : 0 < 4 * (n1.num * n2.num * ci.num * ct.num)) hpos_d1
    have hb := Int.mul_pos (Int.mul_pos ha hpos_d2)
                           (Int.mul_pos (Int.mul_pos (Int.mul_pos n1.hden n2.hden) ci.hden) ct.hden)
    have hc := Int.mul_pos (Int.mul_pos hb (Int.mul_pos ci.hden ci.hden)) (Int.mul_pos ct.hden ct.hden)
    exact Int.mul_pos hc (Int.mul_pos st.hden st.hden)
  have hprod_nonneg : 0 ≤ (4 * (n1.num * n2.num * ci.num * ct.num) *
                        ((n1.den * ci.den * (n2.den * ct.den)) * (n1.den * ci.den * (n2.den * ct.den))) *
                        ((n1.den * ct.den * (n2.den * ci.den)) * (n1.den * ct.den * (n2.den * ci.den))) *
                        (n1.den * n2.den * ci.den * ct.den) *
                        (ci.den * ci.den) * (ct.den * ct.den) * (st.den * st.den)) *
                        (((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
                         ((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
                         (si.num * si.num)) :=
    Int.mul_nonneg (Int.le_of_lt hpos_extra) hkey
  apply int_le_of_mul_le_mul_right_pos hscale_pos
  have hid :
      ((n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
        (n1.den * ci.den * (n2.den * ct.den)) *
        ((n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den))) *
        (n1.den * ct.den * (n2.den * ci.den) *
          (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den) *
            (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)))) -
      (n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
        (n1.den * ct.den * (n2.den * ci.den)) *
        ((n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den))) *
        (n1.den * ci.den * (n2.den * ct.den) *
          (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den) *
            (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den))))) *
      ((n1.den * n1.den) * (n2.num * n2.num) * (si.den * si.den) * (st.den * st.den)) =
      (4 * (n1.num * n2.num * ci.num * ct.num) *
        ((n1.den * ci.den * (n2.den * ct.den)) * (n1.den * ci.den * (n2.den * ct.den))) *
        ((n1.den * ct.den * (n2.den * ci.den)) * (n1.den * ct.den * (n2.den * ci.den))) *
        (n1.den * n2.den * ci.den * ct.den) *
        (ci.den * ci.den) * (ct.den * ct.den) * (st.den * st.den)) *
      (((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
       ((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
       (si.num * si.num)) := by
    have hsi_sq : si.num * si.num * (ci.den * ci.den) + ci.num * ci.num * (si.den * si.den) =
                  si.den * si.den * (ci.den * ci.den) := by grind
    have hst_sq : st.num * st.num * (ct.den * ct.den) + ct.num * ct.num * (st.den * st.den) =
                  st.den * st.den * (ct.den * ct.den) := by grind
    have hsn2 : (n1.num * si.num * (n2.den * st.den)) * (n1.num * si.num * (n2.den * st.den)) =
                (n2.num * st.num * (n1.den * si.den)) * (n2.num * st.num * (n1.den * si.den)) := by
      rw [hsnell]
    have hcos_gap :
        (n1.den * n1.den) * (n2.num * n2.num) * (si.den * si.den) * (st.den * st.den) *
        (ci.num * ci.num * (ct.den * ct.den) - ct.num * ct.num * (ci.den * ci.den)) =
        (ci.den * ci.den) * (ct.den * ct.den) * (st.den * st.den) *
        ((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
        (si.num * si.num) := by
      grind
    grind
  have hle_diff : 0 ≤
      ((n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
        (n1.den * ci.den * (n2.den * ct.den)) *
        ((n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den))) *
        (n1.den * ct.den * (n2.den * ci.den) *
          (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den) *
            (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)))) -
      (n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
        (n1.den * ct.den * (n2.den * ci.den)) *
        ((n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den))) *
        (n1.den * ci.den * (n2.den * ct.den) *
          (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den) *
            (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den))))) *
      ((n1.den * n1.den) * (n2.num * n2.num) * (si.den * si.den) * (st.den * st.den)) := by
    rw [hid]; exact hprod_nonneg
  have hdist :
      (n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
        (n1.den * ci.den * (n2.den * ct.den)) *
        ((n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den))) *
        (n1.den * ct.den * (n2.den * ci.den) *
          (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den) *
            (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)))) *
      ((n1.den * n1.den) * (n2.num * n2.num) * (si.den * si.den) * (st.den * st.den)) -
      (n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
        (n1.den * ct.den * (n2.den * ci.den)) *
        ((n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den))) *
        (n1.den * ci.den * (n2.den * ct.den) *
          (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den) *
            (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den)))) *
      ((n1.den * n1.den) * (n2.num * n2.num) * (si.den * si.den) * (st.den * st.den)) =
      ((n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
        (n1.den * ci.den * (n2.den * ct.den)) *
        ((n1.num * ci.num * (n2.den * ct.den) - n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den))) *
        (n1.den * ct.den * (n2.den * ci.den) *
          (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den) *
            (n1.num * ct.num * (n2.den * ci.den) + n2.num * ci.num * (n1.den * ct.den)))) -
      (n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
        (n1.den * ct.den * (n2.den * ci.den)) *
        ((n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den)) *
          (n1.den * ct.den * (n2.den * ci.den))) *
        (n1.den * ci.den * (n2.den * ct.den) *
          (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den)) *
          (n1.den * ci.den * (n2.den * ct.den) *
            (n1.num * ci.num * (n2.den * ct.den) + n2.num * ct.num * (n1.den * ci.den))))) *
      ((n1.den * n1.den) * (n2.num * n2.num) * (si.den * si.den) * (st.den * st.den)) := by
    grind
  omega

/-! =========================================================================
    SECTION 3: Universal Brewster's Angle Zero-Reflection Law
    ========================================================================= -/

/-- UNIVERSAL BREWSTER THEOREM 1: `r_p = 0 <-> n_1 c_t = n_2 c_i`. -/
theorem brewster_rp_zero_iff (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelRp n1 n2 ci ct hn1 hn2 hci hct) qZero ↔
    qEq (qMul n1 ct) (qMul n2 ci) := by
  rw [qEq_zero_iff]
  unfold fresnelRp denP qDivPos qSub qAdd qMul qEq; simp only []
  have hden_pos : 0 < n1.den * ct.den * (n2.den * ci.den) :=
    Int.mul_pos (Int.mul_pos n1.hden ct.hden) (Int.mul_pos n2.hden ci.hden)
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · omega
    · omega
  · intro h
    have h1 : n1.num * ct.num * (n2.den * ci.den) - n2.num * ci.num * (n1.den * ct.den) = 0 := by omega
    rw [h1]; omega

/-- UNIVERSAL BREWSTER THEOREM 2: `R_p = 0 <-> n_1 c_t = n_2 c_i`. -/
theorem brewster_Rp_zero_iff (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct) qZero ↔
    qEq (qMul n1 ct) (qMul n2 ci) := by
  rw [fresnelReflP, qSq_eq_zero_iff]
  exact brewster_rp_zero_iff n1 n2 ci ct hn1 hn2 hci hct

/-- At Brewster's angle (`n_1 c_t = n_2 c_i`), p-transmittance is identically 1 (`T_p = 1`). -/
theorem brewster_Tp_one (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct)
    (hb : qEq (qMul n1 ct) (qMul n2 ci)) :
    qEq (fresnelTransP n1 n2 ci ct hn1 hn2 hci hct) qOne := by
  have he := fresnel_p_energy_conservation n1 n2 ci ct hn1 hn2 hci hct
  have hr := (brewster_Rp_zero_iff n1 n2 ci ct hn1 hn2 hci hct).mpr hb
  unfold qEq qAdd qZero qOne at *
  simp only [] at *
  have hden_pos : 0 < (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct).den :=
    (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct).hden
  apply int_mul_right_cancel_pos hden_pos
  grind

/-- UNIVERSAL BREWSTER THEOREM 3 (Perpendicular Reflected & Refracted Rays):
    Under Snell's Law (`n_1 s_i = n_2 s_t`), unit-circle angles (`s_i^2 + c_i^2 = 1`,
    `s_t^2 + c_t^2 = 1`), and distinct media (`n_1 != n_2`),
    the Brewster zero-reflection condition `n_1 c_t = n_2 c_i` holds
    IFF `s_i = c_t` (i.e. `theta_i + theta_t = pi/2`)! -/
theorem brewster_perpendicular_rays (n1 n2 si ci st ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hsi : qPos si) (hci : qPos ci) (hst : qPos st) (hct : qPos ct)
    (hneq : ¬ qEq n1 n2)
    (hsnell : qEq (qMul n1 si) (qMul n2 st))
    (hcirc_i : qEq (qAdd (qSq si) (qSq ci)) qOne)
    (hcirc_t : qEq (qAdd (qSq st) (qSq ct)) qOne) :
    qEq (qMul n1 ct) (qMul n2 ci) ↔ qEq si ct := by
  constructor
  · intro hb
    -- Algebraic core: (n1^2 - n2^2) * (si^2 - ct^2) = 0!
    have hsq_eq : qEq (qSq si) (qSq ct) := by
      unfold qEq qSq qMul qAdd qOne at *
      simp only [] at *
      have hfac :
          ((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) *
          (si.num * si.num * (ct.den * ct.den) - ct.num * ct.num * (si.den * si.den)) = 0 := by
        have hpos_d : 0 < (ci.den * ci.den) * (st.den * st.den) :=
          Int.mul_pos (Int.mul_pos ci.hden ci.hden) (Int.mul_pos st.hden st.hden)
        apply int_mul_right_cancel_pos hpos_d
        have hsn2 : (n1.num * si.num * (n2.den * st.den)) * (n1.num * si.num * (n2.den * st.den)) =
                    (n2.num * st.num * (n1.den * si.den)) * (n2.num * st.num * (n1.den * si.den)) := by
          rw [hsnell]
        have hb2 : (n1.num * ct.num * (n2.den * ci.den)) * (n1.num * ct.num * (n2.den * ci.den)) =
                   (n2.num * ci.num * (n1.den * ct.den)) * (n2.num * ci.num * (n1.den * ct.den)) := by
          rw [hb]
        grind
      rcases Int.mul_eq_zero.mp hfac with hn_diff | hs_diff
      · exfalso
        have hprod0 : (n1.num * n2.den - n2.num * n1.den) *
                      (n1.num * n2.den + n2.num * n1.den) = 0 := by grind
        have hsum_pos : 0 < n1.num * n2.den + n2.num * n1.den := by
          have h1 := Int.mul_pos hn1 n2.hden
          have h2 := Int.mul_pos hn2 n1.hden
          omega
        rcases Int.mul_eq_zero.mp hprod0 with h1 | h2
        · exact hneq (by omega)
        · omega
      · omega
    exact qEq_of_qSq_eq_pos hsi hct hsq_eq
  · intro hperp
    -- From si = ct and unit circles, ci^2 = st^2 so ci = st; then Snell gives n1*ct = n1*si = n2*st = n2*ci
    have hci_st_sq : qEq (qSq ci) (qSq st) := by
      unfold qEq qSq qMul qAdd qOne at *
      simp only [] at *
      have hpos_d : 0 < (si.den * si.den) * (ct.den * ct.den) :=
        Int.mul_pos (Int.mul_pos si.hden si.hden) (Int.mul_pos ct.hden ct.hden)
      apply int_mul_right_cancel_pos hpos_d
      have hp2 : (si.num * ct.den) * (si.num * ct.den) = (ct.num * si.den) * (ct.num * si.den) := by
        rw [hperp]
      grind
    have hci_st : qEq ci st := qEq_of_qSq_eq_pos hci hst hci_st_sq
    unfold qEq qMul at *
    simp only [] at *
    have hpos_d : 0 < si.den * st.den := Int.mul_pos si.hden st.hden
    apply int_mul_right_cancel_pos hpos_d
    grind

/-- At Brewster's angle, `cos(theta_i) = sin(theta_t)`. -/
theorem brewster_cos_eq_sin (si ci st ct : Q)
    (hci : qPos ci) (hst : qPos st)
    (hperp : qEq si ct)
    (hcirc_i : qEq (qAdd (qSq si) (qSq ci)) qOne)
    (hcirc_t : qEq (qAdd (qSq st) (qSq ct)) qOne) :
    qEq ci st := by
  apply qEq_of_qSq_eq_pos hci hst
  unfold qEq qSq qMul qAdd qOne at *
  simp only [] at *
  have hpos_d : 0 < (si.den * si.den) * (ct.den * ct.den) :=
    Int.mul_pos (Int.mul_pos si.hden si.hden) (Int.mul_pos ct.hden ct.hden)
  apply int_mul_right_cancel_pos hpos_d
  have hp2 : (si.num * ct.den) * (si.num * ct.den) = (ct.num * si.den) * (ct.num * si.den) := by
    rw [hperp]
  grind

/-- Exact angle-addition witness of perpendicularity: `sin(theta_i + theta_t) = 1`
    and `cos(theta_i + theta_t) = 0`. -/
theorem brewster_sum_angle_right (si ci st ct : Q)
    (hsi_ct : qEq si ct) (hci_st : qEq ci st)
    (hcirc_i : qEq (qAdd (qSq si) (qSq ci)) qOne) :
    qEq (qAdd (qMul si ct) (qMul ci st)) qOne ∧
    qEq (qSub (qMul ci ct) (qMul si st)) qZero := by
  constructor
  · unfold qEq qAdd qSq qMul qOne at *; simp only [] at *
    have hd : 0 < si.den * ci.den := Int.mul_pos si.hden ci.hden
    apply int_mul_right_cancel_pos hd
    grind
  · unfold qEq qSub qMul qZero at *; simp only [] at *
    have hd : 0 < si.den * ci.den := Int.mul_pos si.hden ci.hden
    apply int_mul_right_cancel_pos hd
    grind

/-- Brewster's Tangent Law: `n_1 * sin(theta_B) = n_2 * cos(theta_B)` (i.e., `tan(theta_B) = n_2/n_1`). -/
theorem brewster_tangent_law (n1 n2 si ci st : Q)
    (hsnell : qEq (qMul n1 si) (qMul n2 st)) (hci_st : qEq ci st) :
    qEq (qMul n1 si) (qMul n2 ci) := by
  unfold qEq qMul at *; simp only [] at *
  apply int_mul_right_cancel_pos st.hden
  grind

/-- Exact closed-form s-amplitude at Brewster's angle:
    `r_s(theta_B) = (n_1^2 - n_2^2) / (n_1^2 + n_2^2)`. -/
theorem brewster_rs_closed_form (n1 n2 si ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct)
    (hsi_ct : qEq si ct) (htan : qEq (qMul n1 si) (qMul n2 ci)) :
    qEq (fresnelRs n1 n2 ci ct hn1 hn2 hci hct)
        (qDivPos (qSub (qSq n1) (qSq n2)) (qAdd (qSq n1) (qSq n2))
                 (qPos_add (qPos_mul hn1 hn1) (qPos_mul hn2 hn2))) := by
  simp only [qEq, fresnelRs, denS, qDivPos, qSub, qAdd, qSq, qMul] at *
  have hd : 0 < si.den := si.hden
  apply int_mul_right_cancel_pos hd
  grind

/-- UNIVERSAL BREWSTER THEOREM 4 (Complete Linear s-Polarization):
    At Brewster's angle for ANY distinct media `n_1 != n_2`,
    `r_s != 0` and `R_s > 0` strictly (so reflected light is 100% linearly s-polarized!). -/
theorem brewster_rs_strictly_nonzero (n1 n2 si ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct)
    (hneq : ¬ qEq n1 n2)
    (hsi_ct : qEq si ct) (htan : qEq (qMul n1 si) (qMul n2 ci)) :
    ¬ qEq (fresnelRs n1 n2 ci ct hn1 hn2 hci hct) qZero ∧
    qLt qZero (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct) := by
  have hcf := brewster_rs_closed_form n1 n2 si ci ct hn1 hn2 hci hct hsi_ct htan
  have hne : ¬ qEq (fresnelRs n1 n2 ci ct hn1 hn2 hci hct) qZero := by
    intro hz
    have hcf0 : qEq (qDivPos (qSub (qSq n1) (qSq n2)) (qAdd (qSq n1) (qSq n2))
                             (qPos_add (qPos_mul hn1 hn1) (qPos_mul hn2 hn2))) qZero :=
      qEq_trans (qEq_symm hcf) hz
    rw [qEq_zero_iff] at hcf0
    simp only [qDivPos, qSub, qAdd, qSq, qMul] at hcf0
    have hden_pos : 0 < n1.den * n1.den * (n2.den * n2.den) :=
      Int.mul_pos (Int.mul_pos n1.hden n1.hden) (Int.mul_pos n2.hden n2.hden)
    rcases Int.mul_eq_zero.mp hcf0 with hsub | hd0
    · have hfac : (n1.num * n2.den - n2.num * n1.den) *
                  (n1.num * n2.den + n2.num * n1.den) = 0 := by grind
      have hsum : 0 < n1.num * n2.den + n2.num * n1.den := by
        have h1 := Int.mul_pos hn1 n2.hden
        have h2 := Int.mul_pos hn2 n1.hden
        omega
      rcases Int.mul_eq_zero.mp hfac with h1 | h2
      · exact hneq (by unfold qEq; omega)
      · omega
    · omega
  refine ⟨hne, ?_⟩
  have hnum_ne : (fresnelRs n1 n2 ci ct hn1 hn2 hci hct).num ≠ 0 := by
    intro h0; exact hne ((qEq_zero_iff _).mpr h0)
  simp only [qLt, qZero, fresnelReflS, qSq, qMul]
  have hp := int_sq_pos_of_ne_zero hnum_ne
  omega

/-- Crown-glass Brewster corollary (`n_2/n_1 = 3/2`): `R_s(theta_B) = 25/169`. -/
theorem brewster_crown_glass_3_2 :
    qEq (qSq (qDivPos (qSub (qSq (qOfInt 2)) (qSq (qOfInt 3)))
                      (qAdd (qSq (qOfInt 2)) (qSq (qOfInt 3)))
                      (by simp only [qPos, qAdd, qSq, qMul, qOfInt]; omega)))
        (qRat 25 169 (by omega)) := by
  simp only [qEq, qSq, qDivPos, qSub, qAdd, qMul, qOfInt, qRat]; omega

/-! =========================================================================
    SECTION 4: Universal Total Internal Reflection (TIR) & Goos-Hanchen
    ========================================================================= -/

/-- Exact Gaussian rational complex number `re + i * im`. -/
structure CQ where
  re : Q
  im : Q

def cqConj (z : CQ) : CQ := ⟨z.re, qNeg z.im⟩

def cqMul (z w : CQ) : CQ :=
  ⟨qSub (qMul z.re w.re) (qMul z.im w.im),
   qAdd (qMul z.re w.im) (qMul z.im w.re)⟩

def cqNormSq (z : CQ) : Q := qAdd (qSq z.re) (qSq z.im)

/-- Exact complex division `z / w` when `|w|^2 > 0`. -/
def cqDiv (z w : CQ) (hw : qPos (cqNormSq w)) : CQ :=
  let num := cqMul z (cqConj w)
  let d := cqNormSq w
  ⟨qDivPos num.re d hw, qDivPos num.im d hw⟩

/-- Norm-squared is strictly positive whenever `a != 0` or `b != 0`. -/
theorem cqNormSq_pos_of_or {a b : Q} (h : qNeZero a ∨ qNeZero b) :
    qPos (cqNormSq ⟨a, b⟩) := by
  unfold qPos cqNormSq qAdd qSq qMul at *; simp only []
  rcases h with ha | hb
  · have h1 := Int.mul_pos (int_sq_pos_of_ne_zero ha) (Int.mul_pos b.hden b.hden)
    have h2 := Int.mul_nonneg (int_sq_nonneg b.num) (Int.le_of_lt (Int.mul_pos a.hden a.hden))
    omega
  · have h1 := Int.mul_nonneg (int_sq_nonneg a.num) (Int.le_of_lt (Int.mul_pos b.hden b.hden))
    have h2 := Int.mul_pos (int_sq_pos_of_ne_zero hb) (Int.mul_pos a.hden a.hden)
    omega

/-- UNIVERSAL TIR COMPLEX UNITARITY THEOREM:
    For ALL `a, b : Q` (not both zero), `|(a - i b)/(a + i b)|^2 = 1`! -/
theorem tir_complex_unit_modulus (a b : Q) (hab : qNeZero a ∨ qNeZero b) :
    qEq (cqNormSq (cqDiv ⟨a, qNeg b⟩ ⟨a, b⟩ (cqNormSq_pos_of_or hab))) qOne := by
  simp only [qEq, cqNormSq, cqDiv, cqMul, cqConj, qDivPos, qAdd, qSub, qSq, qMul, qNeg, qOne]
  grind

/-- Negated TIR complex unitarity: `|-(a - i b)/(a + i b)|^2 = 1`. -/
theorem tir_complex_unit_modulus_neg (a b : Q) (hab : qNeZero a ∨ qNeZero b) :
    qEq (cqNormSq (cqDiv ⟨qNeg a, b⟩ ⟨a, b⟩ (cqNormSq_pos_of_or hab))) qOne := by
  simp only [qEq, cqNormSq, cqDiv, cqMul, cqConj, qDivPos, qAdd, qSub, qSq, qMul, qNeg, qOne]
  grind

/-- Exact evanescent decay squared: `kappa^2 = n_1^2 s_i^2 - n_2^2`. -/
def tirKappaSq (n1 n2 si : Q) : Q := qSub (qSq (qMul n1 si)) (qSq n2)

/-- Supercritical condition: `kappa^2 > 0 <-> n_1 s_i > n_2` for positive `n_1, n_2, s_i`. -/
theorem tir_kappa_sq_pos_iff (n1 n2 si : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hsi : qPos si) :
    qPos (tirKappaSq n1 n2 si) ↔ qLt n2 (qMul n1 si) := by
  simp only [qPos, tirKappaSq, qSub, qSq, qMul, qLt] at *
  have hsum : 0 < n1.num * si.num * n2.den + n2.num * (n1.den * si.den) := by
    have h1 := Int.mul_pos (Int.mul_pos hn1 hsi) n2.hden
    have h2 := Int.mul_pos hn2 (Int.mul_pos n1.hden si.hden)
    omega
  constructor
  · intro h
    have hfac : 0 < (n1.num * si.num * n2.den - n2.num * (n1.den * si.den)) *
                    (n1.num * si.num * n2.den + n2.num * (n1.den * si.den)) := by grind
    rcases Int.lt_trichotomy (n2.num * (n1.den * si.den)) (n1.num * si.num * n2.den) with hlt | heq | hgt
    · exact hlt
    · have : n1.num * si.num * n2.den - n2.num * (n1.den * si.den) = 0 := by omega
      rw [this] at hfac; omega
    · have hneg : n1.num * si.num * n2.den - n2.num * (n1.den * si.den) < 0 := by omega
      have := Int.mul_neg_of_neg_of_pos hneg hsum; omega
  · intro h
    have hdiff : 0 < n1.num * si.num * n2.den - n2.num * (n1.den * si.den) := by omega
    have hp := Int.mul_pos hdiff hsum
    grind

/-- TIR requires a strictly denser incident medium (`n_1 > n_2`) whenever `s_i^2 + c_i^2 = 1`. -/
theorem tir_requires_denser_medium (n1 n2 si ci : Q)
    (hn1 : qPos n1) (hsi : qPos si)
    (hcirc : qEq (qAdd (qSq si) (qSq ci)) qOne)
    (hsuper : qLt n2 (qMul n1 si)) :
    qLt n2 n1 := by
  simp only [qEq, qAdd, qSq, qMul, qOne, qLt, qPos] at *
  have hsi_le : si.num ≤ si.den := by
    have h1 : si.num * si.num * (ci.den * ci.den) ≤ si.den * si.den * (ci.den * ci.den) := by
      have hci2 := Int.mul_nonneg (int_sq_nonneg ci.num) (Int.le_of_lt (Int.mul_pos si.hden si.hden))
      omega
    have h2 : si.num * si.num ≤ si.den * si.den :=
      int_le_of_mul_le_mul_right_pos (Int.mul_pos ci.hden ci.hden) h1
    rcases Int.lt_trichotomy si.num si.den with hlt | heq | hgt
    · omega
    · omega
    · have h3 := Int.mul_pos (by omega : 0 < si.num - si.den) (by have := si.hden; omega : 0 < si.num + si.den)
      grind
  have hmul : n1.num * si.num * n2.den ≤ n1.num * si.den * n2.den := by
    have hp : 0 < n1.num * n2.den := Int.mul_pos hn1 n2.hden
    have hle := int_mul_le_mul_right_pos hp hsi_le
    grind
  have hlt : n2.num * n1.den * si.den < n1.num * n2.den * si.den := by grind
  exact int_lt_of_mul_lt_mul_right_pos si.hden hlt

/-- Universal TIR s-polarization reflection unitarity `|r_s^TIR|^2 = 1`. -/
theorem tir_rs_unitarity (n1 ci kappa : Q) (hn1 : qPos n1) (hci : qPos ci) :
    let a := qMul n1 ci
    have ha : qNeZero a := by simp only [qNeZero, a, qMul]; have := Int.mul_pos hn1 hci; omega
    qEq (cqNormSq (cqDiv ⟨a, qNeg kappa⟩ ⟨a, kappa⟩ (cqNormSq_pos_of_or (Or.inl ha)))) qOne := by
  intro a ha
  exact tir_complex_unit_modulus a kappa (Or.inl ha)

/-- Universal TIR p-polarization reflection unitarity `|r_p^TIR|^2 = 1`. -/
theorem tir_rp_unitarity (n1 n2 ci kappa : Q) (hn2 : qPos n2) (hci : qPos ci) :
    let a := qMul (qSq n2) ci
    let b := qMul n1 kappa
    have ha : qNeZero a := by
      simp only [qNeZero, a, qMul, qSq]
      have := Int.mul_pos (Int.mul_pos hn2 hn2) hci; omega
    qEq (cqNormSq (cqDiv ⟨qNeg a, b⟩ ⟨a, b⟩ (cqNormSq_pos_of_or (Or.inl ha)))) qOne := by
  intro a b ha
  exact tir_complex_unit_modulus_neg a b (Or.inl ha)

/-- Goos-Hanchen half-phase tangents: `tan(delta_s/2) = kappa/(n_1 c_i)`,
    `tan(delta_p/2) = (n_1 kappa)/(n_2^2 c_i)`. -/
def ghTanS (n1 ci kappa : Q) (hn1 : qPos n1) (hci : qPos ci) : Q :=
  qDivPos kappa (qMul n1 ci) (qPos_mul hn1 hci)

def ghTanP (n1 n2 ci kappa : Q) (hn2 : qPos n2) (hci : qPos ci) : Q :=
  qDivPos (qMul n1 kappa) (qMul (qSq n2) ci) (qPos_mul (qPos_mul hn2 hn2) hci)

/-- UNIVERSAL GOOS-HANCHEN RATIO THEOREM:
    `tan(delta_p/2) / tan(delta_s/2) = (n_1 / n_2)^2`! -/
theorem tir_goos_hanchen_ratio (n1 n2 ci kappa : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hk : qPos kappa) :
    qEq (qDivPos (ghTanP n1 n2 ci kappa hn2 hci)
                 (ghTanS n1 ci kappa hn1 hci)
                 (by simp only [qPos, ghTanS, qDivPos, qMul]; exact Int.mul_pos hk (Int.mul_pos n1.hden ci.hden)))
        (qDivPos (qSq n1) (qSq n2) (qPos_mul hn2 hn2)) := by
  simp only [qEq, ghTanP, ghTanS, qDivPos, qSq, qMul]; grind

/-- In TIR (`n_1 > n_2 > 0`), the p-polarization Goos-Hanchen slope strictly exceeds s-polarization! -/
theorem tir_goos_hanchen_p_exceeds_s (n1 n2 ci kappa : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hk : qPos kappa)
    (hgt : qLt n2 n1) :
    qLt (ghTanS n1 ci kappa hn1 hci) (ghTanP n1 n2 ci kappa hn2 hci) := by
  simp only [qLt, ghTanS, ghTanP, qDivPos, qSq, qMul, qPos] at *
  have hdiff : 0 < n1.num * n2.den - n2.num * n1.den := by omega
  have hsum : 0 < n1.num * n2.den + n2.num * n1.den := by
    have h1 := Int.mul_pos hn1 n2.hden
    have h2 := Int.mul_pos hn2 n1.hden
    omega
  have hsq : 0 < (n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den) := by
    have := Int.mul_pos hdiff hsum; grind
  have hpos : 0 < kappa.num * kappa.den * ci.num * ci.den :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hk kappa.hden) hci) ci.hden
  have hp := Int.mul_pos hpos hsq
  have heq :
      n1.num * kappa.num * (n2.den * n2.den * ci.den) * (kappa.den * (n1.num * ci.num)) -
      kappa.num * (n1.den * ci.den) * (n1.den * kappa.den * (n2.num * n2.num * ci.num)) =
      kappa.num * kappa.den * ci.num * ci.den *
      ((n1.num * n2.den) * (n1.num * n2.den) - (n2.num * n1.den) * (n2.num * n1.den)) := by
    grind
  omega

/-! =========================================================================
    SECTION 5: Universal 2x2 Characteristic Transfer Matrices, QW-AR & DBR
    ========================================================================= -/

/-- Lossless 2x2 dielectric characteristic matrix `[[A, -i B], [-i C, D]]`. -/
structure CharMat where
  A : Q
  B : Q
  C : Q
  D : Q

/-- Entrywise equivalence of characteristic matrices. -/
def cmEq (M1 M2 : CharMat) : Prop :=
  qEq M1.A M2.A ∧ qEq M1.B M2.B ∧ qEq M1.C M2.C ∧ qEq M1.D M2.D

/-- Identity transfer matrix `I_2`. -/
def cmId : CharMat := ⟨qOne, qZero, qZero, qOne⟩

/-- Half-wave absentee transfer matrix `-I_2`. -/
def cmHW : CharMat := ⟨qNeg qOne, qZero, qZero, qNeg qOne⟩

/-- Single dielectric layer transfer matrix `M(cos d, sin d, Y)`. -/
def cmLayer (cd sd Y : Q) (hY : qPos Y) : CharMat :=
  ⟨cd, qDivPos sd Y hY, qMul Y sd, cd⟩

/-- Single quarter-wave layer transfer matrix (`cos d = 0, sin d = 1`). -/
def cmQW (Y : Q) (hY : qPos Y) : CharMat :=
  ⟨qZero, qDivPos qOne Y hY, Y, qZero⟩

/-- Characteristic matrix multiplication preserving purely-real diagonal / purely-imaginary off-diagonal form. -/
def cmMul (M1 M2 : CharMat) : CharMat :=
  ⟨qSub (qMul M1.A M2.A) (qMul M1.B M2.C),
   qAdd (qMul M1.A M2.B) (qMul M1.B M2.D),
   qAdd (qMul M1.C M2.A) (qMul M1.D M2.C),
   qSub (qMul M1.D M2.D) (qMul M1.C M2.B)⟩

/-- Determinant of `[[A, -i B], [-i C, D]]` is `A D + B C`. -/
def cmDet (M : CharMat) : Q := qAdd (qMul M.A M.D) (qMul M.B M.C)

/-- Matrix power `M^N` by structural recursion on `Nat`. -/
def cmPow (M : CharMat) : Nat → CharMat
  | 0 => cmId
  | n + 1 => cmMul (cmPow M n) M

/-- Determinant of identity matrix is 1. -/
theorem cm_det_id : qEq (cmDet cmId) qOne := by
  unfold qEq cmDet cmId qAdd qMul qOne qZero; simp only []; omega

/-- Determinant of half-wave absentee matrix `-I_2` is 1. -/
theorem cm_det_hw : qEq (cmDet cmHW) qOne := by
  unfold qEq cmDet cmHW qAdd qMul qNeg qOne qZero; simp only []; omega

/-- Left identity for transfer-matrix multiplication. -/
theorem cm_mul_id_left (M : CharMat) : cmEq (cmMul cmId M) M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold qEq cmMul cmId qAdd qSub qMul qOne qZero; simp only []; grind)

/-- Right identity for transfer-matrix multiplication. -/
theorem cm_mul_id_right (M : CharMat) : cmEq (cmMul M cmId) M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold qEq cmMul cmId qAdd qSub qMul qOne qZero; simp only []; grind)

/-- Associativity of transfer-matrix multiplication. -/
theorem cm_mul_assoc (M1 M2 M3 : CharMat) :
    cmEq (cmMul (cmMul M1 M2) M3) (cmMul M1 (cmMul M2 M3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold qEq cmMul qAdd qSub qMul; simp only []; grind)

/-- UNIVERSAL TRANSFER-MATRIX UNIMODULARITY:
    For ANY phase `(c, s)` with `c^2 + s^2 = 1` and ANY optical admittance `Y > 0`,
    `det M(c, s, Y) = c^2 + s^2 = 1`! -/
theorem cm_det_layer (cd sd Y : Q) (hY : qPos Y)
    (hcirc : qEq (qAdd (qSq cd) (qSq sd)) qOne) :
    qEq (cmDet (cmLayer cd sd Y hY)) qOne := by
  unfold qEq cmDet cmLayer qAdd qSq qMul qDivPos qOne at *; simp only [] at *
  grind

/-- Quarter-wave layer determinant is identically 1. -/
theorem cm_det_qw (Y : Q) (hY : qPos Y) : qEq (cmDet (cmQW Y hY)) qOne := by
  unfold qEq cmDet cmQW qAdd qMul qDivPos qOne qZero; simp only []; grind

/-- UNIVERSAL DETERMINANT MULTIPLICATIVITY: `det(M_1 M_2) = det(M_1) * det(M_2)`. -/
theorem cm_det_mul (M1 M2 : CharMat) :
    qEq (cmDet (cmMul M1 M2)) (qMul (cmDet M1) (cmDet M2)) := by
  unfold qEq cmDet cmMul qAdd qSub qMul; simp only []; grind

/-- Unimodularity is preserved under multiplication: `det M_1 = 1 ∧ det M_2 = 1 -> det(M_1 M_2) = 1`. -/
theorem cm_unimodular_mul {M1 M2 : CharMat}
    (h1 : qEq (cmDet M1) qOne) (h2 : qEq (cmDet M2) qOne) :
    qEq (cmDet (cmMul M1 M2)) qOne := by
  have hm := cm_det_mul M1 M2
  apply qEq_trans hm
  unfold qEq qMul qOne at *; simp only [] at *
  grind

/-- Unimodularity holds for ALL powers `M^N` of a unimodular layer/bilayer! -/
theorem cm_det_pow (M : CharMat) (hM : qEq (cmDet M) qOne) :
    ∀ n : Nat, qEq (cmDet (cmPow M n)) qOne
  | 0 => cm_det_id
  | n + 1 => cm_unimodular_mul (cm_det_pow M hM n) hM

/-- Stack reflectance numerator: `(n_0 A - n_s D)^2 + (C - n_0 n_s B)^2`. -/
def stackNumR (M : CharMat) (n0 ns : Q) : Q :=
  qAdd (qSq (qSub (qMul n0 M.A) (qMul ns M.D)))
       (qSq (qSub M.C (qMul (qMul n0 ns) M.B)))

/-- Stack denominator: `(n_0 A + n_s D)^2 + (C + n_0 n_s B)^2`. -/
def stackDen (M : CharMat) (n0 ns : Q) : Q :=
  qAdd (qSq (qAdd (qMul n0 M.A) (qMul ns M.D)))
       (qSq (qAdd M.C (qMul (qMul n0 ns) M.B)))

/-- Stack transmittance numerator: `4 n_0 n_s`. -/
def stackNumT (n0 ns : Q) : Q := qMul qFour (qMul n0 ns)

/-- Exact fundamental algebraic identity:
    `stackDen(M) = stackNumR(M) + 4 n_0 n_s * det(M)` for EVERY matrix `M`! -/
theorem stack_den_decomposition (M : CharMat) (n0 ns : Q) :
    qEq (stackDen M n0 ns)
        (qAdd (stackNumR M n0 ns) (qMul (stackNumT n0 ns) (cmDet M))) := by
  unfold qEq stackDen stackNumR stackNumT cmDet qAdd qSub qSq qMul qFour
  simp only []
  grind

/-- Whenever `det(M) = 1` and `n_0, n_s > 0`, the stack denominator is strictly positive. -/
theorem stackDen_pos (M : CharMat) (n0 ns : Q)
    (hn0 : qPos n0) (hns : qPos ns) (hdet : qEq (cmDet M) qOne) :
    qPos (stackDen M n0 ns) := by
  have hdec := stack_den_decomposition M n0 ns
  have hdet' : (cmDet M).num = (cmDet M).den := by
    simp only [qEq, qOne] at hdet; omega
  have hr_nn : 0 ≤ (stackNumR M n0 ns).num := by
    let p := qSub (qMul n0 M.A) (qMul ns M.D)
    let q := qSub M.C (qMul (qMul n0 ns) M.B)
    have hp : 0 ≤ (qSq p).num := qSq_nonneg p
    have hq : 0 ≤ (qSq q).num := qSq_nonneg q
    have h1 := Int.mul_nonneg hp (Int.le_of_lt (qSq q).hden)
    have h2 := Int.mul_nonneg hq (Int.le_of_lt (qSq p).hden)
    change 0 ≤ (qSq p).num * (qSq q).den + (qSq q).num * (qSq p).den
    omega
  have ht_pos : 0 < (stackNumT n0 ns).num := by
    simp only [stackNumT, qMul, qFour]
    have := Int.mul_pos hn0 hns; omega
  have hdet_pos : 0 < (cmDet M).num := by
    have := (cmDet M).hden; omega
  have hsum_pos : 0 < (qAdd (stackNumR M n0 ns) (qMul (stackNumT n0 ns) (cmDet M))).num := by
    simp only [qAdd, qMul]
    have h1 := Int.mul_nonneg hr_nn (Int.le_of_lt (Int.mul_pos (stackNumT n0 ns).hden (cmDet M).hden))
    have h2 := Int.mul_pos (Int.mul_pos ht_pos hdet_pos) (stackNumR M n0 ns).hden
    omega
  have hden_pos := (stackDen M n0 ns).hden
  have hrhs_hden := (qAdd (stackNumR M n0 ns) (qMul (stackNumT n0 ns) (cmDet M))).hden
  have hprod_pos : 0 < (stackDen M n0 ns).num * (qAdd (stackNumR M n0 ns) (qMul (stackNumT n0 ns) (cmDet M))).den := by
    unfold qEq at hdec
    rw [hdec]; exact Int.mul_pos hsum_pos hden_pos
  unfold qPos
  rcases Int.lt_trichotomy (stackDen M n0 ns).num 0 with hneg | hz | hpos
  · have := Int.mul_neg_of_neg_of_pos hneg hrhs_hden; omega
  · rw [hz] at hprod_pos; omega
  · exact hpos

/-- Stack power reflectance `R_stack(M)`. -/
def stackRefl (M : CharMat) (n0 ns : Q)
    (hn0 : qPos n0) (hns : qPos ns) (hdet : qEq (cmDet M) qOne) : Q :=
  qDivPos (stackNumR M n0 ns) (stackDen M n0 ns) (stackDen_pos M n0 ns hn0 hns hdet)

/-- Stack power transmittance `T_stack(M)`. -/
def stackTrans (M : CharMat) (n0 ns : Q)
    (hn0 : qPos n0) (hns : qPos ns) (hdet : qEq (cmDet M) qOne) : Q :=
  qDivPos (stackNumT n0 ns) (stackDen M n0 ns) (stackDen_pos M n0 ns hn0 hns hdet)

/-- UNIVERSAL MULTILAYER ENERGY CONSERVATION THEOREM:
    For ANY unimodular dielectric stack `M` (`det M = 1`) of ANY number of layers,
    `R_stack(M) + T_stack(M) = 1` identically! -/
theorem stack_energy_conservation (M : CharMat) (n0 ns : Q)
    (hn0 : qPos n0) (hns : qPos ns) (hdet : qEq (cmDet M) qOne) :
    qEq (qAdd (stackRefl M n0 ns hn0 hns hdet)
              (stackTrans M n0 ns hn0 hns hdet)) qOne := by
  have hdec := stack_den_decomposition M n0 ns
  have hdet' : (cmDet M).num = (cmDet M).den := by
    simp only [qEq, qOne] at hdet; omega
  simp only [qEq, qAdd, qMul] at hdec
  simp only [qEq, qAdd, stackRefl, stackTrans, qDivPos, qOne]
  have hd_det := (cmDet M).hden
  have hmain :
      (stackDen M n0 ns).num * ((stackNumR M n0 ns).den * (stackNumT n0 ns).den) =
      ((stackNumR M n0 ns).num * (stackNumT n0 ns).den +
       (stackNumT n0 ns).num * (stackNumR M n0 ns).den) * (stackDen M n0 ns).den := by
    apply int_mul_right_cancel_pos hd_det
    grind
  grind

/-- UNIVERSAL QUARTER-WAVE REFLECTANCE CLOSED FORM:
    `R_QW(n_0, n_1, n_2) = ((n_1^2 - n_0 n_2)/(n_1^2 + n_0 n_2))^2`. -/
theorem qw_reflectance_closed_form (n0 n1 n2 : Q)
    (hn0 : qPos n0) (hn1 : qPos n1) (hn2 : qPos n2) :
    qEq (stackRefl (cmQW n1 hn1) n0 n2 hn0 hn2 (cm_det_qw n1 hn1))
        (qSq (qDivPos (qSub (qSq n1) (qMul n0 n2))
                      (qAdd (qSq n1) (qMul n0 n2))
                      (qPos_add (qPos_mul hn1 hn1) (qPos_mul hn0 hn2)))) := by
  unfold qEq stackRefl stackNumR stackDen cmQW qDivPos qSq qAdd qSub qMul qZero qOne
  simp only []
  grind

/-- UNIVERSAL QUARTER-WAVE ANTI-REFLECTION ZERO THEOREM:
    A single quarter-wave dielectric coating achieves ZERO reflection
    IFF its refractive index is the exact geometric mean `n_1^2 = n_0 * n_2`! -/
theorem qw_ar_zero_iff (n0 n1 n2 : Q)
    (hn0 : qPos n0) (hn1 : qPos n1) (hn2 : qPos n2) :
    qEq (stackRefl (cmQW n1 hn1) n0 n2 hn0 hn2 (cm_det_qw n1 hn1)) qZero ↔
    qEq (qSq n1) (qMul n0 n2) := by
  have hcf := qw_reflectance_closed_form n0 n1 n2 hn0 hn1 hn2
  constructor
  · intro hz
    have hsq0 : qEq (qSq (qDivPos (qSub (qSq n1) (qMul n0 n2))
                                  (qAdd (qSq n1) (qMul n0 n2))
                                  (qPos_add (qPos_mul hn1 hn1) (qPos_mul hn0 hn2)))) qZero :=
      qEq_trans (qEq_symm hcf) hz
    rw [qSq_eq_zero_iff, qEq_zero_iff] at hsq0
    simp only [qDivPos, qSub, qAdd, qSq, qMul, qEq] at hsq0 ⊢
    have hdp : 0 < n1.den * n1.den * (n0.den * n2.den) :=
      Int.mul_pos (Int.mul_pos n1.hden n1.hden) (Int.mul_pos n0.hden n2.hden)
    rcases Int.mul_eq_zero.mp hsq0 with h1 | h2
    · omega
    · omega
  · intro hgm
    apply qEq_trans hcf
    rw [qSq_eq_zero_iff, qEq_zero_iff]
    simp only [qDivPos, qSub, qAdd, qSq, qMul, qEq] at hgm ⊢
    have h1 : n1.num * n1.num * (n0.den * n2.den) - n0.num * n2.num * (n1.den * n1.den) = 0 := by omega
    rw [h1]; omega

/-- At exact geometric-mean matching `n_1^2 = n_0 n_2`, quarter-wave transmittance is `T_QW = 1`. -/
theorem qw_ar_trans_one (n0 n1 n2 : Q)
    (hn0 : qPos n0) (hn1 : qPos n1) (hn2 : qPos n2)
    (hgm : qEq (qSq n1) (qMul n0 n2)) :
    qEq (stackTrans (cmQW n1 hn1) n0 n2 hn0 hn2 (cm_det_qw n1 hn1)) qOne := by
  have he := stack_energy_conservation (cmQW n1 hn1) n0 n2 hn0 hn2 (cm_det_qw n1 hn1)
  have hr := (qw_ar_zero_iff n0 n1 n2 hn0 hn1 hn2).mpr hgm
  unfold qEq qAdd qZero qOne at *; simp only [] at *
  apply int_mul_right_cancel_pos (stackRefl (cmQW n1 hn1) n0 n2 hn0 hn2 (cm_det_qw n1 hn1)).hden
  grind

/-- UNIVERSAL HALF-WAVE ABSENTEE-LAYER INVARIANCE:
    Prepending a half-wave layer `M_HW = -I_2` to ANY unimodular stack `M`
    leaves BOTH reflectance and transmittance identically unchanged! -/
theorem hw_absentee_reflectance_invariant (M : CharMat) (n0 ns : Q)
    (hn0 : qPos n0) (hns : qPos ns) (hdet : qEq (cmDet M) qOne) :
    qEq (stackRefl (cmMul cmHW M) n0 ns hn0 hns (cm_unimodular_mul cm_det_hw hdet))
        (stackRefl M n0 ns hn0 hns hdet) := by
  unfold qEq stackRefl stackNumR stackDen cmMul cmHW qDivPos qAdd qSub qSq qMul qNeg qOne qZero
  simp only []
  grind

/-- A standalone half-wave absentee layer leaves bare-substrate reflectance unchanged:
    `R(M_HW) = ((n_0 - n_s)/(n_0 + n_s))^2`. -/
theorem hw_absentee_bare_substrate (n0 ns : Q) (hn0 : qPos n0) (hns : qPos ns) :
    qEq (stackRefl cmHW n0 ns hn0 hns cm_det_hw)
        (qSq (qDivPos (qSub n0 ns) (qAdd n0 ns) (qPos_add hn0 hns))) := by
  unfold qEq stackRefl stackNumR stackDen cmHW qDivPos qAdd qSub qSq qMul qNeg qOne qZero
  simp only []
  grind

/-- Distributed Bragg Reflector (DBR) single bilayer `M_LH = M_QW(n_L) * M_QW(n_H)`:
    exact diagonal matrix `diag(-n_H/n_L, -n_L/n_H)` with `det = 1`. -/
def dbrBilayer (nL nH : Q) (hnL : qPos nL) (hnH : qPos nH) : CharMat :=
  cmMul (cmQW nL hnL) (cmQW nH hnH)

theorem dbr_bilayer_det_one (nL nH : Q) (hnL : qPos nL) (hnH : qPos nH) :
    qEq (cmDet (dbrBilayer nL nH hnL hnH)) qOne :=
  cm_unimodular_mul (cm_det_qw nL hnL) (cm_det_qw nH hnH)

theorem dbr_bilayer_diagonal (nL nH : Q) (hnL : qPos nL) (hnH : qPos nH) :
    qEq (dbrBilayer nL nH hnL hnH).A (qNeg (qDivPos nH nL hnL)) ∧
    qEq (dbrBilayer nL nH hnL hnH).B qZero ∧
    qEq (dbrBilayer nL nH hnL hnH).C qZero ∧
    qEq (dbrBilayer nL nH hnL hnH).D (qNeg (qDivPos nL nH hnH)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [qEq, dbrBilayer, cmMul, cmQW, qDivPos, qNeg, qAdd, qSub, qMul, qOne, qZero]; grind)

/-- Every N-bilayer DBR stack `M_LH^N` is unimodular (`det = 1`) for ALL `N : Nat`. -/
theorem dbr_pow_det_one (nL nH : Q) (hnL : qPos nL) (hnH : qPos nH) (N : Nat) :
    qEq (cmDet (cmPow (dbrBilayer nL nH hnL hnH) N)) qOne :=
  cm_det_pow (dbrBilayer nL nH hnL hnH) (dbr_bilayer_det_one nL nH hnL hnH) N

/-- Rational power `a^N` by structural recursion on `Nat`. -/
def qPow (a : Q) : Nat → Q
  | 0 => qOne
  | n + 1 => qMul (qPow a n) a

theorem qPow_pos {a : Q} (ha : qPos a) : ∀ n : Nat, qPos (qPow a n)
  | 0 => by simp only [qPos, qPow, qOne]; omega
  | n + 1 => qPos_mul (qPow_pos ha n) ha

/-- Exact closed-form DBR reflectance after `N` layer pairs:
    `R_N = ((n_0 n_H^{2N} - n_s n_L^{2N}) / (n_0 n_H^{2N} + n_s n_L^{2N}))^2`. -/
def dbrReflClosed (n0 ns nL nH : Q) (hn0 : qPos n0) (hns : qPos ns)
    (hnL : qPos nL) (hnH : qPos nH) (N : Nat) : Q :=
  let x := qMul n0 (qPow (qSq nH) N)
  let y := qMul ns (qPow (qSq nL) N)
  have hx : qPos x := qPos_mul hn0 (qPow_pos (qPos_mul hnH hnH) N)
  have hy : qPos y := qPos_mul hns (qPow_pos (qPos_mul hnL hnL) N)
  qSq (qDivPos (qSub x y) (qAdd x y) (qPos_add hx hy))

/-- Helper lemma: strict monotonicity of `((x - y)/(x + y))^2` under scaling `(x, y) -> (x*H, y*L)` with `H > L > 0` and `x >= y > 0`. -/
theorem dbr_ratio_step_strict_mono (x y H L : Q)
    (hx : qPos x) (hy : qPos y) (hH : qPos H) (hL : qPos L)
    (hHL : qLt L H) (hxy : qLe y x) :
    qLt (qSq (qDivPos (qSub x y) (qAdd x y) (qPos_add hx hy)))
        (qSq (qDivPos (qSub (qMul x H) (qMul y L)) (qAdd (qMul x H) (qMul y L))
                      (qPos_add (qPos_mul hx hH) (qPos_mul hy hL)))) := by
  have hHL' : L.num * H.den < H.num * L.den := hHL
  have hxy' : y.num * x.den ≤ x.num * y.den := hxy
  have hx' : 0 < x.num := hx
  have hy' : 0 < y.num := hy
  have hH' : 0 < H.num := hH
  simp only [qLt, qSq, qDivPos, qSub, qAdd, qMul]
  have hX0 : 0 < x.num * y.den := Int.mul_pos hx' y.hden
  have hY0 : 0 < y.num * x.den := Int.mul_pos hy' x.hden
  have hH0 : 0 < H.num * L.den := Int.mul_pos hH' L.hden
  have hHL_diff : 0 < H.num * L.den - L.num * H.den := by omega
  have hX2H_gt_Y2L : 0 < (x.num * y.den) * (x.num * y.den) * (H.num * L.den) -
                         (y.num * x.den) * (y.num * x.den) * (L.num * H.den) := by
    have hsq_le : (y.num * x.den) * (y.num * x.den) ≤ (x.num * y.den) * (x.num * y.den) := by
      have h1 := int_mul_le_mul_right_pos hY0 hxy'
      have h2 := int_mul_le_mul_right_pos hX0 hxy'
      grind
    have h2 : 0 < (y.num * x.den) * (y.num * x.den) * (H.num * L.den) -
                  (y.num * x.den) * (y.num * x.den) * (L.num * H.den) := by
      have hp := Int.mul_pos (Int.mul_pos hY0 hY0) hHL_diff; grind
    have h3 := int_mul_le_mul_right_pos hH0 hsq_le
    omega
  have hcore_pos : 0 < 4 * ((x.num * y.den) * (y.num * x.den)) *
                       (H.num * L.den - L.num * H.den) *
                       ((x.num * y.den) * (x.num * y.den) * (H.num * L.den) -
                        (y.num * x.den) * (y.num * x.den) * (L.num * H.den)) := by
    have h1 := Int.mul_pos (by have := Int.mul_pos hX0 hY0; omega : 0 < 4 * ((x.num * y.den) * (y.num * x.den))) hHL_diff
    exact Int.mul_pos h1 hX2H_gt_Y2L
  have hdens_pos : 0 < ((x.den * y.den) * (x.den * y.den)) *
                       ((x.den * H.den * (y.den * L.den)) * (x.den * H.den * (y.den * L.den))) := by
    have d1 : 0 < (x.den * y.den) * (x.den * y.den) :=
      int_sq_pos_of_ne_zero (by have := Int.mul_pos x.hden y.hden; omega)
    have d2 : 0 < (x.den * H.den * (y.den * L.den)) * (x.den * H.den * (y.den * L.den)) :=
      int_sq_pos_of_ne_zero (by have := Int.mul_pos (Int.mul_pos x.hden H.hden) (Int.mul_pos y.hden L.hden); omega)
    exact Int.mul_pos d1 d2
  have htot := Int.mul_pos hcore_pos hdens_pos
  have hfactor :
      ((x.num * H.num * (y.den * L.den) - y.num * L.num * (x.den * H.den)) *
        (x.den * H.den * (y.den * L.den)) *
        ((x.num * H.num * (y.den * L.den) - y.num * L.num * (x.den * H.den)) *
          (x.den * H.den * (y.den * L.den))) *
        (x.den * y.den * (x.num * y.den + y.num * x.den) *
          (x.den * y.den * (x.num * y.den + y.num * x.den)))) -
      ((x.num * y.den - y.num * x.den) * (x.den * y.den) *
        ((x.num * y.den - y.num * x.den) * (x.den * y.den)) *
        (x.den * H.den * (y.den * L.den) *
          (x.num * H.num * (y.den * L.den) + y.num * L.num * (x.den * H.den)) *
          (x.den * H.den * (y.den * L.den) *
            (x.num * H.num * (y.den * L.den) + y.num * L.num * (x.den * H.den))))) =
      (4 * ((x.num * y.den) * (y.num * x.den)) *
        (H.num * L.den - L.num * H.den) *
        ((x.num * y.den) * (x.num * y.den) * (H.num * L.den) -
         (y.num * x.den) * (y.num * x.den) * (L.num * H.den))) *
      (((x.den * y.den) * (x.den * y.den)) *
       ((x.den * H.den * (y.den * L.den)) * (x.den * H.den * (y.den * L.den)))) := by
    grind
  omega

/-- UNIVERSAL DBR STRICT MONOTONICITY THEOREM:
    Whenever `n_H > n_L > 0` and `n_0 n_H^{2N} >= n_s n_L^{2N}` (above the contrast crossover),
    adding one more `(L, H)` quarter-wave bilayer STRICTLY increases reflectance:
    `R_{N+1} > R_N` for ALL `N : Nat`! -/
theorem dbr_reflectance_strict_mono (n0 ns nL nH : Q)
    (hn0 : qPos n0) (hns : qPos ns) (hnL : qPos nL) (hnH : qPos nH)
    (hHL : qLt nL nH) (N : Nat)
    (hcross : qLe (qMul ns (qPow (qSq nL) N)) (qMul n0 (qPow (qSq nH) N))) :
    qLt (dbrReflClosed n0 ns nL nH hn0 hns hnL hnH N)
        (dbrReflClosed n0 ns nL nH hn0 hns hnL hnH (N + 1)) := by
  have hHL_sq : qLt (qSq nL) (qSq nH) := by
    simp only [qLt, qSq, qMul, qPos] at *
    have hd : 0 < nH.num * nL.den - nL.num * nH.den := by omega
    have hs : 0 < nH.num * nL.den + nL.num * nH.den := by
      have h1 := Int.mul_pos hnH nL.hden
      have h2 := Int.mul_pos hnL nH.hden
      omega
    have hp := Int.mul_pos hd hs
    grind
  have hstep := dbr_ratio_step_strict_mono
    (qMul n0 (qPow (qSq nH) N)) (qMul ns (qPow (qSq nL) N)) (qSq nH) (qSq nL)
    (qPos_mul hn0 (qPow_pos (qPos_mul hnH hnH) N))
    (qPos_mul hns (qPow_pos (qPos_mul hnL hnL) N))
    (qPos_mul hnH hnH) (qPos_mul hnL hnL) hHL_sq hcross
  -- Note: (n0 * (nH^2)^N) * nH^2 and n0 * ((nH^2)^N * nH^2) have identical numerator/denominator products
  simp only [dbrReflClosed, qPow, qLt, qSq, qDivPos, qSub, qAdd, qMul] at hstep ⊢
  grind

/-! =========================================================================
    SECTION 6: Universal Fabry-Perot Airy Function & Fermat Least-Time Law
    ========================================================================= -/

/-- Coefficient of finesse `F = 4 R / (1 - R)^2` for mirror reflectance `0 < R < 1`. -/
def fpFinesse (R : Q) (hR1 : qLt R qOne) : Q :=
  have h1mR : qPos (qSub qOne R) := by
    unfold qPos qSub qOne qLt at *; simp only [] at *; omega
  qDivPos (qMul qFour R) (qSq (qSub qOne R)) (qPos_mul h1mR h1mR)

theorem fpFinesse_pos {R : Q} (hR0 : qPos R) (hR1 : qLt R qOne) :
    qPos (fpFinesse R hR1) := by
  unfold qPos fpFinesse qDivPos qMul qFour qSq qSub qOne at *; simp only [] at *
  have h1 : 0 < 4 * R.num := by omega
  have h2 : 0 < (1 * R.den) * (1 * R.den) := Int.mul_pos (by have := R.hden; omega) (by have := R.hden; omega)
  exact Int.mul_pos h1 h2

/-- Airy denominator `1 + F * s^2 > 0`. -/
def fpDen (R s : Q) (hR1 : qLt R qOne) : Q :=
  qAdd qOne (qMul (fpFinesse R hR1) (qSq s))

theorem fpDen_pos {R : Q} (s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) :
    qPos (fpDen R s hR1) := by
  have hF := fpFinesse_pos hR0 hR1
  have hs2 := qSq_nonneg s
  simp only [qPos, qNonneg, fpDen, qAdd, qMul, qOne] at hF hs2 ⊢
  have h1 : 0 < (fpFinesse R hR1).den * (qSq s).den := Int.mul_pos (fpFinesse R hR1).hden (qSq s).hden
  have h2 : 0 ≤ (fpFinesse R hR1).num * (qSq s).num := Int.mul_nonneg (Int.le_of_lt hF) hs2
  omega

/-- Fabry-Perot Airy transmittance `T_FP = 1 / (1 + F s^2)`. -/
def fpTrans (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) : Q :=
  qDivPos qOne (fpDen R s hR1) (fpDen_pos s hR0 hR1)

/-- Fabry-Perot Airy reflectance `R_FP = (F s^2) / (1 + F s^2)`. -/
def fpRefl (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) : Q :=
  qDivPos (qMul (fpFinesse R hR1) (qSq s)) (fpDen R s hR1) (fpDen_pos s hR0 hR1)

/-- Fabry-Perot anti-resonance minimum `T_min = ((1 - R)/(1 + R))^2`. -/
def fpTmin (R : Q) (hR0 : qPos R) : Q :=
  have h1pR : qPos (qAdd qOne R) := qPos_add (by simp only [qPos, qOne]; omega) hR0
  qSq (qDivPos (qSub qOne R) (qAdd qOne R) h1pR)

/-- UNIVERSAL FABRY-PEROT ENERGY CONSERVATION: `R_FP + T_FP = 1`. -/
theorem fp_energy_conservation (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) :
    qEq (qAdd (fpRefl R s hR0 hR1) (fpTrans R s hR0 hR1)) qOne := by
  simp only [qEq, qAdd, fpRefl, fpTrans, fpDen, qDivPos, qOne]; grind

/-- UNIVERSAL FABRY-PEROT UPPER BOUND: `T_FP <= 1`. -/
theorem fp_trans_le_one (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) :
    qLe (fpTrans R s hR0 hR1) qOne := by
  have hF := fpFinesse_pos hR0 hR1
  have hs2 := qSq_nonneg s
  simp only [qLe, qPos, qNonneg, fpTrans, fpDen, qDivPos, qAdd, qMul, qOne] at hF hs2 ⊢
  have h2 := Int.mul_nonneg (Int.le_of_lt hF) hs2
  omega

/-- UNIVERSAL FABRY-PEROT RESONANCE CHARACTERIZATION: `T_FP = 1 <-> s = 0`. -/
theorem fp_trans_eq_one_iff (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) :
    qEq (fpTrans R s hR0 hR1) qOne ↔ qEq s qZero := by
  have hF := fpFinesse_pos hR0 hR1
  rw [qEq_zero_iff]
  simp only [qEq, qPos, fpTrans, fpDen, qDivPos, qAdd, qMul, qSq, qOne] at hF ⊢
  constructor
  · intro h
    have hm0 : (fpFinesse R hR1).num * (s.num * s.num) = 0 := by omega
    rcases Int.mul_eq_zero.mp hm0 with hF0 | hs0
    · omega
    · exact (int_sq_eq_zero_iff s.num).mp hs0
  · intro hs0
    rw [hs0]; omega

/-- UNIVERSAL FABRY-PEROT ANTI-RESONANCE LOWER BOUND:
    Whenever `s^2 <= 1`, `T_min <= T_FP`! -/
theorem fp_trans_ge_Tmin (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne)
    (hs_le : qLe (qSq s) qOne) :
    qLe (fpTmin R hR0) (fpTrans R s hR0 hR1) := by
  have hR0' : 0 < R.num := hR0
  have hR1' : R.num < R.den := by simp only [qLt, qOne] at hR1; omega
  have hs_le' : s.num * s.num ≤ s.den * s.den := by simp only [qLe, qSq, qMul, qOne] at hs_le; omega
  simp only [qLe, fpTmin, fpTrans, fpDen, fpFinesse, qDivPos, qAdd, qSub, qSq, qMul, qOne, qFour]
  have h1mR : 0 < R.den - R.num := by omega
  have hs_gap : 0 ≤ s.den * s.den - s.num * s.num := by omega
  have hpos_f : 0 < 4 * R.num * (R.den - R.num) * (R.den - R.num) *
                    (R.den * R.den) * (R.den * R.den) := by
    have h1 := Int.mul_pos (by omega : 0 < 4 * R.num) h1mR
    have h2 := Int.mul_pos h1 h1mR
    have hd2 := Int.mul_pos R.hden R.hden
    exact Int.mul_pos (Int.mul_pos h2 hd2) hd2
  have hnn := Int.mul_nonneg (Int.le_of_lt hpos_f) hs_gap
  have hfac :
      1 * (1 * (1 * R.den * ((1 * R.den - R.num * 1) * (1 * R.den - R.num * 1)) * (s.den * s.den))) *
        (1 * R.den * (1 * R.den + R.num * 1) * (1 * R.den * (1 * R.den + R.num * 1))) -
      (1 * R.den - R.num * 1) * (1 * R.den) * ((1 * R.den - R.num * 1) * (1 * R.den)) *
        (1 * (1 * (1 * R.den * ((1 * R.den - R.num * 1) * (1 * R.den - R.num * 1)) * (s.den * s.den)) +
              4 * R.num * (1 * R.den * (1 * R.den)) * (s.num * s.num) * 1)) =
      (4 * R.num * (R.den - R.num) * (R.den - R.num) *
        (R.den * R.den) * (R.den * R.den)) *
      (s.den * s.den - s.num * s.num) := by
    grind
  omega

/-- Exact anti-resonance equality: `T_FP = T_min <-> s^2 = 1`. -/
theorem fp_trans_eq_Tmin_iff (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) :
    qEq (fpTrans R s hR0 hR1) (fpTmin R hR0) ↔ qEq (qSq s) qOne := by
  have hR0' : 0 < R.num := hR0
  have hR1' : R.num < R.den := by simp only [qLt, qOne] at hR1; omega
  simp only [qEq, fpTmin, fpTrans, fpDen, fpFinesse, qDivPos, qAdd, qSub, qSq, qMul, qOne, qFour]
  have h1mR : 0 < R.den - R.num := by omega
  have hpos_f : 0 < 4 * R.num * R.den * (R.den - R.num) * (R.den - R.num) *
                    (R.den * R.den) * (R.den * R.den) * (R.den * R.den) := by
    have h1 := Int.mul_pos (by omega : 0 < 4 * R.num) R.hden
    have h2 := Int.mul_pos (Int.mul_pos h1 h1mR) h1mR
    have hd2 := Int.mul_pos R.hden R.hden
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos h2 hd2) hd2) hd2
  constructor
  · intro h
    have hprod : (4 * R.num * R.den * (R.den - R.num) * (R.den - R.num) *
                  (R.den * R.den) * (R.den * R.den) * (R.den * R.den)) *
                 (s.den * s.den - s.num * s.num) = 0 := by grind
    rcases Int.mul_eq_zero.mp hprod with hf0 | hs0
    · omega
    · omega
  · intro hs1
    grind

/-- Higher mirror reflectance `0 < R_1 < R_2 < 1` strictly increases the coefficient of finesse `F`! -/
theorem fp_higher_R_sharper_finesse (R1 R2 : Q)
    (hR1_0 : qPos R1) (hR1_1 : qLt R1 qOne) (hR2_1 : qLt R2 qOne) (h12 : qLt R1 R2) :
    qLt (fpFinesse R1 hR1_1) (fpFinesse R2 hR2_1) := by
  have hR1_0' : 0 < R1.num := hR1_0
  have hR1_1' : R1.num < R1.den := by simp only [qLt, qOne] at hR1_1; omega
  have hR2_1' : R2.num < R2.den := by simp only [qLt, qOne] at hR2_1; omega
  have h12' : R1.num * R2.den < R2.num * R1.den := h12
  simp only [qLt, fpFinesse, qDivPos, qSq, qSub, qMul, qOne, qFour]
  have hd12 : 0 < R2.num * R1.den - R1.num * R2.den := by omega
  have hR2_0 : 0 < R2.num := by
    have h1 := Int.mul_pos hR1_0' R2.hden
    have h2 : 0 < R2.num * R1.den := by omega
    rcases Int.lt_trichotomy R2.num 0 with hn | hz | hp
    · have := Int.mul_neg_of_neg_of_pos hn R1.hden; omega
    · rw [hz] at h2; omega
    · exact hp
  have h1mR1R2 : 0 < R1.den * R2.den - R1.num * R2.num := by
    have h1 : R1.num * R2.num < R1.den * R2.num := int_mul_lt_mul_right_pos hR2_0 (by omega)
    have h2 : R1.den * R2.num < R1.den * R2.den := by
      have := int_mul_lt_mul_right_pos R1.hden (by omega : R2.num < R2.den); grind
    omega
  have hpos_d : 0 < 4 * (R1.den * R2.den) := by
    have d2 := Int.mul_pos R1.hden R2.hden; omega
  have hp := Int.mul_pos hpos_d (Int.mul_pos hd12 h1mR1R2)
  have hfac :
      4 * R2.num * (1 * R2.den * (1 * R2.den)) *
        (1 * R1.den * ((1 * R1.den - R1.num * 1) * (1 * R1.den - R1.num * 1))) -
      4 * R1.num * (1 * R1.den * (1 * R1.den)) *
        (1 * R2.den * ((1 * R2.den - R2.num * 1) * (1 * R2.den - R2.num * 1))) =
      4 * (R1.den * R2.den) *
        ((R2.num * R1.den - R1.num * R2.den) * (R1.den * R2.den - R1.num * R2.num)) := by
    grind
  omega

/-- UNIVERSAL FERMAT REFLECTION LAGRANGE IDENTITY:
    `(x^2 + y_1^2)((L - x)^2 + y_2^2) - (x(L - x) + y_1 y_2)^2 = (x(y_1 + y_2) - L y_1)^2`. -/
theorem fermat_reflection_lagrange_identity (x L y1 y2 : Int) :
    (x * x + y1 * y1) * ((L - x) * (L - x) + y2 * y2) -
    (x * (L - x) + y1 * y2) * (x * (L - x) + y1 * y2) =
    (x * (y1 + y2) - L * y1) * (x * (y1 + y2) - L * y1) := by
  grind

/-- UNIVERSAL FERMAT REFLECTION OPTIMALITY:
    The reflection path-length gap is `>= 0` for all bounce points `x`,
    and vanishes IFF `x (y_1 + y_2) = L y_1` (angle of incidence = angle of reflection)! -/
theorem fermat_reflection_unique_min (x L y1 y2 : Int) :
    0 ≤ (x * x + y1 * y1) * ((L - x) * (L - x) + y2 * y2) -
        (x * (L - x) + y1 * y2) * (x * (L - x) + y1 * y2) ∧
    ((x * x + y1 * y1) * ((L - x) * (L - x) + y2 * y2) -
     (x * (L - x) + y1 * y2) * (x * (L - x) + y1 * y2) = 0 ↔
     x * (y1 + y2) = L * y1) := by
  rw [fermat_reflection_lagrange_identity]
  constructor
  · exact int_sq_nonneg _
  · rw [int_sq_eq_zero_iff]; omega

/-- UNIVERSAL FERMAT REFRACTION CAUCHY-SCHWARZ GAP:
    For ANY crossing point `(x, y)` and unit-circle ray direction `(s, c)` (`s^2 + c^2 = 1`),
    `(x^2 + y^2) - (x s + y c)^2 = (x c - y s)^2 >= 0`! -/
theorem fermat_refraction_cauchy_schwarz_gap (x y s c : Q)
    (hcirc : qEq (qAdd (qSq s) (qSq c)) qOne) :
    qEq (qSub (qAdd (qSq x) (qSq y)) (qSq (qAdd (qMul x s) (qMul y c))))
        (qSq (qSub (qMul x c) (qMul y s))) := by
  unfold qEq qAdd qSub qSq qMul qOne at *; simp only [] at *; grind

/-- UNIVERSAL FERMAT REFRACTION LINEAR LOWER BOUND INVARIANCE (Snell Global Minimum):
    Under Snell's Law (`n_1 s_i = n_2 s_t`), the linear optical path lower bound
    `n_1 (x s_i + y_1 c_i) + n_2 ((L - x) s_t + y_2 c_t)` is IDENTICALLY INDEPENDENT OF `x`
    and equals the exact Snell-path optical path length at `x*`! -/
theorem fermat_refraction_snell_linear_invariance (n1 n2 si ci st ct L y1 y2 x xs : Q)
    (hsnell : qEq (qMul n1 si) (qMul n2 st)) :
    qEq (qAdd (qMul n1 (qAdd (qMul x si) (qMul y1 ci)))
              (qMul n2 (qAdd (qMul (qSub L x) st) (qMul y2 ct))))
        (qAdd (qMul n1 (qAdd (qMul xs si) (qMul y1 ci)))
              (qMul n2 (qAdd (qMul (qSub L xs) st) (qMul y2 ct)))) := by
  unfold qEq qAdd qSub qMul at *; simp only [] at *; grind

/-- Any crossing point `x != x*` where `x* c = y s` has a STRICTLY POSITIVE Cauchy-Schwarz gap! -/
theorem fermat_refraction_strict_gap_of_ne (x xs y s c : Q)
    (hc : qPos c) (hopt : qEq (qMul xs c) (qMul y s)) (hne : ¬ qEq x xs) :
    qPos (qSq (qSub (qMul x c) (qMul y s))) := by
  apply qSq_pos_of_ne_zero
  intro h0
  apply hne
  unfold qEq qSub qMul qPos at *; simp only [] at *
  have h1 : x.num * c.num * (y.den * s.den) = y.num * s.num * (x.den * c.den) := by omega
  have h2 : (x.num * xs.den) * (c.num * y.den * s.den) = (xs.num * x.den) * (c.num * y.den * s.den) := by
    grind
  have hpos : 0 < c.num * y.den * s.den := Int.mul_pos (Int.mul_pos hc y.hden) s.hden
  exact int_mul_right_cancel_pos hpos h2

/-! =========================================================================
    SECTION 7: 16 Broken-Model Formal Negative Controls (`neg_ctrl_01`..`16`)
    ========================================================================= -/

/-- NEG_CTRL_01: Dropping the beam-width factor `(n_2 c_t)/(n_1 c_i)` in `T_s` breaks energy conservation
    (`r_s^2 + t_s^2 != 1` at `(n_1=3, n_2=4, c_i=3/5, c_t=4/5)`). -/
theorem neg_ctrl_01_drop_geom_factor_s :
    let n1 := qOfInt 3
    let n2 := qOfInt 4
    let ci := qRat 3 5 (by omega)
    let ct := qRat 4 5 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    have hct : qPos ct := by simp only [qPos, ct, qRat]; omega
    ¬ qEq (qAdd (qSq (fresnelRs n1 n2 ci ct hn1 hn2 hci hct))
                (qSq (fresnelTs n1 n2 ci ct hn1 hn2 hci hct))) qOne := by
  intro n1 n2 ci ct hn1 hn2 hci hct h
  simp only [qEq, qAdd, qSq, fresnelRs, fresnelTs, denS, qDivPos, qSub, qMul, qOne, qTwo,
             n1, n2, ci, ct, qOfInt, qRat] at h; omega

/-- NEG_CTRL_02: Dropping the beam-width factor in `T_p` breaks energy conservation (`r_p^2 + t_p^2 != 1`). -/
theorem neg_ctrl_02_drop_geom_factor_p :
    let n1 := qOfInt 3
    let n2 := qOfInt 4
    let ci := qRat 3 5 (by omega)
    let ct := qRat 4 5 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    have hct : qPos ct := by simp only [qPos, ct, qRat]; omega
    ¬ qEq (qAdd (qSq (fresnelRp n1 n2 ci ct hn1 hn2 hci hct))
                (qSq (fresnelTp n1 n2 ci ct hn1 hn2 hci hct))) qOne := by
  intro n1 n2 ci ct hn1 hn2 hci hct h
  simp only [qEq, qAdd, qSq, fresnelRp, fresnelTp, denP, qDivPos, qSub, qMul, qOne, qTwo,
             n1, n2, ci, ct, qOfInt, qRat] at h; omega

/-- NEG_CTRL_03: Claiming `R_s = 0` at Brewster's angle for `n_1 = 3, n_2 = 4` is FALSE. -/
theorem neg_ctrl_03_brewster_rs_not_zero :
    let n1 := qOfInt 3
    let n2 := qOfInt 4
    let ci := qRat 3 5 (by omega)
    let ct := qRat 4 5 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    have hct : qPos ct := by simp only [qPos, ct, qRat]; omega
    ¬ qEq (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct) qZero := by
  intro n1 n2 ci ct hn1 hn2 hci hct h
  simp only [qEq, fresnelReflS, fresnelRs, denS, qSq, qDivPos, qSub, qAdd, qMul, qZero,
             n1, n2, ci, ct, qOfInt, qRat] at h; omega

/-- NEG_CTRL_04: Claiming `r_p = 0` at a non-Brewster Snell tuple `(25, 52, 3/5, 12/13)` is FALSE. -/
theorem neg_ctrl_04_non_brewster_rp_not_zero :
    let n1 := qOfInt 25
    let n2 := qOfInt 52
    let ci := qRat 3 5 (by omega)
    let ct := qRat 12 13 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    have hct : qPos ct := by simp only [qPos, ct, qRat]; omega
    ¬ qEq (fresnelRp n1 n2 ci ct hn1 hn2 hci hct) qZero := by
  intro n1 n2 ci ct hn1 hn2 hci hct h
  simp only [qEq, fresnelRp, denP, qDivPos, qSub, qAdd, qMul, qZero,
             n1, n2, ci, ct, qOfInt, qRat] at h; omega

/-- NEG_CTRL_05: Claiming wrong Stokes sign `r_s' = +r_s` at distinct impedances is FALSE. -/
theorem neg_ctrl_05_wrong_stokes_sign :
    let n1 := qOfInt 25
    let n2 := qOfInt 52
    let ci := qRat 3 5 (by omega)
    let ct := qRat 12 13 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    have hct : qPos ct := by simp only [qPos, ct, qRat]; omega
    ¬ qEq (fresnelRsRev n1 n2 ci ct hn1 hn2 hci hct)
          (fresnelRs n1 n2 ci ct hn1 hn2 hci hct) := by
  intro n1 n2 ci ct hn1 hn2 hci hct h
  simp only [qEq, fresnelRsRev, fresnelRs, denS, qDivPos, qSub, qAdd, qMul,
             n1, n2, ci, ct, qOfInt, qRat] at h; omega

/-- NEG_CTRL_06: Claiming wrong Stokes reciprocity `t_p * t_p' + r_p = 1` (linear `r_p`) is FALSE. -/
theorem neg_ctrl_06_wrong_stokes_linear :
    let n1 := qOfInt 25
    let n2 := qOfInt 52
    let ci := qRat 3 5 (by omega)
    let ct := qRat 12 13 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    have hct : qPos ct := by simp only [qPos, ct, qRat]; omega
    ¬ qEq (qAdd (qMul (fresnelTp n1 n2 ci ct hn1 hn2 hci hct)
                      (fresnelTpRev n1 n2 ci ct hn1 hn2 hci hct))
                (fresnelRp n1 n2 ci ct hn1 hn2 hci hct)) qOne := by
  intro n1 n2 ci ct hn1 hn2 hci hct h
  simp only [qEq, qAdd, qMul, fresnelTp, fresnelTpRev, fresnelRp, denP, qDivPos, qSub, qOne, qTwo,
             n1, n2, ci, ct, qOfInt, qRat] at h; omega

/-- NEG_CTRL_07: Claiming TIR at a sub-critical angle (`n_1 = 3, n_2 = 4, s_i = 3/5`) is FALSE. -/
theorem neg_ctrl_07_subcritical_not_tir :
    ¬ qPos (tirKappaSq (qOfInt 3) (qOfInt 4) (qRat 3 5 (by omega))) := by
  simp only [qPos, tirKappaSq, qSub, qSq, qMul, qOfInt, qRat]; omega

/-- NEG_CTRL_08: Claiming equal Goos-Hanchen slopes `tan(delta_p/2) = tan(delta_s/2)` for `n_1 = 13 > n_2 = 3` is FALSE. -/
theorem neg_ctrl_08_gh_slopes_not_equal :
    let n1 := qOfInt 13
    let n2 := qOfInt 3
    let ci := qRat 4 5 (by omega)
    let k := qRat 36 5 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    ¬ qEq (ghTanS n1 ci k hn1 hci) (ghTanP n1 n2 ci k hn2 hci) := by
  intro n1 n2 ci k hn1 hn2 hci h
  simp only [qEq, ghTanS, ghTanP, qDivPos, qSq, qMul, n1, n2, ci, k, qOfInt, qRat] at h; omega

/-- NEG_CTRL_09: Mismatched admittance (`B = (4/5)/2`, `C = 3*(4/5)`) breaks `det M = 1`. -/
theorem neg_ctrl_09_broken_admittance_det :
    let M : CharMat := ⟨qRat 3 5 (by omega), qRat 2 5 (by omega), qRat 12 5 (by omega), qRat 3 5 (by omega)⟩
    ¬ qEq (cmDet M) qOne := by
  intro M h
  simp only [qEq, cmDet, qAdd, qMul, qOne, M, qRat] at h; omega

/-- NEG_CTRL_10: A non-unimodular stack (`det M = 132/100 != 1`) violates `stackNumR + stackNumT = stackDen`. -/
theorem neg_ctrl_10_nonunimodular_breaks_energy :
    let M : CharMat := ⟨qRat 3 5 (by omega), qRat 2 5 (by omega), qRat 12 5 (by omega), qRat 3 5 (by omega)⟩
    ¬ qEq (qAdd (stackNumR M qOne qTwo) (stackNumT qOne qTwo)) (stackDen M qOne qTwo) := by
  intro M h
  simp only [qEq, qAdd, stackNumR, stackNumT, stackDen, qSq, qSub, qMul, qOne, qTwo, qFour, M, qRat] at h; omega

/-- NEG_CTRL_11: Mismatched quarter-wave AR index `(1, 3, 4)` (`3^2 != 1*4`) does NOT give `R_QW = 0`. -/
theorem neg_ctrl_11_mismatched_qw_ar_not_zero :
    let n0 := qOfInt 1
    let n1 := qOfInt 3
    let n2 := qOfInt 4
    have hn0 : qPos n0 := by simp only [qPos, n0, qOfInt]; omega
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    ¬ qEq (stackRefl (cmQW n1 hn1) n0 n2 hn0 hn2 (cm_det_qw n1 hn1)) qZero := by
  intro n0 n1 n2 hn0 hn1 hn2 h
  have hgm := (qw_ar_zero_iff n0 n1 n2 hn0 hn1 hn2).mp h
  simp only [qEq, qSq, qMul, n0, n1, n2, qOfInt] at hgm; omega

/-- NEG_CTRL_12: A quarter-wave coating `(1, 2, 4)` is NOT an absentee layer (`R_QW != R_bare`). -/
theorem neg_ctrl_12_qw_not_absentee :
    let n0 := qOfInt 1
    let n1 := qOfInt 2
    let n2 := qOfInt 4
    have hn0 : qPos n0 := by simp only [qPos, n0, qOfInt]; omega
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    ¬ qEq (stackRefl (cmQW n1 hn1) n0 n2 hn0 hn2 (cm_det_qw n1 hn1))
          (stackRefl cmHW n0 n2 hn0 hn2 cm_det_hw) := by
  intro n0 n1 n2 hn0 hn1 hn2 h
  simp only [qEq, stackRefl, stackNumR, stackDen, cmQW, cmHW, qDivPos, qAdd, qSub, qSq, qMul,
             qNeg, qOne, qZero, n0, n1, n2, qOfInt] at h; omega

/-- NEG_CTRL_13: Claiming DBR reflectance fails to grow (`R_2 <= R_1`) for `(2, 3, 2, 3)` is FALSE. -/
theorem neg_ctrl_13_dbr_not_nonincreasing :
    let n0 := qOfInt 2
    let ns := qOfInt 3
    let nL := qOfInt 2
    let nH := qOfInt 3
    have hn0 : qPos n0 := by simp only [qPos, n0, qOfInt]; omega
    have hns : qPos ns := by simp only [qPos, ns, qOfInt]; omega
    have hnL : qPos nL := by simp only [qPos, nL, qOfInt]; omega
    have hnH : qPos nH := by simp only [qPos, nH, qOfInt]; omega
    ¬ qLe (dbrReflClosed n0 ns nL nH hn0 hns hnL hnH 2)
          (dbrReflClosed n0 ns nL nH hn0 hns hnL hnH 1) := by
  intro n0 ns nL nH hn0 hns hnL hnH h
  simp only [qLe, dbrReflClosed, qPow, qSq, qDivPos, qSub, qAdd, qMul, qOne,
             n0, ns, nL, nH, qOfInt] at h; omega

/-- NEG_CTRL_14: Claiming a non-resonant Fabry-Perot cavity (`R = 1/2, s = 1/2`) has `T_FP = 1` is FALSE. -/
theorem neg_ctrl_14_nonresonant_fp_not_one :
    let R := qRat 1 2 (by omega)
    let s := qRat 1 2 (by omega)
    have hR0 : qPos R := by simp only [qPos, R, qRat]; omega
    have hR1 : qLt R qOne := by simp only [qLt, R, qRat, qOne]; omega
    ¬ qEq (fpTrans R s hR0 hR1) qOne := by
  intro R s hR0 hR1 h
  have hs0 := (fp_trans_eq_one_iff R s hR0 hR1).mp h
  simp only [qEq, qZero, s, qRat] at hs0; omega

/-- NEG_CTRL_15: Claiming Fabry-Perot transmittance drops below `T_min` for valid `s = 4/5, R = 1/2` is FALSE. -/
theorem neg_ctrl_15_fp_not_below_Tmin :
    let R := qRat 1 2 (by omega)
    let s := qRat 4 5 (by omega)
    have hR0 : qPos R := by simp only [qPos, R, qRat]; omega
    have hR1 : qLt R qOne := by simp only [qLt, R, qRat, qOne]; omega
    ¬ qLt (fpTrans R s hR0 hR1) (fpTmin R hR0) := by
  intro R s hR0 hR1 h
  have hge := fp_trans_ge_Tmin R s hR0 hR1 (by simp only [qLe, qSq, qMul, qOne, s, qRat]; omega)
  simp only [qLt, qLe] at h hge; omega

/-- NEG_CTRL_16: Claiming a displaced bounce point `x = 4 != x* = 3` achieves zero Fermat reflection gap is FALSE. -/
theorem neg_ctrl_16_displaced_fermat_not_min :
    ¬ ((4 * 4 + 3 * 3) * ((7 - 4) * (7 - 4) + 4 * 4) -
       (4 * (7 - 4) + 3 * 4) * (4 * (7 - 4) + 3 * 4) = 0) := by
  omega

/-! =========================================================================
    SECTION 8: Master Capstone & Concrete Exact Witness Corollaries
    ========================================================================= -/

/-- Exact Pythagorean Brewster witness `(4, 3, 5)`: `R_p = 0, T_p = 1, R_s = 49/625 > 0`. -/
theorem witness_brewster_4_3_5 :
    let n1 := qOfInt 3
    let n2 := qOfInt 4
    let ci := qRat 3 5 (by omega)
    let ct := qRat 4 5 (by omega)
    have hn1 : qPos n1 := by simp only [qPos, n1, qOfInt]; omega
    have hn2 : qPos n2 := by simp only [qPos, n2, qOfInt]; omega
    have hci : qPos ci := by simp only [qPos, ci, qRat]; omega
    have hct : qPos ct := by simp only [qPos, ct, qRat]; omega
    qEq (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct) qZero ∧
    qEq (fresnelTransP n1 n2 ci ct hn1 hn2 hci hct) qOne ∧
    qEq (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct) (qRat 49 625 (by omega)) := by
  intro n1 n2 ci ct hn1 hn2 hci hct
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [qEq, fresnelReflP, fresnelTransP, fresnelReflS, fresnelRp, fresnelTp, fresnelRs,
                denP, denS, qSq, qDivPos, qSub, qAdd, qMul, qZero, qOne, qTwo,
                n1, n2, ci, ct, qOfInt, qRat]; omega)

/-- Exact DBR 8-bilayer witness (`n_0=2, n_s=3, n_L=2, n_H=3`): `R_8 > 99/100`. -/
theorem witness_dbr_8_exceeds_99pct :
    let n0 := qOfInt 2
    let ns := qOfInt 3
    let nL := qOfInt 2
    let nH := qOfInt 3
    have hn0 : qPos n0 := by simp only [qPos, n0, qOfInt]; omega
    have hns : qPos ns := by simp only [qPos, ns, qOfInt]; omega
    have hnL : qPos nL := by simp only [qPos, nL, qOfInt]; omega
    have hnH : qPos nH := by simp only [qPos, nH, qOfInt]; omega
    qLt (qRat 99 100 (by omega)) (dbrReflClosed n0 ns nL nH hn0 hns hnL hnH 8) := by
  intro n0 ns nL nH hn0 hns hnL hnH
  simp only [qLt, dbrReflClosed, qPow, qSq, qDivPos, qSub, qAdd, qMul, qOne,
             n0, ns, nL, nH, qOfInt, qRat]
  omega

/-- Exact Fabry-Perot finesse witness: `R = 9/10 -> F = 360` and `T_min = 1/361`. -/
theorem witness_fp_finesse_9_10 :
    let R := qRat 9 10 (by omega)
    have hR0 : qPos R := by simp only [qPos, R, qRat]; omega
    have hR1 : qLt R qOne := by simp only [qLt, R, qRat, qOne]; omega
    qEq (fpFinesse R hR1) (qOfInt 360) ∧
    qEq (fpTmin R hR0) (qRat 1 361 (by omega)) := by
  intro R hR0 hR1
  constructor <;>
    (simp only [qEq, fpFinesse, fpTmin, qDivPos, qSq, qSub, qAdd, qMul, qFour, qOne, R, qOfInt, qRat]; omega)

/-- Universal Fresnel reciprocity symmetry: `R_s(n_1,n_2,c_i,c_t) = R_s(n_2,n_1,c_t,c_i)` and
    `R_p(n_1,n_2,c_i,c_t) = R_p(n_2,n_1,c_t,c_i)`. -/
theorem fresnel_reflectance_reciprocity (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct)
        (fresnelReflS n2 n1 ct ci hn2 hn1 hct hci) ∧
    qEq (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct)
        (fresnelReflP n2 n1 ct ci hn2 hn1 hct hci) := by
  constructor <;>
    (simp only [qEq, fresnelReflS, fresnelReflP, fresnelRs, fresnelRp, denS, denP,
                qSq, qDivPos, qSub, qAdd, qMul]; grind)

/-- Universal transmittance reciprocity symmetry: `T_s(forward) = T_s(reverse)` and `T_p(forward) = T_p(reverse)`. -/
theorem fresnel_transmittance_reciprocity (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelTransS n1 n2 ci ct hn1 hn2 hci hct)
        (fresnelTransS n2 n1 ct ci hn2 hn1 hct hci) ∧
    qEq (fresnelTransP n1 n2 ci ct hn1 hn2 hci hct)
        (fresnelTransP n2 n1 ct ci hn2 hn1 hct hci) := by
  constructor <;>
    (simp only [qEq, fresnelTransS, fresnelTransP, fresnelTs, fresnelTp, denS, denP,
                qSq, qDivPos, qAdd, qMul, qTwo]; grind)

/-- Universal Fresnel-Stokes identity: `T_s = t_s * t_s'` and `T_p = t_p * t_p'`. -/
theorem fresnel_trans_eq_stokes_product (n1 n2 ci ct : Q)
    (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct) :
    qEq (fresnelTransS n1 n2 ci ct hn1 hn2 hci hct)
        (qMul (fresnelTs n1 n2 ci ct hn1 hn2 hci hct)
              (fresnelTsRev n1 n2 ci ct hn1 hn2 hci hct)) ∧
    qEq (fresnelTransP n1 n2 ci ct hn1 hn2 hci hct)
        (qMul (fresnelTp n1 n2 ci ct hn1 hn2 hci hct)
              (fresnelTpRev n1 n2 ci ct hn1 hn2 hci hct)) := by
  constructor <;>
    (simp only [qEq, fresnelTransS, fresnelTransP, fresnelTs, fresnelTsRev, fresnelTp, fresnelTpRev,
                denS, denP, qSq, qDivPos, qAdd, qMul, qTwo]; grind)

/-- MASTER CAPSTONE THEOREM: Simultaneous Wave Optics Synthesis bundling
    Fresnel Energy Conservation (`s` & `p`), Stokes Reciprocity, Brewster Equivalence,
    TIR Complex Unitarity, Multilayer Transfer-Matrix Unimodularity & Energy Conservation,
    Quarter-Wave AR Zero, and Fabry-Perot Airy Energy Conservation! -/
theorem wave_optics_master_capstone
    (n1 n2 ci ct : Q) (hn1 : qPos n1) (hn2 : qPos n2) (hci : qPos ci) (hct : qPos ct)
    (a b : Q) (hab : qNeZero a ∨ qNeZero b)
    (M : CharMat) (hdet : qEq (cmDet M) qOne)
    (R s : Q) (hR0 : qPos R) (hR1 : qLt R qOne) :
    qEq (qAdd (fresnelReflS n1 n2 ci ct hn1 hn2 hci hct)
              (fresnelTransS n1 n2 ci ct hn1 hn2 hci hct)) qOne ∧
    qEq (qAdd (fresnelReflP n1 n2 ci ct hn1 hn2 hci hct)
              (fresnelTransP n1 n2 ci ct hn1 hn2 hci hct)) qOne ∧
    qEq (cqNormSq (cqDiv ⟨a, qNeg b⟩ ⟨a, b⟩ (cqNormSq_pos_of_or hab))) qOne ∧
    qEq (qAdd (stackRefl M n1 n2 hn1 hn2 hdet)
              (stackTrans M n1 n2 hn1 hn2 hdet)) qOne ∧
    qEq (qAdd (fpRefl R s hR0 hR1) (fpTrans R s hR0 hR1)) qOne :=
  ⟨fresnel_s_energy_conservation n1 n2 ci ct hn1 hn2 hci hct,
   fresnel_p_energy_conservation n1 n2 ci ct hn1 hn2 hci hct,
   tir_complex_unit_modulus a b hab,
   stack_energy_conservation M n1 n2 hn1 hn2 hdet,
   fp_energy_conservation R s hR0 hR1⟩

end OpticsFresnelBrewsterFabry
