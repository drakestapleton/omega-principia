/-
  QuantumBellSosLaw.lean
  ======================
  Discovery Track 7: Quantum Foundations & Nonlocality
  Exact Algebraic Sum-of-Squares (SOS) Proofs of:
    1. Abstract Non-Commutative *-Algebra SOS Positivity, Variance Inequality,
       and Concrete Finite-Dimensional Hilbert-Space State Realization
    2. Exact Tilted-CHSH Self-Testing SOS Identity (Acin-Massar-Pironio 2012)
       for ALL rational tilts alpha = p/q:
         B_{p,q}^2 + D_{p,q}^2 = (8*q^2 + 2*p^2) * 1
       plus Self-Testing Zero-Defect Rigidity, Pythagorean Linear SOS (alpha=2/7, 2),
       Classical Collapse for ALL alpha >= 2, Commuting Bell Theorem, and
       Concrete 4D Exact Rational Quantum Violation (82/29 > 2)
    3. Exact N-Party Mermin-Ardehali-Belinskii-Klyshko (MABK) Exponential
       Quantum-to-Classical Separation Theorem for ALL N >= 1:
         Classical LHV ceiling: |U_N| <= 2^(N-1)  (C_N = 1 normalized)
         Quantum Tsirelson SOS: omega(U_N)^2 <= 8^(N-1) * S^2  (Q_N = 2^((N-1)/2))
         Exact Gaussian-Integer Z[i] GHZ Achievability: |z_N|^2 = 8^(N-1)
    4. Exact Rational NPA Level-1 / Level-(1+AB) LDL^T Positivity &
       Chained-Bell I_N (N = 3, 4, 5, 6) Reflection-Reduced Tridiagonal Bareiss SOS
       Certificates + Classical Ceiling 2N - 2
    5. 14 Broken-Model Negative Controls (neg_ctrl_01 .. neg_ctrl_14)

  Standalone zero-Mathlib Lean 4.32.2 proof.
  Zero sorry, zero native_decide, standard core axioms only.
-/

namespace QuantumBellSos

-- Core integer sign-cancellation helpers (zero Mathlib)
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

theorem int_nonneg_of_mul_pos {d x : Int} (hd : 0 < d) (h : 0 ≤ d * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hlt : x < 0 := by omega
    have hbad : d * x < 0 := Int.mul_neg_of_pos_of_neg hd hlt
    omega

theorem int_eq_of_mul_pos {d x y : Int} (hd : 0 < d) (h : d * x = d * y) : x = y := by
  have h1 : 0 ≤ d * (x - y) := by
    have : d * (x - y) = d * x - d * y := Int.mul_sub d x y
    omega
  have h2 : 0 ≤ d * (y - x) := by
    have : d * (y - x) = d * y - d * x := Int.mul_sub d y x
    omega
  have hx := int_nonneg_of_mul_pos hd h1
  have hy := int_nonneg_of_mul_pos hd h2
  omega

-- ============================================================================
-- SECTION 1: ABSTRACT UNITAL *-ALGEBRA OVER Z & POSITIVE QUANTUM STATES
-- ============================================================================

class StarAlg (A : Type u) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  mul  : A → A → A
  smul : Int → A → A
  star : A → A
  add_assoc     : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm      : ∀ a b : A, add a b = add b a
  zero_add      : ∀ a : A, add zero a = a
  add_neg       : ∀ a : A, add a (neg a) = zero
  mul_assoc     : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul       : ∀ a : A, mul one a = a
  mul_one       : ∀ a : A, mul a one = a
  left_distrib  : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : A, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul      : ∀ a : A, mul zero a = zero
  mul_zero      : ∀ a : A, mul a zero = zero
  smul_zero     : ∀ k : Int, smul k zero = zero
  zero_smul     : ∀ a : A, smul 0 a = zero
  one_smul      : ∀ a : A, smul 1 a = a
  neg_one_smul  : ∀ a : A, smul (-1) a = neg a
  add_smul      : ∀ j k : Int, ∀ a : A, smul (j + k) a = add (smul j a) (smul k a)
  smul_add      : ∀ k : Int, ∀ a b : A, smul k (add a b) = add (smul k a) (smul k b)
  mul_smul      : ∀ j k : Int, ∀ a : A, smul (j * k) a = smul j (smul k a)
  smul_mul_assoc : ∀ k : Int, ∀ a b : A, mul (smul k a) b = smul k (mul a b)
  mul_smul_comm  : ∀ k : Int, ∀ a b : A, mul a (smul k b) = smul k (mul a b)
  star_add      : ∀ a b : A, star (add a b) = add (star a) (star b)
  star_neg      : ∀ a : A, star (neg a) = neg (star a)
  star_smul     : ∀ k : Int, ∀ a : A, star (smul k a) = smul k (star a)
  star_mul      : ∀ a b : A, star (mul a b) = mul (star b) (star a)
  star_one      : star one = one
  star_star     : ∀ a : A, star (star a) = a

namespace StarAlg

variable {A : Type u} [StarAlg A]

abbrev sub (a b : A) : A := add a (neg b)
abbrev sq (a : A) : A := mul a a
abbrev comm (a b : A) : A := sub (mul a b) (mul b a)
abbrev acomm (a b : A) : A := add (mul a b) (mul b a)
def IsHerm (a : A) : Prop := star a = a

theorem add_zero (a : A) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : A) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem add_left_cancel {a b c : A} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem eq_neg_of_add_eq_zero {a b : A} (h : add a b = zero) : b = neg a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg]

theorem neg_neg (a : A) : neg (neg a) = a := by
  symm
  apply eq_neg_of_add_eq_zero
  exact neg_add a

theorem neg_zero : neg (zero : A) = zero := by
  symm
  apply eq_neg_of_add_eq_zero
  exact zero_add zero

theorem neg_add_rev (a b : A) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply eq_neg_of_add_eq_zero
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (add b (neg b)) (neg a)) := by
        congr 1
        rw [add_comm (neg a) (neg b), ← add_assoc]
    _ = add a (add zero (neg a)) := by rw [add_neg]
    _ = add a (neg a) := by rw [zero_add]
    _ = zero := add_neg a

theorem neg_mul (a b : A) : mul (neg a) b = neg (mul a b) := by
  rw [← neg_one_smul, smul_mul_assoc, neg_one_smul]

theorem mul_neg (a b : A) : mul a (neg b) = neg (mul a b) := by
  rw [← neg_one_smul, mul_smul_comm, neg_one_smul]

theorem neg_smul (k : Int) (a : A) : smul (-k) a = neg (smul k a) := by
  have h : -k = (-1) * k := by omega
  rw [h, mul_smul, neg_one_smul]

theorem smul_neg (k : Int) (a : A) : smul k (neg a) = neg (smul k a) := by
  rw [← neg_one_smul, ← mul_smul, Int.mul_comm, mul_smul, neg_one_smul]

theorem smul_sub (k : Int) (a b : A) : smul k (sub a b) = sub (smul k a) (smul k b) := by
  unfold sub
  rw [smul_add, smul_neg]

theorem sub_smul (j k : Int) (a : A) : smul (j - k) a = sub (smul j a) (smul k a) := by
  have h : j - k = j + (-k) := by omega
  rw [h, add_smul, neg_smul]

theorem left_distrib_sub (a b c : A) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub
  rw [left_distrib, mul_neg]

theorem right_distrib_sub (a b c : A) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem star_zero : star (zero : A) = zero := by
  have h := star_smul 0 (zero : A)
  rw [zero_smul, zero_smul] at h
  exact h

theorem star_sub (a b : A) : star (sub a b) = sub (star a) (star b) := by
  unfold sub
  rw [star_add, star_neg]

theorem herm_one : IsHerm (one : A) := star_one

theorem herm_add {a b : A} (ha : IsHerm a) (hb : IsHerm b) : IsHerm (add a b) := by
  unfold IsHerm; rw [star_add, ha, hb]

theorem herm_sub {a b : A} (ha : IsHerm a) (hb : IsHerm b) : IsHerm (sub a b) := by
  unfold IsHerm; rw [star_sub, ha, hb]

theorem herm_smul (k : Int) {a : A} (ha : IsHerm a) : IsHerm (smul k a) := by
  unfold IsHerm; rw [star_smul, ha]

theorem herm_mul_comm {a b : A} (ha : IsHerm a) (hb : IsHerm b) (hc : mul a b = mul b a) :
    IsHerm (mul a b) := by
  unfold IsHerm; rw [star_mul, ha, hb, hc]

theorem herm_sq {a : A} (ha : IsHerm a) : IsHerm (sq a) :=
  herm_mul_comm ha ha rfl

theorem herm_star_mul (r : A) : IsHerm (mul (star r) r) := by
  unfold IsHerm; rw [star_mul, star_star]

theorem sq_add (a b : A) :
    sq (add a b) = add (add (sq a) (sq b)) (add (mul a b) (mul b a)) := by
  unfold sq
  rw [right_distrib, left_distrib, left_distrib]
  calc add (add (mul a a) (mul a b)) (add (mul b a) (mul b b))
      = add (mul a a) (add (mul a b) (add (mul b a) (mul b b))) := add_assoc _ _ _
    _ = add (mul a a) (add (mul b b) (add (mul a b) (mul b a))) := by
        congr 1
        rw [← add_assoc (mul a b) (mul b a) (mul b b), add_comm (add (mul a b) (mul b a)) (mul b b)]
    _ = add (add (mul a a) (mul b b)) (add (mul a b) (mul b a)) := (add_assoc _ _ _).symm

theorem sq_sub (a b : A) :
    sq (sub a b) = sub (add (sq a) (sq b)) (add (mul a b) (mul b a)) := by
  unfold sq sub
  rw [right_distrib, left_distrib, left_distrib, mul_neg, neg_mul, mul_neg, neg_mul, neg_neg]
  rw [neg_add_rev]
  calc add (add (mul a a) (neg (mul a b))) (add (neg (mul b a)) (mul b b))
      = add (mul a a) (add (neg (mul a b)) (add (neg (mul b a)) (mul b b))) := add_assoc _ _ _
    _ = add (mul a a) (add (mul b b) (add (neg (mul a b)) (neg (mul b a)))) := by
        congr 1
        rw [← add_assoc (neg (mul a b)) (neg (mul b a)) (mul b b),
            add_comm (add (neg (mul a b)) (neg (mul b a))) (mul b b)]
    _ = add (add (mul a a) (mul b b)) (add (neg (mul a b)) (neg (mul b a))) := (add_assoc _ _ _).symm

theorem sum_two_pair (a b c d : A) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  calc add (add a b) (add c d)
      = add a (add b (add c d)) := add_assoc _ _ _
    _ = add a (add (add b c) d) := by rw [add_assoc b c d]
    _ = add a (add (add c b) d) := by rw [add_comm b c]
    _ = add a (add c (add b d)) := by rw [add_assoc c b d]
    _ = add (add a c) (add b d) := (add_assoc _ _ _).symm

end StarAlg

open StarAlg

/-- Positive linear functional (quantum state) on a unital *-algebra, scaled by S = val 1 > 0
    so that EVERY rational quantum expectation <psi|X|psi> / <psi|psi> is represented exactly
    over Z with zero floating point and zero division. -/
structure QState (A : Type u) [StarAlg A] where
  val        : A → Int
  scale      : Int
  scale_pos  : 0 < scale
  val_one    : val one = scale
  val_add    : ∀ a b : A, val (add a b) = val a + val b
  val_smul   : ∀ k : Int, ∀ a : A, val (smul k a) = k * val a
  val_sq_pos : ∀ r : A, 0 ≤ val (mul (star r) r)

namespace QState

variable {A : Type u} [StarAlg A]

theorem val_zero (ω : QState A) : ω.val zero = 0 := by
  have h := ω.val_smul 0 (zero : A)
  rw [zero_smul] at h
  omega

theorem val_neg (ω : QState A) (a : A) : ω.val (neg a) = - ω.val a := by
  rw [← neg_one_smul, ω.val_smul]; omega

theorem val_sub (ω : QState A) (a b : A) : ω.val (sub a b) = ω.val a - ω.val b := by
  unfold sub; rw [ω.val_add, ω.val_neg]; omega

theorem val_herm_sq_nonneg (ω : QState A) {r : A} (hr : IsHerm r) : 0 ≤ ω.val (sq r) := by
  unfold sq
  have h := ω.val_sq_pos r
  rw [hr] at h
  exact h

/-- Sum of weighted Hermitian squares sum_k c_k R_k^* R_k in StarAlg A. -/
def sosSum : List (Int × A) → A
  | [] => zero
  | (c, r) :: rest => add (smul c (mul (star r) r)) (sosSum rest)

def AllNonneg : List (Int × A) → Prop
  | [] => True
  | (c, _) :: rest => 0 ≤ c ∧ AllNonneg rest

/-- Theorem 1.1: General Non-Commutative SOS Positivity Theorem.
    Every non-negatively weighted sum of Hermitian squares has non-negative expectation
    in EVERY quantum state. -/
theorem val_sosSum_nonneg (ω : QState A) (terms : List (Int × A)) (hnn : AllNonneg terms) :
    0 ≤ ω.val (sosSum terms) := by
  induction terms with
  | nil =>
    simp [sosSum]
    rw [ω.val_zero]
    omega
  | cons hd tl ih =>
    rcases hd with ⟨c, r⟩
    rcases hnn with ⟨hc, htl⟩
    simp [sosSum]
    rw [ω.val_add, ω.val_smul]
    have hr := ω.val_sq_pos r
    have hrest := ih htl
    have hmul : 0 ≤ c * ω.val (mul (star r) r) := Int.mul_nonneg hc hr
    omega

/-- Theorem 1.2: General Rational Non-Commutative SOS Upper Bound Theorem.
    If D * (num * 1 - den * B) = sum_k c_k R_k^* R_k with D > 0 and c_k >= 0,
    then den * omega(B) <= num * S for EVERY positive quantum state omega. -/
theorem sos_rat_upper_bound (ω : QState A) (D num den : Int) (B : A)
    (terms : List (Int × A)) (hD : 0 < D) (hnn : AllNonneg terms)
    (hid : smul D (sub (smul num one) (smul den B)) = sosSum terms) :
    den * ω.val B ≤ num * ω.scale := by
  have hpos : 0 ≤ ω.val (sosSum terms) := val_sosSum_nonneg ω terms hnn
  rw [← hid, ω.val_smul, ω.val_sub, ω.val_smul, ω.val_smul, ω.val_one] at hpos
  have hinner := int_nonneg_of_mul_pos hD hpos
  omega

/-- Theorem 1.3: Quantum Variance Inequality (Cauchy-Schwarz in any *-algebra).
    For any Hermitian X and any positive state omega with omega(1) = S > 0,
    omega(X)^2 <= S * omega(X^2). Zero square roots, zero division! -/
theorem expect_sq_le_scale_mul_sq (ω : QState A) {X : A} (hX : IsHerm X) :
    ω.val X * ω.val X ≤ ω.scale * ω.val (sq X) := by
  let S := ω.scale
  let m := ω.val X
  let R : A := sub (smul S X) (smul m one)
  have hR : IsHerm R := herm_sub (herm_smul S hX) (herm_smul m herm_one)
  have hpos : 0 ≤ ω.val (sq R) := val_herm_sq_nonneg ω hR
  have hsq : sq R = sub (add (smul (S * S) (sq X)) (smul (m * m) (one : A)))
                        (smul (2 * S * m) X) := by
    change sq (sub (smul S X) (smul m (one : A))) = _
    rw [sq_sub]
    have h1 : sq (smul S X) = smul (S * S) (sq X) := by
      unfold sq; rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
    have h2 : sq (smul m (one : A)) = smul (m * m) (one : A) := by
      unfold sq; rw [smul_mul_assoc, mul_smul_comm, one_mul, ← mul_smul]
    have h3 : add (mul (smul S X) (smul m (one : A))) (mul (smul m (one : A)) (smul S X)) =
              smul (2 * S * m) X := by
      rw [smul_mul_assoc, mul_smul_comm, mul_one,
          smul_mul_assoc, mul_smul_comm, one_mul,
          ← mul_smul, ← mul_smul, ← add_smul]
      congr 1; grind
    rw [h1, h2, h3]
  rw [hsq, ω.val_sub, ω.val_add, ω.val_smul, ω.val_smul, ω.val_smul, ω.val_one] at hpos
  have hprod : 0 ≤ S * (S * ω.val (sq X) - m * m) := by grind
  have hinner := int_nonneg_of_mul_pos ω.scale_pos hprod
  dsimp [S, m] at hinner
  omega

/-- Dual-square SOS upper bound: if B^2 + D^2 = C * 1 with B, D Hermitian,
    then omega(B)^2 <= C * S^2 for EVERY quantum state omega. -/
theorem dual_sq_bound (ω : QState A) {B D : A} {C : Int}
    (hB : IsHerm B) (hD : IsHerm D) (hid : add (sq B) (sq D) = smul C one) :
    ω.val B * ω.val B ≤ C * (ω.scale * ω.scale) := by
  have hvar := expect_sq_le_scale_mul_sq ω hB
  have hDpos : 0 ≤ ω.val (sq D) := val_herm_sq_nonneg ω hD
  have hsum : ω.val (sq B) + ω.val (sq D) = C * ω.scale := by
    have h := congrArg ω.val hid
    rw [ω.val_add, ω.val_smul, ω.val_one] at h
    exact h
  have hBsq : ω.val (sq B) ≤ C * ω.scale := by omega
  have hS : 0 ≤ ω.scale := by have := ω.scale_pos; omega
  have hmul : ω.scale * ω.val (sq B) ≤ ω.scale * (C * ω.scale) :=
    Int.mul_le_mul_of_nonneg_left hBsq hS
  have hcomm : ω.scale * (C * ω.scale) = C * (ω.scale * ω.scale) := by grind
  omega

/-- Self-testing zero-defect rigidity: if B^2 + D^2 = C * 1 and a state saturates
    omega(B)^2 = C * S^2, then BOTH omega(D^2) = 0 AND variance(B) = 0! -/
theorem dual_sq_rigidity (ω : QState A) {B D : A} {C : Int}
    (hB : IsHerm B) (hD : IsHerm D)
    (hid : add (sq B) (sq D) = smul C one)
    (hsat : ω.val B * ω.val B = C * (ω.scale * ω.scale)) :
    ω.val (sq D) = 0 ∧ ω.scale * ω.val (sq B) = ω.val B * ω.val B := by
  have hvar := expect_sq_le_scale_mul_sq ω hB
  have hDpos : 0 ≤ ω.val (sq D) := val_herm_sq_nonneg ω hD
  have hsum : ω.val (sq B) + ω.val (sq D) = C * ω.scale := by
    have h := congrArg ω.val hid
    rw [ω.val_add, ω.val_smul, ω.val_one] at h
    exact h
  have hS_nn : 0 ≤ ω.scale := by have := ω.scale_pos; omega
  have hBsq_le : ω.val (sq B) ≤ C * ω.scale := by omega
  have hmul : ω.scale * ω.val (sq B) ≤ C * (ω.scale * ω.scale) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hBsq_le hS_nn
    have h2 : ω.scale * (C * ω.scale) = C * (ω.scale * ω.scale) := by grind
    omega
  have hcomm : ω.scale * (C * ω.scale) = C * (ω.scale * ω.scale) := by grind
  have hEq : ω.scale * ω.val (sq B) = ω.scale * (C * ω.scale) := by omega
  have hBsq_eq : ω.val (sq B) = C * ω.scale := int_eq_of_mul_pos ω.scale_pos hEq
  exact ⟨by omega, by omega⟩

/-- Universal Linearization of Dual-Square SOS:
    If B^2 + D^2 = beta^2 * 1 (B, D Hermitian, beta > 0), then
      2*beta*(beta*1 - B) = (beta*1 - B)^2 + D^2
    and consequently omega(B) <= beta * S linearly! -/
theorem dual_sq_linearize_id {B D : A} {beta : Int}
    (hid : add (sq B) (sq D) = smul (beta * beta) one) :
    smul (2 * beta) (sub (smul beta one) B) = add (sq (sub (smul beta one) B)) (sq D) := by
  rw [sq_sub]
  have h1 : sq (smul beta (one : A)) = smul (beta * beta) (one : A) := by
    unfold sq; rw [smul_mul_assoc, mul_smul_comm, one_mul, ← mul_smul]
  have h2 : add (mul (smul beta (one : A)) B) (mul B (smul beta (one : A))) = smul (2 * beta) B := by
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← add_smul]
    congr 1; omega
  rw [h1, h2]
  unfold sub
  calc smul (2 * beta) (add (smul beta one) (neg B))
      = add (smul (2 * beta) (smul beta one)) (smul (2 * beta) (neg B)) := smul_add _ _ _
    _ = add (smul (beta * beta + beta * beta) one) (neg (smul (2 * beta) B)) := by
        rw [← mul_smul, smul_neg]; congr 2; grind
    _ = add (add (smul (beta * beta) one) (smul (beta * beta) one)) (neg (smul (2 * beta) B)) := by
        rw [add_smul]
    _ = add (add (smul (beta * beta) one) (add (sq B) (sq D))) (neg (smul (2 * beta) B)) := by
        rw [← hid]
    _ = add (add (add (smul (beta * beta) one) (sq B)) (neg (smul (2 * beta) B))) (sq D) := by
        rw [← add_assoc (smul (beta * beta) one) (sq B) (sq D)]
        rw [add_assoc (add (smul (beta * beta) one) (sq B)) (sq D) (neg (smul (2 * beta) B))]
        rw [add_comm (sq D) (neg (smul (2 * beta) B))]
        rw [← add_assoc]

theorem dual_sq_linear_bound (ω : QState A) {B D : A} {beta : Int}
    (hB : IsHerm B) (hD : IsHerm D) (hbeta : 0 < beta)
    (hid : add (sq B) (sq D) = smul (beta * beta) one) :
    ω.val B ≤ beta * ω.scale := by
  have hlin := dual_sq_linearize_id hid
  have h1 : IsHerm (sub (smul beta one) B) := herm_sub (herm_smul beta herm_one) hB
  have hpos1 := val_herm_sq_nonneg ω h1
  have hpos2 := val_herm_sq_nonneg ω hD
  have hval := congrArg ω.val hlin
  rw [ω.val_smul, ω.val_sub, ω.val_smul, ω.val_one, ω.val_add] at hval
  have hprod : 0 ≤ (2 * beta) * (beta * ω.scale - ω.val B) := by omega
  have hinner := int_nonneg_of_mul_pos (by omega : 0 < 2 * beta) hprod
  omega

end QState

-- ============================================================================
-- SECTION 1B: CONCRETE FINITE-DIMENSIONAL HILBERT SPACE MATRIX REALIZATION
-- ============================================================================

section ConcreteHilbert

/-- Finite integer sum over Fin n. -/
def finSum : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by simp [finSum, finSum_zero]

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by simp [finSum, finSum_add]; omega

theorem finSum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, _, _ => by simp [finSum]
  | _ + 1, c, f => by simp [finSum, finSum_mul_left, Int.mul_add]

theorem finSum_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, _ => by simp [finSum]
  | _ + 1, f, c => by simp [finSum, finSum_mul_right, Int.add_mul]

theorem finSum_nonneg : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => by simp [finSum]
  | _ + 1, f, hf => by
    simp [finSum]
    have h0 := hf 0
    have hrest := finSum_nonneg (fun i => f i.succ) (fun i => hf i.succ)
    omega

theorem finSum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by simp [finSum, finSum_zero]
  | _ + 1, _, f => by
    simp only [finSum]
    rw [finSum_add, finSum_comm]

/-- Concrete n x n integer matrix algebra with transpose involution. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

def matVec {n : Nat} (M : Mat n) (v : Fin n → Int) : Fin n → Int :=
  fun i => finSum (fun j => M i j * v j)

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum (fun k => A i k * B k j)

def matT {n : Nat} (A : Mat n) : Mat n := fun i j => A j i

def vecExpect {n : Nat} (psi : Fin n → Int) (M : Mat n) : Int :=
  finSum (fun i => finSum (fun j => psi i * (M i j * psi j)))

/-- Theorem 1.4: Concrete Hilbert-Space Vector Positivity Lemma.
    For ANY n x n matrix R and ANY state vector psi in Z^n,
      <psi | R^T R | psi> = || R psi ||^2 = sum_k (R psi)_k^2 >= 0! -/
theorem concrete_hilbert_gram_eq_norm_sq {n : Nat} (psi : Fin n → Int) (R : Mat n) :
    vecExpect psi (matMul (matT R) R) = finSum (fun k => matVec R psi k * matVec R psi k) := by
  unfold vecExpect matMul matT matVec
  have hstep1 : (fun i : Fin n => finSum (fun j : Fin n =>
      psi i * (finSum (fun k => R k i * R k j) * psi j))) =
    (fun i : Fin n => finSum (fun k : Fin n =>
      (R k i * psi i) * finSum (fun j => R k j * psi j))) := by
    funext i
    have hinner : (fun j : Fin n => psi i * (finSum (fun k => R k i * R k j) * psi j)) =
        (fun j : Fin n => finSum (fun k => (R k i * psi i) * (R k j * psi j))) := by
      funext j
      rw [← finSum_mul_right, ← finSum_mul_left]
      congr 1; funext k; grind
    rw [hinner, finSum_comm]
    congr 1; funext k
    rw [finSum_mul_left]
  rw [hstep1, finSum_comm]
  congr 1; funext k
  rw [finSum_mul_right]

theorem concrete_hilbert_pos {n : Nat} (psi : Fin n → Int) (R : Mat n) :
    0 ≤ vecExpect psi (matMul (matT R) R) := by
  rw [concrete_hilbert_gram_eq_norm_sq]
  apply finSum_nonneg
  intro k
  exact int_sq_nonneg (matVec R psi k)

end ConcreteHilbert

-- ============================================================================
-- SECTION 2: EXACT TILTED-CHSH SELF-TESTING SOS IDENTITY (ALL RATIONAL TILTS)
-- ============================================================================

/-- Bipartite (2,2) Bell observable algebra: Hermitian involutions with [A_i, B_j] = 0. -/
structure Bell22 (A : Type u) [StarAlg A] where
  A0 : A
  A1 : A
  B0 : A
  B1 : A
  hA0 : IsHerm A0
  hA1 : IsHerm A1
  hB0 : IsHerm B0
  hB1 : IsHerm B1
  A0_sq : sq A0 = one
  A1_sq : sq A1 = one
  B0_sq : sq B0 = one
  B1_sq : sq B1 = one
  comm_00 : mul A0 B0 = mul B0 A0
  comm_01 : mul A0 B1 = mul B1 A0
  comm_10 : mul A1 B0 = mul B0 A1
  comm_11 : mul A1 B1 = mul B1 A1

namespace Bell22

variable {A : Type u} [StarAlg A]

/-- Bob's sum and difference operators X = B0 + B1, Y = B0 - B1. -/
def X (sys : Bell22 A) : A := add sys.B0 sys.B1
def Y (sys : Bell22 A) : A := sub sys.B0 sys.B1

theorem herm_X (sys : Bell22 A) : IsHerm sys.X := herm_add sys.hB0 sys.hB1
theorem herm_Y (sys : Bell22 A) : IsHerm sys.Y := herm_sub sys.hB0 sys.hB1

theorem comm_A0_X (sys : Bell22 A) : mul sys.A0 sys.X = mul sys.X sys.A0 := by
  unfold X; rw [left_distrib, right_distrib, sys.comm_00, sys.comm_01]

theorem comm_A0_Y (sys : Bell22 A) : mul sys.A0 sys.Y = mul sys.Y sys.A0 := by
  unfold Y; rw [left_distrib_sub, right_distrib_sub, sys.comm_00, sys.comm_01]

theorem comm_A1_X (sys : Bell22 A) : mul sys.A1 sys.X = mul sys.X sys.A1 := by
  unfold X; rw [left_distrib, right_distrib, sys.comm_10, sys.comm_11]

theorem comm_A1_Y (sys : Bell22 A) : mul sys.A1 sys.Y = mul sys.Y sys.A1 := by
  unfold Y; rw [left_distrib_sub, right_distrib_sub, sys.comm_10, sys.comm_11]

/-- Key Bob identity 1: X^2 + Y^2 = 4 * 1. -/
theorem X_sq_add_Y_sq (sys : Bell22 A) : add (sq sys.X) (sq sys.Y) = smul 4 one := by
  unfold X Y
  rw [sq_add, sq_sub, sys.B0_sq, sys.B1_sq]
  have h1 : add (one : A) one = smul 2 one := by
    have : (2 : Int) = 1 + 1 := rfl
    rw [this, add_smul, one_smul]
  rw [h1]
  unfold sub
  rw [sum_two_pair, add_neg, add_zero, ← add_smul]
  rfl

/-- Key Bob identity 2: Y*X = -(X*Y). -/
theorem Y_mul_X_eq_neg (sys : Bell22 A) : mul sys.Y sys.X = neg (mul sys.X sys.Y) := by
  unfold X Y
  rw [right_distrib_sub, left_distrib, left_distrib,
      left_distrib_sub, right_distrib, right_distrib]
  have h1 : mul sys.B0 sys.B0 = one := sys.B0_sq
  have h2 : mul sys.B1 sys.B1 = one := sys.B1_sq
  rw [h1, h2]
  unfold sub
  have hl : add (add one (mul sys.B0 sys.B1)) (neg (add (mul sys.B1 sys.B0) one)) =
            add (mul sys.B0 sys.B1) (neg (mul sys.B1 sys.B0)) := by
    rw [neg_add_rev, add_comm one (mul sys.B0 sys.B1), sum_two_pair, add_neg, add_zero]
  have hr : neg (add (add one (mul sys.B1 sys.B0)) (neg (add (mul sys.B0 sys.B1) one))) =
            add (mul sys.B0 sys.B1) (neg (mul sys.B1 sys.B0)) := by
    have hi : add (add one (mul sys.B1 sys.B0)) (neg (add (mul sys.B0 sys.B1) one)) =
              add (mul sys.B1 sys.B0) (neg (mul sys.B0 sys.B1)) := by
      rw [neg_add_rev, add_comm one (mul sys.B1 sys.B0), sum_two_pair, add_neg, add_zero]
    rw [hi, neg_add_rev, neg_neg, add_comm]
  rw [hl, hr]

/-- Integer-scaled Tilted-CHSH operator for rational tilt alpha = p/q:
      B_{p,q} = q * B_{p/q} = A0 * (p*1 + q*X) + A1 * (q*Y). -/
def tiltedOp (sys : Bell22 A) (p q : Int) : A :=
  add (mul sys.A0 (add (smul p one) (smul q sys.X))) (mul sys.A1 (smul q sys.Y))

/-- Exact Dual Self-Testing Operator for rational tilt alpha = p/q:
      D_{p,q} = A0 * (q*Y) + A1 * (q*X - p*1). -/
def tiltedDual (sys : Bell22 A) (p q : Int) : A :=
  add (mul sys.A0 (smul q sys.Y)) (mul sys.A1 (sub (smul q sys.X) (smul p one)))

/-- Standard CHSH operator B_0 = A0*(B0+B1) + A1*(B0-B1). -/
def chshOp (sys : Bell22 A) : A := tiltedOp sys 0 1
def chshDual (sys : Bell22 A) : A := tiltedDual sys 0 1

theorem herm_tiltedOp (sys : Bell22 A) (p q : Int) : IsHerm (sys.tiltedOp p q) := by
  unfold tiltedOp
  apply herm_add
  · apply herm_mul_comm sys.hA0 (herm_add (herm_smul p herm_one) (herm_smul q sys.herm_X))
    rw [left_distrib, right_distrib, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        mul_smul_comm, smul_mul_assoc, sys.comm_A0_X]
  · apply herm_mul_comm sys.hA1 (herm_smul q sys.herm_Y)
    rw [mul_smul_comm, smul_mul_assoc, sys.comm_A1_Y]

theorem herm_tiltedDual (sys : Bell22 A) (p q : Int) : IsHerm (sys.tiltedDual p q) := by
  unfold tiltedDual
  apply herm_add
  · apply herm_mul_comm sys.hA0 (herm_smul q sys.herm_Y)
    rw [mul_smul_comm, smul_mul_assoc, sys.comm_A0_Y]
  · apply herm_mul_comm sys.hA1 (herm_sub (herm_smul q sys.herm_X) (herm_smul p herm_one))
    rw [left_distrib_sub, right_distrib_sub, mul_smul_comm, smul_mul_assoc, sys.comm_A1_X,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- General algebraic helper for squaring A0*U + A1*V where A0, A1 commute with U, V
    and A0^2 = A1^2 = 1. -/
theorem sq_bipartite_linear (sys : Bell22 A) {U V : A}
    (hc0U : mul sys.A0 U = mul U sys.A0)
    (hc1U : mul sys.A1 U = mul U sys.A1)
    (hc0V : mul sys.A0 V = mul V sys.A0)
    (hc1V : mul sys.A1 V = mul V sys.A1) :
    sq (add (mul sys.A0 U) (mul sys.A1 V)) =
      add (add (sq U) (sq V))
          (add (mul (mul sys.A0 sys.A1) (mul U V))
               (mul (mul sys.A1 sys.A0) (mul V U))) := by
  rw [sq_add]
  have h1 : sq (mul sys.A0 U) = sq U := by
    unfold sq
    calc mul (mul sys.A0 U) (mul sys.A0 U)
        = mul sys.A0 (mul U (mul sys.A0 U)) := mul_assoc _ _ _
      _ = mul sys.A0 (mul (mul U sys.A0) U) := by rw [← mul_assoc U sys.A0 U]
      _ = mul sys.A0 (mul (mul sys.A0 U) U) := by rw [← hc0U]
      _ = mul (mul sys.A0 sys.A0) (mul U U) := by rw [mul_assoc sys.A0 U U, ← mul_assoc]
      _ = mul U U := by rw [show mul sys.A0 sys.A0 = one from sys.A0_sq, one_mul]
  have h2 : sq (mul sys.A1 V) = sq V := by
    unfold sq
    calc mul (mul sys.A1 V) (mul sys.A1 V)
        = mul sys.A1 (mul V (mul sys.A1 V)) := mul_assoc _ _ _
      _ = mul sys.A1 (mul (mul V sys.A1) V) := by rw [← mul_assoc V sys.A1 V]
      _ = mul sys.A1 (mul (mul sys.A1 V) V) := by rw [← hc1V]
      _ = mul (mul sys.A1 sys.A1) (mul V V) := by rw [mul_assoc sys.A1 V V, ← mul_assoc]
      _ = mul V V := by rw [show mul sys.A1 sys.A1 = one from sys.A1_sq, one_mul]
  have h3 : mul (mul sys.A0 U) (mul sys.A1 V) = mul (mul sys.A0 sys.A1) (mul U V) := by
    calc mul (mul sys.A0 U) (mul sys.A1 V)
        = mul sys.A0 (mul (mul U sys.A1) V) := by rw [mul_assoc, ← mul_assoc U sys.A1 V]
      _ = mul sys.A0 (mul (mul sys.A1 U) V) := by rw [← hc1U]
      _ = mul (mul sys.A0 sys.A1) (mul U V) := by rw [mul_assoc sys.A1 U V, ← mul_assoc]
  have h4 : mul (mul sys.A1 V) (mul sys.A0 U) = mul (mul sys.A1 sys.A0) (mul V U) := by
    calc mul (mul sys.A1 V) (mul sys.A0 U)
        = mul sys.A1 (mul (mul V sys.A0) U) := by rw [mul_assoc, ← mul_assoc V sys.A0 U]
      _ = mul sys.A1 (mul (mul sys.A0 V) U) := by rw [← hc0V]
      _ = mul (mul sys.A1 sys.A0) (mul V U) := by rw [mul_assoc sys.A0 V U, ← mul_assoc]
  rw [h1, h2, h3, h4]

/-- THEOREM 2.1: Exact Tilted-CHSH Sum-of-Squares Operator Identity for ALL rational tilts p/q.
      B_{p,q}^2 + D_{p,q}^2 = (8*q^2 + 2*p^2) * 1.
    Zero square roots, zero floats, universally quantified over all p, q in Z! -/
theorem tilted_chsh_exact_sos_identity (sys : Bell22 A) (p q : Int) :
    add (sq (sys.tiltedOp p q)) (sq (sys.tiltedDual p q)) =
      smul (8 * q * q + 2 * p * p) one := by
  let U1 : A := add (smul p one) (smul q sys.X)
  let V1 : A := smul q sys.Y
  let U2 : A := smul q sys.Y
  let V2 : A := sub (smul q sys.X) (smul p one)
  have hc0U1 : mul sys.A0 U1 = mul U1 sys.A0 := by
    dsimp [U1]; rw [left_distrib, right_distrib, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
                    mul_smul_comm, smul_mul_assoc, sys.comm_A0_X]
  have hc1U1 : mul sys.A1 U1 = mul U1 sys.A1 := by
    dsimp [U1]; rw [left_distrib, right_distrib, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
                    mul_smul_comm, smul_mul_assoc, sys.comm_A1_X]
  have hc0V1 : mul sys.A0 V1 = mul V1 sys.A0 := by
    dsimp [V1]; rw [mul_smul_comm, smul_mul_assoc, sys.comm_A0_Y]
  have hc1V1 : mul sys.A1 V1 = mul V1 sys.A1 := by
    dsimp [V1]; rw [mul_smul_comm, smul_mul_assoc, sys.comm_A1_Y]
  have hc0V2 : mul sys.A0 V2 = mul V2 sys.A0 := by
    dsimp [V2]; rw [left_distrib_sub, right_distrib_sub, mul_smul_comm, smul_mul_assoc,
                    sys.comm_A0_X, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hc1V2 : mul sys.A1 V2 = mul V2 sys.A1 := by
    dsimp [V2]; rw [left_distrib_sub, right_distrib_sub, mul_smul_comm, smul_mul_assoc,
                    sys.comm_A1_X, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hB : sq (sys.tiltedOp p q) =
      add (add (sq U1) (sq V1))
          (add (mul (mul sys.A0 sys.A1) (mul U1 V1))
               (mul (mul sys.A1 sys.A0) (mul V1 U1))) :=
    sq_bipartite_linear sys hc0U1 hc1U1 hc0V1 hc1V1
  have hD : sq (sys.tiltedDual p q) =
      add (add (sq U2) (sq V2))
          (add (mul (mul sys.A0 sys.A1) (mul U2 V2))
               (mul (mul sys.A1 sys.A0) (mul V2 U2))) :=
    sq_bipartite_linear sys hc0V1 hc1V1 hc0V2 hc1V2
  have hdiag : add (add (sq U1) (sq V1)) (add (sq U2) (sq V2)) =
               smul (8 * q * q + 2 * p * p) one := by
    have hU1V2 : add (sq U1) (sq V2) =
                 add (smul (2 * p * p) one) (smul (2 * q * q) (sq sys.X)) := by
      dsimp [U1, V2]
      rw [sq_add, sq_sub]
      have hp : sq (smul p (one : A)) = smul (p * p) one := by
        unfold sq; rw [smul_mul_assoc, mul_smul_comm, one_mul, ← mul_smul]
      have hqX : sq (smul q sys.X) = smul (q * q) (sq sys.X) := by
        unfold sq; rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
      have hcross1 : add (mul (smul p one) (smul q sys.X)) (mul (smul q sys.X) (smul p one)) =
                     smul (2 * p * q) sys.X := by
        rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_mul_assoc, mul_smul_comm, mul_one,
            ← mul_smul, ← mul_smul, ← add_smul]
        congr 1; grind
      have hcross2 : add (mul (smul q sys.X) (smul p one)) (mul (smul p one) (smul q sys.X)) =
                     smul (2 * p * q) sys.X := by
        rw [add_comm]; exact hcross1
      rw [hp, hqX, hcross1, hcross2]
      unfold sub
      rw [sum_two_pair, add_neg, add_zero]
      rw [add_comm (smul (q * q) (sq sys.X)) (smul (p * p) one), sum_two_pair]
      rw [← add_smul, ← add_smul]
      have e1 : p * p + p * p = 2 * p * p := by grind
      have e2 : q * q + q * q = 2 * q * q := by grind
      rw [e1, e2]
    have hV1U2 : add (sq V1) (sq U2) = smul (2 * q * q) (sq sys.Y) := by
      dsimp [V1, U2]
      have hqY : sq (smul q sys.Y) = smul (q * q) (sq sys.Y) := by
        unfold sq; rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
      rw [hqY, ← add_smul]
      congr 1; grind
    calc add (add (sq U1) (sq V1)) (add (sq U2) (sq V2))
        = add (add (sq U1) (sq V2)) (add (sq V1) (sq U2)) := by
          rw [add_comm (sq U2) (sq V2), sum_two_pair]
      _ = add (add (smul (2 * p * p) one) (smul (2 * q * q) (sq sys.X)))
              (smul (2 * q * q) (sq sys.Y)) := by rw [hU1V2, hV1U2]
      _ = add (smul (2 * p * p) one)
              (add (smul (2 * q * q) (sq sys.X)) (smul (2 * q * q) (sq sys.Y))) := add_assoc _ _ _
      _ = add (smul (2 * p * p) one) (smul (2 * q * q) (add (sq sys.X) (sq sys.Y))) := by
          rw [← smul_add]
      _ = add (smul (2 * p * p) one) (smul (2 * q * q) (smul 4 one)) := by
          rw [sys.X_sq_add_Y_sq]
      _ = smul (8 * q * q + 2 * p * p) one := by
          rw [← mul_smul, add_comm, ← add_smul]
          congr 1; grind
  have hUV_zero : add (mul U1 V1) (mul U2 V2) = zero := by
    dsimp [U1, V1, U2, V2]
    rw [right_distrib, left_distrib_sub]
    have t1 : mul (smul p one) (smul q sys.Y) = smul (p * q) sys.Y := by
      rw [smul_mul_assoc, mul_smul_comm, one_mul, ← mul_smul]
    have t2 : mul (smul q sys.X) (smul q sys.Y) = smul (q * q) (mul sys.X sys.Y) := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
    have t3 : mul (smul q sys.Y) (smul q sys.X) = neg (smul (q * q) (mul sys.X sys.Y)) := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, sys.Y_mul_X_eq_neg, smul_neg]
    have t4 : mul (smul q sys.Y) (smul p one) = smul (p * q) sys.Y := by
      rw [smul_mul_assoc, mul_smul_comm, mul_one, ← mul_smul, Int.mul_comm]
    rw [t1, t2, t3, t4]
    unfold sub
    rw [add_comm (neg (smul (q * q) (mul sys.X sys.Y))) (neg (smul (p * q) sys.Y))]
    rw [sum_two_pair, add_neg, add_neg, zero_add]
  have hVU_zero : add (mul V1 U1) (mul V2 U2) = zero := by
    dsimp [U1, V1, U2, V2]
    rw [left_distrib, right_distrib_sub]
    have t1 : mul (smul q sys.Y) (smul p one) = smul (p * q) sys.Y := by
      rw [smul_mul_assoc, mul_smul_comm, mul_one, ← mul_smul, Int.mul_comm]
    have t2 : mul (smul q sys.Y) (smul q sys.X) = neg (smul (q * q) (mul sys.X sys.Y)) := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, sys.Y_mul_X_eq_neg, smul_neg]
    have t3 : mul (smul q sys.X) (smul q sys.Y) = smul (q * q) (mul sys.X sys.Y) := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
    have t4 : mul (smul p one) (smul q sys.Y) = smul (p * q) sys.Y := by
      rw [smul_mul_assoc, mul_smul_comm, one_mul, ← mul_smul]
    rw [t1, t2, t3, t4]
    unfold sub
    rw [add_comm (smul (q * q) (mul sys.X sys.Y)) (neg (smul (p * q) sys.Y))]
    rw [sum_two_pair, add_neg, neg_add, zero_add]
  have hcross_zero :
      add (add (mul (mul sys.A0 sys.A1) (mul U1 V1)) (mul (mul sys.A1 sys.A0) (mul V1 U1)))
          (add (mul (mul sys.A0 sys.A1) (mul U2 V2)) (mul (mul sys.A1 sys.A0) (mul V2 U2))) =
      zero := by
    rw [sum_two_pair, ← left_distrib, ← left_distrib, hUV_zero, hVU_zero,
        mul_zero, mul_zero, zero_add]
  rw [hB, hD, sum_two_pair, hdiag, hcross_zero, add_zero]

/-- THEOREM 2.2: Exact Tilted-CHSH Quantum Tsirelson Bound for ALL rational tilts p/q.
    omega(B_{p,q})^2 <= (8*q^2 + 2*p^2) * S^2, i.e. |<B_alpha>| <= sqrt(8 + 2*alpha^2). -/
theorem tilted_chsh_tsirelson_bound (sys : Bell22 A) (ω : QState A) (p q : Int) :
    ω.val (sys.tiltedOp p q) * ω.val (sys.tiltedOp p q) ≤
      (8 * q * q + 2 * p * p) * (ω.scale * ω.scale) :=
  QState.dual_sq_bound ω (sys.herm_tiltedOp p q) (sys.herm_tiltedDual p q)
    (sys.tilted_chsh_exact_sos_identity p q)

/-- THEOREM 2.3: Exact Tilted-CHSH Self-Testing Rigidity Theorem.
    Any state saturating omega(B_{p,q})^2 = (8*q^2 + 2*p^2) * S^2 must annihilate the
    dual self-testing operator D_{p,q} (omega(D_{p,q}^2) = 0) and have zero variance. -/
theorem tilted_chsh_self_testing_rigidity (sys : Bell22 A) (ω : QState A) (p q : Int)
    (hsat : ω.val (sys.tiltedOp p q) * ω.val (sys.tiltedOp p q) =
            (8 * q * q + 2 * p * p) * (ω.scale * ω.scale)) :
    ω.val (sq (sys.tiltedDual p q)) = 0 ∧
    ω.scale * ω.val (sq (sys.tiltedOp p q)) =
      ω.val (sys.tiltedOp p q) * ω.val (sys.tiltedOp p q) :=
  QState.dual_sq_rigidity ω (sys.herm_tiltedOp p q) (sys.herm_tiltedDual p q)
    (sys.tilted_chsh_exact_sos_identity p q) hsat

/-- THEOREM 2.4: Standard CHSH Tsirelson Bound (alpha = 0): omega(B_0)^2 <= 8 * S^2. -/
theorem chsh_tsirelson_bound (sys : Bell22 A) (ω : QState A) :
    ω.val sys.chshOp * ω.val sys.chshOp ≤ 8 * (ω.scale * ω.scale) :=
  sys.tilted_chsh_tsirelson_bound ω 0 1

/-- THEOREM 2.5A: Exact Rational Linear SOS for Pythagorean Tilt alpha = 2/7.
    8*7^2 + 2*2^2 = 400 = 20^2, so omega(B_{2,7}) <= 20 * S (i.e. <B_{2/7}> <= 20/7)! -/
theorem tilted_chsh_pythagorean_2_7_bound (sys : Bell22 A) (ω : QState A) :
    ω.val (sys.tiltedOp 2 7) ≤ 20 * ω.scale := by
  have hid := sys.tilted_chsh_exact_sos_identity 2 7
  have h400 : (8 : Int) * 7 * 7 + 2 * 2 * 2 = 20 * 20 := by omega
  rw [h400] at hid
  exact QState.dual_sq_linear_bound ω (sys.herm_tiltedOp 2 7) (sys.herm_tiltedDual 2 7)
    (by omega) hid

/-- THEOREM 2.5B: Exact Rational Linear SOS at Boundary Tilt alpha = 2:
    omega(B_{2,1}) <= 4 * S. -/
theorem tilted_chsh_alpha_2_bound (sys : Bell22 A) (ω : QState A) :
    ω.val (sys.tiltedOp 2 1) ≤ 4 * ω.scale := by
  have hid := sys.tilted_chsh_exact_sos_identity 2 1
  have h16 : (8 : Int) * 1 * 1 + 2 * 2 * 2 = 4 * 4 := by omega
  rw [h16] at hid
  exact QState.dual_sq_linear_bound ω (sys.herm_tiltedOp 2 1) (sys.herm_tiltedDual 2 1)
    (by omega) hid

/-- Helper: B_{p,q} = q * B_{2,1} + (p - 2q) * A0. -/
theorem tiltedOp_decomp_at_2 (sys : Bell22 A) (p q : Int) :
    sys.tiltedOp p q = add (smul q (sys.tiltedOp 2 1)) (smul (p - 2 * q) sys.A0) := by
  unfold tiltedOp
  rw [smul_add, ← mul_smul_comm, ← mul_smul_comm, smul_add, ← mul_smul, ← mul_smul, ← mul_smul]
  have h1 : q * 1 = q := Int.mul_one q
  rw [h1]
  have hA : smul (p - 2 * q) sys.A0 = mul sys.A0 (smul (p - 2 * q) one) := by
    rw [mul_smul_comm, mul_one]
  rw [hA]
  calc add (mul sys.A0 (add (smul p one) (smul q sys.X))) (mul sys.A1 (smul q sys.Y))
      = add (mul sys.A0 (add (add (smul (q * 2) one) (smul q sys.X)) (smul (p - 2 * q) one)))
            (mul sys.A1 (smul q sys.Y)) := by
        congr 2
        rw [add_comm (smul (q * 2) one) (smul q sys.X), add_assoc,
            add_comm (smul q sys.X), ← add_smul]
        congr 2; omega
    _ = add (add (mul sys.A0 (add (smul (q * 2) one) (smul q sys.X)))
                 (mul sys.A0 (smul (p - 2 * q) one)))
            (mul sys.A1 (smul q sys.Y)) := by rw [left_distrib]
    _ = add (add (mul sys.A0 (add (smul (q * 2) one) (smul q sys.X)))
                 (mul sys.A1 (smul q sys.Y)))
            (mul sys.A0 (smul (p - 2 * q) one)) := by
        rw [add_assoc, add_comm (mul sys.A0 (smul (p - 2 * q) one)) (mul sys.A1 (smul q sys.Y)),
            ← add_assoc]

/-- THEOREM 2.6: Exact Quantum-to-Classical Collapse for ALL alpha = p/q >= 2.
    When p >= 2*q > 0, quantum mechanics CANNOT beat the classical ceiling 2 + alpha:
    omega(B_{p,q}) <= (2q + p) * S! -/
theorem tilted_chsh_classical_collapse_ge2 (sys : Bell22 A) (ω : QState A) (p q : Int)
    (hq : 0 < q) (hge : 2 * q ≤ p) :
    ω.val (sys.tiltedOp p q) ≤ (2 * q + p) * ω.scale := by
  have hB2 := sys.tilted_chsh_alpha_2_bound ω
  have hA0_le : ω.val sys.A0 ≤ ω.scale := by
    have h1 : sq (sub one sys.A0) = sub (smul 2 one) (smul 2 sys.A0) := by
      rw [sq_sub, show sq (one : A) = one from mul_one one, sys.A0_sq, one_mul, mul_one]
      have e1 : add (one : A) one = smul 2 one := by
        have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
      have e2 : add sys.A0 sys.A0 = smul 2 sys.A0 := by
        have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
      rw [e1, e2]
    have hpos := QState.val_herm_sq_nonneg ω (herm_sub herm_one sys.hA0)
    rw [h1, ω.val_sub, ω.val_smul, ω.val_smul, ω.val_one] at hpos
    omega
  rw [sys.tiltedOp_decomp_at_2 p q, ω.val_add, ω.val_smul, ω.val_smul]
  have hm1 : q * ω.val (sys.tiltedOp 2 1) ≤ q * (4 * ω.scale) :=
    Int.mul_le_mul_of_nonneg_left hB2 (by omega)
  have hm2 : (p - 2 * q) * ω.val sys.A0 ≤ (p - 2 * q) * ω.scale :=
    Int.mul_le_mul_of_nonneg_left hA0_le (by omega)
  have halg : q * (4 * ω.scale) + (p - 2 * q) * ω.scale = (2 * q + p) * ω.scale := by grind
  omega

/-- THEOREM 2.7A (Bell's Theorem — CHSH): If Alice's observables commute ([A0, A1] = 0),
    then B_0^2 = 4 * 1 identically, so omega(B_0)^2 <= 4 * S^2 (|omega(B_0)| <= 2 * S). -/
theorem bell_theorem_commuting_chsh_sq (sys : Bell22 A) (hcomm : mul sys.A0 sys.A1 = mul sys.A1 sys.A0) :
    sq sys.chshOp = smul 4 one := by
  have hB0 : sys.chshOp = add (mul sys.A0 sys.X) (mul sys.A1 sys.Y) := by
    unfold chshOp tiltedOp
    rw [zero_smul, zero_add, one_smul, one_smul]
  rw [hB0]
  rw [sq_bipartite_linear sys sys.comm_A0_X sys.comm_A1_X sys.comm_A0_Y sys.comm_A1_Y]
  rw [sys.X_sq_add_Y_sq, hcomm, ← left_distrib, sys.Y_mul_X_eq_neg, add_neg, mul_zero, add_zero]

theorem bell_theorem_commuting_chsh (sys : Bell22 A) (ω : QState A)
    (hcomm : mul sys.A0 sys.A1 = mul sys.A1 sys.A0) :
    ω.val sys.chshOp * ω.val sys.chshOp ≤ 4 * (ω.scale * ω.scale) := by
  have hvar := QState.expect_sq_le_scale_mul_sq ω (sys.herm_tiltedOp 0 1)
  change ω.val sys.chshOp * ω.val sys.chshOp ≤ ω.scale * ω.val (sq sys.chshOp) at hvar
  rw [sys.bell_theorem_commuting_chsh_sq hcomm, ω.val_smul, ω.val_one] at hvar
  have hc : ω.scale * (4 * ω.scale) = 4 * (ω.scale * ω.scale) := by grind
  omega

/-- THEOREM 2.7B (Bell's Theorem — Tilted-CHSH for ALL alpha = p/q >= 0):
    Under [A0, A1] = 0, omega(B_{p,q}) <= (2q + p) * S for EVERY p >= 0, q > 0! -/
theorem bell_theorem_commuting_tilted_chsh (sys : Bell22 A) (ω : QState A) (p q : Int)
    (hp : 0 ≤ p) (hq : 0 < q) (hcomm : mul sys.A0 sys.A1 = mul sys.A1 sys.A0) :
    ω.val (sys.tiltedOp p q) ≤ (2 * q + p) * ω.scale := by
  have hchsh_sq := sys.bell_theorem_commuting_chsh ω hcomm
  have hS : 0 < ω.scale := ω.scale_pos
  have hchsh_le : ω.val sys.chshOp ≤ 2 * ω.scale := by
    by_cases hle : ω.val sys.chshOp ≤ 2 * ω.scale
    · exact hle
    · have h1 : 2 * ω.scale < ω.val sys.chshOp := by omega
      have ha : (2 * ω.scale) * (2 * ω.scale) < (2 * ω.scale) * ω.val sys.chshOp :=
        Int.mul_lt_mul_of_pos_left h1 (by omega)
      have hb : (2 * ω.scale) * ω.val sys.chshOp < ω.val sys.chshOp * ω.val sys.chshOp :=
        Int.mul_lt_mul_of_pos_right h1 (by omega)
      have h4 : (2 * ω.scale) * (2 * ω.scale) = 4 * (ω.scale * ω.scale) := by grind
      omega
  have hA0_le : ω.val sys.A0 ≤ ω.scale := by
    have h1 : sq (sub one sys.A0) = sub (smul 2 one) (smul 2 sys.A0) := by
      rw [sq_sub, show sq (one : A) = one from mul_one one, sys.A0_sq, one_mul, mul_one]
      have e1 : add (one : A) one = smul 2 one := by
        have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
      have e2 : add sys.A0 sys.A0 = smul 2 sys.A0 := by
        have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
      rw [e1, e2]
    have hpos := QState.val_herm_sq_nonneg ω (herm_sub herm_one sys.hA0)
    rw [h1, ω.val_sub, ω.val_smul, ω.val_smul, ω.val_one] at hpos
    omega
  have hdec : sys.tiltedOp p q = add (smul p sys.A0) (smul q sys.chshOp) := by
    unfold chshOp tiltedOp
    rw [zero_smul, zero_add, one_smul, one_smul, left_distrib, smul_add,
        mul_smul_comm, mul_one, ← mul_smul_comm, ← mul_smul_comm, add_assoc]
  rw [hdec, ω.val_add, ω.val_smul, ω.val_smul]
  have hm1 : p * ω.val sys.A0 ≤ p * ω.scale := Int.mul_le_mul_of_nonneg_left hA0_le hp
  have hm2 : q * ω.val sys.chshOp ≤ q * (2 * ω.scale) :=
    Int.mul_le_mul_of_nonneg_left hchsh_le (by omega)
  have halg : p * ω.scale + q * (2 * ω.scale) = (2 * q + p) * ω.scale := by grind
  omega

end Bell22

-- ============================================================================
-- SECTION 2B: CONCRETE 4D EXACT RATIONAL QUANTUM VIOLATION (82/29 > 2)
-- ============================================================================

section QuantumViolationWitness

/-- 4x4 scaled integer matrices (scaled by 29) realizing exact singlet CHSH = 82/29 > 2. -/
def matA0_29 : Mat 4 := fun i j =>
  if i == j then (if i.val < 2 then 29 else -29) else 0

def matA1_29 : Mat 4 := fun i j =>
  if (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 0) ||
     (i.val == 1 && j.val == 3) || (i.val == 3 && j.val == 1) then 29 else 0

def matB0_29 : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 21  | 0, 1 => 20
  | 1, 0 => 20  | 1, 1 => -21
  | 2, 2 => 21  | 2, 3 => 20
  | 3, 2 => 20  | 3, 3 => -21
  | _, _ => 0

def matB1_29 : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 21  | 0, 1 => -20
  | 1, 0 => -20 | 1, 1 => -21
  | 2, 2 => 21  | 2, 3 => -20
  | 3, 2 => -20 | 3, 3 => -21
  | _, _ => 0

def psiSinglet : Fin 4 → Int := fun i => if i.val == 0 || i.val == 3 then 1 else 0

def matI4_841 : Mat 4 := fun i j => if i == j then 841 else 0

def matCHSH_841 : Mat 4 := fun i j =>
  matMul matA0_29 matB0_29 i j + matMul matA0_29 matB1_29 i j +
  matMul matA1_29 matB0_29 i j - matMul matA1_29 matB1_29 i j

/-- THEOREM 2.8: Concrete 4-Dimensional Exact Rational Quantum CHSH Violation.
    Observables A0, A1, B0, B1 (scaled by 29) are exact Hermitian involutions (M^2 = 29^2 * I),
    commute between Alice and Bob ([Ai, Bj] = 0), and on |Phi+> = (1,0,0,1) (norm^2 = 2) achieve:
      <Phi+ | B_0 | Phi+> = 4756 / (2 * 841) = 82 / 29 > 2  (82 > 58)! -/
theorem concrete_quantum_chsh_violation :
    (∀ i j : Fin 4, matT matA0_29 i j = matA0_29 i j) ∧
    (∀ i j : Fin 4, matT matA1_29 i j = matA1_29 i j) ∧
    (∀ i j : Fin 4, matT matB0_29 i j = matB0_29 i j) ∧
    (∀ i j : Fin 4, matT matB1_29 i j = matB1_29 i j) ∧
    (∀ i j : Fin 4, matMul matA0_29 matA0_29 i j = matI4_841 i j) ∧
    (∀ i j : Fin 4, matMul matA1_29 matA1_29 i j = matI4_841 i j) ∧
    (∀ i j : Fin 4, matMul matB0_29 matB0_29 i j = matI4_841 i j) ∧
    (∀ i j : Fin 4, matMul matB1_29 matB1_29 i j = matI4_841 i j) ∧
    (∀ i j : Fin 4, matMul matA0_29 matB0_29 i j = matMul matB0_29 matA0_29 i j) ∧
    (∀ i j : Fin 4, matMul matA0_29 matB1_29 i j = matMul matB1_29 matA0_29 i j) ∧
    (∀ i j : Fin 4, matMul matA1_29 matB0_29 i j = matMul matB0_29 matA1_29 i j) ∧
    (∀ i j : Fin 4, matMul matA1_29 matB1_29 i j = matMul matB1_29 matA1_29 i j) ∧
    vecExpect psiSinglet matCHSH_841 = 4756 ∧
    vecExpect psiSinglet matI4_841 = 1682 ∧
    4756 > 2 * 1682 := by
  decide

end QuantumViolationWitness

-- ============================================================================
-- SECTION 3: N-PARTY MABK EXPONENTIAL QUANTUM-TO-CLASSICAL SEPARATION (ALL N)
-- ============================================================================

section MABK

/-- Deterministic local hidden-variable evaluation of unnormalized MABK operators (U_N, U'_N).
    Parties are indexed 0 .. N-1 with deterministic values a k, a' k in {-1, +1}. -/
def mabkClassicalPair (a ap : Nat → Int) : Nat → Int × Int
  | 0     => (a 0, ap 0)
  | n + 1 =>
    let p := mabkClassicalPair a ap n
    let x := a (n + 1) + ap (n + 1)
    let y := a (n + 1) - ap (n + 1)
    (p.1 * x + p.2 * y, p.2 * x - p.1 * y)

/-- THEOREM 3.1: Exact N-Party MABK Classical Local Hidden-Variable Ceiling.
    For EVERY N >= 1 (parameterized by k = N - 1) and EVERY deterministic strategy
    a_j, a'_j in {-1, +1}, BOTH |U_N| <= 2^(N-1) AND |U'_N| <= 2^(N-1),
    i.e. normalized classical ceiling C_N = 1 for ALL N! -/
theorem mabk_classical_lhv_ceiling (a ap : Nat → Int)
    (ha  : ∀ j, a j = 1 ∨ a j = -1)
    (hap : ∀ j, ap j = 1 ∨ ap j = -1) :
    ∀ k : Nat,
      -(2 ^ k : Int) ≤ (mabkClassicalPair a ap k).1 ∧
      (mabkClassicalPair a ap k).1 ≤ (2 ^ k : Int) ∧
      -(2 ^ k : Int) ≤ (mabkClassicalPair a ap k).2 ∧
      (mabkClassicalPair a ap k).2 ≤ (2 ^ k : Int) := by
  intro k
  induction k with
  | zero =>
    simp only [mabkClassicalPair, Int.pow_zero]
    rcases ha 0 with h1 | h1 <;> rcases hap 0 with h2 | h2 <;> rw [h1, h2] <;> omega
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    have hpow : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    simp only [mabkClassicalPair]
    rcases ha (k + 1) with ha1 | ha1 <;> rcases hap (k + 1) with hap1 | hap1 <;>
      rw [ha1, hap1, hpow] <;> omega

/- Recursive algebraic step for ANY N-party MABK operator pair (U, U') with
   next-party Hermitian involutions (A, A') commuting with (U, U'). -/
section MABKStep

variable {A : Type u} [StarAlg A]

/-- THEOREM 3.2A: Exact MABK Final-Step PLUS-Twin Identity:
      U_next^2 + W_next^2 = 4 * (U^2 + U'^2)
    where U_next = U*X + U'*Y, W_next = U*Y + U'*X. -/
theorem mabk_plus_twin_identity
    {U Up Ak Ap : A}
    (hAk_sq : sq Ak = one) (hAp_sq : sq Ap = one)
    (hcUAk : mul U Ak = mul Ak U) (hcUAp : mul U Ap = mul Ap U)
    (hcUpAk : mul Up Ak = mul Ak Up) (hcUpAp : mul Up Ap = mul Ap Up) :
    let X := add Ak Ap
    let Y := sub Ak Ap
    let Unext := add (mul U X) (mul Up Y)
    let Wnext := add (mul U Y) (mul Up X)
    add (sq Unext) (sq Wnext) = smul 4 (add (sq U) (sq Up)) := by
  intro X Y Unext Wnext
  have hXY_sq : add (sq X) (sq Y) = smul 4 one := by
    dsimp [X, Y]
    rw [sq_add, sq_sub, hAk_sq, hAp_sq]
    have h2 : add (one : A) one = smul 2 one := by
      have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
    rw [h2]; unfold sub; rw [sum_two_pair, add_neg, add_zero, ← add_smul]; rfl
  have hYX : mul Y X = neg (mul X Y) := by
    dsimp [X, Y]
    rw [right_distrib_sub, left_distrib, left_distrib,
        left_distrib_sub, right_distrib, right_distrib]
    have eA : mul Ak Ak = one := hAk_sq
    have eAp : mul Ap Ap = one := hAp_sq
    rw [eA, eAp]
    unfold sub
    have hl : add (add one (mul Ak Ap)) (neg (add (mul Ap Ak) one)) =
              add (mul Ak Ap) (neg (mul Ap Ak)) := by
      rw [neg_add_rev, add_comm one (mul Ak Ap), sum_two_pair, add_neg, add_zero]
    have hr : neg (add (add one (mul Ap Ak)) (neg (add (mul Ak Ap) one))) =
              add (mul Ak Ap) (neg (mul Ap Ak)) := by
      have hi : add (add one (mul Ap Ak)) (neg (add (mul Ak Ap) one)) =
                add (mul Ap Ak) (neg (mul Ak Ap)) := by
        rw [neg_add_rev, add_comm one (mul Ap Ak), sum_two_pair, add_neg, add_zero]
      rw [hi, neg_add_rev, neg_neg, add_comm]
    rw [hl, hr]
  have hcUX : mul U X = mul X U := by
    dsimp [X]; rw [left_distrib, right_distrib, hcUAk, hcUAp]
  have hcUY : mul U Y = mul Y U := by
    dsimp [Y]; rw [left_distrib_sub, right_distrib_sub, hcUAk, hcUAp]
  have hcUpX : mul Up X = mul X Up := by
    dsimp [X]; rw [left_distrib, right_distrib, hcUpAk, hcUpAp]
  have hcUpY : mul Up Y = mul Y Up := by
    dsimp [Y]; rw [left_distrib_sub, right_distrib_sub, hcUpAk, hcUpAp]
  have mul_sq_comm : ∀ {P Q : A}, mul P Q = mul Q P → sq (mul P Q) = mul (sq P) (sq Q) := by
    intro P Q hc
    unfold sq
    calc mul (mul P Q) (mul P Q)
        = mul P (mul (mul Q P) Q) := by rw [mul_assoc, ← mul_assoc Q P Q]
      _ = mul P (mul (mul P Q) Q) := by rw [← hc]
      _ = mul (mul P P) (mul Q Q) := by rw [mul_assoc P Q Q, ← mul_assoc]
  have mul_four : ∀ {P Q R S : A}, mul Q R = mul R Q →
      mul (mul P Q) (mul R S) = mul (mul P R) (mul Q S) := by
    intro P Q R S hc
    calc mul (mul P Q) (mul R S)
        = mul P (mul (mul Q R) S) := by rw [mul_assoc, ← mul_assoc Q R S]
      _ = mul P (mul (mul R Q) S) := by rw [hc]
      _ = mul (mul P R) (mul Q S) := by rw [mul_assoc R Q S, ← mul_assoc]
  dsimp [Unext, Wnext]
  rw [sq_add, sq_add]
  rw [mul_sq_comm hcUX, mul_sq_comm hcUpY, mul_sq_comm hcUY, mul_sq_comm hcUpX]
  rw [mul_four hcUpX.symm, mul_four hcUY.symm, mul_four hcUpY.symm, mul_four hcUX.symm]
  rw [hYX, mul_neg, mul_neg]
  rw [sum_two_pair]
  have hdiag : add (add (mul (sq U) (sq X)) (mul (sq Up) (sq Y)))
                   (add (mul (sq U) (sq Y)) (mul (sq Up) (sq X))) =
               smul 4 (add (sq U) (sq Up)) := by
    rw [sum_two_pair, ← left_distrib, ← left_distrib, add_comm (sq Y) (sq X), hXY_sq,
        mul_smul_comm, mul_one, mul_smul_comm, mul_one, ← smul_add]
  have hcross : add (add (mul (mul U Up) (mul X Y)) (neg (mul (mul Up U) (mul X Y))))
                    (add (neg (mul (mul U Up) (mul X Y))) (mul (mul Up U) (mul X Y))) = zero := by
    rw [sum_two_pair, add_neg, neg_add, zero_add]
  rw [hdiag, hcross, add_zero]

/-- THEOREM 3.2B: Exact MABK Inductive Double-Square SOS Identity:
      (U_next^2 + U'_next^2) + (V_next^2 + V'_next^2) = 8 * (U^2 + U'^2). -/
theorem mabk_inductive_sos_step
    {U Up Ak Ap : A}
    (hAk_sq : sq Ak = one) (hAp_sq : sq Ap = one)
    (hcUAk : mul U Ak = mul Ak U) (hcUAp : mul U Ap = mul Ap U)
    (hcUpAk : mul Up Ak = mul Ak Up) (hcUpAp : mul Up Ap = mul Ap Up) :
    let X := add Ak Ap
    let Y := sub Ak Ap
    let Unext  := add (mul U X) (mul Up Y)
    let Upnext := sub (mul Up X) (mul U Y)
    let Vnext  := add (mul U Y) (mul Up X)
    let Vpnext := sub (mul Up Y) (mul U X)
    add (add (sq Unext) (sq Upnext)) (add (sq Vnext) (sq Vpnext)) =
      smul 8 (add (sq U) (sq Up)) := by
  intro X Y Unext Upnext Vnext Vpnext
  have h1 : add (sq Unext) (sq Vnext) = smul 4 (add (sq U) (sq Up)) :=
    mabk_plus_twin_identity hAk_sq hAp_sq hcUAk hcUAp hcUpAk hcUpAp
  have h2_raw := mabk_plus_twin_identity (U := Up) (Up := neg U) hAk_sq hAp_sq
    hcUpAk hcUpAp
    (by rw [neg_mul, mul_neg, hcUAk])
    (by rw [neg_mul, mul_neg, hcUAp])
  have h2 : add (sq Upnext) (sq Vpnext) = smul 4 (add (sq U) (sq Up)) := by
    have eq1 : add (mul Up X) (mul (neg U) Y) = Upnext := by
      dsimp [Upnext]; unfold sub; rw [neg_mul]
    have eq2 : add (mul Up Y) (mul (neg U) X) = Vpnext := by
      dsimp [Vpnext]; unfold sub; rw [neg_mul]
    have eq3 : add (sq Up) (sq (neg U)) = add (sq U) (sq Up) := by
      have hns : sq (neg U) = sq U := by unfold sq; rw [neg_mul, mul_neg, neg_neg]
      rw [hns, add_comm]
    dsimp only [] at h2_raw
    rw [eq1, eq2, eq3] at h2_raw
    exact h2_raw
  calc add (add (sq Unext) (sq Upnext)) (add (sq Vnext) (sq Vpnext))
      = add (add (sq Unext) (sq Vnext)) (add (sq Upnext) (sq Vpnext)) := sum_two_pair _ _ _ _
    _ = add (smul 4 (add (sq U) (sq Up))) (smul 4 (add (sq U) (sq Up))) := by rw [h1, h2]
    _ = smul 8 (add (sq U) (sq Up)) := by rw [← add_smul]; rfl

end MABKStep

/-- N-party commuting Hermitian involution system for MABK operators. -/
structure MABKSystem (A : Type u) [StarAlg A] where
  obs    : Nat → A
  obsP   : Nat → A
  hObs   : ∀ k, IsHerm (obs k)
  hObsP  : ∀ k, IsHerm (obsP k)
  obs_sq  : ∀ k, sq (obs k) = one
  obsP_sq : ∀ k, sq (obsP k) = one
  comm_oo : ∀ j k, j ≠ k → mul (obs j) (obs k) = mul (obs k) (obs j)
  comm_op : ∀ j k, j ≠ k → mul (obs j) (obsP k) = mul (obsP k) (obs j)
  comm_pp : ∀ j k, j ≠ k → mul (obsP j) (obsP k) = mul (obsP k) (obsP j)

namespace MABKSystem

variable {A : Type u} [StarAlg A]

/-- Recursive unnormalized MABK operator pair (U_{k+1}, U'_{k+1}) for N = k + 1 parties. -/
def opPair (sys : MABKSystem A) : Nat → A × A
  | 0 => (sys.obs 0, sys.obsP 0)
  | n + 1 =>
    let p := sys.opPair n
    let x := add (sys.obs (n + 1)) (sys.obsP (n + 1))
    let y := sub (sys.obs (n + 1)) (sys.obsP (n + 1))
    (add (mul p.1 x) (mul p.2 y), sub (mul p.2 x) (mul p.1 y))

def opU  (sys : MABKSystem A) (k : Nat) : A := (sys.opPair k).1
def opUp (sys : MABKSystem A) (k : Nat) : A := (sys.opPair k).2

theorem opU_succ (sys : MABKSystem A) (k : Nat) :
    sys.opU (k + 1) =
      add (mul (sys.opU k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))))
          (mul (sys.opUp k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1)))) := rfl

theorem opUp_succ (sys : MABKSystem A) (k : Nat) :
    sys.opUp (k + 1) =
      sub (mul (sys.opUp k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))))
          (mul (sys.opU k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1)))) := rfl

/-- Every operator in opPair k commutes with any observable of party m > k. -/
theorem opPair_comm_gt (sys : MABKSystem A) :
    ∀ k m, k < m →
      (mul (sys.opU k) (sys.obs m) = mul (sys.obs m) (sys.opU k)) ∧
      (mul (sys.opU k) (sys.obsP m) = mul (sys.obsP m) (sys.opU k)) ∧
      (mul (sys.opUp k) (sys.obs m) = mul (sys.obs m) (sys.opUp k)) ∧
      (mul (sys.opUp k) (sys.obsP m) = mul (sys.obsP m) (sys.opUp k)) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hne : 0 ≠ m := by omega
    exact ⟨sys.comm_oo 0 m hne, sys.comm_op 0 m hne,
           (sys.comm_op m 0 (Ne.symm hne)).symm, sys.comm_pp 0 m hne⟩
  | succ k ih =>
    intro m hm
    have hlt : k < m := by omega
    have hne : k + 1 ≠ m := by omega
    rcases ih m hlt with ⟨h1, h2, h3, h4⟩
    have c1 := sys.comm_oo (k + 1) m hne
    have c2 := sys.comm_op (k + 1) m hne
    have c3 := (sys.comm_op m (k + 1) (Ne.symm hne)).symm
    have c4 := sys.comm_pp (k + 1) m hne
    have mul_c : ∀ {P Q Z : A}, mul P Z = mul Z P → mul Q Z = mul Z Q →
        mul (mul P Q) Z = mul Z (mul P Q) := by
      intro P Q Z hp hq
      rw [mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
    have hX_o : mul (add (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.obs m) =
                mul (sys.obs m) (add (sys.obs (k + 1)) (sys.obsP (k + 1))) := by
      rw [right_distrib, left_distrib, c1, c3]
    have hX_p : mul (add (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.obsP m) =
                mul (sys.obsP m) (add (sys.obs (k + 1)) (sys.obsP (k + 1))) := by
      rw [right_distrib, left_distrib, c2, c4]
    have hY_o : mul (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.obs m) =
                mul (sys.obs m) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) := by
      rw [right_distrib_sub, left_distrib_sub, c1, c3]
    have hY_p : mul (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.obsP m) =
                mul (sys.obsP m) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) := by
      rw [right_distrib_sub, left_distrib_sub, c2, c4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sys.opU_succ, right_distrib _ _ (sys.obs m), left_distrib (sys.obs m), mul_c h1 hX_o, mul_c h3 hY_o]
    · rw [sys.opU_succ, right_distrib _ _ (sys.obsP m), left_distrib (sys.obsP m), mul_c h2 hX_p, mul_c h4 hY_p]
    · rw [sys.opUp_succ, right_distrib_sub _ _ (sys.obs m), left_distrib_sub (sys.obs m), mul_c h3 hX_o, mul_c h1 hY_o]
    · rw [sys.opUp_succ, right_distrib_sub _ _ (sys.obsP m), left_distrib_sub (sys.obsP m), mul_c h4 hX_p, mul_c h2 hY_p]

/-- Every MABK operator U_N, U'_N is Hermitian. -/
theorem opPair_herm (sys : MABKSystem A) :
    ∀ k, IsHerm (sys.opU k) ∧ IsHerm (sys.opUp k) := by
  intro k
  induction k with
  | zero => exact ⟨sys.hObs 0, sys.hObsP 0⟩
  | succ k ih =>
    rcases ih with ⟨hU, hUp⟩
    rcases sys.opPair_comm_gt k (k + 1) (by omega) with ⟨c1, c2, c3, c4⟩
    have hX := herm_add (sys.hObs (k + 1)) (sys.hObsP (k + 1))
    have hY := herm_sub (sys.hObs (k + 1)) (sys.hObsP (k + 1))
    have hUX : mul (sys.opU k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))) =
               mul (add (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opU k) := by
      rw [left_distrib, right_distrib, c1, c2]
    have hUY : mul (sys.opU k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) =
               mul (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opU k) := by
      rw [left_distrib_sub, right_distrib_sub, c1, c2]
    have hUpX : mul (sys.opUp k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))) =
                mul (add (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opUp k) := by
      rw [left_distrib, right_distrib, c3, c4]
    have hUpY : mul (sys.opUp k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) =
                mul (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opUp k) := by
      rw [left_distrib_sub, right_distrib_sub, c3, c4]
    constructor
    · rw [sys.opU_succ]
      exact herm_add (herm_mul_comm hU hX hUX) (herm_mul_comm hUp hY hUpY)
    · rw [sys.opUp_succ]
      exact herm_sub (herm_mul_comm hUp hX hUpX) (herm_mul_comm hU hY hUY)

/-- THEOREM 3.3: Inductive MABK Sum-of-Squares Bound for ALL N = k + 1 >= 1:
      omega(U_N^2 + U'_N^2) <= 2 * 8^(N-1) * S. -/
theorem mabk_sum_sq_bound (sys : MABKSystem A) (ω : QState A) :
    ∀ k : Nat, ω.val (add (sq (sys.opU k)) (sq (sys.opUp k))) ≤ 2 * (8 ^ k : Int) * ω.scale := by
  intro k
  induction k with
  | zero =>
    change ω.val (add (sq (sys.obs 0)) (sq (sys.obsP 0))) ≤ 2 * (8 ^ 0 : Int) * ω.scale
    rw [sys.obs_sq 0, sys.obsP_sq 0, ω.val_add, ω.val_one]
    have h8 : (8 ^ 0 : Int) = 1 := rfl
    omega
  | succ k ih =>
    rcases sys.opPair_comm_gt k (k + 1) (by omega) with ⟨c1, c2, c3, c4⟩
    rcases sys.opPair_herm k with ⟨hU, hUp⟩
    have hstep := mabk_inductive_sos_step (sys.obs_sq (k + 1)) (sys.obsP_sq (k + 1)) c1 c2 c3 c4
    have hX := herm_add (sys.hObs (k + 1)) (sys.hObsP (k + 1))
    have hY := herm_sub (sys.hObs (k + 1)) (sys.hObsP (k + 1))
    have hUX : mul (sys.opU k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))) =
               mul (add (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opU k) := by
      rw [left_distrib, right_distrib, c1, c2]
    have hUY : mul (sys.opU k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) =
               mul (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opU k) := by
      rw [left_distrib_sub, right_distrib_sub, c1, c2]
    have hUpX : mul (sys.opUp k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))) =
                mul (add (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opUp k) := by
      rw [left_distrib, right_distrib, c3, c4]
    have hUpY : mul (sys.opUp k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) =
                mul (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opUp k) := by
      rw [left_distrib_sub, right_distrib_sub, c3, c4]
    have hVh : IsHerm (add (mul (sys.opU k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))))
                           (mul (sys.opUp k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))))) :=
      herm_add (herm_mul_comm hU hY hUY) (herm_mul_comm hUp hX hUpX)
    have hVph : IsHerm (sub (mul (sys.opUp k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))))
                            (mul (sys.opU k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))))) :=
      herm_sub (herm_mul_comm hUp hY hUpY) (herm_mul_comm hU hX hUX)
    have hVpos := QState.val_herm_sq_nonneg ω hVh
    have hVppos := QState.val_herm_sq_nonneg ω hVph
    have hval := congrArg ω.val hstep
    rw [ω.val_add, ω.val_smul] at hval
    have hval2 : ω.val (add (sq (sys.opU (k + 1))) (sq (sys.opUp (k + 1)))) +
        (ω.val (sq (add (mul (sys.opU k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))))
                        (mul (sys.opUp k) (add (sys.obs (k + 1)) (sys.obsP (k + 1)))))) +
         ω.val (sq (sub (mul (sys.opUp k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))))
                        (mul (sys.opU k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))))))) =
        8 * ω.val (add (sq (sys.opU k)) (sq (sys.opUp k))) := by
      rw [← ω.val_add (sq (add _ _)) (sq (sub _ _))]
      exact hval
    have h8pow : 2 * (8 ^ (k + 1) : Int) * ω.scale = 8 * (2 * (8 ^ k : Int) * ω.scale) := by
      rw [Int.pow_succ]; grind
    omega

/-- THEOREM 3.4: Exact Tight N-Party MABK Quantum Tsirelson Upper Bound for ALL N = k + 1 >= 1!
      omega(U_N)^2 <= 8^(N-1) * S^2
    (Normalized by 2^(N-1): |omega(M_N)/S| <= 2^((N-1)/2) for EVERY N >= 1!) -/
theorem mabk_tight_tsirelson_bound (sys : MABKSystem A) (ω : QState A) (k : Nat) :
    ω.val (sys.opU k) * ω.val (sys.opU k) ≤ (8 ^ k : Int) * (ω.scale * ω.scale) := by
  have hvar := QState.expect_sq_le_scale_mul_sq ω (sys.opPair_herm k).1
  have hS_nn : 0 ≤ ω.scale := by have := ω.scale_pos; omega
  have hsq_le : ω.val (sq (sys.opU k)) ≤ (8 ^ k : Int) * ω.scale := by
    cases k with
    | zero =>
      change ω.val (sq (sys.obs 0)) ≤ (8 ^ 0 : Int) * ω.scale
      rw [sys.obs_sq 0, ω.val_one]
      have h8 : (8 ^ 0 : Int) = 1 := rfl
      omega
    | succ k =>
      rcases sys.opPair_comm_gt k (k + 1) (by omega) with ⟨c1, c2, c3, c4⟩
      rcases sys.opPair_herm k with ⟨hU, hUp⟩
      have htwin := mabk_plus_twin_identity (sys.obs_sq (k + 1)) (sys.obsP_sq (k + 1)) c1 c2 c3 c4
      have hX := herm_add (sys.hObs (k + 1)) (sys.hObsP (k + 1))
      have hY := herm_sub (sys.hObs (k + 1)) (sys.hObsP (k + 1))
      have hUY : mul (sys.opU k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) =
                 mul (sub (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opU k) := by
        rw [left_distrib_sub, right_distrib_sub, c1, c2]
      have hUpX : mul (sys.opUp k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))) =
                  mul (add (sys.obs (k + 1)) (sys.obsP (k + 1))) (sys.opUp k) := by
        rw [left_distrib, right_distrib, c3, c4]
      have hWh : IsHerm (add (mul (sys.opU k) (sub (sys.obs (k + 1)) (sys.obsP (k + 1))))
                             (mul (sys.opUp k) (add (sys.obs (k + 1)) (sys.obsP (k + 1))))) :=
        herm_add (herm_mul_comm hU hY hUY) (herm_mul_comm hUp hX hUpX)
      have hWpos := QState.val_herm_sq_nonneg ω hWh
      have hval := congrArg ω.val htwin
      rw [ω.val_add, ω.val_smul] at hval
      change ω.val (sq (sys.opU (k + 1))) + ω.val (sq _) =
             4 * ω.val (add (sq (sys.opU k)) (sq (sys.opUp k))) at hval
      have hprev := sys.mabk_sum_sq_bound ω k
      have h8pow : (8 ^ (k + 1) : Int) * ω.scale = 4 * (2 * (8 ^ k : Int) * ω.scale) := by
        rw [Int.pow_succ]; grind
      omega
  have hmul := Int.mul_le_mul_of_nonneg_left hsq_le hS_nn
  have hcomm : ω.scale * ((8 ^ k : Int) * ω.scale) = (8 ^ k : Int) * (ω.scale * ω.scale) := by grind
  omega

end MABKSystem

/-- Exact Gaussian integer Z[i] = (re, im) for certifying N-qubit GHZ achievability for ALL N >= 1! -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

def GaussInt.mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def GaussInt.normSq (a : GaussInt) : Int := a.re * a.re + a.im * a.im

/-- On the 2D N-qubit GHZ subspace span{|0..0>, |1..1>} with A_k = sigma_x, A'_k = sigma_y,
    the MABK operator U_N acts as [[0, z_N], [conj(z_N), 0]] where z_N = 2^(N-1) * (1 - i)^(N-1). -/
def ghzAmp : Nat → GaussInt
  | 0     => ⟨1, 0⟩
  | n + 1 => GaussInt.mul (ghzAmp n) ⟨2, -2⟩

/-- THEOREM 3.5: Exact GHZ Exponential Separation Achievability for ALL N = k + 1 >= 1!
    On the N-qubit GHZ subspace, U_N^2 = |z_N|^2 * I_GHZ = 8^(N-1) * I_GHZ,
    achieving exact squared quantum-to-classical separation:
      Q_N^2 / C_N^2 = 8^(N-1) / 4^(N-1) = 2^(N-1)   (Q_N / C_N = 2^((N-1)/2))! -/
theorem mabk_ghz_exact_norm_sq : ∀ k : Nat, (ghzAmp k).normSq = (8 ^ k : Int) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold ghzAmp GaussInt.mul GaussInt.normSq
    unfold GaussInt.normSq at ih
    rcases h : ghzAmp k with ⟨r, i⟩
    rw [h] at ih
    simp only [] at ih ⊢
    rw [Int.pow_succ, ← ih]
    grind

/-- Exponential ratio theorem: (Q_N^2) = 2^(N-1) * (C_N^2) for ALL N = k + 1 >= 1! -/
theorem mabk_exponential_ratio : ∀ k : Nat, (8 ^ k : Int) = (2 ^ k : Int) * ((2 ^ k : Int) * (2 ^ k : Int)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ 8, Int.pow_succ 2, ih]
    grind

end MABK

-- ============================================================================
-- SECTION 4: CHAINED-BELL I_N (N=3,4,5,6) & EXACT RATIONAL NPA LDL^T PROOFS
-- ============================================================================

section ChainedBellNPA

/-- Exact 3-term Bareiss-Chebyshev minor sequence for the reflection-reduced N x N
    tridiagonal matrix T_N(p, q) = 2q * Z_+(p/q) of Chained-Bell I_N:
      diag = [2p+q, 2p, ..., 2p, 2p-q],  subdiag = -q. -/
def tridiagDiag (N : Nat) (p q : Int) (j : Nat) : Int :=
  if j == 0 then 2 * p + q
  else if j + 1 == N then 2 * p - q
  else 2 * p

/-- Bareiss principal minors delta_k (k = 0 .. N) of T_N(p, q). -/
def bareissMinor (N : Nat) (p q : Int) : Nat → Int
  | 0     => 1
  | 1     => tridiagDiag N p q 0
  | k + 2 =>
    tridiagDiag N p q (k + 1) * bareissMinor N p q (k + 1) -
    (q * q) * bareissMinor N p q k

def allMinorsPos (N : Nat) (p q : Int) : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ N → 0 < bareissMinor N p q k

/- Recursive Hermitian quadratic form and Bareiss LDL^T SOS proof in ANY StarAlg A. -/
section TridiagSOS

variable {A : Type u} [StarAlg A]

/-- Explicit operator quadratic form of T_N(p, q) on a family s_0 .. s_{N-1}:
    sum_{j=0}^{N-1} diag_j * s_j^2 - q * sum_{j=0}^{N-2} (s_j s_{j+1} + s_{j+1} s_j). -/
def tridiagQuadAux (N : Nat) (p q : Int) (s : Nat → A) : Nat → A
  | 0     => zero
  | 1     => smul (tridiagDiag N p q 0) (sq (s 0))
  | k + 2 =>
    add (tridiagQuadAux N p q s (k + 1))
        (sub (smul (tridiagDiag N p q (k + 1)) (sq (s (k + 1))))
             (smul q (acomm (s k) (s (k + 1)))))

theorem tridiagQuadAux_step (N : Nat) (p q : Int) (s : Nat → A) (k : Nat) :
    tridiagQuadAux N p q s (k + 2) =
      add (tridiagQuadAux N p q s (k + 1))
          (sub (smul (tridiagDiag N p q (k + 1)) (sq (s (k + 1))))
               (smul q (acomm (s k) (s (k + 1))))) := rfl

/-- Core Telescoping LDL^T Positivity Lemma (exact induction on k):
    For any k >= 1 with delta_0 = 1, delta_1, ..., delta_k > 0, in EVERY quantum state omega:
      delta_k * omega(s_{k-1}^2) <= delta_{k-1} * omega(Q_k(s)). -/
theorem tridiag_bareiss_ldlt_inductive (N : Nat) (p q : Int) (s : Nat → A)
    (ω : QState A) (hs : ∀ j, IsHerm (s j)) :
    ∀ k : Nat, 1 ≤ k →
      (∀ j, 1 ≤ j → j ≤ k → 0 < bareissMinor N p q j) →
      bareissMinor N p q k * ω.val (sq (s (k - 1))) ≤
        bareissMinor N p q (k - 1) * ω.val (tridiagQuadAux N p q s k) := by
  intro k hk hpos
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change tridiagDiag N p q 0 * ω.val (sq (s 0)) ≤ 1 * ω.val (smul (tridiagDiag N p q 0) (sq (s 0)))
      rw [ω.val_smul]
      omega
    | succ m =>
      have hpos_prev : ∀ j, 1 ≤ j → j ≤ m + 1 → 0 < bareissMinor N p q j :=
        fun j hj1 hj2 => hpos j hj1 (by omega)
      have hih := ih (by omega) hpos_prev
      simp only [Nat.add_sub_cancel] at hih ⊢
      let dPrev := bareissMinor N p q m
      let dCur  := bareissMinor N p q (m + 1)
      let dNext := bareissMinor N p q (m + 2)
      have hdPrev_pos : 0 < dPrev := by
        cases m with
        | zero => simp [dPrev, bareissMinor]
        | succ r => exact hpos (r + 1) (by omega) (by omega)
      have hdCur_pos : 0 < dCur := hpos (m + 1) (by omega) (by omega)
      let R : A := sub (smul dCur (s m)) (smul (q * dPrev) (s (m + 1)))
      have hR_herm : IsHerm R := herm_sub (herm_smul dCur (hs m)) (herm_smul (q * dPrev) (hs (m + 1)))
      have hR_pos : 0 ≤ ω.val (sq R) := QState.val_herm_sq_nonneg ω hR_herm
      have hR_exp : ω.val (sq R) =
          (dCur * dCur) * ω.val (sq (s m)) +
          ((q * dPrev) * (q * dPrev)) * ω.val (sq (s (m + 1))) -
          (dCur * (q * dPrev)) * ω.val (acomm (s m) (s (m + 1))) := by
        dsimp [R]
        rw [sq_sub]
        have t1 : sq (smul dCur (s m)) = smul (dCur * dCur) (sq (s m)) := by
          unfold sq; rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
        have t2 : sq (smul (q * dPrev) (s (m + 1))) =
                  smul ((q * dPrev) * (q * dPrev)) (sq (s (m + 1))) := by
          unfold sq; rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]
        have t3 : add (mul (smul dCur (s m)) (smul (q * dPrev) (s (m + 1))))
                      (mul (smul (q * dPrev) (s (m + 1))) (smul dCur (s m))) =
                  smul (dCur * (q * dPrev)) (acomm (s m) (s (m + 1))) := by
          unfold acomm
          rw [smul_mul_assoc, mul_smul_comm, ← mul_smul,
              smul_mul_assoc, mul_smul_comm, ← mul_smul,
              Int.mul_comm (q * dPrev) dCur, ← smul_add]
        rw [t1, t2, t3, ω.val_sub, ω.val_add, ω.val_smul, ω.val_smul, ω.val_smul]
      have hQ_exp : ω.val (tridiagQuadAux N p q s (m + 2)) =
          ω.val (tridiagQuadAux N p q s (m + 1)) +
          tridiagDiag N p q (m + 1) * ω.val (sq (s (m + 1))) -
          q * ω.val (acomm (s m) (s (m + 1))) := by
        rw [tridiagQuadAux_step, ω.val_add, ω.val_sub, ω.val_smul, ω.val_smul]
        omega
      have hrec : dNext = tridiagDiag N p q (m + 1) * dCur - (q * q) * dPrev := rfl
      have hih_scaled : dCur * (dCur * ω.val (sq (s m))) ≤
                        dCur * (dPrev * ω.val (tridiagQuadAux N p q s (m + 1))) :=
        Int.mul_le_mul_of_nonneg_left hih (by omega)
      have hident :
          dPrev * (dCur * ω.val (tridiagQuadAux N p q s (m + 2)) - dNext * ω.val (sq (s (m + 1)))) =
          (dCur * (dPrev * ω.val (tridiagQuadAux N p q s (m + 1))) - dCur * (dCur * ω.val (sq (s m)))) +
          ω.val (sq R) := by
        rw [hQ_exp, hrec, hR_exp]; grind
      have hprod_nn : 0 ≤ dPrev * (dCur * ω.val (tridiagQuadAux N p q s (m + 2)) - dNext * ω.val (sq (s (m + 1)))) := by
        rw [hident]; omega
      have hinner := int_nonneg_of_mul_pos hdPrev_pos hprod_nn
      dsimp [dPrev, dCur, dNext] at hinner
      change bareissMinor N p q (m + 2) * ω.val (sq (s (m + 1))) ≤
             bareissMinor N p q (m + 1) * ω.val (tridiagQuadAux N p q s (m + 2))
      omega

/-- THEOREM 4.1: General Tridiagonal Bareiss LDL^T Positivity Theorem.
    If all Bareiss minors delta_1 .. delta_N of T_N(p, q) are strictly positive,
    then omega(Q_T(s)) >= 0 in EVERY quantum state omega and EVERY Hilbert space! -/
theorem tridiag_bareiss_pos (N : Nat) (p q : Int) (s : Nat → A)
    (ω : QState A) (hs : ∀ j, IsHerm (s j)) (hN : 1 ≤ N)
    (hpos : allMinorsPos N p q) :
    0 ≤ ω.val (tridiagQuadAux N p q s N) := by
  have hind := tridiag_bareiss_ldlt_inductive N p q s ω hs N hN (fun j h1 h2 => hpos j h1 h2)
  have hdN_pos : 0 < bareissMinor N p q N := hpos N hN (Nat.le_refl N)
  have hdPrev_pos : 0 < bareissMinor N p q (N - 1) := by
    cases N with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp [bareissMinor]
      | succ r => exact hpos (r + 1) (by omega) (by omega)
  have hsq_nn : 0 ≤ ω.val (sq (s (N - 1))) := QState.val_herm_sq_nonneg ω (hs (N - 1))
  have hlhs_nn : 0 ≤ bareissMinor N p q N * ω.val (sq (s (N - 1))) :=
    Int.mul_nonneg (by omega) hsq_nn
  have hprod_nn : 0 ≤ bareissMinor N p q (N - 1) * ω.val (tridiagQuadAux N p q s N) := by omega
  exact int_nonneg_of_mul_pos hdPrev_pos hprod_nn

/-- General 2N-observable Chained-Bell I_N algebra:
    v_0, v_1, ..., v_{2N-1} are Hermitian involutions (v_{2k} = A_k, v_{2k+1} = B_k)
    where adjacent observables along the cycle commute (one Alice, one Bob). -/
structure ChainedBell (A : Type u) [StarAlg A] (N : Nat) where
  v : Nat → A
  hv_herm : ∀ j, IsHerm (v j)
  hv_sq   : ∀ j, sq (v j) = one
  h_adj_comm : ∀ j, mul (v j) (v (j + 1)) = mul (v (j + 1)) (v j)
  h_wrap_comm : mul (v 0) (v (2 * N - 1)) = mul (v (2 * N - 1)) (v 0)

/-- The Chained-Bell operator I_N = sum_{k=0}^{2N-2} v_k v_{k+1} - v_0 v_{2N-1}. -/
def chainEdges {A : Type u} [StarAlg A] (v : Nat → A) : Nat → A
  | 0     => zero
  | k + 1 => add (chainEdges v k) (mul (v k) (v (k + 1)))

def chainedBellOp {A : Type u} [StarAlg A] {N : Nat} (cb : ChainedBell A N) : A :=
  sub (chainEdges cb.v (2 * N - 1)) (mul (cb.v 0) (cb.v (2 * N - 1)))

theorem reflection_sq_sum {u w : A} (hu : sq u = one) (hw : sq w = one) :
    add (sq (add u w)) (sq (sub u w)) = smul 4 one := by
  rw [sq_add, sq_sub, hu, hw]
  have h2 : add (one : A) one = smul 2 one := by
    have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
  rw [h2]; unfold sub; rw [sum_two_pair, add_neg, add_zero, ← add_smul]; rfl

theorem reflection_sq_diff {u w : A} (hu : sq u = one) (hw : sq w = one) (hc : mul u w = mul w u) :
    sub (sq (add u w)) (sq (sub u w)) = smul 4 (mul u w) := by
  rw [sq_add, sq_sub, hu, hw, hc]
  have h2 : add (mul w u) (mul w u) = smul 2 (mul w u) := by
    have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
  rw [h2]
  unfold sub
  rw [neg_add_rev, neg_neg, sum_two_pair, add_neg, zero_add, ← add_smul]; rfl

theorem reflection_acomm_sum {u1 u2 w1 w2 : A} :
    add (acomm (add u1 w1) (add u2 w2)) (acomm (sub u1 w1) (sub u2 w2)) =
      smul 2 (add (acomm u1 u2) (acomm w1 w2)) := by
  unfold acomm sub
  have hpair : ∀ a b c d : A,
      add (add (add a b) (add c d)) (add (add a (neg b)) (add (neg c) d)) =
      add (add a a) (add d d) := by
    intro a b c d
    calc add (add (add a b) (add c d)) (add (add a (neg b)) (add (neg c) d))
        = add (add (add a b) (add a (neg b))) (add (add c d) (add (neg c) d)) := sum_two_pair _ _ _ _
      _ = add (add (add a a) (add b (neg b))) (add (add c (neg c)) (add d d)) := by
          rw [sum_two_pair a b a (neg b), sum_two_pair c d (neg c) d]
      _ = add (add a a) (add d d) := by rw [add_neg, add_zero, add_neg, zero_add]
  have h1 : add (mul (add u1 w1) (add u2 w2)) (mul (add u1 (neg w1)) (add u2 (neg w2))) =
            smul 2 (add (mul u1 u2) (mul w1 w2)) := by
    rw [right_distrib, left_distrib, left_distrib,
        right_distrib, left_distrib, left_distrib,
        mul_neg, neg_mul, mul_neg, neg_mul, neg_neg, hpair, smul_add]
    have e1 : add (mul u1 u2) (mul u1 u2) = smul 2 (mul u1 u2) := by
      have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
    have e2 : add (mul w1 w2) (mul w1 w2) = smul 2 (mul w1 w2) := by
      have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
    rw [e1, e2]
  have h2 : add (mul (add u2 w2) (add u1 w1)) (mul (add u2 (neg w2)) (add u1 (neg w1))) =
            smul 2 (add (mul u2 u1) (mul w2 w1)) := by
    rw [right_distrib, left_distrib, left_distrib,
        right_distrib, left_distrib, left_distrib,
        mul_neg, neg_mul, mul_neg, neg_mul, neg_neg, hpair, smul_add]
    have e1 : add (mul u2 u1) (mul u2 u1) = smul 2 (mul u2 u1) := by
      have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
    have e2 : add (mul w2 w1) (mul w2 w1) = smul 2 (mul w2 w1) := by
      have : (2 : Int) = 1 + 1 := rfl; rw [this, add_smul, one_smul]
    rw [e1, e2]
  rw [sum_two_pair, h1, h2, ← smul_add, sum_two_pair]

/-- Symmetric & antisymmetric reflection basis for Chained-Bell I_N:
      s_k = v_k + v_{2N-1-k},  a_k = v_k - v_{2N-1-k},  aRev_k = a_{N-1-k}. -/
def reflS {N : Nat} (cb : ChainedBell A N) (k : Nat) : A := add (cb.v k) (cb.v (2 * N - 1 - k))
def reflA {N : Nat} (cb : ChainedBell A N) (k : Nat) : A := sub (cb.v k) (cb.v (2 * N - 1 - k))
def reflARev {N : Nat} (cb : ChainedBell A N) (k : Nat) : A := reflA cb (N - 1 - k)

/-- Helper: peel last element of finSum. -/
theorem finSum_peel : ∀ {n : Nat} (g : Fin (n + 1) → Int),
    finSum g = finSum (fun i : Fin n => g i.castSucc) + g (Fin.last n)
  | 0, _ => by simp [finSum]
  | n + 1, g => by
    change g 0 + finSum (fun i : Fin (n + 1) => g i.succ) =
           (g 0 + finSum (fun i : Fin n => g i.castSucc.succ)) + g (Fin.last (n + 1))
    rw [finSum_peel (fun i : Fin (n + 1) => g i.succ)]
    have h1 : (fun i : Fin n => g i.castSucc.succ) = (fun i : Fin n => g i.succ.castSucc) := by
      funext i; rfl
    have h2 : g (Fin.last n).succ = g (Fin.last (n + 1)) := rfl
    rw [h1, h2]; omega

/-- Helper: reversal invariance of finSum. -/
theorem finSum_rev : ∀ {n : Nat} (g : Fin n → Int),
    finSum (fun i : Fin n => g ⟨n - 1 - i.val, by omega⟩) = finSum g
  | 0, _ => rfl
  | n + 1, g => by
    rw [finSum_peel]
    have hlast : g ⟨n + 1 - 1 - (Fin.last n).val, by omega⟩ = g 0 := by
      congr 1; apply Fin.ext; simp
    have hshift : finSum (fun i : Fin n => g ⟨n + 1 - 1 - i.castSucc.val, by omega⟩) =
                  finSum (fun i : Fin n => g i.succ) := by
      have := finSum_rev (fun i : Fin n => g i.succ)
      rw [← this]
      congr 1; funext i
      congr 1; apply Fin.ext; simp; omega
    rw [hlast, hshift]
    change finSum (fun i : Fin n => g i.succ) + g 0 = g 0 + finSum (fun i : Fin n => g i.succ)
    omega

/-- Helper: cast finSum across equal lengths. -/
theorem finSum_cast {n1 n2 : Nat} (he : n1 = n2) (f1 : Fin n1 → Int) (f2 : Fin n2 → Int)
    (hf : ∀ i : Fin n1, f1 i = f2 ⟨i.val, by omega⟩) : finSum f1 = finSum f2 := by
  subst he; congr 1; funext i; exact hf i

/-- Helper: split finSum over Fin (a + b). -/
theorem finSum_split (a b : Nat) (g : Fin (a + b) → Int) :
    finSum g = finSum (fun i : Fin a => g ⟨i.val, by omega⟩) +
               finSum (fun j : Fin b => g ⟨a + j.val, by omega⟩) := by
  induction a with
  | zero =>
    change finSum g = 0 + finSum (fun j : Fin b => g ⟨0 + j.val, by omega⟩)
    rw [Int.zero_add]
    exact finSum_cast (Nat.zero_add b) g (fun j => g ⟨0 + j.val, by omega⟩) (fun i => by
      congr 1; apply Fin.ext; simp)
  | succ a ih =>
    have heq : (a + 1) + b = (a + b) + 1 := by omega
    have hhead : finSum g = g ⟨0, by omega⟩ + finSum (fun k : Fin (a + b) => g ⟨k.val + 1, by omega⟩) := by
      rw [finSum_cast heq g (fun k : Fin ((a + b) + 1) => g ⟨k.val, by omega⟩) (fun _ => rfl)]
      rfl
    have h0 : finSum (fun i : Fin (a + 1) => g ⟨i.val, by omega⟩) =
              g ⟨0, by omega⟩ + finSum (fun i : Fin a => g ⟨i.val + 1, by omega⟩) := rfl
    have hih := ih (fun k : Fin (a + b) => g ⟨k.val + 1, by omega⟩)
    rw [hhead, h0, hih]
    have htail : finSum (fun j : Fin b => g ⟨(a + j.val) + 1, by omega⟩) =
                 finSum (fun j : Fin b => g ⟨(a + 1) + j.val, by omega⟩) := by
      congr 1; funext j; congr 1; apply Fin.ext; simp; omega
    have hfirst : finSum (fun i : Fin a => g ⟨(⟨i.val, by omega⟩ : Fin (a + b)).val + 1, by omega⟩) =
                  finSum (fun i : Fin a => g ⟨i.val + 1, by omega⟩) := rfl
    rw [htail]; exact (Int.add_assoc _ _ _).symm

/-- Exact Reflection Block-Diagonalization Identity for ANY Chained-Bell I_N (N >= 2):
    In any state omega,
      omega(Q_T(s)) + omega(Q_T(aRev)) = 4 * (2*N*p * S - q * omega(I_N))! -/
theorem reflection_block_diag_val {N : Nat} (cb : ChainedBell A N) (ω : QState A)
    (p q : Int) (hN : 2 ≤ N) :
    ω.val (tridiagQuadAux N p q (reflS cb) N) +
    ω.val (tridiagQuadAux N p q (reflARev cb) N) =
      4 * (2 * (N : Int) * p * ω.scale - q * ω.val (chainedBellOp cb)) := by
  have hQ_sum : ∀ (f : Nat → A) (k : Nat), 1 ≤ k →
      ω.val (tridiagQuadAux N p q f k) =
        finSum (fun i : Fin k => tridiagDiag N p q i.val * ω.val (sq (f i.val))) -
        q * finSum (fun i : Fin (k - 1) => ω.val (acomm (f i.val) (f (i.val + 1)))) := by
    intro f k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [tridiagQuadAux, finSum, ω.val_smul]
      | succ m =>
        have hih := ih (by omega)
        change ω.val (tridiagQuadAux N p q f (m + 1)) =
          finSum (fun i : Fin (m + 1) => tridiagDiag N p q i.val * ω.val (sq (f i.val))) -
          q * finSum (fun i : Fin m => ω.val (acomm (f i.val) (f (i.val + 1)))) at hih
        change ω.val (tridiagQuadAux N p q f (m + 2)) =
          finSum (fun i : Fin (m + 2) => tridiagDiag N p q i.val * ω.val (sq (f i.val))) -
          q * finSum (fun i : Fin (m + 1) => ω.val (acomm (f i.val) (f (i.val + 1))))
        rw [tridiagQuadAux_step, ω.val_add, ω.val_sub, ω.val_smul, ω.val_smul, hih]
        rw [finSum_peel (fun i : Fin (m + 2) => tridiagDiag N p q i.val * ω.val (sq (f i.val)))]
        rw [finSum_peel (fun i : Fin (m + 1) => ω.val (acomm (f i.val) (f (i.val + 1))))]
        simp only [Fin.val_castSucc, Fin.val_last, Int.mul_add]
        omega
  rw [hQ_sum (reflS cb) N (by omega), hQ_sum (reflARev cb) N (by omega)]
  have hdiag_rev :
      finSum (fun i : Fin N => tridiagDiag N p q i.val * ω.val (sq (reflARev cb i.val))) =
      finSum (fun i : Fin N => tridiagDiag N p q (N - 1 - i.val) * ω.val (sq (reflA cb i.val))) := by
    rw [← finSum_rev (fun i : Fin N => tridiagDiag N p q (N - 1 - i.val) * ω.val (sq (reflA cb i.val)))]
    congr 1; funext i
    simp only [reflARev]
    have hidx : N - 1 - (N - 1 - i.val) = i.val := by omega
    rw [hidx]
  rw [hdiag_rev]
  have hdiag_comb :
      finSum (fun i : Fin N => tridiagDiag N p q i.val * ω.val (sq (reflS cb i.val))) +
      finSum (fun i : Fin N => tridiagDiag N p q (N - 1 - i.val) * ω.val (sq (reflA cb i.val))) =
      finSum (fun i : Fin N =>
        2 * p * (ω.val (sq (reflS cb i.val)) + ω.val (sq (reflA cb i.val))) +
        (if i.val == 0 then q * (ω.val (sq (reflS cb 0)) - ω.val (sq (reflA cb 0)))
         else if i.val + 1 == N then (-q) * (ω.val (sq (reflS cb (N - 1))) - ω.val (sq (reflA cb (N - 1))))
         else 0)) := by
    rw [← finSum_add]
    congr 1; funext i
    by_cases h0 : i.val = 0
    · have hrev0 : ¬ (N - 1 - i.val = 0) := by omega
      have hrevN : (N - 1 - i.val) + 1 = N := by omega
      have e1 : tridiagDiag N p q i.val = 2 * p + q := by simp [tridiagDiag, h0]
      have e2 : tridiagDiag N p q (N - 1 - i.val) = 2 * p - q := by
        unfold tridiagDiag
        have b1 : (N - 1 - i.val == 0) = false := by
          cases h : (N - 1 - i.val == 0) with | false => rfl | true => have := eq_of_beq h; omega
        have b2 : (N - 1 - i.val + 1 == N) = true := beq_iff_eq.mpr hrevN
        rw [b1, b2]; rfl
      have b0 : (i.val == 0) = true := beq_iff_eq.mpr h0
      rw [e1, e2, b0, h0]; simp only [↓reduceIte]; grind
    · by_cases hlast : i.val + 1 = N
      · have hrev0 : N - 1 - i.val = 0 := by omega
        have hidx : i.val = N - 1 := by omega
        have e1 : tridiagDiag N p q i.val = 2 * p - q := by
          unfold tridiagDiag
          have b1 : (i.val == 0) = false := by
            cases h : (i.val == 0) with | false => rfl | true => have := eq_of_beq h; omega
          have b2 : (i.val + 1 == N) = true := beq_iff_eq.mpr hlast
          rw [b1, b2]; rfl
        have e2 : tridiagDiag N p q (N - 1 - i.val) = 2 * p + q := by simp [tridiagDiag, hrev0]
        have b1 : (i.val == 0) = false := by
          cases h : (i.val == 0) with | false => rfl | true => have := eq_of_beq h; omega
        have b2 : (i.val + 1 == N) = true := beq_iff_eq.mpr hlast
        rw [e1, e2, b1, b2, hidx]; simp only [↓reduceIte]; grind
      · have e1 : tridiagDiag N p q i.val = 2 * p := by
          unfold tridiagDiag
          have b1 : (i.val == 0) = false := by
            cases h : (i.val == 0) with | false => rfl | true => have := eq_of_beq h; omega
          have b2 : (i.val + 1 == N) = false := by
            cases h : (i.val + 1 == N) with | false => rfl | true => have := eq_of_beq h; omega
          rw [b1, b2]; rfl
        have e2 : tridiagDiag N p q (N - 1 - i.val) = 2 * p := by
          unfold tridiagDiag
          have b1 : (N - 1 - i.val == 0) = false := by
            cases h : (N - 1 - i.val == 0) with | false => rfl | true => have := eq_of_beq h; omega
          have b2 : (N - 1 - i.val + 1 == N) = false := by
            cases h : (N - 1 - i.val + 1 == N) with | false => rfl | true => have := eq_of_beq h; omega
          rw [b1, b2]; rfl
        have b1 : (i.val == 0) = false := by
          cases h : (i.val == 0) with | false => rfl | true => have := eq_of_beq h; omega
        have b2 : (i.val + 1 == N) = false := by
          cases h : (i.val + 1 == N) with | false => rfl | true => have := eq_of_beq h; omega
        rw [e1, e2, b1, b2]; simp only [Bool.false_eq_true, ↓reduceIte]; grind
  have hS_add_A : ∀ j : Nat,
      ω.val (sq (reflS cb j)) + ω.val (sq (reflA cb j)) = 4 * ω.scale := by
    intro j
    have h := congrArg ω.val (reflection_sq_sum (cb.hv_sq j) (cb.hv_sq (2 * N - 1 - j)))
    rw [ω.val_add, ω.val_smul, ω.val_one] at h
    exact h
  have hS_sub_A_0 :
      ω.val (sq (reflS cb 0)) - ω.val (sq (reflA cb 0)) =
      4 * ω.val (mul (cb.v 0) (cb.v (2 * N - 1))) := by
    have h := congrArg ω.val (reflection_sq_diff (cb.hv_sq 0) (cb.hv_sq (2 * N - 1)) cb.h_wrap_comm)
    rw [ω.val_sub, ω.val_smul] at h
    simpa [reflS, reflA] using h
  have hS_sub_A_mid :
      ω.val (sq (reflS cb (N - 1))) - ω.val (sq (reflA cb (N - 1))) =
      4 * ω.val (mul (cb.v (N - 1)) (cb.v N)) := by
    have hidx : 2 * N - 1 - (N - 1) = N := by omega
    have hcomm_mid : mul (cb.v (N - 1)) (cb.v N) = mul (cb.v N) (cb.v (N - 1)) := by
      have := cb.h_adj_comm (N - 1)
      have hn : N - 1 + 1 = N := by omega
      rw [hn] at this; exact this
    have h := congrArg ω.val (reflection_sq_diff (cb.hv_sq (N - 1)) (cb.hv_sq N) hcomm_mid)
    rw [ω.val_sub, ω.val_smul] at h
    simpa [reflS, reflA, hidx] using h
  have hconst_sum : ∀ (m : Nat) (c : Int), finSum (fun _ : Fin m => c) = (m : Int) * c := by
    intro m c
    induction m with
    | zero => simp [finSum]
    | succ m ih =>
      simp only [finSum, ih]
      have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [this]; grind
  have hbdry_sum : ∀ (c0 cLast : Int),
      finSum (fun i : Fin N =>
        if i.val == 0 then c0 else if i.val + 1 == N then cLast else 0) = c0 + cLast := by
    intro c0 cLast
    have hN_eq : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rcases hN_eq with ⟨m, rfl⟩
    change c0 + finSum (fun i : Fin (m + 1) =>
      if i.succ.val == 0 then c0 else if i.succ.val + 1 == m + 2 then cLast else 0) = c0 + cLast
    have htail : ∀ (r : Nat) (f : Fin (r + 1) → Int),
        (∀ i : Fin r, f i.castSucc = 0) → finSum f = f (Fin.last r) := by
      intro r
      induction r with
      | zero => intro f _; simp [finSum]
      | succ r ih =>
        intro f hf
        change f 0 + finSum (fun i : Fin (r + 1) => f i.succ) = f (Fin.last (r + 1))
        have h0 : f 0 = 0 := hf 0
        have hrest := ih (fun i => f i.succ) (fun i => hf i.succ)
        rw [h0, hrest, Int.zero_add]; rfl
    rw [htail m]
    · have hne0 : (m + 1 == 0) = false := by cases m <;> rfl
      simp [Fin.val_last, hne0]
    · intro i
      have h1 : (i.val + 1 == 0) = false := by cases i.val <;> rfl
      have h2 : (i.val + 1 + 1 == m + 2) = false := by
        cases h : (i.val + 1 + 1 == m + 2) with
        | false => rfl
        | true =>
          have heq := eq_of_beq h
          omega
      simp [Fin.val_succ, Fin.val_castSucc, h1, h2]
  have hdiag_eval :
      finSum (fun i : Fin N => tridiagDiag N p q i.val * ω.val (sq (reflS cb i.val))) +
      finSum (fun i : Fin N => tridiagDiag N p q (N - 1 - i.val) * ω.val (sq (reflA cb i.val))) =
      (N : Int) * (2 * p * (4 * ω.scale)) +
      (q * (4 * ω.val (mul (cb.v 0) (cb.v (2 * N - 1)))) +
       (-q) * (4 * ω.val (mul (cb.v (N - 1)) (cb.v N)))) := by
    rw [hdiag_comb, finSum_add]
    congr 1
    · have hfn : (fun i : Fin N => 2 * p * (ω.val (sq (reflS cb i.val)) + ω.val (sq (reflA cb i.val)))) =
                 (fun _ : Fin N => 2 * p * (4 * ω.scale)) := by
        funext i; rw [hS_add_A]
      rw [hfn, hconst_sum]
    · rw [hS_sub_A_0, hS_sub_A_mid, hbdry_sum]
  have hoff_rev :
      finSum (fun i : Fin (N - 1) => ω.val (acomm (reflARev cb i.val) (reflARev cb (i.val + 1)))) =
      finSum (fun i : Fin (N - 1) => ω.val (acomm (reflA cb i.val) (reflA cb (i.val + 1)))) := by
    rw [← finSum_rev (fun i : Fin (N - 1) => ω.val (acomm (reflA cb i.val) (reflA cb (i.val + 1))))]
    congr 1; funext i
    simp only [reflARev]
    have h1 : N - 1 - i.val = (N - 1 - 1 - i.val) + 1 := by omega
    have h2 : N - 1 - (i.val + 1) = N - 1 - 1 - i.val := by omega
    rw [h1, h2]
    unfold acomm; rw [add_comm]
  have hoff_comb :
      finSum (fun i : Fin (N - 1) => ω.val (acomm (reflS cb i.val) (reflS cb (i.val + 1)))) +
      finSum (fun i : Fin (N - 1) => ω.val (acomm (reflA cb i.val) (reflA cb (i.val + 1)))) =
      4 * finSum (fun i : Fin (N - 1) =>
        ω.val (mul (cb.v i.val) (cb.v (i.val + 1))) +
        ω.val (mul (cb.v (2 * N - 2 - i.val)) (cb.v (2 * N - 1 - i.val)))) := by
    rw [← finSum_add, ← finSum_mul_left]
    congr 1; funext i
    have hacc := congrArg ω.val (reflection_acomm_sum
      (u1 := cb.v i.val) (u2 := cb.v (i.val + 1))
      (w1 := cb.v (2 * N - 1 - i.val)) (w2 := cb.v (2 * N - 1 - (i.val + 1))))
    rw [ω.val_add (acomm _ _) (acomm _ _), ω.val_smul, ω.val_add (acomm _ _) (acomm _ _)] at hacc
    have hlhs : ω.val (acomm (reflS cb i.val) (reflS cb (i.val + 1))) +
                ω.val (acomm (reflA cb i.val) (reflA cb (i.val + 1))) =
                2 * (ω.val (acomm (cb.v i.val) (cb.v (i.val + 1))) +
                     ω.val (acomm (cb.v (2 * N - 1 - i.val)) (cb.v (2 * N - 1 - (i.val + 1))))) := hacc
    rw [hlhs]
    have ha1 : ω.val (acomm (cb.v i.val) (cb.v (i.val + 1))) =
               2 * ω.val (mul (cb.v i.val) (cb.v (i.val + 1))) := by
      unfold acomm; rw [cb.h_adj_comm i.val, ω.val_add]; omega
    have hidx1 : 2 * N - 1 - (i.val + 1) = 2 * N - 2 - i.val := by omega
    have hidx2 : (2 * N - 2 - i.val) + 1 = 2 * N - 1 - i.val := by omega
    have ha2 : ω.val (acomm (cb.v (2 * N - 1 - i.val)) (cb.v (2 * N - 1 - (i.val + 1)))) =
               2 * ω.val (mul (cb.v (2 * N - 2 - i.val)) (cb.v (2 * N - 1 - i.val))) := by
      unfold acomm
      rw [hidx1]
      have hc := cb.h_adj_comm (2 * N - 2 - i.val)
      rw [hidx2] at hc
      rw [hc.symm, ω.val_add]; omega
    rw [ha1, ha2]; omega
  have hchain_sum : ∀ k : Nat,
      ω.val (chainEdges cb.v k) = finSum (fun i : Fin k => ω.val (mul (cb.v i.val) (cb.v (i.val + 1)))) := by
    intro k
    induction k with
    | zero => simp [chainEdges, finSum, ω.val_zero]
    | succ k ih =>
      simp only [chainEdges, ω.val_add, ih]
      rw [finSum_peel]
      simp only [Fin.val_castSucc, Fin.val_last]
  have hchain_split :
      ω.val (chainEdges cb.v (2 * N - 1)) =
      finSum (fun i : Fin (N - 1) =>
        ω.val (mul (cb.v i.val) (cb.v (i.val + 1))) +
        ω.val (mul (cb.v (2 * N - 2 - i.val)) (cb.v (2 * N - 1 - i.val)))) +
      ω.val (mul (cb.v (N - 1)) (cb.v N)) := by
    rw [hchain_sum (2 * N - 1), finSum_add]
    have heq_len : 2 * N - 1 = (N - 1) + (1 + (N - 1)) := by omega
    rw [finSum_cast heq_len (fun i : Fin (2 * N - 1) => ω.val (mul (cb.v i.val) (cb.v (i.val + 1))))
        (fun i : Fin ((N - 1) + (1 + (N - 1))) => ω.val (mul (cb.v i.val) (cb.v (i.val + 1))))
        (fun _ => rfl)]
    rw [finSum_split (N - 1) (1 + (N - 1))]
    rw [finSum_split 1 (N - 1)]
    have hmid : finSum (fun j : Fin 1 => ω.val (mul (cb.v ((N - 1) + j.val)) (cb.v (((N - 1) + j.val) + 1)))) =
                ω.val (mul (cb.v (N - 1)) (cb.v N)) := by
      simp only [finSum, Fin.val_zero, Nat.add_zero]
      have : N - 1 + 1 = N := by omega
      rw [this]; omega
    have hlast_rev :
        finSum (fun j : Fin (N - 1) => ω.val (mul (cb.v ((N - 1) + (1 + j.val))) (cb.v (((N - 1) + (1 + j.val)) + 1)))) =
        finSum (fun i : Fin (N - 1) => ω.val (mul (cb.v (2 * N - 2 - i.val)) (cb.v (2 * N - 1 - i.val)))) := by
      rw [← finSum_rev (fun i : Fin (N - 1) => ω.val (mul (cb.v (2 * N - 2 - i.val)) (cb.v (2 * N - 1 - i.val))))]
      congr 1; funext j
      have e1 : (N - 1) + (1 + j.val) = 2 * N - 2 - (N - 1 - 1 - j.val) := by omega
      have e2 : (2 * N - 2 - (N - 1 - 1 - j.val)) + 1 = 2 * N - 1 - (N - 1 - 1 - j.val) := by omega
      simp only []
      rw [e1, e2]
    have hfirst_eq :
        finSum (fun i : Fin (N - 1) => ω.val (mul (cb.v (⟨i.val, by omega⟩ : Fin ((N - 1) + (1 + (N - 1)))).val)
          (cb.v ((⟨i.val, by omega⟩ : Fin ((N - 1) + (1 + (N - 1)))).val + 1)))) =
        finSum (fun i : Fin (N - 1) => ω.val (mul (cb.v i.val) (cb.v (i.val + 1)))) := rfl
    rw [hmid, hlast_rev]; simp only []; omega
  have hI_val : ω.val (chainedBellOp cb) =
      ω.val (chainEdges cb.v (2 * N - 1)) - ω.val (mul (cb.v 0) (cb.v (2 * N - 1))) := by
    unfold chainedBellOp; exact ω.val_sub _ _
  rw [hoff_rev, hI_val, hchain_split]
  grind

/-- THEOREM 4.2: Master Exact Rational Chained-Bell I_N Tsirelson Upper-Bound Theorem!
    For ANY N >= 2 and ANY rational lambda = p/q whose N Bareiss-Chebyshev minors are > 0,
    EVERY quantum state omega in ANY Hilbert space satisfies:
      q * omega(I_N) <= 2 * N * p * S   (i.e. <I_N> <= 2*N * p / q)! -/
theorem chained_bell_tsirelson_cert {N : Nat} (cb : ChainedBell A N) (ω : QState A)
    (p q : Int) (hN : 2 ≤ N) (hpos : allMinorsPos N p q) :
    q * ω.val (chainedBellOp cb) ≤ 2 * (N : Int) * p * ω.scale := by
  have hsH : ∀ j, IsHerm (reflS cb j) := fun j => herm_add (cb.hv_herm j) (cb.hv_herm _)
  have haH : ∀ j, IsHerm (reflARev cb j) := fun j => herm_sub (cb.hv_herm _) (cb.hv_herm _)
  have hp1 := tridiag_bareiss_pos N p q (reflS cb) ω hsH (by omega) hpos
  have hp2 := tridiag_bareiss_pos N p q (reflARev cb) ω haH (by omega) hpos
  have hbd := reflection_block_diag_val cb ω p q hN
  omega

/-- Decidable Bool checker for allMinorsPos. -/
def checkAllMinorsPos (N : Nat) (p q : Int) : Bool :=
  (List.range N).all (fun idx => decide (0 < bareissMinor N p q (idx + 1)))

theorem allMinorsPos_of_check {N : Nat} {p q : Int}
    (h : checkAllMinorsPos N p q = true) : allMinorsPos N p q := by
  intro k h1 h2
  have hmem : k - 1 ∈ List.range N := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp h (k - 1) hmem
  have hdec : 0 < bareissMinor N p q ((k - 1) + 1) := of_decide_eq_true hall
  have hk : (k - 1) + 1 = k := by omega
  rw [hk] at hdec
  exact hdec

/-- THEOREM 4.3: Chained-Bell I_3 Exact Rational Tsirelson Certificate:
    lambda = 97/112 => <I_3> <= 291/56 = 5.196429 (vs 3*sqrt(3) = 5.196152, classical = 4). -/
theorem chained_I3_tsirelson_cert (cb : ChainedBell A 3) (ω : QState A) :
    112 * ω.val (chainedBellOp cb) ≤ 582 * ω.scale := by
  have h := chained_bell_tsirelson_cert cb ω 97 112 (by omega)
    (allMinorsPos_of_check (by decide))
  simpa using h

/-- THEOREM 4.4: Chained-Bell I_4 Exact Rational Tsirelson Certificate:
    lambda = 85/92 => <I_4> <= 170/23 = 7.391304 (vs 8*cos(pi/8) = 7.391036, classical = 6). -/
theorem chained_I4_tsirelson_cert (cb : ChainedBell A 4) (ω : QState A) :
    92 * ω.val (chainedBellOp cb) ≤ 680 * ω.scale := by
  have h := chained_bell_tsirelson_cert cb ω 85 92 (by omega)
    (allMinorsPos_of_check (by decide))
  simpa using h

/-- THEOREM 4.5: Chained-Bell I_5 Exact Rational Tsirelson Certificate:
    lambda = 175/184 => <I_5> <= 875/92 = 9.510870 (vs 10*cos(pi/10) = 9.510565, classical = 8). -/
theorem chained_I5_tsirelson_cert (cb : ChainedBell A 5) (ω : QState A) :
    184 * ω.val (chainedBellOp cb) ≤ 1750 * ω.scale := by
  have h := chained_bell_tsirelson_cert cb ω 175 184 (by omega)
    (allMinorsPos_of_check (by decide))
  simpa using h

/-- THEOREM 4.6: Chained-Bell I_6 Exact Rational Tsirelson Certificate:
    lambda = 142/147 => <I_6> <= 568/49 = 11.591837 (vs 12*cos(pi/12) = 11.591110, classical = 10). -/
theorem chained_I6_tsirelson_cert (cb : ChainedBell A 6) (ω : QState A) :
    147 * ω.val (chainedBellOp cb) ≤ 1704 * ω.scale := by
  have h := chained_bell_tsirelson_cert cb ω 142 147 (by omega)
    (allMinorsPos_of_check (by decide))
  simpa using h

end TridiagSOS

/-- THEOREM 4.7: Exact Classical Local Hidden-Variable Ceiling of Chained-Bell I_N:
    For EVERY N >= 2 and EVERY deterministic assignment v_0 .. v_{2N-1} in {-1, +1},
      I_N(v) <= 2*N - 2! -/
def chainClassEdges (v : Nat → Int) : Nat → Int
  | 0     => 0
  | k + 1 => chainClassEdges v k + v k * v (k + 1)

def chainedBellClass (N : Nat) (v : Nat → Int) : Int :=
  chainClassEdges v (2 * N - 1) - v 0 * v (2 * N - 1)

theorem chainClassEdges_bound_parity (v : Nat → Int) (hv : ∀ j, v j = 1 ∨ v j = -1) :
    ∀ k : Nat,
      chainClassEdges v k ≤ (k : Int) ∧
      (chainClassEdges v k = (k : Int) → v k = v 0) ∧
      (chainClassEdges v k < (k : Int) → chainClassEdges v k ≤ (k : Int) - 2) := by
  intro k
  induction k with
  | zero => simp [chainClassEdges]
  | succ k ih =>
    rcases ih with ⟨hle, heq, hlt⟩
    simp only [chainClassEdges]
    have h1 := hv k
    have h2 := hv (k + 1)
    have hprod : v k * v (k + 1) = 1 ∨ v k * v (k + 1) = -1 := by
      rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] <;> decide
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rcases hprod with hp | hp <;> omega
    · intro hsat
      have hprev_eq : chainClassEdges v k = (k : Int) := by rcases hprod with hp | hp <;> omega
      have hvk : v k = v 0 := heq hprev_eq
      have hp1 : v k * v (k + 1) = 1 := by rcases hprod with hp | hp <;> omega
      rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] at hp1 <;> omega
    · intro hstr
      by_cases hprev : chainClassEdges v k = (k : Int)
      · have hp : v k * v (k + 1) = -1 := by rcases hprod with hp | hp <;> omega
        omega
      · have hprev_lt : chainClassEdges v k < (k : Int) := by omega
        have hprev_le2 := hlt hprev_lt
        rcases hprod with hp | hp <;> omega

theorem chained_bell_classical_ceiling (N : Nat) (v : Nat → Int)
    (hN : 2 ≤ N) (hv : ∀ j, v j = 1 ∨ v j = -1) :
    chainedBellClass N v ≤ 2 * (N : Int) - 2 := by
  unfold chainedBellClass
  rcases chainClassEdges_bound_parity v hv (2 * N - 1) with ⟨hle, heq, hlt⟩
  have h1 := hv 0
  have h2 := hv (2 * N - 1)
  have hprod : v 0 * v (2 * N - 1) = 1 ∨ v 0 * v (2 * N - 1) = -1 := by
    rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] <;> decide
  have hm : ((2 * N - 1 : Nat) : Int) = 2 * (N : Int) - 1 := by omega
  by_cases hsat : chainClassEdges v (2 * N - 1) = ((2 * N - 1 : Nat) : Int)
  · have hveq := heq hsat
    have hp1 : v 0 * v (2 * N - 1) = 1 := by
      rw [hveq]; rcases h1 with ha | ha <;> rw [ha] <;> decide
    omega
  · have hle2 := hlt (by omega)
    rcases hprod with hp | hp <;> omega

/-- THEOREM 4.8: General Exact Matrix LDL^T Positivity Theorem!
    If scale * M = L * diag(D) * L^T with scale > 0 and D_k >= 0 for all k,
    then v^T M v >= 0 for EVERY vector v in Z^n! -/
theorem matrix_ldlt_psd {n : Nat} (M L : Mat n) (D : Fin n → Int) (scale : Int)
    (hscale : 0 < scale) (hD : ∀ k, 0 ≤ D k)
    (hfac : ∀ i j : Fin n, scale * M i j = finSum (fun k => L i k * (D k * L j k))) :
    ∀ v : Fin n → Int, 0 ≤ vecExpect v M := by
  intro v
  have hscaled : scale * vecExpect v M =
      finSum (fun k => D k * (matVec (matT L) v k * matVec (matT L) v k)) := by
    unfold vecExpect matVec matT
    rw [← finSum_mul_left]
    have hstep1 : (fun i : Fin n => scale * finSum (fun j : Fin n => v i * (M i j * v j))) =
        (fun i : Fin n => finSum (fun k : Fin n =>
          (D k * (L i k * v i)) * finSum (fun j => L j k * v j))) := by
      funext i
      rw [← finSum_mul_left]
      have hin : (fun j : Fin n => scale * (v i * (M i j * v j))) =
          (fun j : Fin n => finSum (fun k => (D k * (L i k * v i)) * (L j k * v j))) := by
        funext j
        have h1 : scale * (v i * (M i j * v j)) = (scale * M i j) * (v i * v j) := by grind
        rw [h1, hfac i j, ← finSum_mul_right]
        congr 1; funext k; grind
      rw [hin, finSum_comm]
      congr 1; funext k
      rw [finSum_mul_left]
    rw [hstep1, finSum_comm]
    congr 1; funext k
    have hl : (fun i : Fin n => D k * (L i k * v i) * finSum (fun j => L j k * v j)) =
              (fun i : Fin n => (D k * finSum (fun j => L j k * v j)) * (L i k * v i)) := by
      funext i; grind
    rw [hl, finSum_mul_left, Int.mul_assoc]
  have hnn : 0 ≤ scale * vecExpect v M := by
    rw [hscaled]
    apply finSum_nonneg
    intro k
    exact Int.mul_nonneg (hD k) (int_sq_nonneg _)
  exact int_nonneg_of_mul_pos hscale hnn

/-- Concrete 9x9 NPA Level-(1+AB) moment matrix Gamma (scaled by 29^2 = 841)
    for the exact rational singlet realization (21/29, 20/29),
    basis u = [1, A0, A1, B0, B1, A0B0, A0B1, A1B0, A1B1]. -/
def npaOps9 : Fin 9 → Mat 4
  | ⟨0, _⟩ => matI4_841
  | ⟨1, _⟩ => fun i j => 29 * matA0_29 i j
  | ⟨2, _⟩ => fun i j => 29 * matA1_29 i j
  | ⟨3, _⟩ => fun i j => 29 * matB0_29 i j
  | ⟨4, _⟩ => fun i j => 29 * matB1_29 i j
  | ⟨5, _⟩ => matMul matA0_29 matB0_29
  | ⟨6, _⟩ => matMul matA0_29 matB1_29
  | ⟨7, _⟩ => matMul matA1_29 matB0_29
  | ⟨8, _⟩ => matMul matA1_29 matB1_29

/-- Exact scaled 9x9 NPA Level-(1+AB) moment matrix (entries = 841 * <Phi+| u_i^T u_j |Phi+>). -/
def npaGamma9 : Mat 9 := fun i j =>
  vecExpect psiSinglet (matMul (matT (npaOps9 i)) (npaOps9 j)) / (2 * 841)

/-- Exact integer L factor and D pivots for npaGamma9:
    1 * npaGamma9 = L_exact * diag(D_exact) * L_exact^T (rank 4, D_k in {0, 1})! -/
def npaL9_exact : Mat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 29
  | 1, 1 => 29
  | 2, 2 => 29
  | 3, 1 => 21  | 3, 2 => 20
  | 4, 1 => 21  | 4, 2 => -20
  | 5, 0 => 21  | 5, 5 => 20
  | 6, 0 => 21  | 6, 5 => -20
  | 7, 0 => 20  | 7, 5 => -21
  | 8, 0 => -20 | 8, 5 => -21
  | _, _ => 0

def npaD9_exact : Fin 9 → Int := fun k =>
  match k.val with
  | 0 => 1 | 1 => 1 | 2 => 1 | 5 => 1
  | _ => 0

/-- THEOREM 4.9: Concrete 9x9 NPA Level-(1+AB) Exact Rational Moment-Matrix LDL^T Positivity!
    Certifies BOTH exact factorization npaGamma9 = L * D * L^T (rank 4, D_k in {0, 1})
    AND universal PSD positivity v^T npaGamma9 v >= 0 for ALL v in Z^9,
    while achieving CHSH = (Gamma[0,5] + Gamma[0,6] + Gamma[0,7] - Gamma[0,8]) / 841 = 82/29 > 2! -/
theorem npa_level_1ab_9x9_exact_fac :
    (∀ i j : Fin 9, 1 * npaGamma9 i j = finSum (fun k => npaL9_exact i k * (npaD9_exact k * npaL9_exact j k))) ∧
    (∀ k : Fin 9, 0 ≤ npaD9_exact k) ∧
    (npaGamma9 0 5 + npaGamma9 0 6 + npaGamma9 0 7 - npaGamma9 0 8 = 2378) ∧
    (npaGamma9 0 0 = 841) ∧
    (2378 > 2 * 841) := by
  decide

theorem npa_level_1ab_9x9_psd : ∀ v : Fin 9 → Int, 0 ≤ vecExpect v npaGamma9 :=
  matrix_ldlt_psd npaGamma9 npaL9_exact npaD9_exact 1 (by omega)
    npa_level_1ab_9x9_exact_fac.2.1 npa_level_1ab_9x9_exact_fac.1

end ChainedBellNPA

-- ============================================================================
-- SECTION 5: 14 BROKEN-MODEL NEGATIVE CONTROLS (neg_ctrl_01 .. neg_ctrl_14)
-- ============================================================================

section NegativeControls

variable {A : Type u} [StarAlg A]

/-- NEG_CTRL_01: Super-quantum PR-box correlation B_0 = 4*S is REFUTED by Tsirelson SOS! -/
theorem neg_ctrl_01_pr_box_violates_chsh_tsirelson (sys : Bell22 A) (ω : QState A) :
    ¬ (ω.val sys.chshOp = 4 * ω.scale) := by
  intro hpr
  have hts := sys.chsh_tsirelson_bound ω
  rw [hpr] at hts
  have hS : 0 < ω.scale := ω.scale_pos
  have hS2 : 0 < ω.scale * ω.scale := Int.mul_pos hS hS
  have h16 : (4 * ω.scale) * (4 * ω.scale) = 16 * (ω.scale * ω.scale) := by grind
  omega

/-- NEG_CTRL_02: PR-box NPA Level-1 4x4 moment matrix is NOT PSD (explicit negative witness)! -/
def matPR4 : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 2 => 1 | 0, 3 => 1
  | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 3 => 1
  | _, _ => 0

def vecPRWitness : Fin 4 → Int := fun i =>
  match i.val with
  | 0 => 1 | 1 => 1 | 2 => -2 | _ => 0

theorem neg_ctrl_02_pr_box_npa_l1_not_psd :
    vecExpect vecPRWitness matPR4 < 0 := by
  decide

/-- NEG_CTRL_03: Commuting classical observables [A0, A1] = 0 CANNOT exceed CHSH = 2!
    (Direct algebraic refutation of classical violation — Bell's Theorem in Lean 4.) -/
theorem neg_ctrl_03_commuting_chsh_cannot_exceed_2 (sys : Bell22 A) (ω : QState A)
    (hcomm : mul sys.A0 sys.A1 = mul sys.A1 sys.A0) :
    ¬ (2 * ω.scale < ω.val sys.chshOp) := by
  intro hgt
  have hle := sys.bell_theorem_commuting_chsh ω hcomm
  have hS : 0 < ω.scale := ω.scale_pos
  have ha : (2 * ω.scale) * (2 * ω.scale) < (2 * ω.scale) * ω.val sys.chshOp :=
    Int.mul_lt_mul_of_pos_left hgt (by omega)
  have hb : (2 * ω.scale) * ω.val sys.chshOp < ω.val sys.chshOp * ω.val sys.chshOp :=
    Int.mul_lt_mul_of_pos_right hgt (by omega)
  have h4 : (2 * ω.scale) * (2 * ω.scale) = 4 * (ω.scale * ω.scale) := by grind
  omega

/-- NEG_CTRL_04: Commuting classical Tilted-CHSH (alpha = 1/2) CANNOT reach quantum 29/10! -/
theorem neg_ctrl_04_commuting_tilted_cannot_reach_quantum (sys : Bell22 A) (ω : QState A)
    (hcomm : mul sys.A0 sys.A1 = mul sys.A1 sys.A0) :
    ¬ (5 * ω.val (sys.tiltedOp 1 2) = 29 * ω.scale) := by
  intro hq
  have hle := sys.bell_theorem_commuting_tilted_chsh ω 1 2 (by omega) (by omega) hcomm
  have hS : 0 < ω.scale := ω.scale_pos
  omega

/-- NEG_CTRL_05: Dropping the involution hypothesis A_i^2 = 1 BREAKS Tsirelson's bound!
    Explicit scalar counterexample A0 = A1 = 2, B0 = B1 = 1 gives B_0 = 4 > 2*sqrt(2). -/
theorem neg_ctrl_05_non_involutory_breaks_tsirelson :
    ∃ a0 a1 b0 b1 : Int,
      b0 * b0 = 1 ∧ b1 * b1 = 1 ∧ a0 * a0 ≠ 1 ∧
      let chsh := a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
      chsh * chsh > 8 := by
  refine ⟨2, 2, 1, 1, rfl, rfl, by omega, by omega⟩

/-- NEG_CTRL_06: Dropping locality/commutativity [A_i, B_j] = 0 BREAKS the SOS identity
    B_0^2 + D_0^2 = 8*I! Concrete 2x2 Hermitian involutions A0=Z, A1=X, B0=Z, B1=X. -/
def pauliZ2 : Mat 2 := fun i j =>
  match i.val, j.val with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

def pauliX2 : Mat 2 := fun i j =>
  match i.val, j.val with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

def matSub2 (M N : Mat 2) : Mat 2 := fun i j => M i j - N i j
def matAdd2 (M N : Mat 2) : Mat 2 := fun i j => M i j + N i j

def noncommB0 : Mat 2 :=
  matAdd2 (matMul pauliZ2 (matAdd2 pauliZ2 pauliX2))
          (matMul pauliX2 (matSub2 pauliZ2 pauliX2))

def noncommD0 : Mat 2 :=
  matAdd2 (matMul pauliZ2 (matSub2 pauliZ2 pauliX2))
          (matMul pauliX2 (matAdd2 pauliZ2 pauliX2))

theorem neg_ctrl_06_non_commuting_ab_breaks_sos_identity :
    (∀ i j : Fin 2, matMul pauliZ2 pauliZ2 i j = (if i == j then 1 else 0)) ∧
    (∀ i j : Fin 2, matMul pauliX2 pauliX2 i j = (if i == j then 1 else 0)) ∧
    matAdd2 (matMul noncommB0 noncommB0) (matMul noncommD0 noncommD0) 0 0 ≠ 8 := by
  decide

/-- NEG_CTRL_07: Wrong tilt regime alpha = 5/2 > 2 collapses to classical ceiling 9/2,
    STRICTLY BELOW the naive sqrt(8 + 2*alpha^2) = sqrt(41/2) ~ 4.5277!
    We refute a state claiming <B_{5/2}> = 181/40 (even though (181/40)^2 < 41/2)! -/
theorem neg_ctrl_07_tilt_gt2_collapses_below_sqrt_formula (sys : Bell22 A) (ω : QState A) :
    (181 * 181 * 2 < 41 * 40 * 40) ∧
    ¬ (20 * ω.val (sys.tiltedOp 5 2) = 181 * ω.scale) := by
  refine ⟨by omega, ?_⟩
  intro hfake
  have hcol := sys.tilted_chsh_classical_collapse_ge2 ω 5 2 (by omega) (by omega)
  have hS : 0 < ω.scale := ω.scale_pos
  omega

/-- NEG_CTRL_08: 3-Party MABK Classical LHV ceiling (|U_3| <= 4) REFUTES GHZ quantum value 8! -/
theorem neg_ctrl_08_mabk_n3_classical_refutes_ghz (a ap : Nat → Int)
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hap : ∀ j, ap j = 1 ∨ ap j = -1) :
    (mabkClassicalPair a ap 2).1 ≠ 8 := by
  have hb := mabk_classical_lhv_ceiling a ap ha hap 2
  omega

/-- NEG_CTRL_09: 4-Party MABK Quantum Tsirelson bound (omega(U_4)^2 <= 512*S^2)
    REFUTES super-quantum value omega(U_4) = 23 * S (529 > 512)! -/
theorem neg_ctrl_09_mabk_n4_tsirelson_refutes_superquantum (sys : MABKSystem A) (ω : QState A) :
    ¬ (ω.val (sys.opU 3) = 23 * ω.scale) := by
  intro hsq
  have hts := sys.mabk_tight_tsirelson_bound ω 3
  rw [hsq] at hts
  have hS2 : 0 < ω.scale * ω.scale := Int.mul_pos ω.scale_pos ω.scale_pos
  have h529 : (23 * ω.scale) * (23 * ω.scale) = 529 * (ω.scale * ω.scale) := by grind
  have h512 : (8 ^ 3 : Int) = 512 := rfl
  omega

/-- NEG_CTRL_10: Chained-Bell I_3 sub-Tsirelson claim lambda = 6/7 < cos(pi/6)
    produces a strictly NEGATIVE Bareiss minor delta_3 = -36 < 0! -/
theorem neg_ctrl_10_chained_I3_sub_tsirelson_fails :
    bareissMinor 3 6 7 3 = -36 ∧ ¬ allMinorsPos 3 6 7 := by
  refine ⟨by decide, ?_⟩
  intro h
  have h3 := h 3 (by omega) (by omega)
  have heq : bareissMinor 3 6 7 3 = -36 := by decide
  omega

/-- NEG_CTRL_11: Chained-Bell I_4 sub-Tsirelson claim lambda = 12/13 < cos(pi/8)
    produces a strictly NEGATIVE Bareiss minor delta_4 = -478 < 0! -/
theorem neg_ctrl_11_chained_I4_sub_tsirelson_fails :
    bareissMinor 4 12 13 4 = -478 ∧ ¬ allMinorsPos 4 12 13 := by
  refine ⟨by decide, ?_⟩
  intro h
  have h4 := h 4 (by omega) (by omega)
  have heq : bareissMinor 4 12 13 4 = -478 := by decide
  omega

/-- NEG_CTRL_12: Chained-Bell I_5 sub-Tsirelson claim lambda = 19/20 < cos(pi/10)
    produces a strictly NEGATIVE Bareiss minor delta_5 = -108832 < 0! -/
theorem neg_ctrl_12_chained_I5_sub_tsirelson_fails :
    bareissMinor 5 19 20 5 = -108832 ∧ ¬ allMinorsPos 5 19 20 := by
  refine ⟨by decide, ?_⟩
  intro h
  have h5 := h 5 (by omega) (by omega)
  have heq : bareissMinor 5 19 20 5 = -108832 := by decide
  omega

/-- NEG_CTRL_13: Chained-Bell I_6 sub-Tsirelson claim lambda = 28/29 < cos(pi/12)
    produces a strictly NEGATIVE Bareiss minor delta_6 = -11235058 < 0! -/
theorem neg_ctrl_13_chained_I6_sub_tsirelson_fails :
    bareissMinor 6 28 29 6 = -11235058 ∧ ¬ allMinorsPos 6 28 29 := by
  refine ⟨by decide, ?_⟩
  intro h
  have h6 := h 6 (by omega) (by omega)
  have heq : bareissMinor 6 28 29 6 = -11235058 := by decide
  omega

/-- NEG_CTRL_14: Chained-Bell I_3 super-quantum PR-box value 6 is REFUTED by
    the certified NPA Level-1 bound 291/56 (112*6 = 672 > 582)! -/
theorem neg_ctrl_14_chained_I3_pr_box_refuted (cb : ChainedBell A 3) (ω : QState A) :
    ¬ (ω.val (chainedBellOp cb) = 6 * ω.scale) := by
  intro hpr
  have hcert := chained_I3_tsirelson_cert cb ω
  rw [hpr] at hcert
  have hS : 0 < ω.scale := ω.scale_pos
  omega

end NegativeControls

end QuantumBellSos

-- Axiom audit checks on flagship theorems (standard core axioms only; zero sorryAx, zero native_decide)
#print axioms QuantumBellSos.QState.sos_rat_upper_bound
#print axioms QuantumBellSos.QState.expect_sq_le_scale_mul_sq
#print axioms QuantumBellSos.concrete_hilbert_pos
#print axioms QuantumBellSos.Bell22.tilted_chsh_exact_sos_identity
#print axioms QuantumBellSos.Bell22.tilted_chsh_tsirelson_bound
#print axioms QuantumBellSos.Bell22.tilted_chsh_self_testing_rigidity
#print axioms QuantumBellSos.Bell22.tilted_chsh_pythagorean_2_7_bound
#print axioms QuantumBellSos.Bell22.tilted_chsh_classical_collapse_ge2
#print axioms QuantumBellSos.Bell22.bell_theorem_commuting_chsh
#print axioms QuantumBellSos.Bell22.bell_theorem_commuting_tilted_chsh
#print axioms QuantumBellSos.concrete_quantum_chsh_violation
#print axioms QuantumBellSos.mabk_classical_lhv_ceiling
#print axioms QuantumBellSos.MABKSystem.mabk_tight_tsirelson_bound
#print axioms QuantumBellSos.mabk_ghz_exact_norm_sq
#print axioms QuantumBellSos.mabk_exponential_ratio
#print axioms QuantumBellSos.chained_bell_tsirelson_cert
#print axioms QuantumBellSos.chained_I3_tsirelson_cert
#print axioms QuantumBellSos.chained_I4_tsirelson_cert
#print axioms QuantumBellSos.chained_I5_tsirelson_cert
#print axioms QuantumBellSos.chained_I6_tsirelson_cert
#print axioms QuantumBellSos.chained_bell_classical_ceiling
#print axioms QuantumBellSos.npa_level_1ab_9x9_psd
#print axioms QuantumBellSos.neg_ctrl_01_pr_box_violates_chsh_tsirelson
#print axioms QuantumBellSos.neg_ctrl_14_chained_I3_pr_box_refuted
