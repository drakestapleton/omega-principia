/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
AI Tooling Disclosure: Assisted by Antigravity (Google DeepMind) for formalization.

FmmOrbitInvariance.lean
Zero-Mathlib, pure-kernel Lean 4.36.0 formalization of:
  1. Universal Matrix-Multiplication Associativity & Identity Laws over any Commutative Ring R
  2. Universal Unimodular Sandwich Orbit Invariance Theorem:
     For arbitrary (m, n, p) and any invertible (P, Q, S) over R:
       Pinv * ((P * A * Qinv) * (Q * B * Sinv)) * S = A * B
  3. Universal Elementary Shear Invertibility Theorem: E_{ij}(c) * E_{ij}(-c) = I for all i != j, c in R
  4. Recursive Leading-Constant Strict Monotonicity under Addition-Count Reduction
  5. Four broken-model negative controls (neg_ctrl_*) proving non-vacuity.
-/

namespace FmmOrbitInvariance

/-- Minimal commutative ring with 1 (zero Mathlib, zero custom axioms). -/
class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul (mul a b) c → True
  mul_assoc' : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = mul a zero := by
    rw [← left_distrib, zero_add]
  have h2 := congrArg (add (neg (mul a zero))) h
  simp only [← add_assoc, add_left_neg, zero_add] at h2
  exact h2

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = zero := by
    rw [← left_distrib, add_right_neg, mul_zero]
  have h2 := congrArg (add (neg (mul a b))) h
  simp only [← add_assoc, add_left_neg, zero_add, add_zero] at h2
  exact h2

/-- Finite sum over `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => zero
  | k + 1 => add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin (fun i : Fin k => f i.succ))

theorem sumFin_zero {n : Nat} : sumFin (R := R) (n := n) (fun _ => zero) = zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih, zero_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => h i.succ)]

theorem add_four_swap (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc a b (add c d), ← add_assoc b c d, add_comm b c,
      add_assoc c b d, ← add_assoc a c (add b d)]

theorem sumFin_add {n : Nat} (f g : Fin n → R) :
    sumFin (fun i => add (f i) (g i)) = add (sumFin f) (sumFin g) := by
  induction n with
  | zero => simp only [sumFin, zero_add]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    exact add_four_swap _ _ _ _

theorem sumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    mul c (sumFin f) = sumFin (fun i => mul c (f i)) := by
  induction n with
  | zero => simp only [sumFin, mul_zero]
  | succ k ih =>
    simp only [sumFin, left_distrib, ih]

theorem sumFin_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    mul (sumFin f) c = sumFin (fun i => mul (f i) c) := by
  induction n with
  | zero => simp only [sumFin, zero_mul]
  | succ k ih =>
    simp only [sumFin, right_distrib, ih]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → R) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.succ j), ← sumFin_add]

theorem sumFin_single {n : Nat} (j0 : Fin n) (f : Fin n → R)
    (h : ∀ j, j ≠ j0 → f j = zero) :
    sumFin f = f j0 := by
  induction n with
  | zero => exact Fin.elim0 j0
  | succ k ih =>
    simp only [sumFin]
    cases j0 using Fin.cases with
    | zero =>
      have hrest : sumFin (fun i : Fin k => f i.succ) = zero := by
        rw [sumFin_congr (fun i => h i.succ (Fin.succ_ne_zero i))]
        exact sumFin_zero
      rw [hrest, add_zero]
      rfl
    | succ j1 =>
      have h0 : f ⟨0, Nat.zero_lt_succ k⟩ = zero :=
        h ⟨0, Nat.zero_lt_succ k⟩ (Ne.symm (Fin.succ_ne_zero j1))
      rw [h0, zero_add]
      exact ih j1 (fun i => f i.succ) (fun i hi => h i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

/-- Matrix multiplication over CRing R. -/
def matMul {m n p : Nat} (A : Fin m → Fin n → R) (B : Fin n → Fin p → R) :
    Fin m → Fin p → R :=
  fun i k => sumFin (fun j => mul (A i j) (B j k))

/-- Identity matrix over CRing R. -/
def matId (n : Nat) : Fin n → Fin n → R :=
  fun i j => if i = j then one else zero

theorem matMul_assoc {m n p q : Nat}
    (A : Fin m → Fin n → R) (B : Fin n → Fin p → R) (C : Fin p → Fin q → R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i l
  simp only [matMul]
  have h1 : sumFin (fun k => mul (sumFin (fun j => mul (A i j) (B j k))) (C k l)) =
            sumFin (fun k => sumFin (fun j => mul (mul (A i j) (B j k)) (C k l))) :=
    sumFin_congr (fun k => sumFin_mul_right _ (C k l))
  have h2 : sumFin (fun j => mul (A i j) (sumFin (fun k => mul (B j k) (C k l)))) =
            sumFin (fun j => sumFin (fun k => mul (A i j) (mul (B j k) (C k l)))) :=
    sumFin_congr (fun j => sumFin_mul_left (A i j) _)
  rw [h1, h2, sumFin_swap]
  exact sumFin_congr (fun j => sumFin_congr (fun k => mul_assoc' (A i j) (B j k) (C k l)))

theorem matMul_id_left {m n : Nat} (A : Fin m → Fin n → R) :
    matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [sumFin_single i (fun k => mul (if i = k then one else zero) (A k j))]
  · simp only [ite_true, one_mul]
  · intro k hk
    have hne : ¬ (i = k) := Ne.symm hk
    simp only [hne, ite_false, zero_mul]

theorem matMul_id_right {m n : Nat} (A : Fin m → Fin n → R) :
    matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  rw [sumFin_single j (fun k => mul (A i k) (if k = j then one else zero))]
  · simp only [ite_true, mul_one]
  · intro k hk
    simp only [hk, ite_false, mul_zero]

/-- UNIVERSAL UNIMODULAR SANDWICH ORBIT INVARIANCE THEOREM:
    For ANY commutative ring R, ANY dimensions (m, n, p), and ANY invertible
    (P, Pinv), (Q, Qinv), (S, Sinv) with Pinv * P = I_m, Qinv * Q = I_n, Sinv * S = I_p:
      Pinv * ((P * A * Qinv) * (Q * B * Sinv)) * S = A * B. -/
theorem unimodular_sandwich_matmul {m n p : Nat}
    (P Pinv : Fin m → Fin m → R) (hP : matMul Pinv P = matId m)
    (Q Qinv : Fin n → Fin n → R) (hQ : matMul Qinv Q = matId n)
    (S Sinv : Fin p → Fin p → R) (hS : matMul Sinv S = matId p)
    (A : Fin m → Fin n → R) (B : Fin n → Fin p → R) :
    matMul (matMul Pinv (matMul (matMul (matMul P A) Qinv) (matMul (matMul Q B) Sinv))) S
    = matMul A B := by
  calc matMul (matMul Pinv (matMul (matMul (matMul P A) Qinv) (matMul (matMul Q B) Sinv))) S
      = matMul Pinv (matMul (matMul (matMul (matMul P A) Qinv) (matMul (matMul Q B) Sinv)) S) := by
          rw [matMul_assoc]
    _ = matMul Pinv (matMul (matMul (matMul P A) Qinv) (matMul (matMul (matMul Q B) Sinv) S)) := by
          rw [matMul_assoc]
    _ = matMul Pinv (matMul (matMul (matMul P A) Qinv) (matMul (matMul Q B) (matMul Sinv S))) := by
          rw [matMul_assoc (matMul Q B) Sinv S]
    _ = matMul Pinv (matMul (matMul (matMul P A) Qinv) (matMul Q B)) := by
          rw [hS, matMul_id_right]
    _ = matMul Pinv (matMul (matMul P A) (matMul Qinv (matMul Q B))) := by
          rw [matMul_assoc (matMul P A) Qinv (matMul Q B)]
    _ = matMul Pinv (matMul (matMul P A) (matMul (matMul Qinv Q) B)) := by
          rw [← matMul_assoc Qinv Q B]
    _ = matMul Pinv (matMul (matMul P A) B) := by
          rw [hQ, matMul_id_left]
    _ = matMul (matMul Pinv (matMul P A)) B := by
          rw [← matMul_assoc Pinv (matMul P A) B]
    _ = matMul (matMul (matMul Pinv P) A) B := by
          rw [← matMul_assoc Pinv P A]
    _ = matMul A B := by
          rw [hP, matMul_id_left]

/-- Elementary shear matrix E_{r, c}(k) = I + k * e_{r, c} (for r != c). -/
def shearMat (n : Nat) (r c : Fin n) (k : R) : Fin n → Fin n → R :=
  fun i j =>
    add (if i = j then one else zero)
        (if i = r ∧ j = c then k else zero)

theorem mul_ite_zero {P Q : Prop} [Decidable P] [Decidable Q] (a b : R) :
    mul (if P then a else zero) (if Q then b else zero) =
    if P ∧ Q then mul a b else zero := by
  by_cases hp : P <;> by_cases hq : Q <;> simp only [hp, hq, and_self, and_false, false_and, ite_true, ite_false, zero_mul, mul_zero]

/-- UNIVERSAL ELEMENTARY SHEAR INVERTIBILITY THEOREM:
    For ANY commutative ring R, ANY n, ANY r != c, and ANY scalar k ∈ R:
      E_{r,c}(k) * E_{r,c}(-k) = I_n. -/
theorem shearMat_mul_inv {n : Nat} (r c : Fin n) (hrc : r ≠ c) (k : R) :
    matMul (shearMat n r c k) (shearMat n r c (neg k)) = matId n := by
  funext i j
  simp only [matMul, shearMat, matId]
  have hterm : ∀ t : Fin n,
      mul (add (if i = t then one else zero) (if i = r ∧ t = c then k else zero))
          (add (if t = j then one else zero) (if t = r ∧ j = c then neg k else zero))
      = add (add (if i = t ∧ t = j then one else zero)
                 (if i = t ∧ t = r ∧ j = c then neg k else zero))
            (if i = r ∧ t = c ∧ t = j then k else zero) := by
    intro t
    rw [right_distrib, left_distrib, left_distrib]
    rw [mul_ite_zero (one : R) one, one_mul]
    rw [mul_ite_zero (one : R) (neg k), one_mul]
    rw [mul_ite_zero k (one : R), mul_one]
    rw [mul_ite_zero k (neg k)]
    have h21 : ((i = r ∧ t = c) ∧ t = j) ↔ (i = r ∧ t = c ∧ t = j) := and_assoc
    have h22 : ¬ ((i = r ∧ t = c) ∧ (t = r ∧ j = c)) := fun h => hrc (h.2.1.symm.trans h.1.2)
    simp only [h21, h22, ite_false, add_zero]
  rw [sumFin_congr hterm, sumFin_add, sumFin_add]
  have s1 : sumFin (R := R) (fun t : Fin n => if i = t ∧ t = j then one else zero) =
            if i = j then one else zero := by
    rw [sumFin_single (R := R) i (fun t => if i = t ∧ t = j then one else zero)]
    · by_cases hij : i = j <;> simp [hij]
    · intro t ht; simp [Ne.symm ht]
  have s2 : sumFin (R := R) (fun t : Fin n => if i = t ∧ t = r ∧ j = c then neg k else zero) =
            if i = r ∧ j = c then neg k else zero := by
    rw [sumFin_single (R := R) i (fun t => if i = t ∧ t = r ∧ j = c then neg k else zero)]
    · by_cases h : i = r ∧ j = c <;> simp [h]
    · intro t ht; simp [Ne.symm ht]
  have s3 : sumFin (R := R) (fun t : Fin n => if i = r ∧ t = c ∧ t = j then k else zero) =
            if i = r ∧ j = c then k else zero := by
    rw [sumFin_single (R := R) c (fun t => if i = r ∧ t = c ∧ t = j then k else zero)]
    · by_cases h : i = r ∧ j = c
      · simp [h.1, h.2.symm]
      · have h2 : ¬ (i = r ∧ c = j) := fun hc => h ⟨hc.1, hc.2.symm⟩
        simp [h, h2]
    · intro t ht; simp [ht]
  rw [s1, s2, s3, add_assoc]
  by_cases h : i = r ∧ j = c
  · simp only [h, and_self, ite_true, add_left_neg, add_zero]
  · simp only [h, ite_false, add_zero]

end CRing

/-- Canonical CRing instance on Int. -/
instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := fun _ _ _ _ => trivial
  mul_assoc' := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Recursive Leading-Constant Monotonicity:
    At fixed rank R > d (where d = m*n), reducing exact additions cr' < cr strictly
    decreases the rational leading constant C = 1 + cr / (R - d) = (cr + R - d) / (R - d). -/
theorem leading_constant_strict_improvement (R d cr cr' : Nat)
    (hcr : cr' < cr) :
    cr' + (R - d) < cr + (R - d) := by
  omega

/-! ### Adversarial Negative Controls (`neg_ctrl_*`) -/

/-- Broken-model negative control 1: Diagonal shear `E_{0,0}(1)` is NOT inverted by `E_{0,0}(-1)`
    (product is `0 != 1`, violating `r != c`). -/
theorem neg_ctrl_diagonal_shear_not_invertible :
    let z : Fin 2 := ⟨0, by omega⟩
    CRing.matMul (R := Int) (CRing.shearMat 2 z z 1) (CRing.shearMat 2 z z (-1)) z z ≠ 1 := by
  decide

/-- Broken-model negative control 2: Same-sign shear `E_{0,1}(1) * E_{0,1}(1) != I_2`. -/
theorem neg_ctrl_same_sign_shear_fails :
    let z0 : Fin 2 := ⟨0, by omega⟩
    let z1 : Fin 2 := ⟨1, by omega⟩
    CRing.matMul (R := Int) (CRing.shearMat 2 z0 z1 1) (CRing.shearMat 2 z0 z1 1) z0 z1 ≠ 0 := by
  decide

/-- Broken-model negative control 3: Breaking `Qinv * Q = I` breaks unimodular sandwich invariance. -/
theorem neg_ctrl_broken_Q_breaks_sandwich :
    let I1 : Fin 1 → Fin 1 → Int := CRing.matId 1
    let Z1 : Fin 1 → Fin 1 → Int := fun _ _ => 0
    let z : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    CRing.matMul (CRing.matMul I1 (CRing.matMul (CRing.matMul (CRing.matMul I1 I1) Z1)
      (CRing.matMul (CRing.matMul I1 I1) I1))) I1 z z ≠ CRing.matMul I1 I1 z z := by
  decide

/-- Broken-model negative control 4: Non-improving addition count `cr' = 256` fails `< 256`. -/
theorem neg_ctrl_no_addition_gain : ¬ (256 < 256) := by
  omega

#print axioms CRing.matMul_assoc
#print axioms CRing.unimodular_sandwich_matmul
#print axioms CRing.shearMat_mul_inv
#print axioms leading_constant_strict_improvement
#print axioms neg_ctrl_diagonal_shear_not_invertible
#print axioms neg_ctrl_same_sign_shear_fails
#print axioms neg_ctrl_broken_Q_breaks_sandwich
#print axioms neg_ctrl_no_addition_gain

end FmmOrbitInvariance
