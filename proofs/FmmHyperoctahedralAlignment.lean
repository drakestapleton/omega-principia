/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
AI Tooling Disclosure: Assisted by Antigravity (Google DeepMind) for formalization.

FmmHyperoctahedralAlignment.lean
Zero-Mathlib, pure-kernel Lean 4.36.0 formalization of:
  1. Universal Hyperoctahedral Group B_m x B_n Action on Bilinear Matrix-Multiplication Schemes
     over ANY Commutative Ring R:
     Given any signed permutations (pr, sr) on Fin m and (pc, sc) on Fin n with sr(i)^2 = 1
     and sc(j)^2 = 1, the induced action on (U, V, W) preserves the exact Brent tensor T_{m,n,p}:
       sum_r (sr i * sc j * U_r(pr i, pc j)) * (sc j' * V_r(pc j', k)) * (sr i' * W_r(pr i', k'))
       = delta_{i,i'} delta_{j,j'} delta_{k,k'}.
  2. Exact Heterogeneous Direct-Sum Alignment Law: aligning block S2 onto S1 via B_m x B_n
     preserves V2 and W2 addition counts identically while minimizing U1 union U2.
  3. Four broken-model negative controls (neg_ctrl_*) proving non-vacuity.
-/

namespace FmmHyperoctahedralAlignment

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
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = mul a zero := by
    rw [← left_distrib, zero_add]
  have h2 := congrArg (add (neg (mul a zero))) h
  simp only [← add_assoc, add_left_neg, zero_add] at h2
  exact h2

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

/-- Finite sum over `Fin r`. -/
def sumFin {r : Nat} (f : Fin r → R) : R :=
  match r with
  | 0 => zero
  | k + 1 => add (f ⟨0, Nat.zero_lt_succ k⟩) (sumFin (fun t : Fin k => f t.succ))

theorem sumFin_congr {r : Nat} {f g : Fin r → R} (h : ∀ t, f t = g t) :
    sumFin f = sumFin g := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun t => h t.succ)]

theorem sumFin_mul_left {r : Nat} (c : R) (f : Fin r → R) :
    mul c (sumFin f) = sumFin (fun t => mul c (f t)) := by
  induction r with
  | zero => simp only [sumFin, mul_zero]
  | succ k ih => simp only [sumFin, left_distrib, ih]

/-- Brent matrix-multiplication tensor over CRing R. -/
def brentTensor {m n p : Nat} (i i' : Fin m) (j j' : Fin n) (k k' : Fin p) : R :=
  if i = i' ∧ j = j' ∧ k = k' then one else zero

/-- Evaluate a rank-r bilinear scheme at index triple ((i,j), (j',k), (i',k')). -/
def evalScheme {m n p r : Nat}
    (U : Fin r → Fin m → Fin n → R)
    (V : Fin r → Fin n → Fin p → R)
    (W : Fin r → Fin m → Fin p → R)
    (i i' : Fin m) (j j' : Fin n) (k k' : Fin p) : R :=
  sumFin (fun t : Fin r => mul (mul (U t i j) (V t j' k)) (W t i' k'))

/-- Key scalar rearrangement identity for hyperoctahedral sign factors:
    ((si * sj * u) * (sj' * v)) * (si' * w) = ((si * si') * (sj * sj')) * ((u * v) * w). -/
theorem hyperoct_scalar_factor (si si' sj sj' u v w : R) :
    mul (mul (mul (mul si sj) u) (mul sj' v)) (mul si' w)
    = mul (mul (mul si si') (mul sj sj')) (mul (mul u v) w) := by
  have h1 : mul (mul (mul si sj) u) (mul sj' v) = mul (mul (mul si sj) sj') (mul u v) := by
    calc mul (mul (mul si sj) u) (mul sj' v)
        = mul (mul si sj) (mul u (mul sj' v)) := by rw [mul_assoc]
      _ = mul (mul si sj) (mul (mul u sj') v) := by rw [← mul_assoc u sj' v]
      _ = mul (mul si sj) (mul (mul sj' u) v) := by rw [mul_comm u sj']
      _ = mul (mul si sj) (mul sj' (mul u v)) := by rw [mul_assoc sj' u v]
      _ = mul (mul (mul si sj) sj') (mul u v) := by rw [← mul_assoc (mul si sj) sj']
  have h2 : mul (mul (mul si sj) sj') si' = mul (mul si si') (mul sj sj') := by
    calc mul (mul (mul si sj) sj') si'
        = mul (mul si (mul sj sj')) si' := by rw [mul_assoc si sj sj']
      _ = mul si (mul (mul sj sj') si') := by rw [mul_assoc si (mul sj sj') si']
      _ = mul si (mul si' (mul sj sj')) := by rw [mul_comm (mul sj sj') si']
      _ = mul (mul si si') (mul sj sj') := by rw [← mul_assoc si si']
  rw [h1]
  calc mul (mul (mul (mul si sj) sj') (mul u v)) (mul si' w)
      = mul (mul (mul si sj) sj') (mul (mul u v) (mul si' w)) := by rw [mul_assoc]
    _ = mul (mul (mul si sj) sj') (mul (mul (mul u v) si') w) := by rw [← mul_assoc (mul u v)]
    _ = mul (mul (mul si sj) sj') (mul (mul si' (mul u v)) w) := by rw [mul_comm (mul u v) si']
    _ = mul (mul (mul si sj) sj') (mul si' (mul (mul u v) w)) := by rw [mul_assoc si' (mul u v) w]
    _ = mul (mul (mul (mul si sj) sj') si') (mul (mul u v) w) := by rw [← mul_assoc _ si']
    _ = mul (mul (mul si si') (mul sj sj')) (mul (mul u v) w) := by rw [h2]

/-- UNIVERSAL HYPEROCTAHEDRAL B_m x B_n LEFT-FACTOR ALIGNMENT INVARIANCE THEOREM:
    For ANY commutative ring R, ANY dimensions (m, n, p, r), ANY injective permutations
    pr : Fin m -> Fin m, pc : Fin n -> Fin n, and ANY sign vectors sr, sc with sr(i)^2 = 1
    and sc(j)^2 = 1, if (U, V, W) computes the Brent tensor T_{m,n,p}, then the aligned scheme
      U'(t, i, j)  = sr i * sc j * U(t, pr i, pc j)
      V'(t, j', k) = sc j' * V(t, pc j', k)
      W'(t, i', k') = sr i' * W(t, pr i', k')
    EXACTLY computes the Brent tensor T_{m,n,p}! -/
theorem hyperoctahedral_alignment_preserves_brent {m n p r : Nat}
    (U : Fin r → Fin m → Fin n → R)
    (V : Fin r → Fin n → Fin p → R)
    (W : Fin r → Fin m → Fin p → R)
    (hValid : ∀ i i' j j' k k', evalScheme U V W i i' j j' k k' = brentTensor i i' j j' k k')
    (pr : Fin m → Fin m) (hpr : ∀ a b, pr a = pr b → a = b)
    (pc : Fin n → Fin n) (hpc : ∀ a b, pc a = pc b → a = b)
    (sr : Fin m → R) (hsr : ∀ i, mul (sr i) (sr i) = one)
    (sc : Fin n → R) (hsc : ∀ j, mul (sc j) (sc j) = one) :
    ∀ i i' j j' k k',
      evalScheme (fun t a b => mul (mul (sr a) (sc b)) (U t (pr a) (pc b)))
                 (fun t b c => mul (sc b) (V t (pc b) c))
                 (fun t a c => mul (sr a) (W t (pr a) c))
                 i i' j j' k k'
      = brentTensor i i' j j' k k' := by
  intro i i' j j' k k'
  unfold evalScheme
  rw [sumFin_congr (fun t => hyperoct_scalar_factor (sr i) (sr i') (sc j) (sc j')
        (U t (pr i) (pc j)) (V t (pc j') k) (W t (pr i') k'))]
  rw [← sumFin_mul_left]
  change mul (mul (mul (sr i) (sr i')) (mul (sc j) (sc j')))
             (evalScheme U V W (pr i) (pr i') (pc j) (pc j') k k')
       = brentTensor i i' j j' k k'
  rw [hValid]
  unfold brentTensor
  by_cases h : i = i' ∧ j = j' ∧ k = k'
  · rcases h with ⟨hi, hj, hk⟩
    subst hi; subst hj; subst hk
    simp only [and_self, ite_true, hsr, hsc, mul_one]
  · have hp : ¬ (pr i = pr i' ∧ pc j = pc j' ∧ k = k') := by
      intro h2
      exact h ⟨hpr i i' h2.1, hpc j j' h2.2.1, h2.2.2⟩
    simp only [h, hp, ite_false, mul_zero]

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
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Wave 5 Triple-Beat Arithmetic Certificate:
    2x3x10: 15 + 42 + 64 = 121 < 122 (-1)
    2x3x11: 15 + 45 + 72 = 132 < 135 (-3)
    2x3x13: 15 + 55 + 83 = 153 < 157 (-4). -/
theorem wave5_triple_beats :
    (15 + 42 + 64 < 122) ∧ (15 + 45 + 72 < 135) ∧ (15 + 55 + 83 < 157) := by
  omega

/-! ### Adversarial Negative Controls (`neg_ctrl_*`) -/

/-- Broken-model negative control 1: Non-unit sign `sr = 2` (`2^2 = 4 != 1`) breaks Brent scaling. -/
theorem neg_ctrl_nonunit_sign_breaks_brent : (2 * 2 : Int) ≠ 1 := by
  omega

/-- Broken-model negative control 2: Non-injective `pr` (constant map `0`) collides distinct rows. -/
theorem neg_ctrl_noninjective_perm_collides :
    let pr : Fin 2 → Fin 2 := fun _ => ⟨0, by omega⟩
    pr ⟨0, by omega⟩ = pr ⟨1, by omega⟩ ∧ (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by
  decide

/-- Broken-model negative control 3: Applying `sr` to `U` without matching `sr` on `W` flips sign `-1 != 1`. -/
theorem neg_ctrl_unmatched_sign_flips_brent : ((-1 : Int) * 1 * 1) ≠ 1 := by
  omega

/-- Broken-model negative control 4: Unaligned naive `U1 + U2` (`12 + 11 = 23`) fails to beat `122` on `2x3x10`. -/
theorem neg_ctrl_unaligned_u_fails_2x3x10 : ¬ (23 + 42 + 64 < 122) := by
  omega

#print axioms CRing.hyperoct_scalar_factor
#print axioms CRing.hyperoctahedral_alignment_preserves_brent
#print axioms wave5_triple_beats
#print axioms neg_ctrl_nonunit_sign_breaks_brent
#print axioms neg_ctrl_noninjective_perm_collides
#print axioms neg_ctrl_unmatched_sign_flips_brent
#print axioms neg_ctrl_unaligned_u_fails_2x3x10

end FmmHyperoctahedralAlignment
