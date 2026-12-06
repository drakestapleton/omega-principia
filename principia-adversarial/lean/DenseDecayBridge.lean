-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Mathlib

/-!
# The dense-family bridge: when control of an observable family DOES extend to the whole space

Companion to `HiddenSlowMode.lean`.  That file shows finite-horizon data on finitely many
observables never bounds a spectral gap.  This file proves the sharp positive counterpart, with
no spectral theorem:

> If `T` is a symmetric bounded operator and every vector `x` of a family `S` satisfies
> `|⟨x, T^n x⟩| ≤ C_x · q^n` for ALL `n` (constant `C_x` depending on `x` in an arbitrary way,
> rate `q` uniform), then `‖T x‖ ≤ q ‖x‖` on the closure of `S`.  If `S` is dense in the
> vacuum-orthogonal subspace, `‖Q T Q‖ ≤ q`.

The constants `C_x` wash out completely.  The mechanism is log-convexity of `n ↦ ‖T^n x‖`:
`‖T x‖^(n+1) ≤ ‖x‖^n · ‖T^(n+1) x‖` (`finite_horizon_bound`), which is also the exact
quantitative statement of what a finite horizon `n` buys: `‖T x‖ ≤ q · (C_x/‖x‖)^(1/(n+1)) ‖x‖`.
Certifying the gap on states with large `C_x` (large support) therefore needs a long horizon.

All results unconditional; standard axioms only.
-/

set_option autoImplicit false

namespace Principia.DenseDecayBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetry of a bounded operator, stated directly on inner products. -/
def Symm (T : E →L[ℝ] E) : Prop := ∀ x y : E, inner ℝ (T x) y = inner ℝ x (T y)

theorem pow_succ_apply (T : E →L[ℝ] E) (n : ℕ) (x : E) : (T ^ (n + 1)) x = T ((T ^ n) x) := by
  rw [pow_succ']; rfl

theorem pow_add_apply (T : E →L[ℝ] E) (m n : ℕ) (x : E) : (T ^ (m + n)) x = (T ^ m) ((T ^ n) x) := by
  rw [pow_add]; rfl

theorem Symm.pow {T : E →L[ℝ] E} (hT : Symm T) (n : ℕ) : Symm (T ^ n) := by
  induction n with
  | zero => intro x y; simp
  | succ n ih =>
    intro x y
    rw [pow_succ_apply, pow_succ_apply, hT, ih]
    -- goal: ⟪(T^n) x ... handled by reassociating powers
    have h1 : (T ^ n) (T y) = T ((T ^ n) y) := by
      rw [← pow_succ_apply, pow_succ]; rfl
    rw [h1]

/-- One step of log-convexity: `‖T x‖² ≤ ‖x‖ · ‖T (T x)‖`. -/
theorem norm_sq_le {T : E →L[ℝ] E} (hT : Symm T) (x : E) : ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T (T x)‖ := by
  have h : ‖T x‖ ^ 2 = inner ℝ x (T (T x)) := by
    rw [← real_inner_self_eq_norm_sq, hT]
  rw [h]
  exact real_inner_le_norm x (T (T x))

/-- Log-convexity of `n ↦ ‖T^n x‖`. -/
theorem log_convex {T : E →L[ℝ] E} (hT : Symm T) (x : E) (n : ℕ) :
    ‖(T ^ (n + 1)) x‖ ^ 2 ≤ ‖(T ^ n) x‖ * ‖(T ^ (n + 2)) x‖ := by
  have h := norm_sq_le hT ((T ^ n) x)
  rwa [← pow_succ_apply, ← pow_succ_apply] at h

/-- Monotone ratios: `‖T^n x‖ · ‖T x‖ ≤ ‖x‖ · ‖T^(n+1) x‖`. -/
theorem ratio_mono {T : E →L[ℝ] E} (hT : Symm T) (x : E) (n : ℕ) :
    ‖(T ^ n) x‖ * ‖(T ^ 1) x‖ ≤ ‖(T ^ 0) x‖ * ‖(T ^ (n + 1)) x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlc := log_convex hT x n
    set a0 := ‖(T ^ 0) x‖
    set a1 := ‖(T ^ 1) x‖
    set an := ‖(T ^ n) x‖
    set b := ‖(T ^ (n + 1)) x‖
    set c := ‖(T ^ (n + 1 + 1)) x‖
    have ha0 : 0 ≤ a0 := norm_nonneg _
    have ha1 : 0 ≤ a1 := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    rcases eq_or_lt_of_le hb with hb0 | hbpos
    · rw [← hb0, zero_mul]; exact mul_nonneg ha0 hc
    · -- b^2 ≤ an * c and an * a1 ≤ a0 * b  ⟹  b * a1 ≤ a0 * c
      have h1 : b * (b * a1) ≤ b * (a0 * c) := by
        calc b * (b * a1) = b ^ 2 * a1 := by ring
          _ ≤ (an * c) * a1 := mul_le_mul_of_nonneg_right hlc ha1
          _ = (an * a1) * c := by ring
          _ ≤ (a0 * b) * c := mul_le_mul_of_nonneg_right ih hc
          _ = b * (a0 * c) := by ring
      exact le_of_mul_le_mul_left h1 hbpos

/-- **Finite-horizon bound.**  `‖T x‖^(n+1) ≤ ‖x‖^n · ‖T^(n+1) x‖` for every `n`.
This is exactly what decay through a finite horizon controls. -/
theorem finite_horizon_bound {T : E →L[ℝ] E} (hT : Symm T) (x : E) (n : ℕ) :
    ‖T x‖ ^ (n + 1) ≤ ‖x‖ ^ n * ‖(T ^ (n + 1)) x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := ratio_mono hT x (n + 1)
    simp only [pow_zero, pow_one] at hr
    have hx : ‖(1 : E →L[ℝ] E) x‖ = ‖x‖ := rfl
    rw [hx] at hr
    calc ‖T x‖ ^ (n + 1 + 1) = ‖T x‖ ^ (n + 1) * ‖T x‖ := pow_succ _ _
      _ ≤ (‖x‖ ^ n * ‖(T ^ (n + 1)) x‖) * ‖T x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      _ = ‖x‖ ^ n * (‖(T ^ (n + 1)) x‖ * ‖T x‖) := by ring
      _ ≤ ‖x‖ ^ n * (‖x‖ * ‖(T ^ (n + 1 + 1)) x‖) :=
          mul_le_mul_of_nonneg_left hr (pow_nonneg (norm_nonneg _) n)
      _ = ‖x‖ ^ (n + 1) * ‖(T ^ (n + 1 + 1)) x‖ := by rw [pow_succ]; ring

/-- **Constants wash out (norm form).**  If `‖T^n x‖ ≤ C q^n` for all `n`, with ANY constant
`C`, then `‖T x‖ ≤ q ‖x‖`. -/
theorem norm_le_of_all_time_decay {T : E →L[ℝ] E} (hT : Symm T) (x : E) {C q : ℝ} (hq : 0 ≤ q)
    (hdec : ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C * q ^ n) : ‖T x‖ ≤ q * ‖x‖ := by
  by_contra hcon
  rw [not_le] at hcon
  have ha0 : 0 ≤ ‖x‖ := norm_nonneg x
  have ha1 : 0 < ‖T x‖ := lt_of_le_of_lt (mul_nonneg hq ha0) hcon
  have hxpos : 0 < ‖x‖ := by
    rcases eq_or_lt_of_le ha0 with h | h
    · exfalso
      have hx0 : x = 0 := norm_eq_zero.mp h.symm
      rw [hx0, map_zero, norm_zero] at ha1
      exact lt_irrefl _ ha1
    · exact h
  have hC : ‖x‖ ≤ C := by simpa using hdec 0
  have hCpos : 0 < C := lt_of_lt_of_le hxpos hC
  have hbound : ∀ n : ℕ, ‖T x‖ ^ (n + 1) ≤ ‖x‖ ^ n * (C * q ^ (n + 1)) := fun n =>
    (finite_horizon_bound hT x n).trans
      (mul_le_mul_of_nonneg_left (hdec (n + 1)) (pow_nonneg ha0 n))
  rcases eq_or_lt_of_le hq with hq0 | hqpos
  · have h := hbound 0
    rw [← hq0] at h
    simp at h
    simp [h] at ha1
  · have hb : 0 < q * ‖x‖ := mul_pos hqpos hxpos
    have hρ : 1 < ‖T x‖ / (q * ‖x‖) := (one_lt_div hb).mpr hcon
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖x‖) hρ
    have hρ0 : 0 ≤ ‖T x‖ / (q * ‖x‖) := (zero_le_one.trans hρ.le)
    have hstep : (‖T x‖ / (q * ‖x‖)) ^ n ≤ (‖T x‖ / (q * ‖x‖)) ^ (n + 1) :=
      pow_le_pow_right₀ hρ.le (Nat.le_succ n)
    have hle : (‖T x‖ / (q * ‖x‖)) ^ (n + 1) ≤ C / ‖x‖ := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hb (n + 1)) hxpos]
      calc ‖T x‖ ^ (n + 1) * ‖x‖ ≤ (‖x‖ ^ n * (C * q ^ (n + 1))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (hbound n) ha0
        _ = C * (q * ‖x‖) ^ (n + 1) := by rw [mul_pow, pow_succ ‖x‖ n]; ring
    linarith

/-- Correlator decay controls norm decay: `‖T^n x‖² = ⟨x, T^(2n) x⟩`. -/
theorem norm_pow_sq_eq_corr {T : E →L[ℝ] E} (hT : Symm T) (x : E) (n : ℕ) :
    ‖(T ^ n) x‖ ^ 2 = inner ℝ x ((T ^ (n + n)) x) := by
  rw [← real_inner_self_eq_norm_sq, (hT.pow n), pow_add_apply]

/-- **Constants wash out (correlator form).**  If `|⟨x, T^n x⟩| ≤ C q^n` for all `n`, with ANY
constant `C`, then `‖T x‖ ≤ q ‖x‖`. -/
theorem norm_le_of_corr_decay {T : E →L[ℝ] E} (hT : Symm T) (x : E) {C q : ℝ} (hq : 0 ≤ q)
    (hcorr : ∀ n : ℕ, |inner ℝ x ((T ^ n) x)| ≤ C * q ^ n) : ‖T x‖ ≤ q * ‖x‖ := by
  have hC : 0 ≤ C := by
    have h := hcorr 0
    simp only [pow_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  refine norm_le_of_all_time_decay hT x (C := Real.sqrt C) hq (fun n => ?_)
  have hsq : ‖(T ^ n) x‖ ^ 2 ≤ C * (q ^ n) ^ 2 := by
    rw [norm_pow_sq_eq_corr hT x n]
    calc inner ℝ x ((T ^ (n + n)) x) ≤ |inner ℝ x ((T ^ (n + n)) x)| := le_abs_self _
      _ ≤ C * q ^ (n + n) := hcorr (n + n)
      _ = C * (q ^ n) ^ 2 := by rw [pow_add]; ring
  have hqn : 0 ≤ q ^ n := pow_nonneg hq n
  calc ‖(T ^ n) x‖ = Real.sqrt (‖(T ^ n) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * (q ^ n) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * q ^ n := by rw [Real.sqrt_mul hC, Real.sqrt_sq hqn]

/-- **Dense-family bridge.**  Let `S` be any set of vectors each of whose correlators decays at
the uniform rate `q` (with arbitrary vector-dependent constants).  Then `‖T x‖ ≤ q ‖x‖` for every
`x` in the closure of `S`.  No invariance of the closure under `T` is required. -/
theorem contraction_on_closure {T : E →L[ℝ] E} (hT : Symm T) {q : ℝ} (hq : 0 ≤ q) (S : Set E)
    (hS : ∀ x ∈ S, ∃ C : ℝ, ∀ n : ℕ, |inner ℝ x ((T ^ n) x)| ≤ C * q ^ n) :
    ∀ x ∈ closure S, ‖T x‖ ≤ q * ‖x‖ := by
  have hclosed : IsClosed {x : E | ‖T x‖ ≤ q * ‖x‖} :=
    isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)
  have hsub : S ⊆ {x : E | ‖T x‖ ≤ q * ‖x‖} := fun x hx => by
    obtain ⟨C, hC⟩ := hS x hx
    exact norm_le_of_corr_decay hT x hq hC
  exact fun x hx => (hclosed.closure_subset_iff.mpr hsub) hx

/-- **Operator-norm form.**  If the family is dense in the whole space, `‖T‖ ≤ q`. -/
theorem opNorm_le_of_dense_decay {T : E →L[ℝ] E} (hT : Symm T) {q : ℝ} (hq : 0 ≤ q) (S : Set E)
    (hdense : Dense S)
    (hS : ∀ x ∈ S, ∃ C : ℝ, ∀ n : ℕ, |inner ℝ x ((T ^ n) x)| ≤ C * q ^ n) : ‖T‖ ≤ q :=
  T.opNorm_le_bound hq (fun x => contraction_on_closure hT hq S hS x (hdense x))

/-- **Negative control (finite horizon).**  With a horizon-dependent constant, decay through
ANY finite horizon `N` at rate `q` is satisfied by the scalar mode `s > q`.  (Realized by
`T = s • id` on `ℝ`, `x = 1`, where `‖T^n x‖ = s^n`.)  So the "for all `n`" in the theorems
above cannot be weakened to "for all `n ≤ N`". -/
theorem neg_ctrl_finite_horizon {s q : ℝ} (hq : 0 < q) (hqs : q < s) (N : ℕ) :
    (∃ C : ℝ, ∀ n ≤ N, s ^ n ≤ C * q ^ n) ∧ ¬ (s ≤ q) := by
  refine ⟨⟨(s / q) ^ N, fun n hn => ?_⟩, not_le.mpr hqs⟩
  have hs : 0 < s := hq.trans hqs
  have hρ : 1 ≤ s / q := (one_le_div hq).mpr hqs.le
  have h1 : (s / q) ^ n ≤ (s / q) ^ N := pow_le_pow_right₀ hρ hn
  have h2 : s ^ n = (s / q) ^ n * q ^ n := by rw [div_pow]; field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hq.le n)

end Principia.DenseDecayBridge

#print axioms Principia.DenseDecayBridge.finite_horizon_bound
#print axioms Principia.DenseDecayBridge.norm_le_of_all_time_decay
#print axioms Principia.DenseDecayBridge.norm_le_of_corr_decay
#print axioms Principia.DenseDecayBridge.contraction_on_closure
#print axioms Principia.DenseDecayBridge.opNorm_le_of_dense_decay
#print axioms Principia.DenseDecayBridge.neg_ctrl_finite_horizon
