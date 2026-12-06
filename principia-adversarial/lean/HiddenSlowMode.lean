-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Mathlib

/-!
# Hidden slow modes: what one-step (and finite-horizon) correlator contraction does NOT prove

Independent adversarial audit module (PRINCIPIA), targeting the inference pattern behind
Paper #404's "`β = 0.5` single-plaquette one-step contraction `|C_c(1)| ≤ 0.60 · C_c(0)`".

Setting.  For a positive self-adjoint contraction `T` and a vacuum-orthogonal vector `v`, the
correlator is `C(t) = ⟨v, T^t v⟩ = ∫ λ^t dμ_v(λ)` with `μ_v` a positive measure on `[0, 1]`.
This file works with the *explicit finitely-supported* case, which is all a counterexample needs:
`C(t) = c(t) + ε · s^t`, where `c` is any "visible" correlator decaying at rate `a < s`.

Results (all unconditional, standard axioms only):

* `prompt_instance_*`    : the exact rational instance spectrum `{1, 1/2, 99/100}`, weights
                           `4/5` and `1/5`: `C(1)/C(0) = 299/500 = 0.598`, ratios tend to `99/100`.
* `ratio_tendsto_hidden` : adding weight `ε > 0` at `s` to ANY correlator decaying at rate `a < s`
                           forces the asymptotic ratio to be `s`.
* `hidden_mode_uniformly_small` : that perturbation moves every `C(t)` by at most `ε`.
* `one_step_ratio_no_gap` : for every `0 < q < s < 1` there is a two-mode positive-spectrum
                           correlator with one-step ratio EXACTLY `q` and asymptotic ratio `s`.
* `one_step_ratio_le_top` : the only thing a one-step ratio does give: it is a LOWER bound on the
                           top of the spectral support (an UPPER bound on the mass).

Scope.  These are statements about abstract spectral data.  They are NOT a counterexample to the
`SU(3)` Wilson theory; they show that the *inference* "one-step contraction ⇒ mass gap" is invalid.
-/

set_option autoImplicit false

open Filter Topology

namespace Principia.HiddenSlowMode

/-- Two-mode correlator `C(t) = w₁ a^t + w₂ s^t` (spectral weights `w₁, w₂` at `a, s`). -/
def corr (w₁ a w₂ s : ℝ) (t : ℕ) : ℝ := w₁ * a ^ t + w₂ * s ^ t

/-! ## The exact instance from the audit brief -/

/-- Spectrum `{1, 1/2, 99/100}`, centered observable with weights `4/5` on `1/2` and `1/5` on
`99/100`: `C(0) = 1` and `C(1) = 299/500 = 0.598`. -/
theorem prompt_instance_initial_ratio :
    corr (4/5) (1/2) (1/5) (99/100) 0 = 1 ∧
    corr (4/5) (1/2) (1/5) (99/100) 1 = 299 / 500 ∧
    corr (4/5) (1/2) (1/5) (99/100) 1 / corr (4/5) (1/2) (1/5) (99/100) 0 = 598 / 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [corr]

/-- The one-step ratio `0.598` satisfies the Paper #404 form `C(1) ≤ 0.60 · C(0)`. -/
theorem prompt_instance_satisfies_060_contraction :
    corr (4/5) (1/2) (1/5) (99/100) 1 ≤ (60 / 100 : ℝ) * corr (4/5) (1/2) (1/5) (99/100) 0 := by
  norm_num [corr]

/-- **Negative control.**  The same contraction already FAILS one step later:
`C(2) = 39602/100000 > 0.60 · C(1) = 0.3588`.  A one-step bound does not propagate. -/
theorem neg_ctrl_contraction_fails_at_t1 :
    ¬ (corr (4/5) (1/2) (1/5) (99/100) 2 ≤ (60 / 100 : ℝ) * corr (4/5) (1/2) (1/5) (99/100) 1) := by
  norm_num [corr]

/-- Exact values at `t = 10`: the ratio `C(11)/C(10)` already exceeds `0.98`. -/
theorem prompt_instance_ratio_at_10_gt_098 :
    (98 / 100 : ℝ) * corr (4/5) (1/2) (1/5) (99/100) 10 < corr (4/5) (1/2) (1/5) (99/100) 11 := by
  norm_num [corr]

/-! ## General mechanism: a small-weight slow mode controls the asymptotics -/

/-- Perturbation of a correlator `c` by spectral weight `ε` at `s`. -/
def withHidden (c : ℕ → ℝ) (ε s : ℝ) (t : ℕ) : ℝ := c t + ε * s ^ t

/-- The perturbation is uniformly small: `|C'(t) - C(t)| ≤ ε` for every `t` when `0 ≤ s ≤ 1`. -/
theorem hidden_mode_uniformly_small (c : ℕ → ℝ) {ε s : ℝ} (hε : 0 ≤ ε) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (t : ℕ) : |withHidden c ε s t - c t| ≤ ε := by
  have h1 : s ^ t ≤ 1 := pow_le_one₀ hs0 hs1
  have h0 : 0 ≤ s ^ t := pow_nonneg hs0 t
  have : withHidden c ε s t - c t = ε * s ^ t := by simp [withHidden]
  rw [this, abs_of_nonneg (mul_nonneg hε h0)]
  nlinarith

/-- Auxiliary: `c t / s^t → 0` when `|c t| ≤ C a^t` with `0 ≤ a < s`. -/
theorem visible_over_hidden_tendsto_zero (c : ℕ → ℝ) {C a s : ℝ} (ha : 0 ≤ a) (has : a < s)
    (hc : ∀ t, |c t| ≤ C * a ^ t) : Tendsto (fun t => c t / s ^ t) atTop (𝓝 0) := by
  have hs : 0 < s := lt_of_le_of_lt ha has
  have hr0 : 0 ≤ a / s := div_nonneg ha hs.le
  have hr1 : a / s < 1 := (div_lt_one hs).mpr has
  have hgeo : Tendsto (fun t : ℕ => C * (a / s) ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  refine squeeze_zero_norm (fun t => ?_) hgeo
  have hst : 0 < s ^ t := pow_pos hs t
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hst, div_pow, div_le_iff₀ hst]
  calc |c t| ≤ C * a ^ t := hc t
    _ = C * (a ^ t / s ^ t) * s ^ t := by field_simp

/-- **Hidden slow mode theorem.**  Let `c` be ANY correlator decaying at rate `a`
(`|c t| ≤ C a^t`).  Adding spectral weight `ε > 0` at `s ∈ (a, ∞)` forces the asymptotic
ratio `C'(t+1)/C'(t)` to be `s`, regardless of how small `ε` is. -/
theorem ratio_tendsto_hidden (c : ℕ → ℝ) {C a s ε : ℝ} (ha : 0 ≤ a) (has : a < s) (hε : 0 < ε)
    (hc : ∀ t, |c t| ≤ C * a ^ t) :
    Tendsto (fun t => withHidden c ε s (t + 1) / withHidden c ε s t) atTop (𝓝 s) := by
  have hs : 0 < s := lt_of_le_of_lt ha has
  have h0 := visible_over_hidden_tendsto_zero c ha has hc
  have h1 : Tendsto (fun t => c (t + 1) / s ^ (t + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun t => s * (c (t + 1) / s ^ (t + 1) + ε)) atTop (𝓝 (s * (0 + ε))) :=
    (h1.add_const ε).const_mul s
  have hden : Tendsto (fun t => c t / s ^ t + ε) atTop (𝓝 (0 + ε)) := h0.add_const ε
  have hlim := hnum.div hden (by simpa using hε.ne')
  have hval : s * (0 + ε) / (0 + ε) = s := by
    rw [zero_add]; exact mul_div_cancel_right₀ s hε.ne'
  rw [hval] at hlim
  refine hlim.congr (fun t => ?_)
  have hst : s ^ t ≠ 0 := (pow_pos hs t).ne'
  have hst1 : s ^ (t + 1) ≠ 0 := (pow_pos hs (t + 1)).ne'
  have e1 : s * (c (t + 1) / s ^ (t + 1) + ε) = withHidden c ε s (t + 1) / s ^ t := by
    simp only [withHidden]; rw [pow_succ]; field_simp
  have e2 : c t / s ^ t + ε = withHidden c ε s t / s ^ t := by
    simp only [withHidden]; field_simp
  show s * (c (t + 1) / s ^ (t + 1) + ε) / (c t / s ^ t + ε)
      = withHidden c ε s (t + 1) / withHidden c ε s t
  rw [e1, e2, div_div_div_cancel_right₀ hst]

/-- Two-mode correlators are instances of `withHidden`. -/
theorem corr_eq_withHidden (w₁ a w₂ s : ℝ) :
    corr w₁ a w₂ s = withHidden (fun t => w₁ * a ^ t) w₂ s := by
  funext t; simp [corr, withHidden]

/-- Asymptotic ratio of a two-mode correlator is the slow mode `s`. -/
theorem corr_ratio_tendsto {w₁ a w₂ s : ℝ} (hw₂ : 0 < w₂) (ha : 0 ≤ a) (has : a < s) :
    Tendsto (fun t => corr w₁ a w₂ s (t + 1) / corr w₁ a w₂ s t) atTop (𝓝 s) := by
  rw [corr_eq_withHidden]
  refine ratio_tendsto_hidden (fun t => w₁ * a ^ t) (C := |w₁|) ha has hw₂ (fun t => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg ha t)]

/-- The exact instance: ratios `C(t+1)/C(t)` tend to `99/100`, not to `0.598`. -/
theorem prompt_instance_asymptotic_ratio :
    Tendsto (fun t => corr (4/5) (1/2) (1/5) (99/100) (t + 1) / corr (4/5) (1/2) (1/5) (99/100) t)
      atTop (𝓝 (99 / 100)) :=
  corr_ratio_tendsto (by norm_num) (by norm_num) (by norm_num)

/-- **One-step contraction carries no gap information.**  For every target one-step ratio `q`
and every `s` with `0 < q < s < 1` there is a nonnegative-weight, positive-spectrum two-mode
correlator, normalized `C(0) = 1`, with one-step ratio EXACTLY `q` and asymptotic ratio `s`.
Taking `s → 1` makes the true mass `-log s` arbitrarily small at fixed `-log q`. -/
theorem one_step_ratio_no_gap {q s : ℝ} (hq : 0 < q) (hqs : q < s) (_hs : s < 1) :
    ∃ w₁ w₂ a : ℝ, 0 ≤ w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧ 0 ≤ a ∧ a < s ∧
      corr w₁ a w₂ s 0 = 1 ∧ corr w₁ a w₂ s 1 = q * corr w₁ a w₂ s 0 ∧
      Tendsto (fun t => corr w₁ a w₂ s (t + 1) / corr w₁ a w₂ s t) atTop (𝓝 s) := by
  have hspos : 0 < s := hq.trans hqs
  have hw₂ : 0 < q / s := div_pos hq hspos
  have hw₂1 : q / s < 1 := (div_lt_one hspos).mpr hqs
  refine ⟨1 - q / s, q / s, 0, by linarith, hw₂, by ring, le_refl 0, hspos, ?_, ?_, ?_⟩
  · simp [corr]
  · simp only [corr, pow_one, pow_zero, mul_zero, zero_add, mul_one]
    field_simp
    ring
  · exact corr_ratio_tendsto hw₂ (le_refl 0) hspos

/-- **What a one-step ratio does give.**  With nonnegative weights and both modes in `[0, s]`,
`C(1) ≤ s · C(0)` (no sign condition on `w₂` is needed): the one-step ratio is a LOWER bound on the top of the spectral support,
i.e. an UPPER bound on the mass.  It never bounds the mass from below. -/
theorem one_step_ratio_le_top {w₁ a w₂ s : ℝ} (hw₁ : 0 ≤ w₁) (has : a ≤ s) :
    corr w₁ a w₂ s 1 ≤ s * corr w₁ a w₂ s 0 := by
  simp only [corr, pow_one, pow_zero, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left has hw₁]

/-- Log-convexity for two-mode correlators with nonnegative weights and nonnegative spectrum:
`C(t+1)^2 ≤ C(t) · C(t+2)`.  Hence the ratios `C(t+1)/C(t)` are nondecreasing, so an upper bound
on the first ratio can only be WEAKER than the truth at later times. -/
theorem corr_log_convex {w₁ a w₂ s : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (t : ℕ) : corr w₁ a w₂ s (t + 1) ^ 2 ≤ corr w₁ a w₂ s t * corr w₁ a w₂ s (t + 2) := by
  simp only [corr, pow_succ]
  have hA : 0 ≤ a ^ t := pow_nonneg ha t
  have hS : 0 ≤ s ^ t := pow_nonneg hs t
  have key : 0 ≤ w₁ * w₂ * (a ^ t * s ^ t) * (a - s) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hw₁ hw₂) (mul_nonneg hA hS)) (sq_nonneg _)
  nlinarith [key]

end Principia.HiddenSlowMode

#print axioms Principia.HiddenSlowMode.prompt_instance_initial_ratio
#print axioms Principia.HiddenSlowMode.prompt_instance_satisfies_060_contraction
#print axioms Principia.HiddenSlowMode.neg_ctrl_contraction_fails_at_t1
#print axioms Principia.HiddenSlowMode.prompt_instance_ratio_at_10_gt_098
#print axioms Principia.HiddenSlowMode.hidden_mode_uniformly_small
#print axioms Principia.HiddenSlowMode.ratio_tendsto_hidden
#print axioms Principia.HiddenSlowMode.prompt_instance_asymptotic_ratio
#print axioms Principia.HiddenSlowMode.one_step_ratio_no_gap
#print axioms Principia.HiddenSlowMode.one_step_ratio_le_top
#print axioms Principia.HiddenSlowMode.corr_log_convex
