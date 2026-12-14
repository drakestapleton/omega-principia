import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- A common scalar when a positive weight list is normalized to probabilities.
   The interpretation as a thermal trace requires a spectral representation.
   No statement about Wilson convergence or model training is assumed. -/
namespace Participation
open Real Finset

variable {ι : Type} [Fintype ι]

noncomputable def effective (w : ι → ℝ) := (∑ i, w i) ^ 2 / (∑ i, w i ^ 2)

theorem collision (w : ι → ℝ) :
    effective w = (∑ i, (w i / ∑ j, w j) ^ 2)⁻¹ := by
  simp_rw [div_pow]
  rw [← sum_div, inv_div, effective]

/-- The count command accepts nonnegative weights with a positive entry.
    Both denominators are positive on this domain, before division. -/
theorem denominators (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∃ i, 0 < w i) :
    0 < ∑ i, w i ∧ 0 < ∑ i, w i ^ 2 := by
  obtain ⟨i, hi⟩ := h
  exact ⟨sum_pos' (fun j _ => hw j) ⟨i, mem_univ _, hi⟩,
    sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, pow_pos hi _⟩⟩

theorem range_of_weights (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : 0 < ∑ i, w i ^ 2) : 1 ≤ effective w ∧ effective w ≤ Fintype.card ι := by
  unfold effective
  rw [le_div_iff₀ hp, div_le_iff₀ hp, one_mul]
  constructor
  · exact sum_sq_le_sq_sum_of_nonneg (fun i _ => hw i)
  · rw [← Finset.card_univ]
    exact sq_sum_le_card_mul_sum_sq

theorem scale (w : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    effective (fun i => c * w i) = effective w := by
  unfold effective
  simp_rw [mul_pow, ← mul_sum, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

theorem transfer (values : ι → ℝ) (t : ℕ) :
    effective (fun i => values i ^ t) - 1 =
      (∑ i, values i ^ t) ^ 2 / (∑ i, values i ^ (2*t)) - 1 := by
  simp_rw [effective, mul_comm 2 t, pow_mul]

noncomputable def pair (a : ℝ) := (1 + a) ^ 2 / (1 + a ^ 2)

theorem monotone {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) :
    pair a < pair b := by
  have hp : 0 < 1 - a*b := by
    nlinarith [mul_le_mul_of_nonneg_left hb ha]
  unfold pair
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr h) hp]

theorem band {u : ℝ} (m : ℕ) :
    ((1 + (2:ℝ)^m)^2 / (1 + ((2:ℝ)^m)^2) ≤ pair (exp (-|u|))) ↔
      |u| ≤ (m : ℝ) * log 2 := by
  have hid : (1 + (2:ℝ)^m)^2 / (1 + ((2:ℝ)^m)^2) = pair (exp (-(↑m * log 2))) := by
    rw [pair, exp_neg, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
    field_simp
    ring
  rw [hid]
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
  have hm := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (Nat.cast_nonneg m) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))))
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) (monotone (exp_pos _).le hm (exp_lt_exp.mpr (neg_lt_neg h')))
  · intro h
    rcases h.eq_or_lt with he | hl
    · rw [he]
    exact (monotone (exp_pos _).le hu (exp_lt_exp.mpr (neg_lt_neg hl))).le

theorem threshold_bounds :
    693147180 / (10 : ℝ)^9 < log 2 ∧ log 2 < 693147181 / (10 : ℝ)^9 := by
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem lost_direction (u : ℝ) :
    pair (exp (-|u|)) = pair (exp (-|-u|)) := by rw [abs_neg]

theorem two_lists :
    (6+5+1 : ℕ) = 7+3+2 ∧
    (6^2+5^2+1^2 : ℕ) = 7^2+3^2+2^2 ∧
    (6^3+5^3+1^3 : ℕ) ≠ 7^3+3^3+2^3 ∧
    (5:ℝ)/6 ≠ 3/7 := by norm_num

#print axioms collision
#print axioms denominators
#print axioms range_of_weights
#print axioms scale
#print axioms transfer
#print axioms band
#print axioms threshold_bounds
#print axioms lost_direction
#print axioms two_lists
end Participation
