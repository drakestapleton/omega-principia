import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- The dimensionless Planck integral. Integrate over the *open* half-line.
   Every frequency and every index used in a denominator is positive. -/
namespace Radiation
open MeasureTheory Set Real

theorem no_quotient : ¬ ∃ q : ℝ, 0 * q = 1 := by simp

theorem many_quotients : ∃ a b : ℝ, a ≠ b ∧ 0 * a = 0 ∧ 0 * b = 0 :=
  ⟨0, 1, zero_ne_one, zero_mul _, zero_mul _⟩

/-- At low frequencies the apparent singularity is removable. -/
theorem low_frequency (u : ℝ) (hu : 0 < u) :
    0 < exp u - 1 ∧ 0 ≤ u ^ 3 / (exp u - 1) ∧ u ^ 3 / (exp u - 1) ≤ u ^ 2 := by
  have h : u ≤ exp u - 1 := by linarith [add_one_le_exp u]
  have hh := lt_of_lt_of_le hu h
  refine ⟨hh, div_nonneg (by positivity) hh.le, (div_le_iff₀ hh).mpr ?_⟩
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg u)

/-- Raising the high-frequency cutoff B multiplies the integrated classical
    prediction by the cube of the scale factor. -/
theorem classical_cutoff (B : ℝ) :
    (∫ u in (0 : ℝ)..B, u ^ 2) = B ^ 3 / 3 := by
  rw [integral_pow]
  norm_num

#print axioms no_quotient
#print axioms many_quotients
#print axioms low_frequency
#print axioms classical_cutoff

noncomputable def term (n : ℕ) (u : ℝ) :=
  u ^ 3 * exp (-(((n : ℝ) + 1) * u))

theorem spectrum {u : ℝ} (hu : 0 < u) :
    (∑' n : ℕ, term n u) = u ^ 3 / (exp u - 1) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-u)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have hi : 1 < exp u := one_lt_exp_iff.mpr hu
  have hp := exp_pos u
  have hs : ∀ n : ℕ, term n u = (u ^ 3 * exp (-u)) * exp (-u) ^ n := by
    intro n
    rw [term, ← exp_nat_mul, mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [hs]
  rw [(h.mul_left _).tsum_eq, exp_neg]
  have hne := ne_of_gt (sub_pos.mpr hi)
  have hne' : 1 - (exp u)⁻¹ ≠ 0 := by
    rw [← exp_neg]
    exact ne_of_gt (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)))
  field_simp

theorem mode (n : ℕ) :
    (∫ u in Ioi (0 : ℝ), term n u) = 6 * (1 / ((n : ℝ) + 1) ^ 4) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < (↑(3 : ℕ) : ℝ) + 1 by positivity)
    (show 0 < (n : ℝ) + 1 by positivity)
  rw [Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp only [rpow_natCast] at h
  rw [← Nat.cast_succ 3, rpow_natCast] at h
  unfold term
  rw [h]
  norm_num [Nat.factorial, div_pow]
  ring

theorem shifted :
    HasSum (fun n : ℕ => 6 * (1 / ((n : ℝ) + 1) ^ 4)) (π ^ 4 / 15) := by
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  rw [show π ^ 4 / 15 = 6 * (π ^ 4 / 90) by ring]
  exact hz.mul_left 6

theorem planck :
    (∫ u in Ioi (0 : ℝ), u ^ 3 / (exp u - 1)) = π ^ 4 / 15 := by
  have hi (n : ℕ) : IntegrableOn (term n) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [mode]
    positivity
  have hn (n : ℕ) :
      (∫ u in Ioi (0 : ℝ), ‖term n u‖) = 6 * (1 / ((n : ℝ) + 1) ^ 4) := by
    rw [← mode]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have h : 0 < u := hu
    rw [Real.norm_of_nonneg]
    unfold term
    positivity
  have hsum : Summable (fun n : ℕ => ∫ u in Ioi (0 : ℝ), ‖term n u‖) := by
    simp_rw [hn]
    exact shifted.summable
  calc
    _ = ∫ u in Ioi (0 : ℝ), ∑' n : ℕ, term n u :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hu => (spectrum hu).symm
    _ = ∑' n : ℕ, ∫ u in Ioi (0 : ℝ), term n u :=
      (integral_tsum_of_summable_integral_norm hi hsum).symm
    _ = _ := by simp_rw [mode]; exact shifted.tsum_eq

theorem planck_zeta :
    ((∫ u in Ioi (0 : ℝ), u ^ 3 / (exp u - 1) : ℝ) : ℂ) =
      6 * riemannZeta 4 := by
  rw [planck, riemannZeta_four]
  push_cast
  ring

/-- One error estimate common to the direct sum and Euler product.
    Telescoping from n = N+1 gives the missing tail at most 1/(3 N³). -/
theorem step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 4 ≤ 1 / (3 * x ^ 3) - 1 / (3 * (x + 1) ^ 3) := by
  field_simp
  nlinarith [sq_nonneg x]

/-- The analytic tail bound used by the two integer log enclosures. -/
theorem log_error {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1 / 3) :
    let a := 2 * ∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * i + 1)
    a ≤ log ((1 + z) / (1 - z)) ∧ log ((1 + z) / (1 - z)) ≤ a + 1 / 1000000000 := by
  dsimp only
  have hu : z < 1 := by linarith
  have hp := sum_range_le_log_div hz hu 11
  have hq := log_div_le_sum_range_add hz hu 11
  have ht : z ^ (2 * 11 + 1) / (1 - z ^ 2) ≤ (1 / 3 : ℝ)^23 / (1 - (1 / 3 : ℝ)^2) := by
    refine div_le_div₀ (by positivity) ?_ (by norm_num) ?_
    · exact pow_le_pow_left₀ hz h _
    · exact sub_le_sub_left (pow_le_pow_left₀ hz h _) _
  constructor <;> linarith

/-- Collision count of the normalized inverse-square distribution.
    The ratio is evaluated on the absolutely convergent side. -/
theorem zeta_count : (riemannZeta 2) ^ 2 / riemannZeta 4 = 5 / 2 := by
  rw [riemannZeta_two, riemannZeta_four]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

#print axioms zeta_count
#print axioms spectrum
#print axioms mode
#print axioms planck
#print axioms planck_zeta
#print axioms step
#print axioms log_error
end Radiation
