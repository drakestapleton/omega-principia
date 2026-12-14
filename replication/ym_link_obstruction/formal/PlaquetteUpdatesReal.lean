-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import PlaquetteUpdates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PlaquetteUpdatesReal
open Filter Topology PlaquetteUpdates

theorem twist (g h : ℝ) (hg : 0 < g) (hc : 10*g < 149*h) :
    10000*g < 8329*(g+3*h) := twist_cut g h hg hc

theorem transport (v e : ℝ) (h : 2 < 5*v-6*e) (hv : v ≤ 392) :
    10000*e < 8329*v := transport_cut v e h hv

theorem localized (a g v p t l : ℝ)
    (ht : 0 < t) (hp : 0 < p) (hv : p*t ≤ v) (hg : a ≤ g)
    (he : (g-a)*v ≤ 4*l*t*t) : g ≤ a + (4*l/p)*t := by
  have h := predictor_bound a g v p t l ht hv hg he
  rw [div_mul_eq_mul_div]
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ hp).mpr h)

theorem fixed_mixture (a l p : ℝ) (g : ℝ → ℝ)
    (low : ∀ b : ℝ, 0 < b → a ≤ g b)
    (high : ∀ b : ℝ, 0 < b → g b ≤ a + (4*l/p)*Real.exp (-(b/131072))) :
    Tendsto g atTop (𝓝 a) := by
  have h : Tendsto (fun b : ℝ => b/131072) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 131072)
  have z : Tendsto (fun b : ℝ => a + (4*l/p)*Real.exp (-(b/131072))) atTop (𝓝 a) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := a)).add ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (4*l/p))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    ((eventually_gt_atTop 0).mono low) ((eventually_gt_atTop 0).mono high)

theorem no_constant_floor {a c : ℝ} (g : ℝ → ℝ) (h : Tendsto g atTop (𝓝 a))
    (hc : a < c) : ∀ᶠ b in atTop, g b < c := h.eventually (gt_mem_nhds hc)

#print axioms twist
#print axioms transport
#print axioms localized
#print axioms fixed_mixture
#print axioms no_constant_floor
end PlaquetteUpdatesReal
