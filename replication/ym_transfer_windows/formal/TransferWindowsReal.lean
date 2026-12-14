-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import TransferWindows
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace TransferWindowsReal
open TransferWindows

-- The index h starts at zero, so the first tail point is 1/2.
theorem tail_series (j : ℕ) :
    HasSum (fun h : ℕ => 3 * ((2:ℝ)^(j+2))⁻¹ ^ (h+1))
      (3 / ((2:ℝ)^(j+2) - 1)) := by
  let t := (2:ℝ)^(j+2)
  have ht : 1 < t := one_lt_pow₀ (by norm_num) (by omega)
  have hp : 0 < t := lt_trans zero_lt_one ht
  have hq : t⁻¹ < 1 := (inv_lt_one₀ hp).mpr ht
  have h := (hasSum_geometric_of_lt_one (inv_pos.mpr hp).le hq).mul_right (t⁻¹)
  have hm := h.mul_left 3
  have hn : 1 - t⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have ht' : t-1 ≠ 0 := ne_of_gt (sub_pos.mpr ht)
  have eq : 3 * ((1-t⁻¹)⁻¹ * t⁻¹) = 3/(t-1) := by field_simp
  rw [eq] at hm
  simpa only [t,pow_succ] using hm

noncomputable def moments (x : ℕ → ℤ) (j : ℕ) : ℝ :=
  x j / ((511:ℝ)*W*8^j)

theorem observed {A : Type} (avg : (A → ℝ) → ℝ) (phi : ℕ → A → ℝ)
    (n : ℕ) (h : n ≤ 6) :
    word avg phi (moments (scaled first)) n =
    word avg phi (moments (scaled second)) n :=
  seven_readings avg phi (fun j x => (x : ℝ) / ((511:ℝ)*W*8^j)) n h

theorem first_difference :
    moments (scaled second) 7 - moments (scaled first) 7 =
      3870125524500480 / ((511:ℝ)*W*8^7) := by
  unfold moments
  rw [← sub_div, ← Int.cast_sub, gap_witness]
  norm_num

theorem strictly_larger : moments (scaled first) 7 < moments (scaled second) 7 := by
  apply sub_pos.mp
  rw [first_difference]
  unfold W
  positivity

#print axioms tail_series
#print axioms observed
#print axioms first_difference
#print axioms strictly_larger
end TransferWindowsReal
