-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-!
# Arithmetic stress tests for the conditional score estimate

All quantities use integers with denominators cleared. The operator
argument and continuous threshold are in the companion proof archive.
-/
set_option autoImplicit false
namespace ScoreChecks

/-- At a zero staple, the high center 1.22 costs more than 0.88 squared. -/
theorem bad_center : ¬ 122^2 ≤ 88^2 := by decide +kernel

/-- The margin at the first excluded grid point is strictly negative. -/
theorem past_range : ¬ 138 * 5453 ≤ 752480 := by decide +kernel

/-- The continuous endpoint gives equality, so it cannot give strict margin. -/
theorem equality : ¬ 5 * 1000000 * 8 * 8625000 <
    6 * (834901 * 8 * 8625000 - 23 * 4703 * 1000000) := by decide +kernel

def cost (j v : Nat) :=
  (96080000+14*j)*(1000000-v)^2 ≤ 2*(752480-138*j)*(v*1000000)

theorem early_rounding : ¬ cost 2143 907144 := by unfold cost; decide +kernel
theorem middle_rounding : ¬ cost 5000 964593 := by unfold cost; decide +kernel
theorem late_rounding : ¬ cost 5452 998530 := by unfold cost; decide +kernel

def admits (i n k : Nat) := decide (i = 7 ∧ n = 81 ∧ k = 6)

theorem admit_iff (i n k : Nat) :
    admits i n k = true ↔ i = 7 ∧ n = 81 ∧ k = 6 := by simp [admits]
theorem missing : admits 7 80 6 = false ∧ admits 7 81 5 = false ∧
    admits 6 81 6 = false := by decide +kernel

#print axioms bad_center
#print axioms past_range
#print axioms equality
#print axioms early_rounding
#print axioms middle_rounding
#print axioms late_rounding
#print axioms admit_iff
#print axioms missing
end ScoreChecks
