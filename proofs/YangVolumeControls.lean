-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-!
# Independent integer checks on the volume certificate

The full Yang proof proves the analytic estimates. This file checks an
equivalent arithmetic predicate, two sample crossings, damaged rows,
insufficient observation sets and the packet counts without that import.
-/
set_option autoImplicit false
namespace OmegaVolumeAudit

abbrev side (a q h m c : Nat) : Prop :=
  2^(3*m-1) * a^(8*h) * q^(4*h) * 1000000000 >
  2^(94*h) * (a+q)^(12*h) * c

def witness (p b q h m : Nat) :=
  decide (0 < p + b ∧ 0 < q ∧ 0 < h ∧ 16*h < m) &&
    decide (side (p*m+b) q h m 693147182) &&
    decide (2^(3*(m-1)-1) * (p*(m-1)+b)^(8*h) * q^(4*h) * 1000000000 <
      2^(94*h) * (p*(m-1)+b+q)^(12*h) * 693147180)

theorem positive : witness 0 6 1 4 143 = true := by decide +kernel
theorem varying : witness 1 72 12 128 5526 = true := by decide +kernel
theorem neg_ctrl_previous : witness 0 6 1 4 142 = false := by decide +kernel
theorem neg_ctrl_next : witness 0 6 1 4 144 = false := by decide +kernel
theorem neg_ctrl_zero : witness 0 6 0 4 143 = false := by decide +kernel
theorem neg_ctrl_constant : witness 0 72 12 128 5526 = false := by decide +kernel

/-- At angles zero and pi/2 the test polynomial 1-cos(t)-sin(t) vanishes.
At pi its value is 2. Two values do not determine the cosine coefficient. -/
def sample (a b c x y : Int) := a + b*x + c*y

theorem neg_ctrl_two :
    sample 1 (-1) (-1) 1 0 = 0 ∧ sample 1 (-1) (-1) 0 1 = 0 ∧
    sample 1 (-1) (-1) (-1) 0 ≠ 0 := by decide +kernel

/-- The linear quantity 7/10 exceeds 0.693147182, while 1+7/10 < 2.
The lower logarithmic correction matters if the small-atom bound is removed. -/
theorem neg_ctrl_log : 7*1000000000 > 10*693147182 ∧ 10+7 < 2*10 := by decide +kernel

def header (i n k : Nat) := decide (i = 9 ∧ n = 132 ∧ k = 408)
theorem header_iff (i n k : Nat) : header i n k = true ↔ i = 9 ∧ n = 132 ∧ k = 408 := by
  simp [header]
theorem missing : header 8 132 408 = false ∧ header 9 131 408 = false ∧
    header 9 132 407 = false := by decide +kernel

#print axioms positive
#print axioms varying
#print axioms neg_ctrl_previous
#print axioms neg_ctrl_next
#print axioms neg_ctrl_zero
#print axioms neg_ctrl_constant
#print axioms neg_ctrl_two
#print axioms neg_ctrl_log
#print axioms header_iff
#print axioms missing
end OmegaVolumeAudit
