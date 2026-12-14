-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- The OM-2 generators scan b base-b digits, b in {3,4,5}. In both
-- programs 'seen' ORs 1 << digit. Natural-number arithmetic suffices
-- for this model since the highest bit used is bit four. The theorem
-- verifies the acceptance test given the list of digits. Enumeration
-- order, packing, code generation and execution are checked by replay.
import Std

namespace Principia.Permutations

def seen : List Nat → Nat
  | [] => 0
  | d :: ds => (1 <<< d) ||| seen ds

theorem seen_bit (ds : List Nat) (i : Nat) :
    (seen ds).testBit i = true ↔ i ∈ ds := by
  induction ds with
  | nil => simp [seen]
  | cons d ds ih =>
    simp [seen, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, ih, eq_comm (a := d) (b := i)]

theorem covered {xs ys : List Nat} (distinct : ys.Nodup) (sub : ys ⊆ xs)
    (size : xs.length = ys.length) : xs.Perm ys := by
  induction ys generalizing xs with
  | nil =>
    have : xs = [] := List.eq_nil_of_length_eq_zero size
    simp [this]
  | cons y ys ih =>
    obtain ⟨hy, d⟩ := List.nodup_cons.mp distinct
    have h : y ∈ xs := sub (by simp)
    have sub' : ys ⊆ xs.erase y := by
      intro a ha
      have ne : a ≠ y := fun eq => hy (eq ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [ha]))
    have size' : (xs.erase y).length = ys.length := by
      rw [List.length_erase_of_mem h, size, List.length_cons]
      exact Nat.add_sub_cancel _ _
    exact (List.perm_cons_erase h).trans ((ih d sub' size').cons y)

theorem mask_iff_permutation (b : Nat) (ds : List Nat) (len : ds.length = b) :
    seen ds = (1 <<< b) - 1 ↔ ds.Perm (List.range b) := by
  rw [Nat.one_shiftLeft]
  constructor
  · intro hit
    refine covered List.nodup_range ?_ (by simpa using len)
    intro i hi
    apply (seen_bit ds i).mp
    rw [hit, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (List.mem_range.mp hi)
  · intro hp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, seen_bit, hp.mem_iff, List.mem_range,
        Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem wrong_mask : seen [0,1,2,2] = 7 ∧ seen [0,1,2,2] ≠ 15 := by decide
theorem wrong_width : seen [0,1,2,3,3] = 15 ∧ ¬ ([0,1,2,3,3] : List Nat).Perm (List.range 4) := by
  refine ⟨by decide, fun h => ?_⟩
  have := h.length_eq
  simp at this

#print axioms seen_bit
#print axioms covered
#print axioms mask_iff_permutation
#print axioms wrong_mask
#print axioms wrong_width

end Principia.Permutations
