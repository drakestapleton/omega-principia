-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Complete Duodecimal (v = 12) Divisor-Lattice Projection Theorem (v = 12 -> {2, 3, 4, 6} via mod & div homomorphisms).
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayDuodecimalLatticeW23

def IsCA3 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 : Fin k, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ a0 a1 a2 : Nat, a0 < v → a1 < v → a2 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2)

/-- Universal strength-3 surjective alphabet projection. -/
theorem ca3_surjective_projection {N k v1 v2 : Nat} {A : Fin N → Fin k → Nat}
    (f : Nat → Nat)
    (hf_range : ∀ x, x < v1 → f x < v2)
    (hf_surj : ∀ y, y < v2 → ∃ x, x < v1 ∧ f x = y)
    (hA : IsCA3 N k v1 A) :
    IsCA3 N k v2 (fun r c => f (A r c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    exact hf_range (A r c) (hA.1 r c)
  · intro c0 c1 c2 h01 h02 h12 b0 b1 b2 hb0 hb1 hb2
    rcases hf_surj b0 hb0 with ⟨a0, ha0, rfl⟩
    rcases hf_surj b1 hb1 with ⟨a1, ha1, rfl⟩
    rcases hf_surj b2 hb2 with ⟨a2, ha2, rfl⟩
    rcases hA.2 c0 c1 c2 h01 h02 h12 a0 a1 a2 ha0 ha1 ha2 with ⟨r, hr0, hr1, hr2⟩
    exact ⟨r, congrArg f hr0, congrArg f hr1, congrArg f hr2⟩

/-- General divisor-factor remainder projection `CA(N; 3, k, a * b) -> CA(N; 3, k, a)`. -/
theorem ca3_mod_factor {N k a b : Nat} {A : Fin N → Fin k → Nat}
    (ha : 0 < a) (hb : 0 < b) (hA : IsCA3 N k (a * b) A) :
    IsCA3 N k a (fun r c => A r c % a) := by
  apply ca3_surjective_projection (fun x => x % a)
  · intro x _; exact Nat.mod_lt x ha
  · intro y hy
    exact ⟨y, Nat.lt_of_lt_of_le hy (Nat.le_mul_of_pos_right a hb), Nat.mod_eq_of_lt hy⟩
  · exact hA

/-- General divisor-factor quotient projection `CA(N; 3, k, a * b) -> CA(N; 3, k, b)`. -/
theorem ca3_div_factor {N k a b : Nat} {A : Fin N → Fin k → Nat}
    (ha : 0 < a) (_hb : 0 < b) (hA : IsCA3 N k (a * b) A) :
    IsCA3 N k b (fun r c => A r c / a) := by
  apply ca3_surjective_projection (fun x => x / a)
  · intro x hx
    exact (Nat.div_lt_iff_lt_mul ha).2 (by rw [Nat.mul_comm]; exact hx)
  · intro y hy
    refine ⟨a * y, Nat.mul_lt_mul_of_pos_left hy ha, ?_⟩
    rw [Nat.mul_comm]; exact Nat.mul_div_cancel y ha
  · exact hA

/-- Complete Duodecimal (`v = 12`) Divisor-Lattice Projections onto `{2, 3, 4, 6}`. -/
theorem ca3_duodecimal_mod2 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 2 (fun r c => A r c % 2) :=
  ca3_mod_factor (a := 2) (b := 6) (by decide) (by decide) hA

theorem ca3_duodecimal_mod3 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 3 (fun r c => A r c % 3) :=
  ca3_mod_factor (a := 3) (b := 4) (by decide) (by decide) hA

theorem ca3_duodecimal_mod4 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 4 (fun r c => A r c % 4) :=
  ca3_mod_factor (a := 4) (b := 3) (by decide) (by decide) hA

theorem ca3_duodecimal_mod6 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 6 (fun r c => A r c % 6) :=
  ca3_mod_factor (a := 6) (b := 2) (by decide) (by decide) hA

theorem ca3_duodecimal_div2 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 6 (fun r c => A r c / 2) :=
  ca3_div_factor (a := 2) (b := 6) (by decide) (by decide) hA

theorem ca3_duodecimal_div3 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 4 (fun r c => A r c / 3) :=
  ca3_div_factor (a := 3) (b := 4) (by decide) (by decide) hA

theorem ca3_duodecimal_div4 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 3 (fun r c => A r c / 4) :=
  ca3_div_factor (a := 4) (b := 3) (by decide) (by decide) hA

theorem ca3_duodecimal_div6 {N k : Nat} {A : Fin N → Fin k → Nat} (hA : IsCA3 N k 12 A) :
    IsCA3 N k 2 (fun r c => A r c / 6) :=
  ca3_div_factor (a := 6) (b := 2) (by decide) (by decide) hA

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca3_v12 :
    ¬ IsCA3 0 3 12 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    0 0 0 (by decide) (by decide) (by decide) with ⟨r, _, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_bad_duodecimal_symbol :
    ¬ IsCA3 1 3 12 (fun _ _ => 12) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 12 hlt

theorem neg_ctrl_const_zero_not_ca3_v12 :
    ¬ IsCA3 2898 3 12 (fun _ _ => 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    1 0 0 (by decide) (by decide) (by decide) with ⟨r, hr0, _, _⟩
  exact Nat.noConfusion hr0

theorem neg_ctrl_div6_overflow : ¬ (12 / 6 < 2) := by
  decide

#print axioms ca3_surjective_projection
#print axioms ca3_mod_factor
#print axioms ca3_div_factor
#print axioms ca3_duodecimal_mod2
#print axioms ca3_duodecimal_mod3
#print axioms ca3_duodecimal_mod4
#print axioms ca3_duodecimal_mod6
#print axioms ca3_duodecimal_div2
#print axioms ca3_duodecimal_div3
#print axioms ca3_duodecimal_div4
#print axioms ca3_duodecimal_div6
#print axioms neg_ctrl_empty_not_ca3_v12
#print axioms neg_ctrl_bad_duodecimal_symbol
#print axioms neg_ctrl_const_zero_not_ca3_v12
#print axioms neg_ctrl_div6_overflow

end CoveringArrayDuodecimalLatticeW23
