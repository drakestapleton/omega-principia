-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Composite-Alphabet Strength-2 Covering Array Factorization & Decimal (v = 10 = 2 * 5) Splitting.
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayDecimalFactorizationW17

def IsCA2 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 : Fin k, c0 ≠ c1 →
    ∀ a0 a1 : Nat, a0 < v → a1 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1)

/-- Universal strength-2 alphabet-homomorphism projection:
    any surjection `f : [0, v1) -> [0, v2)` preserves strength-2 covering arrays. -/
theorem ca2_surjective_projection {N k v1 v2 : Nat} {A : Fin N → Fin k → Nat}
    (f : Nat → Nat)
    (hf_range : ∀ x, x < v1 → f x < v2)
    (hf_surj : ∀ y, y < v2 → ∃ x, x < v1 ∧ f x = y)
    (hA : IsCA2 N k v1 A) :
    IsCA2 N k v2 (fun r c => f (A r c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    exact hf_range (A r c) (hA.1 r c)
  · intro c0 c1 hne b0 b1 hb0 hb1
    rcases hf_surj b0 hb0 with ⟨a0, ha0, rfl⟩
    rcases hf_surj b1 hb1 with ⟨a1, ha1, rfl⟩
    rcases hA.2 c0 c1 hne a0 a1 ha0 ha1 with ⟨r, hr0, hr1⟩
    exact ⟨r, congrArg f hr0, congrArg f hr1⟩

/-- Composite-alphabet lower-factor projection: `CA(N; 2, k, a * b)` projects via `x % a`
    onto `CA(N; 2, k, a)` for all `a > 0, b > 0`. -/
theorem ca2_mod_projection {N k a b : Nat} {A : Fin N → Fin k → Nat}
    (ha : 0 < a) (hb : 0 < b)
    (hA : IsCA2 N k (a * b) A) :
    IsCA2 N k a (fun r c => A r c % a) := by
  apply ca2_surjective_projection (fun x => x % a)
  · intro x _
    exact Nat.mod_lt x ha
  · intro y hy
    refine ⟨y, ?_, Nat.mod_eq_of_lt hy⟩
    have h1 : a ≤ a * b := Nat.le_mul_of_pos_right a hb
    exact Nat.lt_of_lt_of_le hy h1
  · exact hA

/-- Composite-alphabet upper-factor projection: `CA(N; 2, k, a * b)` projects via `x / a`
    onto `CA(N; 2, k, b)` for all `a > 0, b > 0`. -/
theorem ca2_div_projection {N k a b : Nat} {A : Fin N → Fin k → Nat}
    (ha : 0 < a) (_hb : 0 < b)
    (hA : IsCA2 N k (a * b) A) :
    IsCA2 N k b (fun r c => A r c / a) := by
  apply ca2_surjective_projection (fun x => x / a)
  · intro x hx
    exact (Nat.div_lt_iff_lt_mul ha).2 (by rw [Nat.mul_comm]; exact hx)
  · intro y hy
    refine ⟨a * y, ?_, ?_⟩
    · exact Nat.mul_lt_mul_of_pos_left hy ha
    · rw [Nat.mul_comm]
      exact Nat.mul_div_cancel y ha
  · exact hA

/-- Decimal (`v = 10 = 2 * 5`) Binary Projection: every decimal strength-2 CA induces a binary strength-2 CA. -/
theorem ca2_decimal_binary_projection {N k : Nat} {A : Fin N → Fin k → Nat}
    (hA : IsCA2 N k 10 A) :
    IsCA2 N k 2 (fun r c => A r c % 2) :=
  ca2_mod_projection (a := 2) (b := 5) (by decide) (by decide) hA

/-- Decimal (`v = 10 = 2 * 5`) Quinary Projection: every decimal strength-2 CA induces a quinary strength-2 CA. -/
theorem ca2_decimal_quinary_projection {N k : Nat} {A : Fin N → Fin k → Nat}
    (hA : IsCA2 N k 10 A) :
    IsCA2 N k 5 (fun r c => A r c / 2) :=
  ca2_div_projection (a := 2) (b := 5) (by decide) (by decide) hA

/-- Column-truncation monotonicity for strength-2 covering arrays. -/
theorem ca2_column_truncate {N k1 k2 v : Nat} {A : Fin N → Fin k2 → Nat}
    (hk : k1 ≤ k2) (hA : IsCA2 N k2 v A) :
    IsCA2 N k1 v (fun r c => A r ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩) := by
  refine ⟨?_, ?_⟩
  · intro r c
    exact hA.1 r ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩
  · intro c0 c1 hne a0 a1 ha0 ha1
    have hne' : (⟨c0.val, Nat.lt_of_lt_of_le c0.isLt hk⟩ : Fin k2) ≠
                ⟨c1.val, Nat.lt_of_lt_of_le c1.isLt hk⟩ := by
      intro heq
      apply hne
      exact Fin.ext (congrArg (fun x : Fin k2 => x.val) heq)
    exact hA.2 _ _ hne' a0 a1 ha0 ha1

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca2_v10 :
    ¬ IsCA2 0 2 10 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) 0 0 (by decide) (by decide) with ⟨r, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_bad_decimal_symbol :
    ¬ IsCA2 1 2 10 (fun _ _ => 10) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 10 hlt

theorem neg_ctrl_const_zero_not_ca2_v7 :
    ¬ IsCA2 109 2 7 (fun _ _ => 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) 1 0 (by decide) (by decide) with ⟨r, hr0, _⟩
  exact Nat.noConfusion hr0

theorem neg_ctrl_factor_overflow : ¬ (10 / 2 < 5) := by
  decide

#print axioms ca2_surjective_projection
#print axioms ca2_mod_projection
#print axioms ca2_div_projection
#print axioms ca2_decimal_binary_projection
#print axioms ca2_decimal_quinary_projection
#print axioms ca2_column_truncate
#print axioms neg_ctrl_empty_not_ca2_v10
#print axioms neg_ctrl_bad_decimal_symbol
#print axioms neg_ctrl_const_zero_not_ca2_v7
#print axioms neg_ctrl_factor_overflow

end CoveringArrayDecimalFactorizationW17
