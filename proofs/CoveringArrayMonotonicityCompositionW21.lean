-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- General Zero-Mathlib Lean 4.36.0 Structural Theorems:
-- Universal Strength-3 Alphabet-Monotonicity Saturation Projection (v2 <= v1) & Row-Padding Monotonicity.
-- Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
-- 0 sorry, 0 native_decide, zero custom axioms.

namespace CoveringArrayMonotonicityCompositionW21

def IsCA3 (N k v : Nat) (A : Fin N → Fin k → Nat) : Prop :=
  (∀ r c, A r c < v) ∧
  (∀ c0 c1 c2 : Fin k, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ a0 a1 a2 : Nat, a0 < v → a1 < v → a2 < v →
      ∃ r : Fin N, A r c0 = a0 ∧ A r c1 = a1 ∧ A r c2 = a2)

/-- Saturation map `clamp(v2, x) = if x < v2 then x else 0`, mapping `[0, v1)` surjectively onto `[0, v2)`
    whenever `0 < v2 <= v1`. -/
def clampAlpha (v2 x : Nat) : Nat :=
  if x < v2 then x else 0

/-- Universal Strength-3 Alphabet-Monotonicity Theorem:
    for ANY `0 < v2 <= v1`, clamping an alphabet-`v1` strength-3 covering array yields
    a strength-3 covering array over alphabet `v2` with identical `(N, k)`. -/
theorem ca3_alphabet_monotone {N k v1 v2 : Nat} {A : Fin N → Fin k → Nat}
    (hv2 : 0 < v2) (hle : v2 ≤ v1)
    (hA : IsCA3 N k v1 A) :
    IsCA3 N k v2 (fun r c => clampAlpha v2 (A r c)) := by
  refine ⟨?_, ?_⟩
  · intro r c
    dsimp only
    unfold clampAlpha
    split
    · assumption
    · exact hv2
  · intro c0 c1 c2 h01 h02 h12 a0 a1 a2 ha0 ha1 ha2
    rcases hA.2 c0 c1 c2 h01 h02 h12 a0 a1 a2
      (Nat.lt_of_lt_of_le ha0 hle)
      (Nat.lt_of_lt_of_le ha1 hle)
      (Nat.lt_of_lt_of_le ha2 hle) with ⟨r, hr0, hr1, hr2⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · simp [clampAlpha, hr0, ha0]
    · simp [clampAlpha, hr1, ha1]
    · simp [clampAlpha, hr2, ha2]

/-- Decimal-to-Octal Monotonicity Corollary: any `CA(N; 3, k, 10)` induces a `CA(N; 3, k, 8)`. -/
theorem ca3_decimal_to_octal {N k : Nat} {A : Fin N → Fin k → Nat}
    (hA : IsCA3 N k 10 A) :
    IsCA3 N k 8 (fun r c => clampAlpha 8 (A r c)) :=
  ca3_alphabet_monotone (by decide) (by decide) hA

/-- Decimal-to-Nonary Monotonicity Corollary: any `CA(N; 3, k, 10)` induces a `CA(N; 3, k, 9)`. -/
theorem ca3_decimal_to_nonary {N k : Nat} {A : Fin N → Fin k → Nat}
    (hA : IsCA3 N k 10 A) :
    IsCA3 N k 9 (fun r c => clampAlpha 9 (A r c)) :=
  ca3_alphabet_monotone (by decide) (by decide) hA

/-- Universal Row-Padding Monotonicity: appending arbitrary valid rows preserves `IsCA3`. -/
theorem ca3_row_append {N1 N2 k v : Nat}
    {A : Fin N1 → Fin k → Nat} {B : Fin N2 → Fin k → Nat}
    (hA : IsCA3 N1 k v A) (hB : ∀ r c, B r c < v) :
    IsCA3 (N1 + N2) k v (fun r c =>
      if h : r.val < N1 then A ⟨r.val, h⟩ c else B ⟨r.val - N1, by omega⟩ c) := by
  refine ⟨?_, ?_⟩
  · intro r c
    dsimp only
    split
    · exact hA.1 _ c
    · exact hB _ c
  · intro c0 c1 c2 h01 h02 h12 a0 a1 a2 ha0 ha1 ha2
    rcases hA.2 c0 c1 c2 h01 h02 h12 a0 a1 a2 ha0 ha1 ha2 with ⟨r, hr0, hr1, hr2⟩
    refine ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right N1 N2)⟩, ?_, ?_, ?_⟩
    · simp [r.isLt, hr0]
    · simp [r.isLt, hr1]
    · simp [r.isLt, hr2]

-- Broken-model negative controls (>= 4 literal neg_ctrl_*)

theorem neg_ctrl_empty_not_ca3_v10 :
    ¬ IsCA3 0 3 10 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    0 0 0 (by decide) (by decide) (by decide) with ⟨r, _, _, _⟩
  exact Fin.elim0 r

theorem neg_ctrl_duplicate_cols_not_ca3 :
    ¬ IsCA3 100 3 2 (fun r c => if c.val == 0 || c.val == 1 then r.val % 2 else 0) := by
  intro h
  rcases h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    0 1 0 (by decide) (by decide) (by decide) with ⟨r, hr0, hr1, _⟩
  simp at hr0 hr1
  omega

theorem neg_ctrl_bad_octal_symbol :
    ¬ IsCA3 1 3 8 (fun _ _ => 8) := by
  intro h
  have hlt := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩
  exact Nat.lt_irrefl 8 hlt

theorem neg_ctrl_clamp_zero_not_lt_zero : ¬ (clampAlpha 0 0 < 0) := by
  decide

#print axioms ca3_alphabet_monotone
#print axioms ca3_decimal_to_octal
#print axioms ca3_decimal_to_nonary
#print axioms ca3_row_append
#print axioms neg_ctrl_empty_not_ca3_v10
#print axioms neg_ctrl_duplicate_cols_not_ca3
#print axioms neg_ctrl_bad_octal_symbol
#print axioms neg_ctrl_clamp_zero_not_lt_zero

end CoveringArrayMonotonicityCompositionW21
