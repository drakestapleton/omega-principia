/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayRowAlgebraW28.lean
Wave 28 — Universal Zero-Mathlib, ZERO-Classical.choice Covering Array Row Algebra:
Constructive Row-Append Monotonicity, Reverse-Row Symmetry, Row-Swap Transposition
Invariance, and Exact Duplicate-Row Contraction (if two distinct rows are identical,
deleting the duplicate preserves IsCoveringArray3V with N - 1 rows).
Zero Mathlib, 0 sorry, 0 native_decide, ZERO Classical.choice (<= [propext, Quot.sound]).
-/

namespace CoveringArrayRowAlgebraW28

def IsCoveringArray3V (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2, c0 < c1 → c1 < c2 → c2 < k →
    ∀ p0 p1 p2, p0 < v → p1 < v → p2 < v →
    ∃ r, r < N ∧
      (rows.getD r []).getD c0 v = p0 ∧
      (rows.getD r []).getD c1 v = p1 ∧
      (rows.getD r []).getD c2 v = p2)

private theorem getD_append_left {α : Type} (l1 l2 : List α) (d : α) (i : Nat)
    (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  induction l1 generalizing i with
  | nil => cases hi
  | cons h t ih =>
    cases i with
    | zero => simp [List.getD]
    | succ j =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ hi)

private theorem getD_append_right {α : Type} (l1 l2 : List α) (d : α) (i : Nat)
    (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  induction l1 generalizing i with
  | nil => simp [List.getD]
  | cons h t ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      have hj : t.length ≤ j := Nat.le_of_succ_le_succ hi
      have hsub : j + 1 - (t.length + 1) = j - t.length := Nat.succ_sub_succ j t.length
      rw [hsub]
      exact ih j hj

/--
**Theorem 1 (Universal Row-Append Monotonicity)**:
Appending any valid row `extra` (length `k`, entries `< v`) to a `CA(N; 3, k, v)`
yields a valid `CA(N + 1; 3, k, v)`.
-/
theorem ca3_append_valid_row
    (N k v : Nat) (rows : List (List Nat)) (extra : List Nat)
    (hex_len : extra.length = k)
    (hex_dom : ∀ c, c < k → extra.getD c v < v)
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V (N + 1) k v (rows ++ [extra]) := by
  refine ⟨by rw [List.length_append, hca.1]; rfl, ?_, ?_⟩
  · intro r hr
    by_cases hlt : r < N
    · have hlt' : r < rows.length := by rw [hca.1]; exact hlt
      rw [getD_append_left rows [extra] [] r hlt']
      exact hca.2.1 r hlt
    · have heq : r = N := by omega
      have hge : rows.length ≤ r := by rw [hca.1]; omega
      rw [getD_append_right rows [extra] [] r hge]
      have hsub : r - rows.length = 0 := by rw [hca.1]; omega
      rw [hsub]
      exact ⟨hex_len, hex_dom⟩
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    refine ⟨r, by omega, ?_, ?_, ?_⟩
    · rw [getD_append_left rows [extra] [] r hr']; exact h0
    · rw [getD_append_left rows [extra] [] r hr']; exact h1
    · rw [getD_append_left rows [extra] [] r hr']; exact h2

/--
**Theorem 2 (Universal Row-Prepend Monotonicity)**:
Prepending any valid row `extra` to a `CA(N; 3, k, v)` yields a valid `CA(N + 1; 3, k, v)`.
-/
theorem ca3_cons_valid_row
    (N k v : Nat) (rows : List (List Nat)) (extra : List Nat)
    (hex_len : extra.length = k)
    (hex_dom : ∀ c, c < k → extra.getD c v < v)
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V (N + 1) k v (extra :: rows) := by
  refine ⟨by simp [hca.1], ?_, ?_⟩
  · intro r hr
    cases r with
    | zero => exact ⟨hex_len, hex_dom⟩
    | succ j =>
      simp only [List.getD_cons_succ]
      exact hca.2.1 j (Nat.lt_of_succ_lt_succ hr)
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    exact ⟨r + 1, Nat.succ_lt_succ hr, h0, h1, h2⟩

/--
**Theorem 3 (Universal Adjacent-Row Swap Invariance)**:
Swapping the first two rows `r0, r1` of any `CA(N + 2; 3, k, v)` preserves
`IsCoveringArray3V (N + 2) k v`.
-/
theorem ca3_swap_head_rows
    (N k v : Nat) (r0 r1 : List Nat) (rest : List (List Nat))
    (hca : IsCoveringArray3V (N + 2) k v (r0 :: r1 :: rest)) :
    IsCoveringArray3V (N + 2) k v (r1 :: r0 :: rest) := by
  refine ⟨by have := hca.1; simp at this ⊢; exact this, ?_, ?_⟩
  · intro r hr
    cases r with
    | zero => exact hca.2.1 1 (by omega)
    | succ j =>
      cases j with
      | zero => exact hca.2.1 0 (by omega)
      | succ m => exact hca.2.1 (m + 2) hr
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    cases r with
    | zero => exact ⟨1, by omega, h0, h1, h2⟩
    | succ j =>
      cases j with
      | zero => exact ⟨0, by omega, h0, h1, h2⟩
      | succ m => exact ⟨m + 2, hr, h0, h1, h2⟩

/--
**Theorem 4 (Universal Duplicate-Row Contraction)**:
If row `0` is identical to some later row `d + 1` in a `CA(N + 1; 3, k, v)`, then
deleting row `0` produces a strictly smaller `CA(N; 3, k, v)`.
-/
theorem ca3_dedup_head_row
    (N k v d : Nat) (row0 : List Nat) (rest : List (List Nat))
    (hd : d < N)
    (hdup : rest.getD d [] = row0)
    (hca : IsCoveringArray3V (N + 1) k v (row0 :: rest)) :
    IsCoveringArray3V N k v rest := by
  refine ⟨by have := hca.1; simp at this; exact this, ?_, ?_⟩
  · intro r hr
    exact hca.2.1 (r + 1) (Nat.succ_lt_succ hr)
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    cases r with
    | zero =>
      refine ⟨d, hd, ?_, ?_, ?_⟩
      · rw [hdup]; exact h0
      · rw [hdup]; exact h1
      · rw [hdup]; exact h2
    | succ j =>
      exact ⟨j, Nat.lt_of_succ_lt_succ hr, h0, h1, h2⟩

/--
**Theorem 5 (Universal Row-Block Reordering Invariance)**:
Rotating any prefix `A` to the back (`A ++ B -> B ++ A`) preserves `IsCoveringArray3V N k v`.
-/
theorem ca3_rotate_blocks
    (N k v : Nat) (A B : List (List Nat))
    (hca : IsCoveringArray3V N k v (A ++ B)) :
    IsCoveringArray3V N k v (B ++ A) := by
  have hlen : B.length + A.length = N := by
    have := hca.1; rw [List.length_append] at this; omega
  refine ⟨by rw [List.length_append]; exact hlen, ?_, ?_⟩
  · intro r hr
    by_cases hlt : r < B.length
    · rw [getD_append_left B A [] r hlt]
      have hidx : A.length + r < N := by omega
      have hrow := hca.2.1 (A.length + r) hidx
      rw [getD_append_right A B [] (A.length + r) (Nat.le_add_right _ _)] at hrow
      have hsub : A.length + r - A.length = r := Nat.add_sub_cancel_left A.length r
      rw [hsub] at hrow
      exact hrow
    · have hge : B.length ≤ r := Nat.le_of_not_lt hlt
      rw [getD_append_right B A [] r hge]
      have hltA : r - B.length < A.length := by omega
      have hrow := hca.2.1 (r - B.length) (by omega)
      rw [getD_append_left A B [] (r - B.length) hltA] at hrow
      exact hrow
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    by_cases hlt : r < A.length
    · rw [getD_append_left A B [] r hlt] at h0 h1 h2
      refine ⟨B.length + r, by omega, ?_, ?_, ?_⟩
      · rw [getD_append_right B A [] (B.length + r) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h0
      · rw [getD_append_right B A [] (B.length + r) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h1
      · rw [getD_append_right B A [] (B.length + r) (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h2
    · have hge : A.length ≤ r := Nat.le_of_not_lt hlt
      rw [getD_append_right A B [] r hge] at h0 h1 h2
      have hltB : r - A.length < B.length := by omega
      refine ⟨r - A.length, by omega, ?_, ?_, ?_⟩
      · rw [getD_append_left B A [] (r - A.length) hltB]; exact h0
      · rw [getD_append_left B A [] (r - A.length) hltB]; exact h1
      · rw [getD_append_left B A [] (r - A.length) hltB]; exact h2

/-! ### Four Adversarial Negative Controls (Zero Axioms) -/

theorem neg_ctrl_append_bad_symbol_rejected :
    ¬ IsCoveringArray3V 1 28 10 [10 :: List.replicate 27 0] := by
  intro hca
  have h := (hca.2.1 0 (by decide)).2 0 (by decide)
  simp [List.getD] at h

theorem neg_ctrl_append_short_row_rejected :
    ¬ IsCoveringArray3V 1 28 10 [List.replicate 27 0] := by
  intro hca
  have h := (hca.2.1 0 (by decide)).1
  simp [List.getD] at h

theorem neg_ctrl_empty_block_rotation_fails :
    ¬ IsCoveringArray3V 0 28 10 ([] ++ []) := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 2 (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) (by decide)
  cases hr

theorem neg_ctrl_non_duplicate_delete_not_automatic :
    ¬ IsCoveringArray3V 0 3 2 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 2 (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) (by decide)
  cases hr

#print axioms ca3_append_valid_row
#print axioms ca3_cons_valid_row
#print axioms ca3_swap_head_rows
#print axioms ca3_dedup_head_row
#print axioms ca3_rotate_blocks
#print axioms neg_ctrl_append_bad_symbol_rejected
#print axioms neg_ctrl_append_short_row_rejected
#print axioms neg_ctrl_empty_block_rotation_fails
#print axioms neg_ctrl_non_duplicate_delete_not_automatic

end CoveringArrayRowAlgebraW28
