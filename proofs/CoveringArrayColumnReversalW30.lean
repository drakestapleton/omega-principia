/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayColumnReversalW30.lean
Wave 30 — Universal Zero-Mathlib, ZERO-Classical.choice Dihedral Matrix Symmetries
of Strength-3 Covering Arrays:
1. Universal Column-Reversal Involution (`ca3_reverse_columns`): reversing the
   column order of every row preserves `IsCoveringArray3V N k v`.
2. Universal Row-Reversal Involution (`ca3_reverse_rows`): reversing the row order
   preserves `IsCoveringArray3V N k v`.
3. Universal 180-Degree Matrix Rotation (`ca3_rotate_180`): simultaneously reversing
   both rows and columns preserves `IsCoveringArray3V N k v` (Klein four-group Z_2 x Z_2 action).
Zero Mathlib, 0 sorry, 0 native_decide, ZERO Classical.choice (<= [propext, Quot.sound]).
-/

namespace CoveringArrayColumnReversalW30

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

private theorem getD_map_eq {α β : Type} (f : α → β) (l : List α) (d : α) (db : β)
    (i : Nat) (hi : i < l.length) :
    (l.map f).getD i db = f (l.getD i d) := by
  induction l generalizing i with
  | nil => cases hi
  | cons h t ih =>
    cases i with
    | zero => simp [List.getD]
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ hi)

private theorem getD_range_eq (n i d : Nat) (hi : i < n) :
    (List.range n).getD i d = i := by
  simp [List.getD, List.getElem?_range hi]

/-- Explicit column-reversed row of length `k`: entry `i` is `row.getD (k - 1 - i) v`. -/
def revRow (k v : Nat) (row : List Nat) : List Nat :=
  (List.range k).map (fun i => row.getD (k - 1 - i) v)

/-- Explicit row-reversed matrix of length `N`: row `r` is `rows.getD (N - 1 - r) []`. -/
def revRows (N : Nat) (rows : List (List Nat)) : List (List Nat) :=
  (List.range N).map (fun r => rows.getD (N - 1 - r) [])

private theorem revRow_len (k v : Nat) (row : List Nat) :
    (revRow k v row).length = k := by
  simp [revRow, List.length_map, List.length_range]

private theorem revRow_getD (k v : Nat) (row : List Nat) (i : Nat) (hi : i < k) :
    (revRow k v row).getD i v = row.getD (k - 1 - i) v := by
  unfold revRow
  have hlen : i < (List.range k).length := by rw [List.length_range]; exact hi
  rw [getD_map_eq (fun j => row.getD (k - 1 - j) v) (List.range k) 0 v i hlen]
  rw [getD_range_eq k i 0 hi]

private theorem revRows_len (N : Nat) (rows : List (List Nat)) :
    (revRows N rows).length = N := by
  simp [revRows, List.length_map, List.length_range]

private theorem revRows_getD (N : Nat) (rows : List (List Nat)) (r : Nat) (hr : r < N) :
    (revRows N rows).getD r [] = rows.getD (N - 1 - r) [] := by
  unfold revRows
  have hlen : r < (List.range N).length := by rw [List.length_range]; exact hr
  rw [getD_map_eq (fun j => rows.getD (N - 1 - j) []) (List.range N) 0 [] r hlen]
  rw [getD_range_eq N r 0 hr]

/--
**Theorem 1 (Universal Column-Reversal Involution)**:
For every `N, k, v`, reversing the column order of every row in any `CA(N; 3, k, v)`
produces a valid `CA(N; 3, k, v)`.
-/
theorem ca3_reverse_columns
    (N k v : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V N k v (rows.map (revRow k v)) := by
  refine ⟨by rw [List.length_map, hca.1], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    rw [getD_map_eq (revRow k v) rows [] [] r hr']
    refine ⟨revRow_len k v _, ?_⟩
    intro c hc
    rw [revRow_getD k v _ c hc]
    exact (hca.2.1 r hr).2 (k - 1 - c) (by omega)
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    have hlt0 : k - 1 - c2 < k - 1 - c1 := by omega
    have hlt1 : k - 1 - c1 < k - 1 - c0 := by omega
    have hlt2 : k - 1 - c0 < k := by omega
    obtain ⟨r, hr, h2, h1, h0⟩ :=
      hca.2.2 (k - 1 - c2) (k - 1 - c1) (k - 1 - c0) hlt0 hlt1 hlt2 p2 p1 p0 hp2 hp1 hp0
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [getD_map_eq (revRow k v) rows [] [] r hr', revRow_getD k v _ c0 (by omega)]; exact h0
    · rw [getD_map_eq (revRow k v) rows [] [] r hr', revRow_getD k v _ c1 (by omega)]; exact h1
    · rw [getD_map_eq (revRow k v) rows [] [] r hr', revRow_getD k v _ c2 h2k]; exact h2

/--
**Theorem 2 (Universal Row-Reversal Involution)**:
For every `N, k, v`, reversing the row order of any `CA(N; 3, k, v)` produces a
valid `CA(N; 3, k, v)`.
-/
theorem ca3_reverse_rows
    (N k v : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V N k v (revRows N rows) := by
  refine ⟨revRows_len N rows, ?_, ?_⟩
  · intro r hr
    rw [revRows_getD N rows r hr]
    exact hca.2.1 (N - 1 - r) (by omega)
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    have hr' : N - 1 - r < N := by omega
    have hinv : N - 1 - (N - 1 - r) = r := by omega
    refine ⟨N - 1 - r, hr', ?_, ?_, ?_⟩
    · rw [revRows_getD N rows (N - 1 - r) hr', hinv]; exact h0
    · rw [revRows_getD N rows (N - 1 - r) hr', hinv]; exact h1
    · rw [revRows_getD N rows (N - 1 - r) hr', hinv]; exact h2

/--
**Theorem 3 (Universal 180-Degree Matrix Rotation — Klein Four-Group Action)**:
Simultaneously reversing both rows and columns preserves `IsCoveringArray3V N k v`.
-/
theorem ca3_rotate_180
    (N k v : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V N k v (revRows N (rows.map (revRow k v))) :=
  ca3_reverse_rows N k v (rows.map (revRow k v)) (ca3_reverse_columns N k v rows hca)

/-! ### Four Adversarial Negative Controls (Zero Axioms) -/

theorem neg_ctrl_reverse_empty_still_fails :
    ¬ IsCoveringArray3V 0 26 10 (revRows 0 []) := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 2 (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) (by decide)
  cases hr

theorem neg_ctrl_revrow_length_mismatch_rejected :
    ¬ IsCoveringArray3V 1 26 10 [revRow 25 10 (List.replicate 25 0)] := by
  intro hca
  have h := (hca.2.1 0 (by decide)).1
  simp [List.getD, revRow] at h

theorem neg_ctrl_revrow_bad_symbol_rejected :
    ¬ IsCoveringArray3V 1 3 10 [revRow 3 10 [0, 0, 10]] := by
  intro hca
  have h := (hca.2.1 0 (by decide)).2 0 (by decide)
  simp [List.getD, revRow] at h

theorem neg_ctrl_rotate180_empty_fails :
    ¬ IsCoveringArray3V 0 26 10 (revRows 0 (([] : List (List Nat)).map (revRow 26 10))) := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 2 (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) (by decide)
  cases hr

#print axioms ca3_reverse_columns
#print axioms ca3_reverse_rows
#print axioms ca3_rotate_180
#print axioms neg_ctrl_reverse_empty_still_fails
#print axioms neg_ctrl_revrow_length_mismatch_rejected
#print axioms neg_ctrl_revrow_bad_symbol_rejected
#print axioms neg_ctrl_rotate180_empty_fails

end CoveringArrayColumnReversalW30
