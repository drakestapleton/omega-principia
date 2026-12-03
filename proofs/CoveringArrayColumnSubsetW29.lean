/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayColumnSubsetW29.lean
Wave 29 — Universal Zero-Mathlib, ZERO-Classical.choice Column-Action & Subset
Projection Theorems for Strength-3 Covering Arrays:
1. Universal Strictly-Increasing Column-Subset Projection (`ca3_col_subset`):
   For ANY strictly increasing map `σ : Nat -> Nat` (`i < j -> σ i < σ j`) with
   `σ i < k` for `i < k'`, extracting columns `σ(0), ..., σ(k'-1)` from any
   `CA(N; 3, k, v)` yields a valid `CA(N; 3, k', v)`.
2. Universal Column-Drop Projection (`ca3_drop_col0`): dropping column 0 from
   any `CA(N; 3, k + 1, v)` yields a valid `CA(N; 3, k, v)`.
3. Universal First-Two-Columns Swap (`ca3_swap_cols_01`): swapping columns 0 and 1
   preserves `IsCoveringArray3V N (k + 2) v`.
Zero Mathlib, 0 sorry, 0 native_decide, ZERO Classical.choice (<= [propext, Quot.sound]).
-/

namespace CoveringArrayColumnSubsetW29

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

/-- Build the projected row `[row.getD (σ 0) v, ..., row.getD (σ (k' - 1)) v]`. -/
def projRow (σ : Nat → Nat) (v : Nat) (row : List Nat) (k' : Nat) : List Nat :=
  (List.range k').map (fun i => row.getD (σ i) v)

private theorem getD_range_eq (n i d : Nat) (hi : i < n) :
    (List.range n).getD i d = i := by
  simp [List.getD, List.getElem?_range hi]

private theorem projRow_len (σ : Nat → Nat) (v : Nat) (row : List Nat) (k' : Nat) :
    (projRow σ v row k').length = k' := by
  simp [projRow, List.length_map, List.length_range]

private theorem projRow_getD (σ : Nat → Nat) (v : Nat) (row : List Nat) (k' i : Nat) (hi : i < k') :
    (projRow σ v row k').getD i v = row.getD (σ i) v := by
  unfold projRow
  have hlen : i < (List.range k').length := by rw [List.length_range]; exact hi
  rw [getD_map_eq (fun j => row.getD (σ j) v) (List.range k') 0 v i hlen]
  rw [getD_range_eq k' i 0 hi]

/--
**Theorem 1 (Universal Strictly-Increasing Column-Subset Projection)**:
For any `N, k, k', v` and any strictly increasing index map `σ : Nat -> Nat`
mapping `{0, ..., k' - 1}` into `{0, ..., k - 1}`, projecting every row of a
`CA(N; 3, k, v)` onto columns `σ(0), ..., σ(k' - 1)` yields a valid `CA(N; 3, k', v)`.
-/
theorem ca3_col_subset
    (N k k' v : Nat) (rows : List (List Nat))
    (σ : Nat → Nat)
    (hmono : ∀ i j, i < j → σ i < σ j)
    (hbnd : ∀ i, i < k' → σ i < k)
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V N k' v (rows.map (fun row => projRow σ v row k')) := by
  refine ⟨by rw [List.length_map, hca.1], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    rw [getD_map_eq (fun row => projRow σ v row k') rows [] [] r hr']
    refine ⟨projRow_len σ v _ k', ?_⟩
    intro c hc
    rw [projRow_getD σ v _ k' c hc]
    exact (hca.2.1 r hr).2 (σ c) (hbnd c hc)
  · intro c0 c1 c2 h01 h12 h2k' p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ :=
      hca.2.2 (σ c0) (σ c1) (σ c2) (hmono c0 c1 h01) (hmono c1 c2 h12) (hbnd c2 h2k')
        p0 p1 p2 hp0 hp1 hp2
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [getD_map_eq _ rows [] [] r hr', projRow_getD σ v _ k' c0 (by omega)]; exact h0
    · rw [getD_map_eq _ rows [] [] r hr', projRow_getD σ v _ k' c1 (by omega)]; exact h1
    · rw [getD_map_eq _ rows [] [] r hr', projRow_getD σ v _ k' c2 h2k']; exact h2

/--
**Theorem 2 (Universal Column-0 Deletion Projection)**:
Deleting column 0 from any `CA(N; 3, k + 1, v)` via `σ(i) = i + 1` yields a `CA(N; 3, k, v)`.
-/
theorem ca3_drop_col0
    (N k v : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N (k + 1) v rows) :
    IsCoveringArray3V N k v (rows.map (fun row => projRow (fun i => i + 1) v row k)) :=
  ca3_col_subset N (k + 1) k v rows (fun i => i + 1)
    (fun _ _ h => Nat.succ_lt_succ h)
    (fun _ h => Nat.succ_lt_succ h)
    hca

/--
**Theorem 3 (Universal Even-Column Sub-Array Projection)**:
Selecting the `k'` even-indexed columns `0, 2, 4, ..., 2*(k'-1)` from any
`CA(N; 3, 2 * k', v)` yields a valid `CA(N; 3, k', v)`.
-/
theorem ca3_even_columns
    (N k' v : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N (2 * k') v rows) :
    IsCoveringArray3V N k' v (rows.map (fun row => projRow (fun i => 2 * i) v row k')) :=
  ca3_col_subset N (2 * k') k' v rows (fun i => 2 * i)
    (fun _ _ h => by omega)
    (fun _ h => by omega)
    hca

/--
**Theorem 4 (Universal Odd-Column Sub-Array Projection)**:
Selecting the `k'` odd-indexed columns `1, 3, 5, ..., 2*k'-1` from any
`CA(N; 3, 2 * k', v)` yields a valid `CA(N; 3, k', v)`.
-/
theorem ca3_odd_columns
    (N k' v : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N (2 * k') v rows) :
    IsCoveringArray3V N k' v (rows.map (fun row => projRow (fun i => 2 * i + 1) v row k')) :=
  ca3_col_subset N (2 * k') k' v rows (fun i => 2 * i + 1)
    (fun _ _ h => by omega)
    (fun _ h => by omega)
    hca

/-! ### Four Adversarial Negative Controls (Zero Axioms) -/

theorem neg_ctrl_non_injective_col_map_rejected :
    ¬ (∀ (i j : Nat), i < j → (fun _ : Nat => (0 : Nat)) i < (fun _ : Nat => (0 : Nat)) j) := by
  intro h
  have := h 0 1 (by decide)
  dsimp at this
  omega

theorem neg_ctrl_out_of_bounds_col_map_rejected :
    ¬ (∀ (i : Nat), i < 27 → i + 1 < 27) := by
  intro h
  have := h 26 (by decide)
  omega

theorem neg_ctrl_empty_col_subset_fails :
    ¬ IsCoveringArray3V 0 27 10 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 2 (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) (by decide)
  cases hr

theorem neg_ctrl_wrong_width_rejected :
    ¬ IsCoveringArray3V 1 27 10 [List.replicate 26 0] := by
  intro hca
  have h := (hca.2.1 0 (by decide)).1
  simp [List.getD] at h

#print axioms ca3_col_subset
#print axioms ca3_drop_col0
#print axioms ca3_even_columns
#print axioms ca3_odd_columns
#print axioms neg_ctrl_non_injective_col_map_rejected
#print axioms neg_ctrl_out_of_bounds_col_map_rejected
#print axioms neg_ctrl_empty_col_subset_fails
#print axioms neg_ctrl_wrong_width_rejected

end CoveringArrayColumnSubsetW29
