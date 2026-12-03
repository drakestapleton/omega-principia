/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CoveringArrayStrength6BoundW11.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of General Strength-6 Covering
  Array Structural Theorems (Wave 11):
    1. Universal Strength-6 Symbol-Surjection / Relabeling Theorem:
       applying any surjection f : [0, v) -> [0, v') entrywise to CA(N; 6, k, v)
       yields CA(N; 6, k, v'), proving CAN(6, k, v') <= CAN(6, k, v).
    2. Universal Strength-6 Column-Restriction Theorem:
       restricting CA(N; 6, k, v) along any injective map ι : [0, k') -> [0, k)
       yields CA(N; 6, k', v), proving CAN(6, k', v) <= CAN(6, k, v).
    3. Universal Strength-6 -> Strength-5 Reduction Theorem:
       every CA(N; 6, k, v) with k >= 6 and v >= 1 is a CA(N; 5, k, v).
    4. Universal Strength-6 Row-Prepending Monotonicity Theorem.
    5. Four literal broken-model negative controls (`neg_ctrl_*`).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CoveringArrayStrength6BoundW11

/-- Strength-6 covering array with arbitrary alphabet size `v`. -/
def IsCA6 (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2 c3 c4 c5,
    c0 < k → c1 < k → c2 < k → c3 < k → c4 < k → c5 < k →
    c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c0 ≠ c4 → c0 ≠ c5 →
    c1 ≠ c2 → c1 ≠ c3 → c1 ≠ c4 → c1 ≠ c5 →
    c2 ≠ c3 → c2 ≠ c4 → c2 ≠ c5 →
    c3 ≠ c4 → c3 ≠ c5 → c4 ≠ c5 →
    ∀ p0 p1 p2 p3 p4 p5,
    p0 < v → p1 < v → p2 < v → p3 < v → p4 < v → p5 < v →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 v = p0 ∧
        (rows.getD r []).getD c1 v = p1 ∧
        (rows.getD r []).getD c2 v = p2 ∧
        (rows.getD r []).getD c3 v = p3 ∧
        (rows.getD r []).getD c4 v = p4 ∧
        (rows.getD r []).getD c5 v = p5)

/-- Strength-5 covering array with arbitrary alphabet size `v`. -/
def IsCA5 (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2 c3 c4,
    c0 < k → c1 < k → c2 < k → c3 < k → c4 < k →
    c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c0 ≠ c4 →
    c1 ≠ c2 → c1 ≠ c3 → c1 ≠ c4 →
    c2 ≠ c3 → c2 ≠ c4 → c3 ≠ c4 →
    ∀ p0 p1 p2 p3 p4,
    p0 < v → p1 < v → p2 < v → p3 < v → p4 < v →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 v = p0 ∧
        (rows.getD r []).getD c1 v = p1 ∧
        (rows.getD r []).getD c2 v = p2 ∧
        (rows.getD r []).getD c3 v = p3 ∧
        (rows.getD r []).getD c4 v = p4)

theorem getD_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (da : α) (db : β)
    (hi : i < l.length) :
    (l.map f).getD i db = f (l.getD i da) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a rest ih =>
      cases i with
      | zero => simp [List.getD]
      | succ j =>
          simp only [List.length_cons] at hi
          simp only [List.map_cons, List.getD_cons_succ]
          exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem getD_range {k c : Nat} (hc : c < k) : (List.range k).getD c 0 = c := by
  simp [List.getD, List.getElem?_range hc]

/-- Theorem 1 (Universal Strength-6 Symbol Surjection / Alphabet Fusion):
    Applying any surjection `f : [0, v) -> [0, v')` entrywise maps `CA(N; 6, k, v)` to `CA(N; 6, k, v')`. -/
theorem ca6_symbol_surjection_preserves
    {N k v v' : Nat} {rows : List (List Nat)} {f : Nat → Nat}
    (hca : IsCA6 N k v rows)
    (hmap : ∀ x, x < v → f x < v')
    (hsurj : ∀ y, y < v' → ∃ x, x < v ∧ f x = y) :
    IsCA6 N k v' (rows.map (fun row => row.map f)) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (fun row => row.map f)).getD r [] = (rows.getD r []).map f :=
      getD_map (fun row => row.map f) rows r [] [] hr'
    obtain ⟨hrlen, hrent⟩ := hwf r hr
    rw [hrow]
    refine ⟨by rw [List.length_map]; exact hrlen, ?_⟩
    intro c hc
    rw [getD_map f (rows.getD r []) c v v' (by omega)]
    exact hmap _ (hrent c hc)
  · intro c0 c1 c2 c3 c4 c5 hc0 hc1 hc2 hc3 hc4 hc5
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
    obtain ⟨q0, hq0, hf0⟩ := hsurj p0 hp0
    obtain ⟨q1, hq1, hf1⟩ := hsurj p1 hp1
    obtain ⟨q2, hq2, hf2⟩ := hsurj p2 hp2
    obtain ⟨q3, hq3, hf3⟩ := hsurj p3 hp3
    obtain ⟨q4, hq4, hf4⟩ := hsurj p4 hp4
    obtain ⟨q5, hq5, hf5⟩ := hsurj p5 hp5
    obtain ⟨r, hr, he0, he1, he2, he3, he4, he5⟩ :=
      hcov c0 c1 c2 c3 c4 c5 hc0 hc1 hc2 hc3 hc4 hc5
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        q0 q1 q2 q3 q4 q5 hq0 hq1 hq2 hq3 hq4 hq5
    have hr' : r < rows.length := by omega
    have hrlen : (rows.getD r []).length = k := (hwf r hr).1
    have hrow : (rows.map (fun row => row.map f)).getD r [] = (rows.getD r []).map f :=
      getD_map (fun row => row.map f) rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrow, getD_map f (rows.getD r []) c0 v v' (by omega), he0, hf0]
    · rw [hrow, getD_map f (rows.getD r []) c1 v v' (by omega), he1, hf1]
    · rw [hrow, getD_map f (rows.getD r []) c2 v v' (by omega), he2, hf2]
    · rw [hrow, getD_map f (rows.getD r []) c3 v v' (by omega), he3, hf3]
    · rw [hrow, getD_map f (rows.getD r []) c4 v v' (by omega), he4, hf4]
    · rw [hrow, getD_map f (rows.getD r []) c5 v v' (by omega), he5, hf5]

def restrictRow (k' v : Nat) (ι : Nat → Nat) (row : List Nat) : List Nat :=
  (List.range k').map (fun c => row.getD (ι c) v)

/-- Theorem 2 (Universal Strength-6 Column Restriction):
    Restricting `CA(N; 6, k, v)` along any injective `ι : [0, k') -> [0, k)` yields `CA(N; 6, k', v)`. -/
theorem ca6_column_restriction_preserves
    {N k k' v : Nat} {rows : List (List Nat)} {ι : Nat → Nat}
    (hca : IsCA6 N k v rows)
    (hbound : ∀ c, c < k' → ι c < k)
    (hinj : ∀ a b, a < k' → b < k' → ι a = ι b → a = b) :
    IsCA6 N k' v (rows.map (restrictRow k' v ι)) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (restrictRow k' v ι)).getD r [] = restrictRow k' v ι (rows.getD r []) :=
      getD_map (restrictRow k' v ι) rows r [] [] hr'
    rw [hrow]
    refine ⟨by simp [restrictRow], ?_⟩
    intro c hc
    unfold restrictRow
    rw [getD_map (fun j => (rows.getD r []).getD (ι j) v) (List.range k') c 0 v (by simp [hc]), getD_range hc]
    exact (hwf r hr).2 (ι c) (hbound c hc)
  · intro c0 c1 c2 c3 c4 c5 hc0 hc1 hc2 hc3 hc4 hc5
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
    obtain ⟨r, hr, he0, he1, he2, he3, he4, he5⟩ :=
      hcov (ι c0) (ι c1) (ι c2) (ι c3) (ι c4) (ι c5)
        (hbound c0 hc0) (hbound c1 hc1) (hbound c2 hc2) (hbound c3 hc3) (hbound c4 hc4) (hbound c5 hc5)
        (fun h => h01 (hinj _ _ hc0 hc1 h)) (fun h => h02 (hinj _ _ hc0 hc2 h))
        (fun h => h03 (hinj _ _ hc0 hc3 h)) (fun h => h04 (hinj _ _ hc0 hc4 h))
        (fun h => h05 (hinj _ _ hc0 hc5 h)) (fun h => h12 (hinj _ _ hc1 hc2 h))
        (fun h => h13 (hinj _ _ hc1 hc3 h)) (fun h => h14 (hinj _ _ hc1 hc4 h))
        (fun h => h15 (hinj _ _ hc1 hc5 h)) (fun h => h23 (hinj _ _ hc2 hc3 h))
        (fun h => h24 (hinj _ _ hc2 hc4 h)) (fun h => h25 (hinj _ _ hc2 hc5 h))
        (fun h => h34 (hinj _ _ hc3 hc4 h)) (fun h => h35 (hinj _ _ hc3 hc5 h))
        (fun h => h45 (hinj _ _ hc4 hc5 h))
        p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (restrictRow k' v ι)).getD r [] = restrictRow k' v ι (rows.getD r []) :=
      getD_map (restrictRow k' v ι) rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c0 0 v (by simp [hc0]), getD_range hc0]; exact he0
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c1 0 v (by simp [hc1]), getD_range hc1]; exact he1
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c2 0 v (by simp [hc2]), getD_range hc2]; exact he2
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c3 0 v (by simp [hc3]), getD_range hc3]; exact he3
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c4 0 v (by simp [hc4]), getD_range hc4]; exact he4
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c5 0 v (by simp [hc5]), getD_range hc5]; exact he5

theorem exists_sixth_col {k c0 c1 c2 c3 c4 : Nat} (hk : 6 ≤ k) :
    ∃ c5, c5 < k ∧ c0 ≠ c5 ∧ c1 ≠ c5 ∧ c2 ≠ c5 ∧ c3 ≠ c5 ∧ c4 ≠ c5 := by
  by_cases h0 : c0 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 ∧ c3 ≠ 0 ∧ c4 ≠ 0
  · exact ⟨0, by omega, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2⟩
  · by_cases h1 : c0 ≠ 1 ∧ c1 ≠ 1 ∧ c2 ≠ 1 ∧ c3 ≠ 1 ∧ c4 ≠ 1
    · exact ⟨1, by omega, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
    · by_cases h2 : c0 ≠ 2 ∧ c1 ≠ 2 ∧ c2 ≠ 2 ∧ c3 ≠ 2 ∧ c4 ≠ 2
      · exact ⟨2, by omega, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
      · by_cases h3 : c0 ≠ 3 ∧ c1 ≠ 3 ∧ c2 ≠ 3 ∧ c3 ≠ 3 ∧ c4 ≠ 3
        · exact ⟨3, by omega, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
        · by_cases h4 : c0 ≠ 4 ∧ c1 ≠ 4 ∧ c2 ≠ 4 ∧ c3 ≠ 4 ∧ c4 ≠ 4
          · exact ⟨4, by omega, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2⟩
          · exact ⟨5, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 3 (Universal Strength-6 -> Strength-5 Reduction):
    Every `CA(N; 6, k, v)` with `k >= 6` and `v >= 1` is automatically a `CA(N; 5, k, v)`. -/
theorem ca6_implies_ca5
    {N k v : Nat} {rows : List (List Nat)}
    (hca : IsCA6 N k v rows) (hk : 6 ≤ k) (hv : 1 ≤ v) :
    IsCA5 N k v rows := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨hlen, hwf, ?_⟩
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    p0 p1 p2 p3 p4 hp0 hp1 hp2 hp3 hp4
  obtain ⟨c5, hc5, h05, h15, h25, h35, h45⟩ :=
    exists_sixth_col (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hk
  obtain ⟨r, hr, he0, he1, he2, he3, he4, _⟩ :=
    hcov c0 c1 c2 c3 c4 c5 hc0 hc1 hc2 hc3 hc4 hc5
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      p0 p1 p2 p3 p4 0 hp0 hp1 hp2 hp3 hp4 (by omega)
  exact ⟨r, hr, he0, he1, he2, he3, he4⟩

/-- Theorem 4 (Universal Strength-6 Row-Prepending Monotonicity):
    Prepending any well-formed row to `CA(N; 6, k, v)` yields `CA(N + 1; 6, k, v)`. -/
theorem ca6_cons_row_preserves
    {N k v : Nat} {rows : List (List Nat)} {row : List Nat}
    (hca : IsCA6 N k v rows)
    (hlen_row : row.length = k)
    (hent_row : ∀ c, c < k → row.getD c v < v) :
    IsCA6 (N + 1) k v (row :: rows) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    cases r with
    | zero => exact ⟨hlen_row, hent_row⟩
    | succ j => exact hwf j (Nat.lt_of_succ_lt_succ hr)
  · intro c0 c1 c2 c3 c4 c5 hc0 hc1 hc2 hc3 hc4 hc5
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
    obtain ⟨r, hr, he0, he1, he2, he3, he4, he5⟩ :=
      hcov c0 c1 c2 c3 c4 c5 hc0 hc1 hc2 hc3 hc4 hc5
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        p0 p1 p2 p3 p4 p5 hp0 hp1 hp2 hp3 hp4 hp5
    exact ⟨r + 1, Nat.succ_lt_succ hr, he0, he1, he2, he3, he4, he5⟩

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: `exists_sixth_col` fails for `k = 5`. -/
theorem neg_ctrl_no_sixth_col_k5 :
    ¬ (∃ c5, c5 < 5 ∧ 0 ≠ c5 ∧ 1 ≠ c5 ∧ 2 ≠ c5 ∧ 3 ≠ c5 ∧ 4 ≠ c5) := by
  intro ⟨c5, hc5, h0, h1, h2, h3, h4⟩; omega

/-- Negative Control 2: Empty array fails `IsCA6 0 6 2 []`. -/
theorem neg_ctrl_empty_not_ca6 : ¬ IsCA6 0 6 2 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ :=
    hca.2.2 0 1 2 3 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      0 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Negative Control 3: Single all-zero row fails `IsCA5 1 6 2`. -/
theorem neg_ctrl_one_row_not_ca5 : ¬ IsCA5 1 6 2 [[0, 0, 0, 0, 0, 0]] := by
  intro hca
  obtain ⟨r, hr, he0, _⟩ :=
    hca.2.2 0 1 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      1 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hr0 : r = 0 := by omega
  subst hr0; simp at he0

/-- Negative Control 4: Out-of-alphabet entry 3 fails `IsCA6 1 6 3`. -/
theorem neg_ctrl_bad_alphabet_ca6 : ¬ IsCA6 1 6 3 [[3, 0, 0, 0, 0, 0]] := by
  intro hca
  have hlt := (hca.2.1 0 (by omega)).2 0 (by omega)
  simp at hlt

#print axioms ca6_symbol_surjection_preserves
#print axioms ca6_column_restriction_preserves
#print axioms ca6_implies_ca5
#print axioms ca6_cons_row_preserves
#print axioms neg_ctrl_no_sixth_col_k5
#print axioms neg_ctrl_empty_not_ca6
#print axioms neg_ctrl_one_row_not_ca5
#print axioms neg_ctrl_bad_alphabet_ca6

end CoveringArrayStrength6BoundW11
