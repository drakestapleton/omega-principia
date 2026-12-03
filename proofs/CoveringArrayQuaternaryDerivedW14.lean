/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CoveringArrayQuaternaryDerivedW14.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of Universal Strength-3 Derived
  Section, Vertical Concatenation & Swap-Invariance Theorems (Wave 14):
    1. Universal Strength-3 Derived-Array Theorem (`ca3_derived_section_is_ca2`):
       filtering rows of any CA(N; 3, k+1, v) where column `k` equals symbol `s < v`
       and dropping column `k` yields a valid strength-2 covering array CA(N_s; 2, k, v).
    2. Universal Strength-3 Vertical Concatenation Theorem (`ca3_append_preserves`):
       vertically concatenating a CA(N1; 3, k, v) with any well-formed block of N2 rows
       yields a CA(N1 + N2; 3, k, v).
    3. Universal Strength-3 Column-Swap Involution Theorem (`ca3_swap_cols_preserves`):
       swapping any two columns `a, b < k` preserves exact strength-3 coverage.
    4. Four literal broken-model negative controls (`neg_ctrl_*`).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CoveringArrayQuaternaryDerivedW14

def IsCA3 (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2,
    c0 < k → c1 < k → c2 < k →
    c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ p0 p1 p2, p0 < v → p1 < v → p2 < v →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 v = p0 ∧
        (rows.getD r []).getD c1 v = p1 ∧
        (rows.getD r []).getD c2 v = p2)

def IsCA2 (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1,
    c0 < k → c1 < k → c0 ≠ c1 →
    ∀ p0 p1, p0 < v → p1 < v →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 v = p0 ∧
        (rows.getD r []).getD c1 v = p1)

def derivedSection (k v s : Nat) (rows : List (List Nat)) : List (List Nat) :=
  (rows.filter (fun row => row.getD k v == s)).map (fun row => row.take k)

theorem mem_of_getD {α : Type} [Inhabited α] (l : List α) (i : Nat) (hi : i < l.length) :
    l.getD i default ∈ l := by
  induction l generalizing i with
  | nil => cases hi
  | cons a rest ih =>
      cases i with
      | zero => simp [List.getD]
      | succ j =>
          simp only [List.length_cons] at hi
          simp only [List.getD_cons_succ]
          exact List.mem_cons_of_mem a (ih j (Nat.lt_of_succ_lt_succ hi))

theorem exists_index_of_mem {α : Type} (l : List α) (x : α) (d : α) (hm : x ∈ l) :
    ∃ i, i < l.length ∧ l.getD i d = x := by
  induction l with
  | nil => cases hm
  | cons a rest ih =>
      cases hm with
      | head => exact ⟨0, Nat.zero_lt_succ _, by simp [List.getD]⟩
      | tail _ hrest =>
          obtain ⟨j, hj, heq⟩ := ih hrest
          exact ⟨j + 1, Nat.succ_lt_succ hj, by rw [List.getD_cons_succ]; exact heq⟩

theorem getD_take {α : Type} (l : List α) (k c : Nat) (d : α) (hc : c < k) :
    (l.take k).getD c d = l.getD c d := by
  induction l generalizing k c with
  | nil => simp [List.getD]
  | cons a rest ih =>
      cases k with
      | zero => omega
      | succ k' =>
          cases c with
          | zero => simp [List.getD]
          | succ c' =>
              simp only [List.take_succ_cons, List.getD_cons_succ]
              exact ih k' c' (Nat.lt_of_succ_lt_succ hc)

/-- Theorem 1 (Universal Strength-3 Derived-Array Section Theorem):
    For any `CA(N; 3, k + 1, v)` and any symbol `s < v`, the derived section of rows
    having symbol `s` in column `k` (with column `k` dropped) is a valid strength-2
    covering array `CA(N_s; 2, k, v)`. -/
theorem ca3_derived_section_is_ca2
    {N k v s : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N (k + 1) v rows) (hs : s < v) :
    IsCA2 (derivedSection k v s rows).length k v (derivedSection k v s rows) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨rfl, ?_, ?_⟩
  · intro r hr
    have hmem : (derivedSection k v s rows).getD r [] ∈ derivedSection k v s rows :=
      mem_of_getD (derivedSection k v s rows) r hr
    unfold derivedSection at hmem
    rw [List.mem_map] at hmem
    obtain ⟨orig, horig_f, heq_row⟩ := hmem
    rw [List.mem_filter] at horig_f
    obtain ⟨horig_m, _⟩ := horig_f
    obtain ⟨i, hilt, hi_eq⟩ := exists_index_of_mem rows orig [] horig_m
    have hwf_i := hwf i (by omega)
    rw [hi_eq] at hwf_i
    unfold derivedSection
    rw [← heq_row]
    refine ⟨by simp [List.length_take, hwf_i.1], ?_⟩
    intro c hc
    rw [getD_take orig k c v hc]
    exact hwf_i.2 c (by omega)
  · intro c0 c1 hc0 hc1 h01 p0 p1 hp0 hp1
    obtain ⟨r, hr, he0, he1, hek⟩ :=
      hcov c0 c1 k (by omega) (by omega) (by omega) h01 (by omega) (by omega) p0 p1 s hp0 hp1 hs
    have hrow_mem : rows.getD r [] ∈ rows := mem_of_getD rows r (by omega)
    have hfilt_mem : rows.getD r [] ∈ rows.filter (fun row => row.getD k v == s) := by
      rw [List.mem_filter]
      exact ⟨hrow_mem, beq_iff_eq.mpr hek⟩
    have hsec_mem : (rows.getD r []).take k ∈ derivedSection k v s rows := by
      unfold derivedSection
      rw [List.mem_map]
      exact ⟨rows.getD r [], hfilt_mem, rfl⟩
    obtain ⟨j, hjlt, hj_eq⟩ := exists_index_of_mem (derivedSection k v s rows) ((rows.getD r []).take k) [] hsec_mem
    refine ⟨j, hjlt, ?_, ?_⟩
    · rw [hj_eq, getD_take _ k c0 v hc0]; exact he0
    · rw [hj_eq, getD_take _ k c1 v hc1]; exact he1

theorem getD_append_left {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  induction l1 generalizing i with
  | nil => cases hi
  | cons a rest ih =>
      cases i with
      | zero => simp [List.getD]
      | succ j =>
          simp only [List.length_cons] at hi
          simp only [List.cons_append, List.getD_cons_succ]
          exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem getD_append_right {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  induction l1 generalizing i with
  | nil => simp [List.getD]
  | cons a rest ih =>
      cases i with
      | zero => simp at hi
      | succ j =>
          simp only [List.length_cons] at hi ⊢
          simp only [List.cons_append, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
          exact ih j (Nat.le_of_succ_le_succ hi)

/-- Theorem 2 (Universal Strength-3 Vertical Concatenation):
    Vertically concatenating `CA(N1; 3, k, v)` with any well-formed `N2`-row block yields `CA(N1 + N2; 3, k, v)`. -/
theorem ca3_append_preserves
    {N1 N2 k v : Nat} {rows1 rows2 : List (List Nat)}
    (hca : IsCA3 N1 k v rows1)
    (hlen2 : rows2.length = N2)
    (hwf2 : ∀ r, r < N2 → (rows2.getD r []).length = k ∧ ∀ c, c < k → (rows2.getD r []).getD c v < v) :
    IsCA3 (N1 + N2) k v (rows1 ++ rows2) := by
  obtain ⟨hlen1, hwf1, hcov1⟩ := hca
  refine ⟨by simp [hlen1, hlen2], ?_, ?_⟩
  · intro r hr
    by_cases hlt : r < N1
    · rw [getD_append_left rows1 rows2 r [] (by omega)]
      exact hwf1 r hlt
    · rw [getD_append_right rows1 rows2 r [] (by omega), hlen1]
      exact hwf2 (r - N1) (by omega)
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov1 c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    refine ⟨r, by omega, ?_, ?_, ?_⟩
    · rw [getD_append_left rows1 rows2 r [] (by omega)]; exact he0
    · rw [getD_append_left rows1 rows2 r [] (by omega)]; exact he1
    · rw [getD_append_left rows1 rows2 r [] (by omega)]; exact he2

def swapIdx (a b c : Nat) : Nat :=
  if c == a then b else if c == b then a else c

theorem swapIdx_lt {a b c k : Nat} (ha : a < k) (hb : b < k) (hc : c < k) :
    swapIdx a b c < k := by
  unfold swapIdx
  by_cases hca : c = a
  · simp [hca, hb]
  · by_cases hcb : c = b
    · have hba : b ≠ a := fun h => hca (hcb.trans h)
      simp [hcb, hba, ha]
    · simp [hca, hcb, hc]

theorem swapIdx_involutive (a b c : Nat) : swapIdx a b (swapIdx a b c) = c := by
  unfold swapIdx
  by_cases hca : c = a
  · subst hca
    by_cases hcb : c = b
    · subst hcb; simp
    · have hbc : b ≠ c := fun h => hcb h.symm
      simp [hbc]
  · by_cases hcb : c = b
    · subst hcb
      have hca' : c ≠ a := hca
      simp [hca']
    · simp [hca, hcb]

theorem swapIdx_inj {a b x y : Nat} (h : swapIdx a b x = swapIdx a b y) : x = y := by
  have h2 := congrArg (swapIdx a b) h
  rw [swapIdx_involutive, swapIdx_involutive] at h2
  exact h2

def swapRow (k v a b : Nat) (row : List Nat) : List Nat :=
  (List.range k).map (fun c => row.getD (swapIdx a b c) v)

theorem getD_map {α β : Type} (f : α → β) (l : List α) (i : Nat) (da : α) (db : β)
    (hi : i < l.length) :
    (l.map f).getD i db = f (l.getD i da) := by
  induction l generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero => simp [List.getD]
      | succ j =>
          simp only [List.length_cons] at hi
          simp only [List.map_cons, List.getD_cons_succ]
          exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem getD_range {k c : Nat} (hc : c < k) : (List.range k).getD c 0 = c := by
  simp [List.getD, List.getElem?_range hc]

/-- Theorem 3 (Universal Strength-3 Column-Swap Involution):
    Swapping any two columns `a, b < k` of a `CA(N; 3, k, v)` preserves exact strength-3 coverage. -/
theorem ca3_swap_cols_preserves
    {N k v a b : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N k v rows) (ha : a < k) (hb : b < k) :
    IsCA3 N k v (rows.map (swapRow k v a b)) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (swapRow k v a b)).getD r [] = swapRow k v a b (rows.getD r []) :=
      getD_map _ rows r [] [] hr'
    rw [hrow]
    refine ⟨by simp [swapRow], ?_⟩
    intro c hc
    unfold swapRow
    rw [getD_map _ (List.range k) c 0 v (by simp [hc]), getD_range hc]
    exact (hwf r hr).2 (swapIdx a b c) (swapIdx_lt ha hb hc)
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov (swapIdx a b c0) (swapIdx a b c1) (swapIdx a b c2)
        (swapIdx_lt ha hb hc0) (swapIdx_lt ha hb hc1) (swapIdx_lt ha hb hc2)
        (fun h => h01 (swapIdx_inj h)) (fun h => h02 (swapIdx_inj h)) (fun h => h12 (swapIdx_inj h))
        p0 p1 p2 hp0 hp1 hp2
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (swapRow k v a b)).getD r [] = swapRow k v a b (rows.getD r []) :=
      getD_map _ rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [hrow]; unfold swapRow; rw [getD_map _ (List.range k) c0 0 v (by simp [hc0]), getD_range hc0]; exact he0
    · rw [hrow]; unfold swapRow; rw [getD_map _ (List.range k) c1 0 v (by simp [hc1]), getD_range hc1]; exact he1
    · rw [hrow]; unfold swapRow; rw [getD_map _ (List.range k) c2 0 v (by simp [hc2]), getD_range hc2]; exact he2

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

theorem neg_ctrl_derived_empty_not_ca2 : ¬ IsCA2 0 2 4 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 (by omega) (by omega) (by omega) 0 0 (by omega) (by omega)
  omega

theorem neg_ctrl_single_row_not_ca2_v4 : ¬ IsCA2 1 2 4 [[0, 0]] := by
  intro hca
  obtain ⟨r, hr, he0, _⟩ := hca.2.2 0 1 (by omega) (by omega) (by omega) 3 0 (by omega) (by omega)
  have hr0 : r = 0 := by omega
  subst hr0; simp at he0

theorem neg_ctrl_swap_out_of_bounds : ¬ (swapIdx 0 5 0 < 5) := by decide

theorem neg_ctrl_bad_entry_v4 : ¬ IsCA2 1 2 4 [[4, 0]] := by
  intro hca
  have hlt := (hca.2.1 0 (by omega)).2 0 (by omega)
  simp at hlt

#print axioms ca3_derived_section_is_ca2
#print axioms ca3_append_preserves
#print axioms ca3_swap_cols_preserves
#print axioms neg_ctrl_derived_empty_not_ca2
#print axioms neg_ctrl_single_row_not_ca2_v4
#print axioms neg_ctrl_swap_out_of_bounds
#print axioms neg_ctrl_bad_entry_v4

end CoveringArrayQuaternaryDerivedW14
