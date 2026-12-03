/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CoveringArrayStrength3QuaternaryW12.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of General Strength-3 Covering
  Array Structural Theorems (Wave 12):
    1. Universal Strength-3 Symbol-Surjection / Alphabet Fusion Theorem.
    2. Universal Strength-3 Cartesian / Kronecker Alphabet-Product Theorem:
       CA(N1; 3, k, v1) x CA(N2; 3, k, v2) -> CA(N1 * N2; 3, k, v1 * v2).
    3. Universal Strength-3 Column-Restriction Theorem.
    4. Universal Strength-3 -> Strength-2 Reduction Theorem.
    5. Four literal broken-model negative controls (`neg_ctrl_*`).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CoveringArrayStrength3QuaternaryW12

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

theorem prod_bound {a b v1 v2 : Nat} (ha : a < v1) (hb : b < v2) :
    a * v2 + b < v1 * v2 := by
  have h1 : (a + 1) * v2 ≤ v1 * v2 := Nat.mul_le_mul_right v2 ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Theorem 1 (Universal Strength-3 Symbol Surjection / Alphabet Fusion). -/
theorem ca3_symbol_surjection_preserves
    {N k v v' : Nat} {rows : List (List Nat)} {f : Nat → Nat}
    (hca : IsCA3 N k v rows)
    (hmap : ∀ x, x < v → f x < v')
    (hsurj : ∀ y, y < v' → ∃ x, x < v ∧ f x = y) :
    IsCA3 N k v' (rows.map (fun row => row.map f)) := by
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
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    obtain ⟨q0, hq0, hf0⟩ := hsurj p0 hp0
    obtain ⟨q1, hq1, hf1⟩ := hsurj p1 hp1
    obtain ⟨q2, hq2, hf2⟩ := hsurj p2 hp2
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 q0 q1 q2 hq0 hq1 hq2
    have hr' : r < rows.length := by omega
    have hrlen : (rows.getD r []).length = k := (hwf r hr).1
    have hrow : (rows.map (fun row => row.map f)).getD r [] = (rows.getD r []).map f :=
      getD_map (fun row => row.map f) rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [hrow, getD_map f (rows.getD r []) c0 v v' (by omega), he0, hf0]
    · rw [hrow, getD_map f (rows.getD r []) c1 v v' (by omega), he1, hf1]
    · rw [hrow, getD_map f (rows.getD r []) c2 v v' (by omega), he2, hf2]

def combineRow (k v1 v2 : Nat) (row1 row2 : List Nat) : List Nat :=
  (List.range k).map (fun c => row1.getD c v1 * v2 + row2.getD c v2)

def prodCA3 (N1 N2 k v1 v2 : Nat) (rows1 rows2 : List (List Nat)) : List (List Nat) :=
  (List.range (N1 * N2)).map (fun r =>
    combineRow k v1 v2 (rows1.getD (r / N2) []) (rows2.getD (r % N2) []))

theorem combineRow_getD {k v1 v2 c : Nat} (row1 row2 : List Nat) (hc : c < k) :
    (combineRow k v1 v2 row1 row2).getD c (v1 * v2) =
      row1.getD c v1 * v2 + row2.getD c v2 := by
  unfold combineRow
  rw [getD_map (fun j => row1.getD j v1 * v2 + row2.getD j v2) (List.range k) c 0 (v1 * v2) (by simp [hc])]
  rw [getD_range hc]

/-- Theorem 2 (Universal Strength-3 Cartesian / Kronecker Alphabet-Product Theorem). -/
theorem ca3_cartesian_product
    {N1 N2 k v1 v2 : Nat} {rows1 rows2 : List (List Nat)}
    (h1 : IsCA3 N1 k v1 rows1) (h2 : IsCA3 N2 k v2 rows2) :
    IsCA3 (N1 * N2) k (v1 * v2) (prodCA3 N1 N2 k v1 v2 rows1 rows2) := by
  obtain ⟨hlen1, hwf1, hcov1⟩ := h1
  obtain ⟨hlen2, hwf2, hcov2⟩ := h2
  refine ⟨by simp [prodCA3], ?_, ?_⟩
  · intro r hr
    have hN2pos : 0 < N2 := by cases N2 with | zero => simp at hr | succ _ => exact Nat.zero_lt_succ _
    have hdiv : r / N2 < N1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    have hmod : r % N2 < N2 := Nat.mod_lt r hN2pos
    have hrow : (prodCA3 N1 N2 k v1 v2 rows1 rows2).getD r [] =
        combineRow k v1 v2 (rows1.getD (r / N2) []) (rows2.getD (r % N2) []) := by
      unfold prodCA3
      rw [getD_map _ (List.range (N1 * N2)) r 0 [] (by simp [hr]), getD_range hr]
    rw [hrow]
    refine ⟨by simp [combineRow], ?_⟩
    intro c hc
    rw [combineRow_getD _ _ hc]
    exact prod_bound ((hwf1 (r / N2) hdiv).2 c hc) ((hwf2 (r % N2) hmod).2 c hc)
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    have hv2pos : 0 < v2 := by cases v2 with | zero => simp at hp0 | succ _ => exact Nat.zero_lt_succ _
    have hq0 : p0 / v2 < v1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp0)
    have hq1 : p1 / v2 < v1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp1)
    have hq2 : p2 / v2 < v1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)
    have hr0 : p0 % v2 < v2 := Nat.mod_lt p0 hv2pos
    have hr1 : p1 % v2 < v2 := Nat.mod_lt p1 hv2pos
    have hr2 : p2 % v2 < v2 := Nat.mod_lt p2 hv2pos
    obtain ⟨r1, hr1lt, ha0, ha1, ha2⟩ :=
      hcov1 c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 (p0 / v2) (p1 / v2) (p2 / v2) hq0 hq1 hq2
    obtain ⟨r2, hr2lt, hb0, hb1, hb2⟩ :=
      hcov2 c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 (p0 % v2) (p1 % v2) (p2 % v2) hr0 hr1 hr2
    have hN2pos : 0 < N2 := Nat.lt_of_le_of_lt (Nat.zero_le r2) hr2lt
    have hrlt : r1 * N2 + r2 < N1 * N2 := prod_bound hr1lt hr2lt
    have hdiv_eq : (r1 * N2 + r2) / N2 = r1 := by
      rw [Nat.mul_comm r1 N2, Nat.mul_add_div hN2pos, Nat.div_eq_of_lt hr2lt, Nat.add_zero]
    have hmod_eq : (r1 * N2 + r2) % N2 = r2 := by
      rw [Nat.mul_comm r1 N2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2lt]
    have hrow : (prodCA3 N1 N2 k v1 v2 rows1 rows2).getD (r1 * N2 + r2) [] =
        combineRow k v1 v2 (rows1.getD r1 []) (rows2.getD r2 []) := by
      unfold prodCA3
      rw [getD_map _ (List.range (N1 * N2)) (r1 * N2 + r2) 0 [] (by simp [hrlt]),
          getD_range hrlt, hdiv_eq, hmod_eq]
    refine ⟨r1 * N2 + r2, hrlt, ?_, ?_, ?_⟩
    · rw [hrow, combineRow_getD _ _ hc0, ha0, hb0, Nat.mul_comm (p0 / v2) v2, Nat.div_add_mod]
    · rw [hrow, combineRow_getD _ _ hc1, ha1, hb1, Nat.mul_comm (p1 / v2) v2, Nat.div_add_mod]
    · rw [hrow, combineRow_getD _ _ hc2, ha2, hb2, Nat.mul_comm (p2 / v2) v2, Nat.div_add_mod]

def restrictRow (k' v : Nat) (ι : Nat → Nat) (row : List Nat) : List Nat :=
  (List.range k').map (fun c => row.getD (ι c) v)

/-- Theorem 3 (Universal Strength-3 Column Restriction). -/
theorem ca3_column_restriction_preserves
    {N k k' v : Nat} {rows : List (List Nat)} {ι : Nat → Nat}
    (hca : IsCA3 N k v rows)
    (hbound : ∀ c, c < k' → ι c < k)
    (hinj : ∀ a b, a < k' → b < k' → ι a = ι b → a = b) :
    IsCA3 N k' v (rows.map (restrictRow k' v ι)) := by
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
    rw [getD_map _ (List.range k') c 0 v (by simp [hc]), getD_range hc]
    exact (hwf r hr).2 (ι c) (hbound c hc)
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov (ι c0) (ι c1) (ι c2) (hbound c0 hc0) (hbound c1 hc1) (hbound c2 hc2)
        (fun h => h01 (hinj _ _ hc0 hc1 h)) (fun h => h02 (hinj _ _ hc0 hc2 h))
        (fun h => h12 (hinj _ _ hc1 hc2 h)) p0 p1 p2 hp0 hp1 hp2
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (restrictRow k' v ι)).getD r [] = restrictRow k' v ι (rows.getD r []) :=
      getD_map (restrictRow k' v ι) rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c0 0 v (by simp [hc0]), getD_range hc0]; exact he0
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c1 0 v (by simp [hc1]), getD_range hc1]; exact he1
    · rw [hrow]; unfold restrictRow; rw [getD_map _ (List.range k') c2 0 v (by simp [hc2]), getD_range hc2]; exact he2

theorem exists_third_col {k c0 c1 : Nat} (hk : 3 ≤ k) :
    ∃ c2, c2 < k ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
  by_cases h0 : c0 ≠ 0 ∧ c1 ≠ 0
  · exact ⟨0, by omega, h0.1, h0.2⟩
  · by_cases h1 : c0 ≠ 1 ∧ c1 ≠ 1
    · exact ⟨1, by omega, h1.1, h1.2⟩
    · exact ⟨2, by omega, by omega, by omega⟩

/-- Theorem 4 (Universal Strength-3 -> Strength-2 Reduction). -/
theorem ca3_implies_ca2
    {N k v : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N k v rows) (hk : 3 ≤ k) (hv : 1 ≤ v) :
    IsCA2 N k v rows := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨hlen, hwf, ?_⟩
  intro c0 c1 hc0 hc1 h01 p0 p1 hp0 hp1
  obtain ⟨c2, hc2, h02, h12⟩ := exists_third_col (c0 := c0) (c1 := c1) hk
  obtain ⟨r, hr, he0, he1, _⟩ :=
    hcov c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 0 hp0 hp1 (by omega)
  exact ⟨r, hr, he0, he1⟩

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

theorem neg_ctrl_no_third_col_k2 :
    ¬ (∃ c2, c2 < 2 ∧ 0 ≠ c2 ∧ 1 ≠ c2) := by
  intro ⟨c2, hc2, h0, h1⟩; omega

theorem neg_ctrl_empty_not_ca2 : ¬ IsCA2 0 3 4 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 (by omega) (by omega) (by omega) 0 0 (by omega) (by omega)
  omega

theorem neg_ctrl_one_row_not_ca2 : ¬ IsCA2 1 3 4 [[0, 0, 0]] := by
  intro hca
  obtain ⟨r, hr, he0, _⟩ := hca.2.2 0 1 (by omega) (by omega) (by omega) 1 0 (by omega) (by omega)
  have hr0 : r = 0 := by omega
  subst hr0; simp at he0

theorem neg_ctrl_bad_alphabet_v4 : ¬ IsCA3 1 3 4 [[4, 0, 0]] := by
  intro hca
  have hlt := (hca.2.1 0 (by omega)).2 0 (by omega)
  simp at hlt

#print axioms ca3_symbol_surjection_preserves
#print axioms ca3_cartesian_product
#print axioms ca3_column_restriction_preserves
#print axioms ca3_implies_ca2
#print axioms neg_ctrl_no_third_col_k2
#print axioms neg_ctrl_empty_not_ca2
#print axioms neg_ctrl_one_row_not_ca2
#print axioms neg_ctrl_bad_alphabet_v4

end CoveringArrayStrength3QuaternaryW12
