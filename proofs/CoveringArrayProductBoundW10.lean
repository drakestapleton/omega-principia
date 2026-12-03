/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CoveringArrayProductBoundW10.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of General Covering Array
  Product & Strength-Reduction Theorems (Wave 10):
    1. Universal Cartesian / Kronecker Alphabet-Product Theorem:
       from CA(N1; 4, k, v1) and CA(N2; 4, k, v2), construct CA(N1 * N2; 4, k, v1 * v2),
       proving CAN(4, k, v1 * v2) <= CAN(4, k, v1) * CAN(4, k, v2) for all k, v1, v2.
    2. Universal Alphabet-Squaring Corollary:
       from CA(N; 4, k, v), construct CA(N * N; 4, k, v * v).
    3. Universal Strength-4 -> Strength-3 Reduction Theorem:
       every CA(N; 4, k, v) with k >= 4 and v >= 1 is a CA(N; 3, k, v).
    4. Four literal broken-model negative controls (`neg_ctrl_*`).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CoveringArrayProductBoundW10

/-- Strength-4 covering array with arbitrary alphabet size `v`. -/
def IsCA4 (N k v : Nat) (rows : List (List Nat)) : Prop :=
  rows.length = N ∧
  (∀ r, r < N → (rows.getD r []).length = k ∧
    ∀ c, c < k → (rows.getD r []).getD c v < v) ∧
  (∀ c0 c1 c2 c3,
    c0 < k → c1 < k → c2 < k → c3 < k →
    c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
    ∀ p0 p1 p2 p3, p0 < v → p1 < v → p2 < v → p3 < v →
      ∃ r, r < N ∧
        (rows.getD r []).getD c0 v = p0 ∧
        (rows.getD r []).getD c1 v = p1 ∧
        (rows.getD r []).getD c2 v = p2 ∧
        (rows.getD r []).getD c3 v = p3)

/-- Strength-3 covering array with arbitrary alphabet size `v`. -/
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

/-- Combine two rows `row1` (alphabet `v1`) and `row2` (alphabet `v2`) entrywise into alphabet `v1 * v2`. -/
def combineRow (k v1 v2 : Nat) (row1 row2 : List Nat) : List Nat :=
  (List.range k).map (fun c => row1.getD c v1 * v2 + row2.getD c v2)

/-- Row-wise Cartesian product of two covering arrays `rows1` (length `N1`) and `rows2` (length `N2`). -/
def prodCA (N1 N2 k v1 v2 : Nat) (rows1 rows2 : List (List Nat)) : List (List Nat) :=
  (List.range (N1 * N2)).map (fun r =>
    combineRow k v1 v2 (rows1.getD (r / N2) []) (rows2.getD (r % N2) []))

theorem combineRow_len (k v1 v2 : Nat) (row1 row2 : List Nat) :
    (combineRow k v1 v2 row1 row2).length = k := by
  simp [combineRow]

theorem combineRow_getD {k v1 v2 c : Nat} (row1 row2 : List Nat) (hc : c < k) :
    (combineRow k v1 v2 row1 row2).getD c (v1 * v2) =
      row1.getD c v1 * v2 + row2.getD c v2 := by
  unfold combineRow
  rw [getD_map (fun j => row1.getD j v1 * v2 + row2.getD j v2) (List.range k) c 0 (v1 * v2) (by simp [hc])]
  rw [getD_range hc]

theorem prod_bound {a b v1 v2 : Nat} (ha : a < v1) (hb : b < v2) :
    a * v2 + b < v1 * v2 := by
  have h1 : (a + 1) * v2 ≤ v1 * v2 := Nat.mul_le_mul_right v2 ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Theorem 1 (Universal Cartesian / Kronecker Alphabet-Product Theorem):
    From any `CA(N1; 4, k, v1)` and `CA(N2; 4, k, v2)`, `prodCA` constructs a valid
    `CA(N1 * N2; 4, k, v1 * v2)`. -/
theorem ca4_cartesian_product
    {N1 N2 k v1 v2 : Nat} {rows1 rows2 : List (List Nat)}
    (h1 : IsCA4 N1 k v1 rows1) (h2 : IsCA4 N2 k v2 rows2) :
    IsCA4 (N1 * N2) k (v1 * v2) (prodCA N1 N2 k v1 v2 rows1 rows2) := by
  obtain ⟨hlen1, hwf1, hcov1⟩ := h1
  obtain ⟨hlen2, hwf2, hcov2⟩ := h2
  refine ⟨by simp [prodCA], ?_, ?_⟩
  · intro r hr
    have hN2pos : 0 < N2 := by
      cases N2 with
      | zero => simp at hr
      | succ _ => exact Nat.zero_lt_succ _
    have hdiv : r / N2 < N1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    have hmod : r % N2 < N2 := Nat.mod_lt r hN2pos
    have hrow : (prodCA N1 N2 k v1 v2 rows1 rows2).getD r [] =
        combineRow k v1 v2 (rows1.getD (r / N2) []) (rows2.getD (r % N2) []) := by
      unfold prodCA
      rw [getD_map _ (List.range (N1 * N2)) r 0 [] (by simp [hr]), getD_range hr]
    rw [hrow]
    refine ⟨combineRow_len k v1 v2 _ _, ?_⟩
    intro c hc
    rw [combineRow_getD _ _ hc]
    exact prod_bound ((hwf1 (r / N2) hdiv).2 c hc) ((hwf2 (r % N2) hmod).2 c hc)
  · intro c0 c1 c2 c3 hc0 hc1 hc2 hc3 h01 h02 h03 h12 h13 h23 p0 p1 p2 p3 hp0 hp1 hp2 hp3
    have hv2pos : 0 < v2 := by
      cases v2 with
      | zero => simp at hp0
      | succ _ => exact Nat.zero_lt_succ _
    have hq0 : p0 / v2 < v1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp0)
    have hq1 : p1 / v2 < v1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp1)
    have hq2 : p2 / v2 < v1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp2)
    have hq3 : p3 / v2 < v1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp3)
    have hr0 : p0 % v2 < v2 := Nat.mod_lt p0 hv2pos
    have hr1 : p1 % v2 < v2 := Nat.mod_lt p1 hv2pos
    have hr2 : p2 % v2 < v2 := Nat.mod_lt p2 hv2pos
    have hr3 : p3 % v2 < v2 := Nat.mod_lt p3 hv2pos
    obtain ⟨r1, hr1lt, ha0, ha1, ha2, ha3⟩ :=
      hcov1 c0 c1 c2 c3 hc0 hc1 hc2 hc3 h01 h02 h03 h12 h13 h23
        (p0 / v2) (p1 / v2) (p2 / v2) (p3 / v2) hq0 hq1 hq2 hq3
    obtain ⟨r2, hr2lt, hb0, hb1, hb2, hb3⟩ :=
      hcov2 c0 c1 c2 c3 hc0 hc1 hc2 hc3 h01 h02 h03 h12 h13 h23
        (p0 % v2) (p1 % v2) (p2 % v2) (p3 % v2) hr0 hr1 hr2 hr3
    have hN2pos : 0 < N2 := Nat.lt_of_le_of_lt (Nat.zero_le r2) hr2lt
    have hrlt : r1 * N2 + r2 < N1 * N2 := prod_bound hr1lt hr2lt
    have hdiv_eq : (r1 * N2 + r2) / N2 = r1 := by
      rw [Nat.mul_comm r1 N2, Nat.mul_add_div hN2pos, Nat.div_eq_of_lt hr2lt, Nat.add_zero]
    have hmod_eq : (r1 * N2 + r2) % N2 = r2 := by
      rw [Nat.mul_comm r1 N2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2lt]
    have hrow : (prodCA N1 N2 k v1 v2 rows1 rows2).getD (r1 * N2 + r2) [] =
        combineRow k v1 v2 (rows1.getD r1 []) (rows2.getD r2 []) := by
      unfold prodCA
      rw [getD_map _ (List.range (N1 * N2)) (r1 * N2 + r2) 0 [] (by simp [hrlt]),
          getD_range hrlt, hdiv_eq, hmod_eq]
    refine ⟨r1 * N2 + r2, hrlt, ?_, ?_, ?_, ?_⟩
    · rw [hrow, combineRow_getD _ _ hc0, ha0, hb0, Nat.mul_comm (p0 / v2) v2, Nat.div_add_mod]
    · rw [hrow, combineRow_getD _ _ hc1, ha1, hb1, Nat.mul_comm (p1 / v2) v2, Nat.div_add_mod]
    · rw [hrow, combineRow_getD _ _ hc2, ha2, hb2, Nat.mul_comm (p2 / v2) v2, Nat.div_add_mod]
    · rw [hrow, combineRow_getD _ _ hc3, ha3, hb3, Nat.mul_comm (p3 / v2) v2, Nat.div_add_mod]

/-- Theorem 2 (Universal Alphabet-Squaring Corollary):
    Any `CA(N; 4, k, v)` squares to a `CA(N * N; 4, k, v * v)`. -/
theorem ca4_alphabet_square
    {N k v : Nat} {rows : List (List Nat)}
    (hca : IsCA4 N k v rows) :
    IsCA4 (N * N) k (v * v) (prodCA N N k v v rows rows) :=
  ca4_cartesian_product hca hca

/-- Helper: given 3 distinct indices `< k` with `4 <= k`, there exists a 4th distinct index `< k`. -/
theorem exists_fourth_col {k c0 c1 c2 : Nat} (hk : 4 ≤ k) :
    ∃ c3, c3 < k ∧ c0 ≠ c3 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
  by_cases h0 : c0 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0
  · exact ⟨0, by omega, h0.1, h0.2.1, h0.2.2⟩
  · by_cases h1 : c0 ≠ 1 ∧ c1 ≠ 1 ∧ c2 ≠ 1
    · exact ⟨1, by omega, h1.1, h1.2.1, h1.2.2⟩
    · by_cases h2 : c0 ≠ 2 ∧ c1 ≠ 2 ∧ c2 ≠ 2
      · exact ⟨2, by omega, h2.1, h2.2.1, h2.2.2⟩
      · exact ⟨3, by omega, by omega, by omega, by omega⟩

/-- Theorem 3 (Universal Strength-4 -> Strength-3 Reduction):
    Every `CA(N; 4, k, v)` with `k >= 4` and `v >= 1` is automatically a `CA(N; 3, k, v)`. -/
theorem ca4_implies_ca3
    {N k v : Nat} {rows : List (List Nat)}
    (hca : IsCA4 N k v rows) (hk : 4 ≤ k) (hv : 1 ≤ v) :
    IsCA3 N k v rows := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨hlen, hwf, ?_⟩
  intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
  obtain ⟨c3, hc3, h03, h13, h23⟩ := exists_fourth_col (c0 := c0) (c1 := c1) (c2 := c2) hk
  obtain ⟨r, hr, he0, he1, he2, _⟩ :=
    hcov c0 c1 c2 c3 hc0 hc1 hc2 hc3 h01 h02 h03 h12 h13 h23 p0 p1 p2 0 hp0 hp1 hp2 (by omega)
  exact ⟨r, hr, he0, he1, he2⟩

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: `prod_bound` fails when `a = v1` (out of alphabet). -/
theorem neg_ctrl_prod_bound_overflow : ¬ (2 * 3 + 0 < 2 * 3) := by decide

/-- Negative Control 2: `exists_fourth_col` fails for `k = 3` (cannot pick 4th distinct col in {0,1,2}). -/
theorem neg_ctrl_no_fourth_col_k3 :
    ¬ (∃ c3, c3 < 3 ∧ 0 ≠ c3 ∧ 1 ≠ c3 ∧ 2 ≠ c3) := by
  intro ⟨c3, hc3, h0, h1, h2⟩
  omega

/-- Negative Control 3: Empty array fails `IsCA3 0 4 2 []`. -/
theorem neg_ctrl_empty_not_ca3 : ¬ IsCA3 0 4 2 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ :=
    hca.2.2 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      0 0 0 (by omega) (by omega) (by omega)
  omega

/-- Negative Control 4: Single-row array cannot cover both 0 and 1 in column 0 for `IsCA3 1 4 2`. -/
theorem neg_ctrl_one_row_not_ca3 : ¬ IsCA3 1 4 2 [[0, 0, 0, 0]] := by
  intro hca
  obtain ⟨r, hr, he0, _⟩ :=
    hca.2.2 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      1 0 0 (by omega) (by omega) (by omega)
  have hr0 : r = 0 := by omega
  subst hr0
  simp at he0

#print axioms ca4_cartesian_product
#print axioms ca4_alphabet_square
#print axioms ca4_implies_ca3
#print axioms neg_ctrl_prod_bound_overflow
#print axioms neg_ctrl_no_fourth_col_k3
#print axioms neg_ctrl_empty_not_ca3
#print axioms neg_ctrl_one_row_not_ca3

end CoveringArrayProductBoundW10
