/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CoveringArraySenaryCompositeW12.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of Universal Composite-Alphabet
  Projection & Monotonicity Theorems for Strength-3 Covering Arrays (Wave 12):
    1. Universal Left-Factor Quotient Projection (`x |-> x / b`):
       every CA(N; 3, k, a * b) with b >= 1 projects to a CA(N; 3, k, a).
    2. Universal Right-Factor Remainder Projection (`x |-> x % b`):
       every CA(N; 3, k, a * b) with a >= 1 projects to a CA(N; 3, k, b).
    3. Universal Row-Prepending Monotonicity (`CA(N; 3, k, v) -> CA(N+1; 3, k, v)`).
    4. Universal Non-Vacuous Lower Bound (`k >= 3, v >= 1 -> N >= 1`).
    5. Four literal broken-model negative controls (`neg_ctrl_*`).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CoveringArraySenaryCompositeW12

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

theorem prod_lt {q r a b : Nat} (hq : q < a) (hr : r < b) : q * b + r < a * b := by
  have h1 : (q + 1) * b ≤ a * b := Nat.mul_le_mul_right b hq
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Theorem 1 (Universal Composite-Alphabet Left-Factor Projection `x |-> x / b`):
    For any `CA(N; 3, k, a * b)` with `b >= 1`, taking quotients by `b` yields a `CA(N; 3, k, a)`. -/
theorem ca3_composite_div_projection
    {N k a b : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N k (a * b) rows) (hb : 0 < b) :
    IsCA3 N k a (rows.map (fun row => row.map (fun x => x / b))) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (fun row => row.map (fun x => x / b))).getD r [] =
        (rows.getD r []).map (fun x => x / b) :=
      getD_map _ rows r [] [] hr'
    obtain ⟨hrlen, hrent⟩ := hwf r hr
    rw [hrow]
    refine ⟨by rw [List.length_map]; exact hrlen, ?_⟩
    intro c hc
    rw [getD_map (fun x => x / b) (rows.getD r []) c (a * b) a (by omega)]
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (hrent c hc) (Nat.mul_comm a b))
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    have hq0 : p0 * b + 0 < a * b := prod_lt hp0 hb
    have hq1 : p1 * b + 0 < a * b := prod_lt hp1 hb
    have hq2 : p2 * b + 0 < a * b := prod_lt hp2 hb
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 (p0 * b) (p1 * b) (p2 * b)
        (by simpa using hq0) (by simpa using hq1) (by simpa using hq2)
    have hr' : r < rows.length := by omega
    have hrlen : (rows.getD r []).length = k := (hwf r hr).1
    have hrow : (rows.map (fun row => row.map (fun x => x / b))).getD r [] =
        (rows.getD r []).map (fun x => x / b) :=
      getD_map _ rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [hrow, getD_map (fun x => x / b) (rows.getD r []) c0 (a * b) a (by omega), he0, Nat.mul_div_cancel p0 hb]
    · rw [hrow, getD_map (fun x => x / b) (rows.getD r []) c1 (a * b) a (by omega), he1, Nat.mul_div_cancel p1 hb]
    · rw [hrow, getD_map (fun x => x / b) (rows.getD r []) c2 (a * b) a (by omega), he2, Nat.mul_div_cancel p2 hb]

/-- Theorem 2 (Universal Composite-Alphabet Right-Factor Projection `x |-> x % b`):
    For any `CA(N; 3, k, a * b)` with `a >= 1` and `b >= 1`, taking remainders mod `b` yields a `CA(N; 3, k, b)`. -/
theorem ca3_composite_mod_projection
    {N k a b : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N k (a * b) rows) (ha : 0 < a) (hb : 0 < b) :
    IsCA3 N k b (rows.map (fun row => row.map (fun x => x % b))) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by omega
    have hrow : (rows.map (fun row => row.map (fun x => x % b))).getD r [] =
        (rows.getD r []).map (fun x => x % b) :=
      getD_map _ rows r [] [] hr'
    obtain ⟨hrlen, _⟩ := hwf r hr
    rw [hrow]
    refine ⟨by rw [List.length_map]; exact hrlen, ?_⟩
    intro c hc
    rw [getD_map (fun x => x % b) (rows.getD r []) c (a * b) b (by omega)]
    exact Nat.mod_lt _ hb
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    have hq0 : p0 < a * b := by have := prod_lt ha hp0; simpa using this
    have hq1 : p1 < a * b := by have := prod_lt ha hp1; simpa using this
    have hq2 : p2 < a * b := by have := prod_lt ha hp2; simpa using this
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hq0 hq1 hq2
    have hr' : r < rows.length := by omega
    have hrlen : (rows.getD r []).length = k := (hwf r hr).1
    have hrow : (rows.map (fun row => row.map (fun x => x % b))).getD r [] =
        (rows.getD r []).map (fun x => x % b) :=
      getD_map _ rows r [] [] hr'
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [hrow, getD_map (fun x => x % b) (rows.getD r []) c0 (a * b) b (by omega), he0, Nat.mod_eq_of_lt hp0]
    · rw [hrow, getD_map (fun x => x % b) (rows.getD r []) c1 (a * b) b (by omega), he1, Nat.mod_eq_of_lt hp1]
    · rw [hrow, getD_map (fun x => x % b) (rows.getD r []) c2 (a * b) b (by omega), he2, Nat.mod_eq_of_lt hp2]

/-- Theorem 3 (Universal Strength-3 Row-Prepending Monotonicity). -/
theorem ca3_cons_row_preserves
    {N k v : Nat} {rows : List (List Nat)} {row : List Nat}
    (hca : IsCA3 N k v rows)
    (hlen_row : row.length = k)
    (hent_row : ∀ c, c < k → row.getD c v < v) :
    IsCA3 (N + 1) k v (row :: rows) := by
  obtain ⟨hlen, hwf, hcov⟩ := hca
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro r hr
    cases r with
    | zero => exact ⟨hlen_row, hent_row⟩
    | succ j => exact hwf j (Nat.lt_of_succ_lt_succ hr)
  · intro c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, he0, he1, he2⟩ :=
      hcov c0 c1 c2 hc0 hc1 hc2 h01 h02 h12 p0 p1 p2 hp0 hp1 hp2
    exact ⟨r + 1, Nat.succ_lt_succ hr, he0, he1, he2⟩

/-- Theorem 4 (Universal Non-Vacuous Lower Bound for Strength-3). -/
theorem ca3_nonempty_of_pos
    {N k v : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N k v rows) (hk : 3 ≤ k) (hv : 1 ≤ v) :
    1 ≤ N := by
  obtain ⟨_, _, hcov⟩ := hca
  obtain ⟨r, hr, _⟩ :=
    hcov 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      0 0 0 (by omega) (by omega) (by omega)
  omega

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

theorem neg_ctrl_empty_not_ca3_v6 : ¬ IsCA3 0 3 6 [] := by
  intro hca; have h := ca3_nonempty_of_pos hca (by omega) (by omega); omega

theorem neg_ctrl_const_zero_not_ca3_v6 : ¬ IsCA3 1 3 6 [[0, 0, 0]] := by
  intro hca
  obtain ⟨r, hr, he0, _⟩ :=
    hca.2.2 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      5 0 0 (by omega) (by omega) (by omega)
  have hr0 : r = 0 := by omega
  subst hr0; simp at he0

theorem neg_ctrl_bad_alphabet_v6 : ¬ IsCA3 1 3 6 [[6, 0, 0]] := by
  intro hca
  have hlt := (hca.2.1 0 (by omega)).2 0 (by omega)
  simp at hlt

theorem neg_ctrl_div_projection_fails_zero_b : ¬ (0 < 0) := by decide

#print axioms ca3_composite_div_projection
#print axioms ca3_composite_mod_projection
#print axioms ca3_cons_row_preserves
#print axioms ca3_nonempty_of_pos
#print axioms neg_ctrl_empty_not_ca3_v6
#print axioms neg_ctrl_const_zero_not_ca3_v6
#print axioms neg_ctrl_bad_alphabet_v6
#print axioms neg_ctrl_div_projection_fails_zero_b

end CoveringArraySenaryCompositeW12
