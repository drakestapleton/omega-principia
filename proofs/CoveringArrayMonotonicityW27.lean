/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayMonotonicityW27.lean
Wave 27 — Universal Zero-Mathlib Covering Array Monotonicity, Column-Subset
Projection, Full S_v Symbol-Relabeling Group Action, and Complementary
Decimal (v = 10 = 2 * 5) Quotient/Remainder Factorizations.
Zero Mathlib, 0 sorry, 0 native_decide, standard/zero axioms only.
-/

namespace CoveringArrayMonotonicityW27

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

private theorem getD_take_eq (l : List Nat) (k' i v : Nat) (hi : i < k') (hl : k' ≤ l.length) :
    (l.take k').getD i v = l.getD i v := by
  induction l generalizing k' i with
  | nil =>
    simp only [List.length_nil] at hl
    omega
  | cons h t ih =>
    cases k' with
    | zero => cases hi
    | succ m =>
      cases i with
      | zero => simp [List.getD]
      | succ j =>
        simp only [List.take_succ_cons, List.getD_cons_succ]
        simp only [List.length_cons] at hl
        exact ih m j (Nat.lt_of_succ_lt_succ hi) (Nat.le_of_succ_le_succ hl)

/--
**Theorem 1 (Universal Column-Prefix Monotonicity, `CAN(3, k', v) <= CAN(3, k, v)`)**:
For every `N, k, k', v` with `k' <= k`, truncating every row of a `CA(N; 3, k, v)`
to its first `k'` columns yields a valid `CA(N; 3, k', v)`.
-/
theorem ca3_prefix_columns
    (N k k' v : Nat) (rows : List (List Nat))
    (hk' : k' ≤ k)
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V N k' v (rows.map (fun row => row.take k')) := by
  refine ⟨by rw [List.length_map, hca.1], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    rw [getD_map_eq (fun row => row.take k') rows [] [] r hr']
    have hrow := hca.2.1 r hr
    refine ⟨by rw [List.length_take, hrow.1, Nat.min_eq_left hk'], ?_⟩
    intro c hc
    rw [getD_take_eq (rows.getD r []) k' c v hc (by omega)]
    exact hrow.2 c (by omega)
  · intro c0 c1 c2 h01 h12 h2k' p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ :=
      hca.2.2 c0 c1 c2 h01 h12 (by omega) p0 p1 p2 hp0 hp1 hp2
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    have hrowlen : (rows.getD r []).length = k := (hca.2.1 r hr).1
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [getD_map_eq _ rows [] [] r hr', getD_take_eq _ k' c0 v (by omega) (by omega)]; exact h0
    · rw [getD_map_eq _ rows [] [] r hr', getD_take_eq _ k' c1 v (by omega) (by omega)]; exact h1
    · rw [getD_map_eq _ rows [] [] r hr', getD_take_eq _ k' c2 v (by omega) (by omega)]; exact h2

/--
**Theorem 2 (Universal `S_v` Symbol-Relabeling Group Action)**:
For every `N, k, v` and any bijection `π` on `{0, ..., v - 1}` (witnessed by `π_inv`),
applying `π` entrywise to any `CA(N; 3, k, v)` preserves `IsCoveringArray3V N k v`.
-/
theorem ca3_symbol_permutation_invariance
    (N k v : Nat) (rows : List (List Nat))
    (π π_inv : Nat → Nat)
    (hπ_lt : ∀ x, x < v → π x < v)
    (hinv_lt : ∀ y, y < v → π_inv y < v)
    (hright : ∀ y, y < v → π (π_inv y) = y)
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V N k v (rows.map (fun row => row.map π)) := by
  refine ⟨by rw [List.length_map, hca.1], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    rw [getD_map_eq (fun row => row.map π) rows [] [] r hr']
    have hrow := hca.2.1 r hr
    refine ⟨by rw [List.length_map, hrow.1], ?_⟩
    intro c hc
    have hc' : c < (rows.getD r []).length := by rw [hrow.1]; exact hc
    rw [getD_map_eq π (rows.getD r []) v v c hc']
    exact hπ_lt _ (hrow.2 c hc)
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ :=
      hca.2.2 c0 c1 c2 h01 h12 h2k
        (π_inv p0) (π_inv p1) (π_inv p2)
        (hinv_lt p0 hp0) (hinv_lt p1 hp1) (hinv_lt p2 hp2)
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    have hrowlen : (rows.getD r []).length = k := (hca.2.1 r hr).1
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [getD_map_eq _ rows [] [] r hr', getD_map_eq π _ v v c0 (by omega), h0, hright p0 hp0]
    · rw [getD_map_eq _ rows [] [] r hr', getD_map_eq π _ v v c1 (by omega), h1, hright p1 hp1]
    · rw [getD_map_eq _ rows [] [] r hr', getD_map_eq π _ v v c2 (by omega), h2, hright p2 hp2]

/--
**Theorem 3 (Universal Surjective Alphabet Projection)**:
Any surjection `f : {0..v-1} -> {0..w-1}` projects every `CA(N; 3, k, v)` to `CA(N; 3, k, w)`.
-/
theorem ca3_surjective_projection
    (N k v w : Nat) (rows : List (List Nat))
    (f : Nat → Nat)
    (hf_lt : ∀ x, x < v → f x < w)
    (hf_surj : ∀ y, y < w → ∃ x, x < v ∧ f x = y)
    (hca : IsCoveringArray3V N k v rows) :
    IsCoveringArray3V N k w (rows.map (fun row => row.map f)) := by
  refine ⟨by rw [List.length_map, hca.1], ?_, ?_⟩
  · intro r hr
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    rw [getD_map_eq (fun row => row.map f) rows [] [] r hr']
    have hrow := hca.2.1 r hr
    refine ⟨by rw [List.length_map, hrow.1], ?_⟩
    intro c hc
    have hc' : c < (rows.getD r []).length := by rw [hrow.1]; exact hc
    rw [getD_map_eq f (rows.getD r []) v w c hc']
    exact hf_lt _ (hrow.2 c hc)
  · intro c0 c1 c2 h01 h12 h2k p0 p1 p2 hp0 hp1 hp2
    obtain ⟨q0, hq0, hfq0⟩ := hf_surj p0 hp0
    obtain ⟨q1, hq1, hfq1⟩ := hf_surj p1 hp1
    obtain ⟨q2, hq2, hfq2⟩ := hf_surj p2 hp2
    obtain ⟨r, hr, h0, h1, h2⟩ := hca.2.2 c0 c1 c2 h01 h12 h2k q0 q1 q2 hq0 hq1 hq2
    have hr' : r < rows.length := by rw [hca.1]; exact hr
    have hrowlen : (rows.getD r []).length = k := (hca.2.1 r hr).1
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [getD_map_eq _ rows [] [] r hr', getD_map_eq f _ v w c0 (by omega), h0, hfq0]
    · rw [getD_map_eq _ rows [] [] r hr', getD_map_eq f _ v w c1 (by omega), h1, hfq1]
    · rw [getD_map_eq _ rows [] [] r hr', getD_map_eq f _ v w c2 (by omega), h2, hfq2]

/-- **Corollary 4a (Decimal `v = 10 -> 2` Parity Projection `x % 2`)**. -/
theorem ca3_dec_mod2 (N k : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N k 10 rows) :
    IsCoveringArray3V N k 2 (rows.map (fun row => row.map (fun x => x % 2))) :=
  ca3_surjective_projection N k 10 2 rows (fun x => x % 2)
    (fun _ _ => Nat.mod_lt _ (by decide))
    (fun y hy => ⟨y, by omega, Nat.mod_eq_of_lt hy⟩) hca

/-- **Corollary 4b (Decimal `v = 10 -> 2` Half-Range Projection `x / 5`)**. -/
theorem ca3_dec_div5 (N k : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N k 10 rows) :
    IsCoveringArray3V N k 2 (rows.map (fun row => row.map (fun x => x / 5))) :=
  ca3_surjective_projection N k 10 2 rows (fun x => x / 5)
    (fun x hx => by omega)
    (fun y hy => ⟨5 * y, by omega, by omega⟩) hca

/-- **Corollary 4c (Decimal `v = 10 -> 5` Residue Projection `x % 5`)**. -/
theorem ca3_dec_mod5 (N k : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N k 10 rows) :
    IsCoveringArray3V N k 5 (rows.map (fun row => row.map (fun x => x % 5))) :=
  ca3_surjective_projection N k 10 5 rows (fun x => x % 5)
    (fun _ _ => Nat.mod_lt _ (by decide))
    (fun y hy => ⟨y, by omega, Nat.mod_eq_of_lt hy⟩) hca

/-- **Corollary 4d (Decimal `v = 10 -> 5` Quotient Projection `x / 2`)**. -/
theorem ca3_dec_div2 (N k : Nat) (rows : List (List Nat))
    (hca : IsCoveringArray3V N k 10 rows) :
    IsCoveringArray3V N k 5 (rows.map (fun row => row.map (fun x => x / 2))) :=
  ca3_surjective_projection N k 10 5 rows (fun x => x / 2)
    (fun x hx => by omega)
    (fun y hy => ⟨2 * y, by omega, by omega⟩) hca

/-! ### Four Adversarial Negative Controls (Zero Axioms) -/

theorem neg_ctrl_non_bijective_fails_s10 :
    ¬ (∀ y, y < 10 → ∃ x, x < 10 ∧ (x % 5) = y) := by
  intro h
  obtain ⟨x, _, hx⟩ := h 5 (by decide)
  omega

theorem neg_ctrl_prefix_exceeds_k_rejected :
    ¬ IsCoveringArray3V 1 26 10 [(List.replicate 25 0)] := by
  intro hca
  have h := (hca.2.1 0 (by decide)).1
  simp [List.getD] at h

theorem neg_ctrl_empty_dec_array_fails :
    ¬ IsCoveringArray3V 0 25 10 [] := by
  intro hca
  obtain ⟨r, hr, _⟩ := hca.2.2 0 1 2 (by decide) (by decide) (by decide) 0 0 0 (by decide) (by decide) (by decide)
  cases hr

theorem neg_ctrl_const_map_not_surjective_mod5 :
    ¬ (∀ y, y < 5 → ∃ x, x < 10 ∧ (fun _ => 0) x = y) := by
  intro h
  obtain ⟨_, _, hx⟩ := h 1 (by decide)
  cases hx

#print axioms ca3_prefix_columns
#print axioms ca3_symbol_permutation_invariance
#print axioms ca3_surjective_projection
#print axioms ca3_dec_mod2
#print axioms ca3_dec_div5
#print axioms ca3_dec_mod5
#print axioms ca3_dec_div2
#print axioms neg_ctrl_non_bijective_fails_s10
#print axioms neg_ctrl_prefix_exceeds_k_rejected
#print axioms neg_ctrl_empty_dec_array_fails
#print axioms neg_ctrl_const_map_not_surjective_mod5

end CoveringArrayMonotonicityW27
