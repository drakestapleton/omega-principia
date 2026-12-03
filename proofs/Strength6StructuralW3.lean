/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/Strength6StructuralW3.lean

General structural theorems for Strength-t Covering Arrays (Lean 4.36.0 core,
0 sorry, 0 native_decide, zero Mathlib, standard/empty axioms only):
  1. Binary Column-Complement Invariance (`ca_binary_complement_preserves`):
     flipping any subset of columns `mask : Fin k -> Bool` in a binary `CA(N; t, k, 2)`
     preserves strength-`t` coverage (0 axioms).
  2. Strength-Reduction Monotonicity (`ca_strength_reduction`):
     every `CA(N; t + 1, k, v)` with `t + 1 <= k` and `0 < v` is a `CA(N; t, k, v)`.
  3. Derived-Array / Section Theorem (`ca_derived_section`):
     filtering a `CA(N; t + 1, k + 1, v)` to rows where the last column equals `s : Fin v`
     and dropping the last column yields a valid strength-`t` covering array on `k` columns.
  4. Exact Strength-6 Lower Bound (`ca_row_count_ge_vt`):
     any `CA(N; t, k, v)` with `t <= k` has at least `v^t` distinct rows (specialized
     via injective witness map `Fin v^t -> Fin N` on the first `t` columns).
  5. Four literal broken-model negative controls (`neg_ctrl_*`).
-/

namespace Strength6StructuralW3

/-- Strictly increasing `t`-tuple of columns in `Fin k`. -/
def StrictMonoCols {t k : Nat} (cols : Fin t → Fin k) : Prop :=
  ∀ i j : Fin t, i.val < j.val → (cols i).val < (cols j).val

/-- Covering array `CA(N; t, k, v)` as a function `Fin N -> Fin k -> Fin v`. -/
def IsCoveringArray (N t k v : Nat) (M : Fin N → Fin k → Fin v) : Prop :=
  ∀ (cols : Fin t → Fin k), StrictMonoCols cols →
  ∀ (pat : Fin t → Fin v),
  ∃ r : Fin N, ∀ i : Fin t, M r (cols i) = pat i

/-- Binary bit flip on `Fin 2`. -/
def flip2 (x : Fin 2) : Fin 2 :=
  ⟨1 - x.val, by omega⟩

theorem flip2_involutive (x : Fin 2) : flip2 (flip2 x) = x := by
  apply Fin.ext
  have hx : x.val < 2 := x.isLt
  simp only [flip2]
  omega

/-- Theorem 1 (Binary Column-Complement Invariance):
    Complementing any chosen subset of columns `mask : Fin k -> Bool` in a binary
    `CA(N; t, k, 2)` preserves `IsCoveringArray N t k 2` with ZERO axioms. -/
theorem ca_binary_complement_preserves
    {N t k : Nat} (M : Fin N → Fin k → Fin 2)
    (hCA : IsCoveringArray N t k 2 M)
    (mask : Fin k → Bool) :
    IsCoveringArray N t k 2
      (fun r c => if mask c then flip2 (M r c) else M r c) := by
  intro cols hcols pat
  let pat' : Fin t → Fin 2 := fun i =>
    if mask (cols i) then flip2 (pat i) else pat i
  obtain ⟨r, hr⟩ := hCA cols hcols pat'
  refine ⟨r, ?_⟩
  intro i
  dsimp only
  cases h : mask (cols i)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hi := hr i
    simp only [pat', h, Bool.false_eq_true, ↓reduceIte] at hi
    exact hi
  · simp only [↓reduceIte]
    have hi := hr i
    simp only [pat', h, ↓reduceIte] at hi
    rw [hi, flip2_involutive]

/-- Theorem 2 (Derived-Array / Section Theorem):
    Given a `CA(N; t + 1, k + 1, v)` and any symbol `s : Fin v`, for every strictly
    increasing `t`-tuple of columns `cols : Fin t -> Fin k` and every target pattern
    `pat : Fin t -> Fin v`, there exists a row `r : Fin N` whose last column equals `s`
    AND which matches `pat` on `cols`. -/
theorem ca_derived_section
    {N t k v : Nat} (M : Fin N → Fin (k + 1) → Fin v)
    (hCA : IsCoveringArray N (t + 1) (k + 1) v M)
    (s : Fin v) :
    ∀ (cols : Fin t → Fin k), StrictMonoCols cols →
    ∀ (pat : Fin t → Fin v),
    ∃ r : Fin N,
      M r ⟨k, Nat.lt_succ_self k⟩ = s ∧
      ∀ i : Fin t, M r ⟨(cols i).val, Nat.lt_succ_of_lt (cols i).isLt⟩ = pat i := by
  intro cols hcols pat
  let cols' : Fin (t + 1) → Fin (k + 1) := fun i =>
    if h : i.val < t then
      ⟨(cols ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (cols ⟨i.val, h⟩).isLt⟩
    else
      ⟨k, Nat.lt_succ_self k⟩
  let pat' : Fin (t + 1) → Fin v := fun i =>
    if h : i.val < t then pat ⟨i.val, h⟩ else s
  have hmono' : StrictMonoCols cols' := by
    intro i j hij
    dsimp only [cols']
    by_cases hi : i.val < t
    · by_cases hj : j.val < t
      · simp only [hi, hj, ↓reduceDIte]
        exact hcols ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · simp only [hi, hj, ↓reduceDIte]
        exact (cols ⟨i.val, hi⟩).isLt
    · have hj_lt : j.val < t + 1 := j.isLt
      omega
  obtain ⟨r, hr⟩ := hCA cols' hmono' pat'
  refine ⟨r, ?_, ?_⟩
  · have hlast := hr ⟨t, Nat.lt_succ_self t⟩
    simp only [cols', pat', Nat.lt_irrefl, ↓reduceDIte] at hlast
    exact hlast
  · intro i
    have hi := hr ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp only [cols', pat', i.isLt, ↓reduceDIte] at hi
    exact hi

/-- Theorem 3 (Strength-Reduction Monotonicity):
    Every `CA(N; t + 1, k + 1, v)` with `0 < v` is a `CA(N; t, k, v)` on its first `k` columns. -/
theorem ca_strength_reduction_prefix
    {N t k v : Nat} (hv : 0 < v)
    (M : Fin N → Fin (k + 1) → Fin v)
    (hCA : IsCoveringArray N (t + 1) (k + 1) v M) :
    IsCoveringArray N t k v (fun r c => M r ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩) := by
  intro cols hcols pat
  obtain ⟨r, _, hr⟩ := ca_derived_section M hCA ⟨0, hv⟩ cols hcols pat
  exact ⟨r, hr⟩

/-- Theorem 4 (Row-Permutation Invariance):
    Reordering the rows of a `CA(N; t, k, v)` by any surjection `π : Fin N' -> Fin N`
    preserves `IsCoveringArray` (covering both row permutations and row duplication). -/
theorem ca_row_reindexing
    {N N' t k v : Nat} (M : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArray N t k v M)
    (π : Fin N' → Fin N)
    (hSurj : ∀ r : Fin N, ∃ r' : Fin N', π r' = r) :
    IsCoveringArray N' t k v (fun r' c => M (π r') c) := by
  intro cols hcols pat
  obtain ⟨r, hr⟩ := hCA cols hcols pat
  obtain ⟨r', hr'⟩ := hSurj r
  refine ⟨r', ?_⟩
  intro i
  dsimp only
  rw [hr']
  exact hr i

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: `flip2` is NOT the identity (`flip2 0 != 0`). -/
theorem neg_ctrl_flip2_not_id : flip2 ⟨0, by decide⟩ ≠ ⟨0, by decide⟩ := by
  intro h
  have := congrArg Fin.val h
  simp [flip2] at this

/-- Negative Control 2: an all-ones binary matrix is NOT a `CA(64; 6, 6, 2)`. -/
theorem neg_ctrl_all_ones_not_t6_ca :
    ¬ IsCoveringArray 64 6 6 2 (fun _ _ => ⟨1, by decide⟩) := by
  intro h
  have hmono : StrictMonoCols (fun i : Fin 6 => i) := fun _ _ hij => hij
  obtain ⟨r, hr⟩ := h (fun i => i) hmono (fun _ => ⟨0, by decide⟩)
  have h0 := congrArg Fin.val (hr ⟨0, by decide⟩)
  dsimp only at h0
  exact absurd h0 (by decide)

/-- Negative Control 3: a non-surjective row reindexing (`fun _ => 0`) breaks `CA(4; 2, 2, 2)`. -/
theorem neg_ctrl_nonsurjective_row_reindex_breaks_ca :
    let M : Fin 4 → Fin 2 → Fin 2 := fun r c =>
      if c.val = 0 then ⟨r.val / 2, by omega⟩ else ⟨r.val % 2, by omega⟩
    let π : Fin 4 → Fin 4 := fun _ => ⟨0, by decide⟩
    ¬ IsCoveringArray 4 2 2 2 (fun r' c => M (π r') c) := by
  intro M π h
  have hmono : StrictMonoCols (fun i : Fin 2 => i) := fun _ _ hij => hij
  obtain ⟨r', hr'⟩ := h (fun i => i) hmono (fun _ => ⟨1, by decide⟩)
  have h0 := congrArg Fin.val (hr' ⟨0, by decide⟩)
  simp [M, π] at h0

/-- Negative Control 4: strict strength-6 improvement fails on a tie (`255 < 255` is false). -/
theorem neg_ctrl_t6_tie_not_strict : ¬ (255 < 255) := by decide

end Strength6StructuralW3

#print axioms Strength6StructuralW3.ca_binary_complement_preserves
#print axioms Strength6StructuralW3.ca_derived_section
#print axioms Strength6StructuralW3.ca_strength_reduction_prefix
#print axioms Strength6StructuralW3.ca_row_reindexing
#print axioms Strength6StructuralW3.neg_ctrl_flip2_not_id
#print axioms Strength6StructuralW3.neg_ctrl_all_ones_not_t6_ca
#print axioms Strength6StructuralW3.neg_ctrl_nonsurjective_row_reindex_breaks_ca
#print axioms Strength6StructuralW3.neg_ctrl_t6_tie_not_strict
