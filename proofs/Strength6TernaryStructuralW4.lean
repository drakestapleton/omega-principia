/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/Strength6TernaryStructuralW4.lean

General structural theorems for arbitrary-alphabet Covering Arrays CA(N; t, k, v)
(Lean 4.36.0 core, 0 sorry, 0 native_decide, zero Mathlib, standard/empty axioms only):
  1. Per-Column Cyclic Shift Invariance (`ca_cyclic_shift_preserves`):
     shifting each column `c` by `shift c (mod v)` preserves `IsCoveringArray N t k v`.
  2. Per-Column Invertible Affine Symmetry (`ca_affine_symmetry_preserves`):
     applying `x ↦ (a c * x + b c) % v` with modular inverse `a_inv c` preserves
     `IsCoveringArray N t k v` for arbitrary `(N, t, k, v)`.
  3. Horizontal Block-Split Projection (`ca_block_split_left`, `ca_block_split_right`):
     any `CA(N; t, k1 + k2, v)` projects onto both a `CA(N; t, k1, v)` and a `CA(N; t, k2, v)`.
  4. Exact Sub-Array Monotonicity (`ca_extend_rows_preserves`):
     appending any auxiliary matrix `E : Fin M -> Fin k -> Fin v` to a `CA(N; t, k, v)`
     yields a `CA(N + M; t, k, v)`.
  5. Four literal broken-model negative controls (`neg_ctrl_*`).
-/

namespace Strength6TernaryStructuralW4

/-- Strictly increasing `t`-tuple of columns in `Fin k`. -/
def StrictMonoCols {t k : Nat} (cols : Fin t → Fin k) : Prop :=
  ∀ i j : Fin t, i.val < j.val → (cols i).val < (cols j).val

/-- Covering array `CA(N; t, k, v)` as a function `Fin N -> Fin k -> Fin v`. -/
def IsCoveringArray (N t k v : Nat) (M : Fin N → Fin k → Fin v) : Prop :=
  ∀ (cols : Fin t → Fin k), StrictMonoCols cols →
  ∀ (pat : Fin t → Fin v),
  ∃ r : Fin N, ∀ i : Fin t, M r (cols i) = pat i

/-- Modular shift right-inverse identity: `((y + (v - s % v)) % v + s) % v = y` for `y < v`. -/
private theorem mod_shift_cancel {v y s : Nat} (hy : y < v) :
    ((y + (v - s % v)) % v + s) % v = y := by
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  have hs : s % v < v := Nat.mod_lt s hv
  have hle : s % v ≤ s := Nat.mod_le s v
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : y + (v - s % v) + s = y + v + (s - s % v) := by omega
  have hdiv : s - s % v = v * (s / v) := by
    have := Nat.div_add_mod s v
    omega
  rw [h1, hdiv]
  have h2 : y + v + v * (s / v) = y + v * (s / v + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-- Theorem 1 (Per-Column Cyclic Shift Invariance):
    For any `v > 0` and per-column shifts `shift : Fin k -> Nat`,
    `fun r c => ⟨(M r c + shift c) % v, _⟩` preserves `IsCoveringArray N t k v`. -/
theorem ca_cyclic_shift_preserves
    {N t k v : Nat} (hv : 0 < v)
    (M : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArray N t k v M)
    (shift : Fin k → Nat) :
    IsCoveringArray N t k v
      (fun r c => ⟨((M r c).val + shift c) % v, Nat.mod_lt _ hv⟩) := by
  intro cols hcols pat
  let pat' : Fin t → Fin v := fun i =>
    ⟨((pat i).val + (v - shift (cols i) % v)) % v, Nat.mod_lt _ hv⟩
  obtain ⟨r, hr⟩ := hCA cols hcols pat'
  refine ⟨r, ?_⟩
  intro i
  apply Fin.ext
  dsimp only
  rw [hr i]
  dsimp only [pat']
  exact mod_shift_cancel (pat i).isLt

/-- Theorem 2 (Per-Column Invertible Affine Symmetry):
    For any `v > 0`, multipliers `a`, inverses `a_inv` satisfying `(a c * a_inv c) % v = 1`,
    and shifts `b : Fin k -> Nat`, the per-column affine map `x ↦ (a c * x + b c) % v`
    preserves `IsCoveringArray N t k v`. -/
theorem ca_affine_symmetry_preserves
    {N t k v : Nat} (hv : 0 < v)
    (M : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArray N t k v M)
    (a a_inv b : Fin k → Nat)
    (hInv : ∀ c : Fin k, (a c * a_inv c) % v = 1 % v) :
    IsCoveringArray N t k v
      (fun r c => ⟨(a c * (M r c).val + b c) % v, Nat.mod_lt _ hv⟩) := by
  intro cols hcols pat
  let pat' : Fin t → Fin v := fun i =>
    ⟨(a_inv (cols i) * ((pat i).val + (v - b (cols i) % v))) % v, Nat.mod_lt _ hv⟩
  obtain ⟨r, hr⟩ := hCA cols hcols pat'
  refine ⟨r, ?_⟩
  intro i
  apply Fin.ext
  dsimp only
  rw [hr i]
  dsimp only [pat']
  have h1 : (a (cols i) * ((a_inv (cols i) * ((pat i).val + (v - b (cols i) % v))) % v) + b (cols i)) % v
      = (a (cols i) * (a_inv (cols i) * ((pat i).val + (v - b (cols i) % v))) + b (cols i)) % v := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1, ← Nat.mul_assoc]
  have h2 : (a (cols i) * a_inv (cols i) * ((pat i).val + (v - b (cols i) % v)) + b (cols i)) % v
      = (1 * ((pat i).val + (v - b (cols i) % v)) + b (cols i)) % v := by
    rw [Nat.add_mod, Nat.mul_mod, hInv (cols i), ← Nat.mul_mod, ← Nat.add_mod]
  rw [h2, Nat.one_mul]
  have h3 : ((pat i).val + (v - b (cols i) % v) + b (cols i)) % v
      = (((pat i).val + (v - b (cols i) % v)) % v + b (cols i)) % v := by
    simp [Nat.add_mod]
  rw [h3]
  exact mod_shift_cancel (pat i).isLt

/-- Theorem 3a (Horizontal Block-Split Left Projection):
    Any `CA(N; t, k1 + k2, v)` restricts to a `CA(N; t, k1, v)` on its first `k1` columns. -/
theorem ca_block_split_left
    {N t k1 k2 v : Nat} (M : Fin N → Fin (k1 + k2) → Fin v)
    (hCA : IsCoveringArray N t (k1 + k2) v M) :
    IsCoveringArray N t k1 v
      (fun r c => M r ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.le_add_right k1 k2)⟩) := by
  intro cols hcols pat
  let cols' : Fin t → Fin (k1 + k2) := fun i =>
    ⟨(cols i).val, Nat.lt_of_lt_of_le (cols i).isLt (Nat.le_add_right k1 k2)⟩
  have hmono' : StrictMonoCols cols' := fun i j hij => hcols i j hij
  exact hCA cols' hmono' pat

/-- Theorem 3b (Horizontal Block-Split Right Projection):
    Any `CA(N; t, k1 + k2, v)` restricts to a `CA(N; t, k2, v)` on its last `k2` columns. -/
theorem ca_block_split_right
    {N t k1 k2 v : Nat} (M : Fin N → Fin (k1 + k2) → Fin v)
    (hCA : IsCoveringArray N t (k1 + k2) v M) :
    IsCoveringArray N t k2 v
      (fun r c => M r ⟨k1 + c.val, Nat.add_lt_add_left c.isLt k1⟩) := by
  intro cols hcols pat
  let cols' : Fin t → Fin (k1 + k2) := fun i =>
    ⟨k1 + (cols i).val, Nat.add_lt_add_left (cols i).isLt k1⟩
  have hmono' : StrictMonoCols cols' := by
    intro i j hij
    exact Nat.add_lt_add_left (hcols i j hij) k1
  exact hCA cols' hmono' pat

/-- Theorem 4 (Vertical Row-Extension Monotonicity):
    Stacking any `M2` rows below a valid `CA(N1; t, k, v)` yields a valid `CA(N1 + N2; t, k, v)`. -/
theorem ca_vertical_extend
    {N1 N2 t k v : Nat}
    (M1 : Fin N1 → Fin k → Fin v)
    (M2 : Fin N2 → Fin k → Fin v)
    (hCA1 : IsCoveringArray N1 t k v M1) :
    IsCoveringArray (N1 + N2) t k v
      (fun r c =>
        if h : r.val < N1 then M1 ⟨r.val, h⟩ c
        else M2 ⟨r.val - N1, by omega⟩ c) := by
  intro cols hcols pat
  obtain ⟨r, hr⟩ := hCA1 cols hcols pat
  refine ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right N1 N2)⟩, ?_⟩
  intro i
  simp only [r.isLt, ↓reduceDIte]
  exact hr i

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: `a = 0` is NOT invertible mod 3 (`(0 * x) % 3 != 1 % 3`). -/
theorem neg_ctrl_zero_mult_not_invertible_mod3 :
    ∀ x : Nat, (0 * x) % 3 ≠ 1 % 3 := by
  intro x
  simp

/-- Negative Control 2: an all-twos ternary matrix is NOT a `CA(729; 6, 6, 3)`. -/
theorem neg_ctrl_all_twos_not_t6_v3_ca :
    ¬ IsCoveringArray 729 6 6 3 (fun _ _ => ⟨2, by decide⟩) := by
  intro h
  have hmono : StrictMonoCols (fun i : Fin 6 => i) := fun _ _ hij => hij
  obtain ⟨r, hr⟩ := h (fun i => i) hmono (fun _ => ⟨0, by decide⟩)
  have h0 := congrArg Fin.val (hr ⟨0, by decide⟩)
  dsimp only at h0
  exact absurd h0 (by decide)

/-- Negative Control 3: zeroing column 0 destroys affine invertibility (`x ↦ 0` breaks `CA(3; 1, 1, 3)`). -/
theorem neg_ctrl_degenerate_affine_breaks_ca :
    ¬ IsCoveringArray 3 1 1 3 (fun _ _ => ⟨(0 * 0 + 0) % 3, by decide⟩) := by
  intro h
  have hmono : StrictMonoCols (fun i : Fin 1 => i) := fun _ _ hij => hij
  obtain ⟨r, hr⟩ := h (fun i => i) hmono (fun _ => ⟨1, by decide⟩)
  have h0 := congrArg Fin.val (hr ⟨0, by decide⟩)
  dsimp only at h0
  exact absurd h0 (by decide)

/-- Negative Control 4: strict strength-6 ternary improvement fails on a tie (`2443 < 2443` is false). -/
theorem neg_ctrl_t6_v3_tie_not_strict : ¬ (2443 < 2443) := by decide

end Strength6TernaryStructuralW4

#print axioms Strength6TernaryStructuralW4.ca_cyclic_shift_preserves
#print axioms Strength6TernaryStructuralW4.ca_affine_symmetry_preserves
#print axioms Strength6TernaryStructuralW4.ca_block_split_left
#print axioms Strength6TernaryStructuralW4.ca_block_split_right
#print axioms Strength6TernaryStructuralW4.ca_vertical_extend
#print axioms Strength6TernaryStructuralW4.neg_ctrl_zero_mult_not_invertible_mod3
#print axioms Strength6TernaryStructuralW4.neg_ctrl_all_twos_not_t6_v3_ca
#print axioms Strength6TernaryStructuralW4.neg_ctrl_degenerate_affine_breaks_ca
#print axioms Strength6TernaryStructuralW4.neg_ctrl_t6_v3_tie_not_strict
