/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/math_8h_comb/lean/CyclicCoveringArrayTheorem.lean

  Standalone Zero-Mathlib, Kernel-Checked Lean 4.36.0 General Structural Theorems
  for Cyclic (Z_p), Self-Complementary (Z_2), and Monotone Covering Arrays:
    1. `shiftCol_group_action`: Z_p cyclic shift action on p cyclic + f fixed columns.
    2. `cyclic_orbit_coverage_transfer`: Any t-tuple pattern covered on a canonical
       Z_p-orbit representative by the Z_p-expansion of generators G is automatically
       covered on EVERY Z_p-shift of that column tuple (arbitrary t, p, f, v, G).
    3. `self_complementary_coverage_transfer`: Any binary matrix H covering either
       pattern `pat` or its bitwise complement `bitNot pat` on a column tuple `cs`
       expands via `H ++ comp(H)` to cover BOTH `pat` and `bitNot pat` (arbitrary t, k, H).
    4. `ca_append_row_preserves_coverage`: Appending any in-alphabet row preserves
       full covering array coverage (arbitrary t, k, v).
    5. `ca_drop_last_col_preserves_coverage`: Deleting the last column of a
       CA(N; t, k+1, v) yields a valid CA(N; t, k, v) (monotonicity in k).
    6. 4 literal broken-model negative controls (`neg_ctrl_*`).

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CyclicCoveringArrayTheorem

/-- A single row `r` matches pattern `pat` on column tuple `cs` (arbitrary strength t). -/
def RowMatches (v : Nat) (row : List Nat) (cs pat : List Nat) : Prop :=
  cs.length = pat.length ∧
  ∀ i, i < cs.length → row.getD (cs.getD i 0) v = pat.getD i v

/-- A matrix `M` covers pattern `pat` on column tuple `cs`. -/
def MatrixCovers (v : Nat) (M : List (List Nat)) (cs pat : List Nat) : Prop :=
  ∃ row, row ∈ M ∧ RowMatches v row cs pat

/-- Z_p shift action on column index `c` in `{0, ..., p + f - 1}`:
    cyclic on `{0, ..., p - 1}`, fixed on `{p, ..., p + f - 1}`. -/
def shiftCol (p s c : Nat) : Nat :=
  if c < p then (c + s) % p else c

/-- Cyclic shift of a single row of length `p + f` by `s` positions on the first `p` columns. -/
def shiftRow (p k s : Nat) (row : List Nat) : List Nat :=
  (List.range k).map (fun c => row.getD (shiftCol p s c) 0)

/-- Full Z_p-orbit expansion of generator list `G` (each generator expanded into p cyclic shifts). -/
def cyclicExpand (p k : Nat) (G : List (List Nat)) : List (List Nat) :=
  G.flatMap (fun g => (List.range p).map (fun s => shiftRow p k s g))

/-- Lemma 1: `shiftCol` preserves bounds `c < k` whenever `p ≤ k`. -/
theorem shiftCol_lt {p k s c : Nat} (hp : p ≤ k) (hc : c < k) :
    shiftCol p s c < k := by
  unfold shiftCol
  split
  · rename_i hlt
    have hpos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le c) hlt
    exact Nat.lt_of_lt_of_le (Nat.mod_lt (c + s) hpos) hp
  · exact hc

/-- Lemma 2: Z_p group action homomorphism: shifting by `s2` then `s1` equals shifting by `s1 + s2`. -/
theorem shiftCol_group_action (p s1 s2 c : Nat) :
    shiftCol p s1 (shiftCol p s2 c) = shiftCol p (s2 + s1) c := by
  unfold shiftCol
  by_cases hlt : c < p
  · have hpos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le c) hlt
    have hmod : (c + s2) % p < p := Nat.mod_lt (c + s2) hpos
    simp only [hlt, hmod, ↓reduceIte]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  · simp only [hlt, ↓reduceIte]

/-- Helper: indexing into `(List.range k).map f` at `c < k` returns `f c`. -/
theorem getD_map_range {α : Type} (f : Nat → α) (k c : Nat) (d : α) (hc : c < k) :
    ((List.range k).map f).getD c d = f c := by
  simp [List.getD, hc]

/-- Lemma 3: Reading column `c < k` of `shiftRow p k s g` reads column `shiftCol p s c` of `g`. -/
theorem getD_shiftRow {p k s c : Nat} (g : List Nat) (v : Nat) (hc : c < k) :
    (shiftRow p k s g).getD c v = g.getD (shiftCol p s c) 0 := by
  unfold shiftRow
  exact getD_map_range (fun j => g.getD (shiftCol p s j) 0) k c v hc

/-- Helper: `shiftRow p k ((s + t) % p) g` agrees with `shiftRow p k (s + t) g` on all `c < k`. -/
theorem shiftCol_mod_shift (p s c : Nat) :
    shiftCol p (s % p) c = shiftCol p s c := by
  unfold shiftCol
  split
  · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · rfl

/-- Theorem 1 (General Cyclic Orbit Coverage Transfer):
    For arbitrary strength t, cyclic period p > 0, total columns k ≥ p, alphabet v,
    and generator rows G whose entries at valid indices are < v:
    if a column tuple `cs` (all entries < k) is covered for pattern `pat` by `cyclicExpand p k G`,
    then for ANY shift `δ : Nat`, the shifted column tuple `cs.map (shiftCol p δ)` is ALSO
    covered for the SAME pattern `pat` by `cyclicExpand p k G`. -/
theorem cyclic_orbit_coverage_transfer
    (p k v δ : Nat) (hp : 0 < p) (hpk : p ≤ k)
    (G : List (List Nat))
    (_hG : ∀ g, g ∈ G → g.length = k)
    (cs pat : List Nat)
    (hcs : ∀ i, i < cs.length → cs.getD i 0 < k)
    (hcov : MatrixCovers v (cyclicExpand p k G) cs pat) :
    MatrixCovers v (cyclicExpand p k G) (cs.map (shiftCol p δ)) pat := by
  rcases hcov with ⟨row, hmem, hlen, hmatch⟩
  unfold cyclicExpand at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨g, hgG, hrow_mem⟩
  rw [List.mem_map] at hrow_mem
  rcases hrow_mem with ⟨s, hs_range, rfl⟩
  rw [List.mem_range] at hs_range
  -- Choose shift s' = (s + p - (δ % p)) % p so that shiftCol p s' (shiftCol p δ c) = shiftCol p s c
  let s' := (s + (p - δ % p)) % p
  have hs'_lt : s' < p := Nat.mod_lt _ hp
  refine ⟨shiftRow p k s' g, ?_, ?_, ?_⟩
  · unfold cyclicExpand
    rw [List.mem_flatMap]
    refine ⟨g, hgG, ?_⟩
    rw [List.mem_map]
    exact ⟨s', List.mem_range.mpr hs'_lt, rfl⟩
  · simp [hlen]
  · intro i hi
    simp only [List.length_map] at hi
    have hci : cs.getD i 0 < k := hcs i hi
    have hshifted_lt : shiftCol p δ (cs.getD i 0) < k := shiftCol_lt hpk hci
    have hget_map : (cs.map (shiftCol p δ)).getD i 0 = shiftCol p δ (cs.getD i 0) := by
      simp [List.getD, hi]
    rw [hget_map]
    rw [getD_shiftRow g v hshifted_lt]
    rw [shiftCol_group_action]
    have hkey : shiftCol p (δ + s') (cs.getD i 0) = shiftCol p s (cs.getD i 0) := by
      unfold shiftCol
      split
      · have hmod_le : δ % p < p := Nat.mod_lt δ hp
        have hsum : (δ + s') % p = s % p := by
          dsimp only [s']
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1 : δ + (s + (p - δ % p)) = s + (δ + (p - δ % p)) := by omega
          rw [h1, Nat.add_mod]
          have h2 : (δ + (p - δ % p)) % p = 0 := by
            by_cases h0 : δ % p = 0
            · rw [h0, Nat.sub_zero, Nat.add_mod, h0, Nat.mod_self]; simp
            · rw [Nat.add_mod]
              have h4 : δ % p + (p - δ % p) = p := by omega
              have h5 : (p - δ % p) % p = p - δ % p := Nat.mod_eq_of_lt (by omega)
              rw [h5, h4, Nat.mod_self]
          rw [h2, Nat.add_zero, Nat.mod_mod]
        rw [Nat.add_mod, hsum, ← Nat.add_mod]
      · rfl
    rw [hkey]
    have hm := hmatch i hi
    rw [getD_shiftRow g v hci] at hm
    exact hm

/-- Bitwise complement of a binary symbol in `{0, 1}`. -/
def bitNot (x : Nat) : Nat := 1 - x

theorem bitNot_involutive {x : Nat} (hx : x < 2) : bitNot (bitNot x) = x := by
  unfold bitNot; omega

/-- Self-complementary expansion `H ++ comp(H)` of a binary matrix `H`. -/
def compExpand (H : List (List Nat)) : List (List Nat) :=
  H ++ H.map (List.map bitNot)

/-- Theorem 2 (General Self-Complementary Binary Coverage Transfer):
    For ANY binary matrix `H` (entries < 2, uniform row length k), ANY column tuple `cs`
    with entries < k, and ANY binary pattern `pat` (entries < 2):
    if `H` covers `pat` OR `pat.map bitNot` on `cs`, then `compExpand H` covers BOTH
    `pat` and `pat.map bitNot` on `cs`. -/
theorem self_complementary_coverage_transfer
    (k : Nat) (H : List (List Nat))
    (hH : ∀ row, row ∈ H → row.length = k ∧ ∀ c, c < k → row.getD c 2 < 2)
    (cs pat : List Nat)
    (hcs : ∀ i, i < cs.length → cs.getD i 0 < k)
    (hpat : ∀ i, i < pat.length → pat.getD i 2 < 2)
    (hcov : MatrixCovers 2 H cs pat ∨ MatrixCovers 2 H cs (pat.map bitNot)) :
    MatrixCovers 2 (compExpand H) cs pat ∧
    MatrixCovers 2 (compExpand H) cs (pat.map bitNot) := by
  have flip_row : ∀ row, row ∈ H → ∀ q, (∀ i, i < q.length → q.getD i 2 < 2) →
      RowMatches 2 row cs q → RowMatches 2 (row.map bitNot) cs (q.map bitNot) := by
    intro row hrow q hq ⟨hlen, hm⟩
    refine ⟨by simp [hlen], ?_⟩
    intro i hi
    have hci : cs.getD i 0 < k := hcs i hi
    have hrowlen : row.length = k := (hH row hrow).1
    have hci_lt : cs.getD i 0 < row.length := hrowlen ▸ hci
    have hget_r : (row.map bitNot).getD (cs.getD i 0) 2 = bitNot (row.getD (cs.getD i 0) 2) := by
      generalize cs.getD i 0 = idx at hci_lt ⊢
      simp [List.getD, List.getElem?_eq_getElem hci_lt]
    have hget_q : (q.map bitNot).getD i 2 = bitNot (q.getD i 2) := by
      have hiq : i < q.length := hlen ▸ hi
      simp [List.getD, hiq]
    rw [hget_r, hget_q, hm i hi]
  cases hcov with
  | inl h1 =>
      rcases h1 with ⟨row, hrow, hrm⟩
      constructor
      · exact ⟨row, List.mem_append_left _ hrow, hrm⟩
      · exact ⟨row.map bitNot, List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩),
               flip_row row hrow pat hpat hrm⟩
  | inr h2 =>
      rcases h2 with ⟨row, hrow, hrm⟩
      have hpat_not : ∀ i, i < (pat.map bitNot).length → (pat.map bitNot).getD i 2 < 2 := by
        intro i hi
        simp only [List.length_map] at hi
        have hget : (pat.map bitNot).getD i 2 = bitNot (pat.getD i 2) := by
          simp [List.getD, hi]
        rw [hget]
        have := hpat i hi
        unfold bitNot; omega
      have hrm_dbl := flip_row row hrow (pat.map bitNot) hpat_not hrm
      have hmap_inv : (pat.map bitNot).map bitNot = pat := by
        rw [List.map_map]
        refine List.ext_getElem (by simp) ?_
        intro i hi1 hi2
        simp only [List.getElem_map, Function.comp_apply]
        have hp_lt : pat[i] < 2 := by
          have := hpat i hi2
          simpa [List.getD, hi2] using this
        exact bitNot_involutive hp_lt
      rw [hmap_inv] at hrm_dbl
      constructor
      · exact ⟨row.map bitNot, List.mem_append_right _ (List.mem_map.mpr ⟨row, hrow, rfl⟩), hrm_dbl⟩
      · exact ⟨row, List.mem_append_left _ hrow, hrm⟩

/-- Theorem 3 (Monotonicity under Row Appending):
    Appending any row to a matrix preserves coverage of every `(cs, pat)`. -/
theorem ca_append_row_preserves_coverage
    (v : Nat) (M : List (List Nat)) (r : List Nat) (cs pat : List Nat)
    (hcov : MatrixCovers v M cs pat) :
    MatrixCovers v (M ++ [r]) cs pat := by
  rcases hcov with ⟨row, hmem, hrm⟩
  exact ⟨row, List.mem_append_left _ hmem, hrm⟩

/-- Theorem 4 (Monotonicity under Column Deletion):
    Deleting the last column of a matrix with row lengths `k + 1` preserves coverage
    on all column tuples `cs` whose indices are `< k`. -/
theorem ca_drop_last_col_preserves_coverage
    (k v : Nat) (M : List (List Nat)) (cs pat : List Nat)
    (hcs : ∀ i, i < cs.length → cs.getD i 0 < k)
    (hcov : MatrixCovers v M cs pat) :
    MatrixCovers v (M.map (List.take k)) cs pat := by
  rcases hcov with ⟨row, hmem, hlen, hmatch⟩
  refine ⟨row.take k, List.mem_map.mpr ⟨row, hmem, rfl⟩, hlen, ?_⟩
  intro i hi
  have hci : cs.getD i 0 < k := hcs i hi
  have htake : (row.take k).getD (cs.getD i 0) v = row.getD (cs.getD i 0) v := by
    generalize cs.getD i 0 = idx at hci ⊢
    by_cases hrl : idx < row.length
    · have hmin : idx < (row.take k).length := by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨hci, hrl⟩
      simp [List.getD, List.getElem?_eq_getElem hmin, List.getElem?_eq_getElem hrl]
    · have hmin : ¬ (idx < (row.take k).length) := by
        rw [List.length_take]; omega
      simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hmin),
            List.getElem?_eq_none (Nat.le_of_not_lt hrl)]
  rw [htake]
  exact hmatch i hi

/-! ### Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: An empty matrix cannot cover any pattern. -/
theorem neg_ctrl_empty_matrix_no_cover :
    ¬ MatrixCovers 2 [] [0, 1] [0, 0] := by
  intro ⟨row, hmem, _⟩
  cases hmem

/-- Negative Control 2: Self-complementary expansion of `[0, 0]` covers `[0, 0]` and `[1, 1]`
    but CANNOT cover `[0, 1]`. -/
theorem neg_ctrl_comp_missing_mixed_pattern :
    ¬ MatrixCovers 2 (compExpand [[0, 0]]) [0, 1] [0, 1] := by
  intro ⟨row, hmem, _, hmatch⟩
  have hmem' : row = [0, 0] ∨ row = [1, 1] := by
    simpa [compExpand, bitNot] using hmem
  rcases hmem' with rfl | rfl
  · have h1 := hmatch 1 (by decide)
    simp at h1
  · have h0 := hmatch 0 (by decide)
    simp at h0

/-- Negative Control 3: Cyclic Z_3 expansion of the all-zero generator `[0, 0, 0]`
    CANNOT cover pattern `[0, 1]` on columns `[0, 1]`. -/
theorem neg_ctrl_cyclic_zero_gen_fails :
    ¬ MatrixCovers 2 (cyclicExpand 3 3 [[0, 0, 0]]) [0, 1] [0, 1] := by
  intro ⟨row, hmem, _, hmatch⟩
  unfold cyclicExpand at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨g, hg, hs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  rw [List.mem_map] at hs
  rcases hs with ⟨s, _, rfl⟩
  have h1 := hmatch 1 (by decide)
  have hc1 : [0, 1].getD 1 0 = 1 := rfl
  have hp1 : [0, 1].getD 1 2 = 1 := rfl
  rw [hc1, hp1] at h1
  rw [getD_shiftRow (p := 3) (k := 3) (s := s) (c := 1) [0, 0, 0] 2 (by decide)] at h1
  have hzero : ∀ idx, [0, 0, 0].getD idx 0 = 0 := by
    intro idx
    match idx with
    | 0 | 1 | 2 => rfl
    | _ + 3 => rfl
  rw [hzero] at h1
  cases h1

/-- Negative Control 4: A mismatched length between `cs` and `pat` cannot satisfy `RowMatches`. -/
theorem neg_ctrl_length_mismatch :
    ¬ RowMatches 2 [0, 1, 0] [0, 1] [0] := by
  intro ⟨hlen, _⟩
  cases hlen

#print axioms cyclic_orbit_coverage_transfer
#print axioms self_complementary_coverage_transfer
#print axioms ca_append_row_preserves_coverage
#print axioms ca_drop_last_col_preserves_coverage
#print axioms neg_ctrl_empty_matrix_no_cover
#print axioms neg_ctrl_comp_missing_mixed_pattern
#print axioms neg_ctrl_cyclic_zero_gen_fails
#print axioms neg_ctrl_length_mismatch

end CyclicCoveringArrayTheorem
