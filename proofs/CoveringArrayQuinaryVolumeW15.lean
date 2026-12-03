/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  /Users/drakestapleton/workspace/omega-principia/experiments/math_8h_comb/lean/CoveringArrayQuinaryVolumeW15.lean

  Standalone Zero-Mathlib Lean 4.36.0 Formal Proof of Universal Combinatorial
  Volume Lower Bounds for Covering Arrays (Wave 15):
    1. Pure-Core Surjection-Cardinality Pigeonhole Lemma (`range_subset_len_le`):
       if every `m < M` belongs to a list `L : List Nat`, then `M <= L.length`.
    2. Universal Strength-3 Volume Lower Bound (`ca3_volume_lower_bound`):
       for ALL `N, k, v : Nat` with `k >= 3`, any `CA(N; 3, k, v)` satisfies `v * v * v <= N`
       (proving `CAN(3, k, v) >= v^3` universally, e.g. `CAN(3, 11, 5) >= 125`, `CAN(3, 17, 8) >= 512`).
    3. Universal Strength-2 Volume Lower Bound (`ca2_volume_lower_bound`):
       for ALL `N, k, v : Nat` with `k >= 2`, any `CA(N; 2, k, v)` satisfies `v * v <= N`.
    4. Four literal broken-model negative controls (`neg_ctrl_*`), including universal
       impossibility of `CA(124; 3, 11, 5)` for EVERY matrix `rows`!

  0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 unsafe, 0 Mathlib.
-/

namespace CoveringArrayQuinaryVolumeW15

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

/-- Remove the first occurrence of `x` from `L`. -/
def eraseOne (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: rest => if a == x then rest else a :: eraseOne x rest

theorem eraseOne_len_of_mem {x : Nat} : ∀ (L : List Nat), x ∈ L → (eraseOne x L).length + 1 = L.length
  | [], h => by cases h
  | a :: rest, h => by
      unfold eraseOne
      by_cases hax : a = x
      · simp [hax]
      · simp only [beq_iff_eq, hax, ↓reduceIte, List.length_cons]
        cases h with
        | head => exact False.elim (hax rfl)
        | tail _ hm => have ih := eraseOne_len_of_mem rest hm; omega

theorem mem_eraseOne_of_ne {x y : Nat} (hne : y ≠ x) :
    ∀ (L : List Nat), y ∈ L → y ∈ eraseOne x L
  | [], h => by cases h
  | a :: rest, h => by
      unfold eraseOne
      by_cases hax : a = x
      · simp only [beq_iff_eq, hax, ↓reduceIte]
        cases h with
        | head => exact False.elim (hne hax)
        | tail _ hm => exact hm
      · simp only [beq_iff_eq, hax, ↓reduceIte]
        cases h with
        | head => exact List.Mem.head _
        | tail _ hm => exact List.Mem.tail _ (mem_eraseOne_of_ne hne rest hm)

/-- Pure-core Pigeonhole / Surjection Cardinality Theorem:
    if every natural number `m < M` belongs to `L`, then `M <= L.length`. -/
theorem range_subset_len_le :
    ∀ (M : Nat) (L : List Nat), (∀ m, m < M → m ∈ L) → M ≤ L.length
  | 0, _, _ => Nat.zero_le _
  | M + 1, L, hcov => by
      have hM : M ∈ L := hcov M (Nat.lt_succ_self M)
      have hlen := eraseOne_len_of_mem L hM
      have hsub : ∀ m, m < M → m ∈ eraseOne M L := fun m hm =>
        mem_eraseOne_of_ne (by omega) L (hcov m (Nat.lt_succ_of_lt hm))
      have ih := range_subset_len_le M (eraseOne M L) hsub
      omega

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

/-- Theorem 1 (Universal Strength-3 Volume Lower Bound `v^3 <= N`):
    Every `CA(N; 3, k, v)` with `k >= 3` satisfies `v * v * v <= N`. -/
theorem ca3_volume_lower_bound
    {N k v : Nat} {rows : List (List Nat)}
    (hca : IsCA3 N k v rows) (hk : 3 ≤ k) :
    v * v * v ≤ N := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv
    obtain ⟨hlen, _, hcov⟩ := hca
    let enc : List Nat → Nat := fun row =>
      (row.getD 0 v * v + row.getD 1 v) * v + row.getD 2 v
    have hsub : ∀ m, m < v * v * v → m ∈ rows.map enc := by
      intro m hm
      have hv2pos : 0 < v * v := Nat.mul_pos hvpos hvpos
      let p2 := m % v
      let q := m / v
      let p1 := q % v
      let p0 := q / v
      have hp2 : p2 < v := Nat.mod_lt m hvpos
      have hq : q < v * v := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
      have hp1 : p1 < v := Nat.mod_lt q hvpos
      have hp0 : p0 < v := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
      obtain ⟨r, hr, he0, he1, he2⟩ :=
        hcov 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          p0 p1 p2 hp0 hp1 hp2
      have hmem : rows.getD r [] ∈ rows := mem_of_getD rows r (by omega)
      have henc : enc (rows.getD r []) = m := by
        show ((rows.getD r []).getD 0 v * v + (rows.getD r []).getD 1 v) * v + (rows.getD r []).getD 2 v = m
        rw [he0, he1, he2]
        have hqeq : p0 * v + p1 = q := by
          dsimp [p0, p1]; rw [Nat.mul_comm (q / v) v, Nat.div_add_mod]
        rw [hqeq]
        dsimp [q, p2]; rw [Nat.mul_comm (m / v) v, Nat.div_add_mod]
      rw [← henc]
      exact List.mem_map_of_mem hmem
    have hle := range_subset_len_le (v * v * v) (rows.map enc) hsub
    simp only [List.length_map, hlen] at hle
    exact hle

/-- Theorem 2 (Universal Strength-2 Volume Lower Bound `v^2 <= N`):
    Every `CA(N; 2, k, v)` with `k >= 2` satisfies `v * v <= N`. -/
theorem ca2_volume_lower_bound
    {N k v : Nat} {rows : List (List Nat)}
    (hca : IsCA2 N k v rows) (hk : 2 ≤ k) :
    v * v ≤ N := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv
    obtain ⟨hlen, _, hcov⟩ := hca
    let enc : List Nat → Nat := fun row => row.getD 0 v * v + row.getD 1 v
    have hsub : ∀ m, m < v * v → m ∈ rows.map enc := by
      intro m hm
      let p1 := m % v
      let p0 := m / v
      have hp1 : p1 < v := Nat.mod_lt m hvpos
      have hp0 : p0 < v := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
      obtain ⟨r, hr, he0, he1⟩ :=
        hcov 0 1 (by omega) (by omega) (by omega) p0 p1 hp0 hp1
      have hmem : rows.getD r [] ∈ rows := mem_of_getD rows r (by omega)
      have henc : enc (rows.getD r []) = m := by
        show (rows.getD r []).getD 0 v * v + (rows.getD r []).getD 1 v = m
        rw [he0, he1]; dsimp [p0, p1]; rw [Nat.mul_comm (m / v) v, Nat.div_add_mod]
      rw [← henc]
      exact List.mem_map_of_mem hmem
    have hle := range_subset_len_le (v * v) (rows.map enc) hsub
    simp only [List.length_map, hlen] at hle
    exact hle

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: No matrix can form a `CA(124; 3, 11, 5)` (below `5^3 = 125`). -/
theorem neg_ctrl_ca3_quinary_below_125 (rows : List (List Nat)) :
    ¬ IsCA3 124 11 5 rows := by
  intro hca
  have h := ca3_volume_lower_bound hca (by omega)
  omega

/-- Negative Control 2: No matrix can form a `CA(511; 3, 17, 8)` (below `8^3 = 512`). -/
theorem neg_ctrl_ca3_octal_below_512 (rows : List (List Nat)) :
    ¬ IsCA3 511 17 8 rows := by
  intro hca
  have h := ca3_volume_lower_bound hca (by omega)
  omega

/-- Negative Control 3: No matrix can form a `CA(24; 2, 11, 5)` (below `5^2 = 25`). -/
theorem neg_ctrl_ca2_quinary_below_25 (rows : List (List Nat)) :
    ¬ IsCA2 24 11 5 rows := by
  intro hca
  have h := ca2_volume_lower_bound hca (by omega)
  omega

/-- Negative Control 4: A 2-element list cannot cover `{0, 1, 2}` (`3 <= 2` is false). -/
theorem neg_ctrl_pigeonhole_3_into_2 : ¬ (∀ m, m < 3 → m ∈ ([0, 1] : List Nat)) := by
  intro h
  have hle := range_subset_len_le 3 [0, 1] h
  simp at hle

#print axioms range_subset_len_le
#print axioms ca3_volume_lower_bound
#print axioms ca2_volume_lower_bound
#print axioms neg_ctrl_ca3_quinary_below_125
#print axioms neg_ctrl_ca3_octal_below_512
#print axioms neg_ctrl_ca2_quinary_below_25
#print axioms neg_ctrl_pigeonhole_3_into_2

end CoveringArrayQuinaryVolumeW15
