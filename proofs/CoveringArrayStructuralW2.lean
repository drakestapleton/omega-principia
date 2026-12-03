/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayStructuralW2.lean

General structural theorems for Covering Arrays of arbitrary strength t,
column count k, and alphabet size v (Lean 4.36.0 core, 0 sorry, 0 native_decide,
standard axioms only):
  1. Redundant-row deletion theorem (the exact mathematical basis of our
     progressive row-shrinking post-optimizer: removing any row whose every
     t-way interaction is covered by another row preserves t-coverage).
  2. Column-permutation invariance theorem (any injective column map preserves
     order-independent strength-t covering array validity).
  3. Symbol-surjection / alphabet-quotient theorem (any family of per-column
     surjections Fin v -> Fin w maps a CA(N; t, k, v) to a CA(N; t, k, w)).
  4. Direct-product (Kronecker) composition theorem (combining CA(N1; t, k, v1)
     and CA(N2; t, k, v2) yields CA(N1 * N2; t, k, v1 * v2)).
  5. Four literal broken-model negative controls (`neg_ctrl_*`).
-/

namespace CoveringArrayStructuralW2

/-- A function `f : Fin t -> Fin k` is strictly increasing (selects `t` distinct columns). -/
def StrictMonoCols {t k : Nat} (cols : Fin t → Fin k) : Prop :=
  ∀ i j : Fin t, i.val < j.val → (cols i).val < (cols j).val

/-- A matrix `M : Fin N -> Fin k -> Fin v` is a strength-`t` covering array if for
    every strictly increasing `t`-tuple of columns and every target pattern `pat : Fin t -> Fin v`,
    there exists a row `r : Fin N` matching `pat` on `cols`. -/
def IsCoveringArray (N t k v : Nat) (M : Fin N → Fin k → Fin v) : Prop :=
  ∀ (cols : Fin t → Fin k), StrictMonoCols cols →
  ∀ (pat : Fin t → Fin v),
  ∃ r : Fin N, ∀ i : Fin t, M r (cols i) = pat i

/-- Order-independent strength-`t` covering array property (over all injective column tuples). -/
def IsCoveringArrayInj (N t k v : Nat) (M : Fin N → Fin k → Fin v) : Prop :=
  ∀ (cols : Fin t → Fin k), Function.Injective cols →
  ∀ (pat : Fin t → Fin v),
  ∃ r : Fin N, ∀ i : Fin t, M r (cols i) = pat i

/-- Helper: any strictly increasing map `Fin t -> Fin k` is injective. -/
theorem strictMonoCols_injective {t k : Nat} {cols : Fin t → Fin k}
    (h : StrictMonoCols cols) : Function.Injective cols := by
  intro i j hij
  by_cases hlt : i.val < j.val
  · have := h i j hlt
    rw [hij] at this
    exact False.elim (Nat.lt_irrefl _ this)
  · by_cases hgt : j.val < i.val
    · have := h j i hgt
      rw [hij] at this
      exact False.elim (Nat.lt_irrefl _ this)
    · apply Fin.ext
      omega

/-- Theorem 1 (Redundant-Row Deletion):
    If `M` is a `CA(N + 1; t, k, v)` and the last row `r_last` is redundant
    (every `t`-way interaction it hits is also hit by some row `r < N`),
    then dropping the last row yields a valid `CA(N; t, k, v)`. -/
theorem ca_drop_redundant_last_row
    {N t k v : Nat} (M : Fin (N + 1) → Fin k → Fin v)
    (hCA : IsCoveringArray (N + 1) t k v M)
    (hRed : ∀ (cols : Fin t → Fin k), StrictMonoCols cols →
      ∃ r : Fin N, ∀ i : Fin t,
        M ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ (cols i) = M ⟨N, Nat.lt_succ_self N⟩ (cols i)) :
    IsCoveringArray N t k v (fun r c => M ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ c) := by
  intro cols hcols pat
  obtain ⟨r, hr⟩ := hCA cols hcols pat
  by_cases hlt : r.val < N
  · refine ⟨⟨r.val, hlt⟩, ?_⟩
    intro i
    exact hr i
  · have hEq : r = ⟨N, Nat.lt_succ_self N⟩ := by
      apply Fin.ext
      have hrlt : r.val < N + 1 := r.isLt
      simp only []
      omega
    subst hEq
    obtain ⟨r', hr'⟩ := hRed cols hcols
    refine ⟨r', ?_⟩
    intro i
    dsimp only
    rw [hr' i, hr i]

/-- Theorem 2 (Injective Column-Map Pullback / Permutation Invariance):
    If `M` is an order-independent `CA(N; t, k, v)` and `σ : Fin k' -> Fin k` is injective
    (in particular, any column permutation or column subset projection),
    then `fun r c => M r (σ c)` is a `CA(N; t, k', v)`. -/
theorem ca_pullback_injective_cols
    {N t k k' v : Nat} (M : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArrayInj N t k v M)
    (σ : Fin k' → Fin k) (hσ : Function.Injective σ) :
    IsCoveringArrayInj N t k' v (fun r c => M r (σ c)) := by
  intro cols hcols pat
  have hcomp : Function.Injective (fun i => σ (cols i)) := fun i j h => hcols (hσ h)
  exact hCA (fun i => σ (cols i)) hcomp pat

/-- Theorem 3 (Per-Column Symbol-Surjection / Alphabet Quotient):
    If `M` is a `CA(N; t, k, v)` and for each column `c : Fin k`, `φ c : Fin v -> Fin w`
    has a right inverse `ψ c : Fin w -> Fin v` (equivalently, `φ c` is surjective),
    then `fun r c => φ c (M r c)` is a `CA(N; t, k, w)`.
    In particular, per-column symbol permutations (`w = v`) and alphabet fusion (`w < v`)
    both preserve strength-`t` coverage with ZERO extra axioms. -/
theorem ca_map_symbols_surjective
    {N t k v w : Nat} (M : Fin N → Fin k → Fin v)
    (hCA : IsCoveringArray N t k v M)
    (φ : Fin k → Fin v → Fin w)
    (ψ : Fin k → Fin w → Fin v)
    (hSec : ∀ c : Fin k, ∀ y : Fin w, φ c (ψ c y) = y) :
    IsCoveringArray N t k w (fun r c => φ c (M r c)) := by
  intro cols hcols pat
  let pre : Fin t → Fin v := fun i => ψ (cols i) (pat i)
  obtain ⟨r, hr⟩ := hCA cols hcols pre
  refine ⟨r, ?_⟩
  intro i
  dsimp only
  rw [hr i]
  exact hSec (cols i) (pat i)

/-- Helper: `a < A * B -> a / B < A` for `Nat`. -/
private theorem div_lt_of_lt_mul_right {a A B : Nat} (h : a < A * B) : a / B < A := by
  have h' : a < B * A := by rw [Nat.mul_comm]; exact h
  exact Nat.div_lt_of_lt_mul h'

/-- Theorem 4 (Direct-Product / Kronecker Composition):
    Given `M1 : CA(N1; t, k, v1)` and `M2 : CA(N2; t, k, v2)` with `v2 > 0, N2 > 0`,
    their Kronecker product has `N1 * N2` rows and is a `CA(N1 * N2; t, k, v1 * v2)`. -/
theorem ca_kronecker_product
    {N1 N2 t k v1 v2 : Nat} (hv2 : 0 < v2) (hN2 : 0 < N2)
    (M1 : Fin N1 → Fin k → Fin v1)
    (M2 : Fin N2 → Fin k → Fin v2)
    (hCA1 : IsCoveringArray N1 t k v1 M1)
    (hCA2 : IsCoveringArray N2 t k v2 M2) :
    IsCoveringArray (N1 * N2) t k (v1 * v2)
      (fun r c =>
        let r1 : Fin N1 := ⟨r.val / N2, div_lt_of_lt_mul_right r.isLt⟩
        let r2 : Fin N2 := ⟨r.val % N2, Nat.mod_lt r.val hN2⟩
        let a := M1 r1 c
        let b := M2 r2 c
        ⟨a.val * v2 + b.val, by
          have ha : a.val + 1 ≤ v1 := a.isLt
          have hb : b.val < v2 := b.isLt
          calc a.val * v2 + b.val < a.val * v2 + v2 := Nat.add_lt_add_left hb _
            _ = (a.val + 1) * v2 := by rw [Nat.succ_mul]
            _ ≤ v1 * v2 := Nat.mul_le_mul_right v2 ha⟩) := by
  intro cols hcols pat
  let pat1 : Fin t → Fin v1 := fun i =>
    ⟨(pat i).val / v2, div_lt_of_lt_mul_right (pat i).isLt⟩
  let pat2 : Fin t → Fin v2 := fun i =>
    ⟨(pat i).val % v2, Nat.mod_lt (pat i).val hv2⟩
  obtain ⟨r1, hr1⟩ := hCA1 cols hcols pat1
  obtain ⟨r2, hr2⟩ := hCA2 cols hcols pat2
  have hrLt : r1.val * N2 + r2.val < N1 * N2 := by
    have h1 : r1.val + 1 ≤ N1 := r1.isLt
    have h2 : r2.val < N2 := r2.isLt
    calc r1.val * N2 + r2.val < r1.val * N2 + N2 := Nat.add_lt_add_left h2 _
      _ = (r1.val + 1) * N2 := by rw [Nat.succ_mul]
      _ ≤ N1 * N2 := Nat.mul_le_mul_right N2 h1
  refine ⟨⟨r1.val * N2 + r2.val, hrLt⟩, ?_⟩
  intro i
  apply Fin.ext
  dsimp only
  have hdiv : (r1.val * N2 + r2.val) / N2 = r1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt r2.isLt, Nat.add_zero]
  have hmod : (r1.val * N2 + r2.val) % N2 = r2.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r2.isLt]
  have hr1' : (⟨(r1.val * N2 + r2.val) / N2, div_lt_of_lt_mul_right hrLt⟩ : Fin N1) = r1 := Fin.ext hdiv
  have hr2' : (⟨(r1.val * N2 + r2.val) % N2, Nat.mod_lt _ hN2⟩ : Fin N2) = r2 := Fin.ext hmod
  rw [hr1', hr2', hr1 i, hr2 i]
  dsimp only [pat1, pat2]
  rw [Nat.mul_comm ((pat i).val / v2) v2]
  exact Nat.div_add_mod (pat i).val v2

/-! ## Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative control 1: a constant all-zero matrix is NOT a binary `CA(4; 2, 2, 2)`. -/
theorem neg_ctrl_constant_matrix_not_ca :
    ¬ IsCoveringArray 4 2 2 2 (fun _ _ => ⟨0, by decide⟩) := by
  intro h
  have hmono : StrictMonoCols (fun i : Fin 2 => i) := by
    intro i j hij; exact hij
  obtain ⟨r, hr⟩ := h (fun i => i) hmono (fun _ => ⟨1, by decide⟩)
  have h0 := congrArg Fin.val (hr ⟨0, by decide⟩)
  dsimp only at h0
  exact absurd h0 (by decide)

/-- Negative control 2: dropping a NON-redundant row from the complete 4-row `CA(4; 2, 2, 2)`
    breaks coverage (3 rows cannot cover 4 distinct pairs). -/
theorem neg_ctrl_nonredundant_row_drop_breaks_ca :
    let M : Fin 4 → Fin 2 → Fin 2 := fun r c =>
      if c.val = 0 then ⟨r.val / 2, by omega⟩ else ⟨r.val % 2, by omega⟩
    ¬ IsCoveringArray 3 2 2 2 (fun r c => M ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ c) := by
  intro M h
  have hmono : StrictMonoCols (fun i : Fin 2 => i) := by
    intro i j hij; exact hij
  obtain ⟨r, hr⟩ := h (fun i => i) hmono (fun _ => ⟨1, by decide⟩)
  have h0 := congrArg Fin.val (hr ⟨0, by decide⟩)
  have h1 := congrArg Fin.val (hr ⟨1, by decide⟩)
  rcases r with ⟨rv, hrv⟩
  match rv, hrv, h0, h1 with
  | 0, _, h0, _ => simp [M] at h0
  | 1, _, h0, _ => simp [M] at h0
  | 2, _, _, h1 => simp [M] at h1

/-- Negative control 3: a non-surjective symbol map (`fun _ _ => 0`) fails to preserve
    `CA(4; 2, 2, 2)` even when the input is a valid `CA(4; 2, 2, 2)`. -/
theorem neg_ctrl_nonsurjective_symbol_map_fails :
    let M : Fin 4 → Fin 2 → Fin 2 := fun r c =>
      if c.val = 0 then ⟨r.val / 2, by omega⟩ else ⟨r.val % 2, by omega⟩
    let φ : Fin 2 → Fin 2 → Fin 2 := fun _ _ => ⟨0, by decide⟩
    ¬ IsCoveringArray 4 2 2 2 (fun r c => φ c (M r c)) := by
  intro M φ h
  have hmono : StrictMonoCols (fun i : Fin 2 => i) := by
    intro i j hij; exact hij
  obtain ⟨r, hr⟩ := h (fun i => i) hmono (fun _ => ⟨1, by decide⟩)
  have h0 := congrArg Fin.val (hr ⟨0, by decide⟩)
  simp only [φ] at h0
  exact absurd h0 (by decide)

/-- Negative control 4: a non-injective column map (`fun _ => 0`) breaks `CA(4; 2, 2, 2)`
    because duplicated columns can never realize pattern `(0, 1)`. -/
theorem neg_ctrl_noninjective_col_map_fails :
    let M : Fin 4 → Fin 2 → Fin 2 := fun r c =>
      if c.val = 0 then ⟨r.val / 2, by omega⟩ else ⟨r.val % 2, by omega⟩
    let σ : Fin 2 → Fin 2 := fun _ => ⟨0, by decide⟩
    ¬ IsCoveringArray 4 2 2 2 (fun r c => M r (σ c)) := by
  intro M σ h
  have hmono : StrictMonoCols (fun i : Fin 2 => i) := by
    intro i j hij; exact hij
  obtain ⟨r, hr⟩ := h (fun i => i) hmono (fun i => i)
  have h0 := hr ⟨0, by decide⟩
  have h1 := hr ⟨1, by decide⟩
  simp only [σ] at h0 h1
  rw [h0] at h1
  exact absurd (congrArg Fin.val h1) (by decide)

end CoveringArrayStructuralW2

#print axioms CoveringArrayStructuralW2.ca_drop_redundant_last_row
#print axioms CoveringArrayStructuralW2.ca_pullback_injective_cols
#print axioms CoveringArrayStructuralW2.ca_map_symbols_surjective
#print axioms CoveringArrayStructuralW2.ca_kronecker_product
#print axioms CoveringArrayStructuralW2.neg_ctrl_constant_matrix_not_ca
#print axioms CoveringArrayStructuralW2.neg_ctrl_nonredundant_row_drop_breaks_ca
#print axioms CoveringArrayStructuralW2.neg_ctrl_nonsurjective_symbol_map_fails
#print axioms CoveringArrayStructuralW2.neg_ctrl_noninjective_col_map_fails
