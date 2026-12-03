/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/math_8h_comb/lean/CoveringArrayCompositionW8.lean

Zero-Dependency Pure Lean 4.36.0 Core Structural Theorems for Covering Arrays CA(N; t, k, v):
  1. `ca_column_projection_monotone`: Deleting trailing columns preserves strength-t coverage
     (every CA(N; t, k, v) restricts to CA(N; t, k', v) for all k' <= k).
  2. `ca_vertical_concat_preserves`: Appending arbitrary extra rows preserves strength-t coverage
     (CA(N1; t, k, v) extends to CA(N1 + N2; t, k, v)).
  3. `ca_column_extension_reduction`: Exact Column-Extension Equivalence Theorem — if an
     (N + d) x (k + 1) array A' extends a valid CA(N; t, k, v) A in its top-left N x k block,
     then A' is a CA(N + d; t, k + 1, v) IF AND ONLY IF every t-subset of columns containing
     the new column k is covered! (Eliminates all C(k, t) interior t-sets from verification.)
  4. `ca_pigeonhole_derived_section`: Universal Recursive Lower-Bound Theorem — given any
     CA(N; t + 1, k + 1, v) with v >= 1, there exists a symbol s < v occurring at most N / v
     times in column 0, whose derived section is a valid CA(count(s); t, k, v) with
     v * count(s) <= N (proving v * CAN(t, k, v) <= CAN(t + 1, k + 1, v) universally!).
  5. Four literal `neg_ctrl_*` broken-model controls.

Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

namespace CoveringArrayCompositionW8

/-- A covering array `CA(N; t, k, v)` represented as a matrix `A : Fin N -> Fin k -> Fin v`
    such that every injective `t`-tuple of columns `cols : Fin t -> Fin k` and every
    target pattern `pat : Fin t -> Fin v` is realized by some row `r : Fin N`. -/
def IsCA (N t k v : Nat) (A : Fin N -> Fin k -> Fin v) : Prop :=
  forall (cols : Fin t -> Fin k),
    (forall i j : Fin t, cols i = cols j -> i = j) ->
    forall (pat : Fin t -> Fin v),
      exists r : Fin N, forall i : Fin t, A r (cols i) = pat i

/-! =========================================================================
    THEOREM 1: MONOTONIC COLUMN PROJECTION (ALL N, t, k' <= k, v)
    ========================================================================= -/

theorem ca_column_projection_monotone {N t k k' v : Nat} (hk : k' <= k)
    (A : Fin N -> Fin k -> Fin v) (hA : IsCA N t k v A) :
    IsCA N t k' v (fun r c => A r ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩) := by
  intro cols hinj pat
  let cols' : Fin t -> Fin k := fun i => ⟨(cols i).val, Nat.lt_of_lt_of_le (cols i).isLt hk⟩
  have hinj' : forall i j : Fin t, cols' i = cols' j -> i = j := by
    intro i j heq
    have hv := congrArg Fin.val heq
    dsimp [cols'] at hv
    exact hinj i j (Fin.ext hv)
  rcases hA cols' hinj' pat with ⟨r, hr⟩
  exact ⟨r, hr⟩

/-! =========================================================================
    THEOREM 2: VERTICAL ROW EXTENSION / CONCATENATION (ALL N1, N2, t, k, v)
    ========================================================================= -/

theorem ca_vertical_concat_preserves {N1 N2 t k v : Nat}
    (A : Fin N1 -> Fin k -> Fin v) (B : Fin N2 -> Fin k -> Fin v)
    (hA : IsCA N1 t k v A) :
    IsCA (N1 + N2) t k v (fun r c =>
      if h : r.val < N1 then A ⟨r.val, h⟩ c else B ⟨r.val - N1, by omega⟩ c) := by
  intro cols hinj pat
  rcases hA cols hinj pat with ⟨r, hr⟩
  refine ⟨⟨r.val, by omega⟩, ?_⟩
  intro i
  simp [r.isLt, hr i]

/-! =========================================================================
    THEOREM 3: EXACT COLUMN-EXTENSION REDUCTION (THE WAVE 8 ENGINE THEOREM!)
    ========================================================================= -/

/-- A `t`-tuple of columns `cols : Fin t -> Fin (k + 1)` contains the new column `k`. -/
def UsesNewCol {t k : Nat} (cols : Fin t -> Fin (k + 1)) : Prop :=
  exists i : Fin t, (cols i).val = k

theorem ca_column_extension_reduction {N d t k v : Nat}
    (A : Fin N -> Fin k -> Fin v) (hA : IsCA N t k v A)
    (A' : Fin (N + d) -> Fin (k + 1) -> Fin v)
    (hblock : forall (r : Fin N) (c : Fin k),
      A' ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = A r c) :
    IsCA (N + d) t (k + 1) v A' <->
    (forall (cols : Fin t -> Fin (k + 1)),
      (forall i j : Fin t, cols i = cols j -> i = j) ->
      UsesNewCol cols ->
      forall (pat : Fin t -> Fin v),
        exists r : Fin (N + d), forall i : Fin t, A' r (cols i) = pat i) := by
  constructor
  · intro hAll cols hinj _ pat
    exact hAll cols hinj pat
  · intro hBoundary cols hinj pat
    by_cases huses : UsesNewCol cols
    · exact hBoundary cols hinj huses pat
    · -- None of the t columns equals k => all t columns are strictly < k => covered by A!
      have hlt : forall i : Fin t, (cols i).val < k := by
        intro i
        have hle := (cols i).isLt
        have hne : (cols i).val ≠ k := fun heq => huses ⟨i, heq⟩
        omega
      let cols0 : Fin t -> Fin k := fun i => ⟨(cols i).val, hlt i⟩
      have hinj0 : forall i j : Fin t, cols0 i = cols0 j -> i = j := by
        intro i j heq
        have hv := congrArg Fin.val heq
        dsimp [cols0] at hv
        exact hinj i j (Fin.ext hv)
      rcases hA cols0 hinj0 pat with ⟨r, hr⟩
      refine ⟨⟨r.val, by omega⟩, ?_⟩
      intro i
      have hcol_eq : cols i = ⟨(cols0 i).val, by omega⟩ := Fin.ext rfl
      rw [hcol_eq, hblock r (cols0 i)]
      exact hr i

/-! =========================================================================
    THEOREM 4: UNIVERSAL RECURSIVE PIGEONHOLE LOWER BOUND
               v * CAN(t, k, v) <= CAN(t + 1, k + 1, v)
    ========================================================================= -/

/-- Sum of a function over `Fin m`. -/
def sumFin {m : Nat} (f : Fin m -> Nat) : Nat :=
  ((List.finRange m).map f).sum

/-- Count of rows in `Fin N` where column `0` equals symbol `s`. -/
def col0Count {N k v : Nat} (A : Fin N -> Fin (k + 1) -> Fin v) (s : Fin v) : Nat :=
  (List.finRange N).countP (fun r => decide (A r ⟨0, Nat.zero_lt_succ k⟩ = s))

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α -> Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_swap {α β : Type} (la : List α) (lb : List β) (f : α -> β -> Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction lb with
    | nil => rfl
    | cons b tb ihb => rw [List.map_cons, List.sum_cons, ← ihb]; rfl
  | cons a ta iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    rw [← list_sum_map_add]

private theorem list_countP_eq_sum {α : Type} (l : List α) (p : α -> Bool) :
    l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp <;> omega

private theorem sum_col0Count_eq_N {N k v : Nat} (A : Fin N -> Fin (k + 1) -> Fin v) :
    sumFin (col0Count A) = N := by
  dsimp [sumFin, col0Count]
  have h1 : (List.finRange v).map (col0Count A) =
      (List.finRange v).map (fun s => ((List.finRange N).map (fun r => if decide (A r ⟨0, Nat.zero_lt_succ k⟩ = s) then 1 else 0)).sum) := by
    apply List.map_congr_left
    intro s _
    exact list_countP_eq_sum _ _
  rw [h1]
  rw [list_sum_swap]
  have hrow : forall r : Fin N,
      ((List.finRange v).map (fun s => if decide (A r ⟨0, Nat.zero_lt_succ k⟩ = s) then 1 else 0)).sum = 1 := by
    intro r
    rw [← list_countP_eq_sum, List.countP_eq_length_filter]
    let target := A r ⟨0, Nat.zero_lt_succ k⟩
    have hmem : target ∈ (List.finRange v).filter (fun s => decide (target = s)) := by
      simp [List.mem_filter]
    have hnd : ((List.finRange v).filter (fun s => decide (target = s))).Nodup :=
      (List.nodup_finRange v).filter _
    cases hl : (List.finRange v).filter (fun s => decide (target = s)) with
    | nil => rw [hl] at hmem; simp at hmem
    | cons a t =>
      have ha : target = a := by
        have : a ∈ (List.finRange v).filter (fun s => decide (target = s)) := by rw [hl]; simp
        simp [List.mem_filter] at this; exact this
      cases t with
      | nil => rfl
      | cons b t2 =>
        have hb : target = b := by
          have : b ∈ (List.finRange v).filter (fun s => decide (target = s)) := by rw [hl]; simp
          simp [List.mem_filter] at this; exact this
        rw [hl] at hnd
        simp [ha.symm.trans hb] at hnd
  have hmap : (List.finRange N).map (fun r =>
      ((List.finRange v).map (fun s => if decide (A r ⟨0, Nat.zero_lt_succ k⟩ = s) then 1 else 0)).sum) =
      List.replicate N 1 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      exact hrow ⟨i, by simp at h2; exact h2⟩
  rw [hmap]
  clear hmap hrow h1 A
  induction N with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]; omega

/-- Average-value Pigeonhole Principle: if `v >= 1` and `sum_{s : Fin v} f s = N`,
    then some `s : Fin v` satisfies `v * f s <= N`. -/
private theorem exists_le_avg {v N : Nat} (hv : 1 <= v) (f : Fin v -> Nat)
    (hsum : sumFin f = N) : exists s : Fin v, v * f s <= N := by
  by_cases h : exists s : Fin v, v * f s <= N
  · exact h
  · exfalso
    have hgt : forall s : Fin v, N < v * f s := by
      intro s
      have hns : ¬(v * f s <= N) := fun hs => h ⟨s, hs⟩
      omega
    have hsum_gt : forall (l : List (Fin v)),
        l.length * N + l.length <= v * (l.map f).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := hgt a
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
    have hfin := hsum_gt (List.finRange v)
    simp only [List.length_finRange] at hfin
    dsimp [sumFin] at hsum
    rw [hsum] at hfin
    omega

/-- **UNIVERSAL RECURSIVE PIGEONHOLE DERIVED-SECTION THEOREM**:
    From ANY `CA(N; t + 1, k + 1, v)` with `v >= 1`, there exists a symbol `s : Fin v`
    and a derived covering array `CA(M; t, k, v)` on the remaining `k` columns with
    `v * M <= N` (proving `v * CAN(t, k, v) <= CAN(t + 1, k + 1, v)` universally!). -/
theorem ca_pigeonhole_derived_section {N t k v : Nat} (hv : 1 <= v)
    (A : Fin N -> Fin (k + 1) -> Fin v) (hA : IsCA N (t + 1) (k + 1) v A) :
    exists (M : Nat) (D : Fin M -> Fin k -> Fin v), v * M <= N /\ IsCA M t k v D := by
  rcases exists_le_avg hv (col0Count A) (sum_col0Count_eq_N A) with ⟨s, hs_le⟩
  let rows := (List.finRange N).filter (fun r => decide (A r ⟨0, Nat.zero_lt_succ k⟩ = s))
  have hlen : rows.length = col0Count A s := by
    dsimp [rows, col0Count]
    rw [List.countP_eq_length_filter]
  let D : Fin rows.length -> Fin k -> Fin v := fun i c =>
    A (rows[i.val]'i.isLt) ⟨c.val + 1, by omega⟩
  refine ⟨rows.length, D, by rw [hlen]; exact hs_le, ?_⟩
  intro cols hinj pat
  -- Lift (cols, pat) to (t + 1)-tuple with column 0 fixed to symbol s
  let cols' : Fin (t + 1) -> Fin (k + 1) := fun i =>
    if h : i.val = 0 then ⟨0, Nat.zero_lt_succ k⟩
    else ⟨(cols ⟨i.val - 1, by omega⟩).val + 1, by have := (cols ⟨i.val - 1, by omega⟩).isLt; omega⟩
  let pat' : Fin (t + 1) -> Fin v := fun i =>
    if h : i.val = 0 then s else pat ⟨i.val - 1, by omega⟩
  have hinj' : forall i j : Fin (t + 1), cols' i = cols' j -> i = j := by
    intro i j heq
    dsimp [cols'] at heq
    split at heq <;> split at heq
    · rename_i h1 h2; exact Fin.ext (h1.trans h2.symm)
    · have := congrArg Fin.val heq; simp at this
    · have := congrArg Fin.val heq; simp at this
    · rename_i h1 h2
      have hval := congrArg Fin.val heq
      simp at hval
      have hsub := hinj ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (Fin.ext hval)
      have hsv := congrArg Fin.val hsub
      simp at hsv
      exact Fin.ext (by omega)
  rcases hA cols' hinj' pat' with ⟨r, hr⟩
  have hr0 : A r ⟨0, Nat.zero_lt_succ k⟩ = s := by
    have := hr ⟨0, Nat.zero_lt_succ t⟩
    dsimp [cols', pat'] at this
    exact this
  have hrmem : r ∈ rows := by
    dsimp [rows]
    rw [List.mem_filter]
    exact ⟨List.mem_finRange r, decide_eq_true hr0⟩
  rcases List.mem_iff_getElem.mp hrmem with ⟨idx, hidx, hr_eq⟩
  refine ⟨⟨idx, hidx⟩, ?_⟩
  intro i
  dsimp [D]
  rw [hr_eq]
  have hri := hr ⟨i.val + 1, by omega⟩
  dsimp [cols', pat'] at hri
  exact hri

/-! =========================================================================
    LITERAL BROKEN-MODEL NEGATIVE CONTROLS (4/4)
    ========================================================================= -/

/-- Broken model 1: Constant 0-matrix fails `IsCA 1 1 1 2` (cannot cover symbol 1). -/
theorem neg_ctrl_const_zero_fails :
    ¬ IsCA 1 1 1 2 (fun _ _ => ⟨0, by decide⟩) := by
  intro h
  rcases h (fun _ => ⟨0, by decide⟩) (fun i j _ => Fin.ext (by omega)) (fun _ => ⟨1, by decide⟩) with ⟨r, hr⟩
  have h0 := hr ⟨0, by decide⟩
  have := congrArg Fin.val h0
  simp at this

/-- Broken model 2: Zero rows cannot form a `CA(0; 1, 1, 2)`. -/
theorem neg_ctrl_zero_rows_fails :
    ¬ IsCA 0 1 1 2 (fun r _ => Fin.elim0 r) := by
  intro h
  rcases h (fun _ => ⟨0, by decide⟩) (fun i j _ => Fin.ext (by omega)) (fun _ => ⟨0, by decide⟩) with ⟨r, _⟩
  exact Fin.elim0 r

/-- Broken model 3: Derived-section bound refutes `CA(3; 2, 2, 2)` (since `2 * 2 = 4 > 3`). -/
theorem neg_ctrl_ca_3_2_2_2_impossible (A : Fin 3 -> Fin 2 -> Fin 2) :
    ¬ IsCA 3 2 2 2 A := by
  intro hA
  rcases ca_pigeonhole_derived_section (by decide) A hA with ⟨M, D, hle, hD⟩
  -- M <= 1, so D cannot cover both symbols 0 and 1 in column 0!
  rcases hD (fun _ => ⟨0, by decide⟩) (fun i j _ => Fin.ext (by omega)) (fun _ => ⟨0, by decide⟩) with ⟨r0, hr0⟩
  rcases hD (fun _ => ⟨0, by decide⟩) (fun i j _ => Fin.ext (by omega)) (fun _ => ⟨1, by decide⟩) with ⟨r1, hr1⟩
  have heq : r0 = r1 := Fin.ext (by omega)
  rw [heq] at hr0
  have h0 := hr0 ⟨0, by decide⟩
  have h1 := hr1 ⟨0, by decide⟩
  rw [h0] at h1
  have := congrArg Fin.val h1
  simp at this

/-- Broken model 4: Identical-columns extension fails `IsCA N 2 2 2` (cannot cover `(0, 1)`). -/
theorem neg_ctrl_duplicate_col_fails (N : Nat) (col0 : Fin N -> Fin 2) :
    ¬ IsCA N 2 2 2 (fun r _ => col0 r) := by
  intro h
  let cols : Fin 2 -> Fin 2 := fun i => i
  let pat : Fin 2 -> Fin 2 := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  rcases h cols (fun _ _ heq => heq) pat with ⟨r, hr⟩
  have h0 := hr ⟨0, by decide⟩
  have h1 := hr ⟨1, by decide⟩
  dsimp [cols, pat] at h0 h1
  rw [h0] at h1
  have := congrArg Fin.val h1
  simp at this

#print axioms ca_column_projection_monotone
#print axioms ca_vertical_concat_preserves
#print axioms ca_column_extension_reduction
#print axioms ca_pigeonhole_derived_section
#print axioms neg_ctrl_const_zero_fails
#print axioms neg_ctrl_zero_rows_fails
#print axioms neg_ctrl_ca_3_2_2_2_impossible
#print axioms neg_ctrl_duplicate_col_fails

end CoveringArrayCompositionW8
