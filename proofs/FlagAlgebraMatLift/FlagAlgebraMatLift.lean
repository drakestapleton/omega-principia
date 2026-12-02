import FlagAlgebraCore
import FlagAlgebraBridge
import FlagAlgebraLifting
import FlagAlgebraK5
import FlagAlgebraPSD

/-!
# Universal Finite-`n` Matrix Flag-Algebra Lifting Engine (`FlagAlgebraMatLift`)

Generalizes `FlagAlgebraLifting` from rank-1 weight lists to arbitrary exact integer
positive semidefinite matrices `M : Nat → Nat → Int` (`∀ x, ∑_{i<N} ∑_{j<N} M i j * x i * x j ≥ 0`),
eliminating all rank-1 eigenvector rounding loss while keeping exact `O(1)`-lookup evaluation
independent of matrix rank.

Zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only.
-/

namespace FlagAlgebra

/-! ## Section 1: Commuting `sumInjFrom` with `listSum` & Indicator Decomposition -/

theorem sumInjFrom_listSum_comm (n : Nat) :
    ∀ (k : Nat) (used : List (Fin n)) (l : List Nat) (F : Nat → (Fin k → Fin n) → Int),
      sumInjFrom n k used (fun f => listSum l (fun i => F i f)) =
      listSum l (fun i => sumInjFrom n k used (fun f => F i f))
  | _, _, [], _ => by
    -- sumInjFrom of 0 is 0
    rename_i k used F
    have hz : sumInjFrom n k used (fun _ => (0 : Int)) = 0 := by
      clear F
      induction k generalizing used with
      | zero => rfl
      | succ k ih =>
        simp only [sumInjFrom]
        have h1 : listSum ((List.finRange n).filter (fun x => !used.contains x))
            (fun a => sumInjFrom n k (a :: used) (fun _ => (0 : Int))) =
            listSum ((List.finRange n).filter (fun x => !used.contains x)) (fun _ => 0) :=
          listSum_congr _ _ _ (fun a _ => ih (a :: used))
        rw [h1, listSum_const]; omega
    simpa [listSum] using hz
  | k, used, x :: xs, F => by
    simp only [listSum]
    rw [sumInjFrom_add, sumInjFrom_listSum_comm n k used xs F]

theorem indicator_lookup_eq (N : Nat) (g : Nat → Int) (idx : Nat) (hidx : idx < N) :
    listSum (List.range N) (fun i => g i * (if idx == i then 1 else 0)) = g idx := by
  have haux : ∀ (l : List Nat), l.Nodup → idx ∈ l →
      listSum l (fun i => g i * (if idx == i then 1 else 0)) = g idx := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [listSum]
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hix | hxs
      · subst hix
        simp only [beq_self_eq_true, ↓reduceIte, Int.mul_one]
        have hz : listSum xs (fun i => g i * if idx == i then 1 else 0) = 0 := by
          have := listSum_congr xs (fun i => g i * if idx == i then 1 else 0) (fun _ => 0) (fun y hy => by
            have hbf : (idx == y) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hy))
            simp [hbf])
          rw [this, listSum_const]; omega
        omega
      · have hbf : (idx == x) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hxs))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
        exact ih hnd.2 hxs
  exact haux (List.range N) List.nodup_range (List.mem_range.mpr hidx)

/-! ## Section 2: Matrix Cauchy-Schwarz / PSD Flag-Algebra Lifting -/

theorem mat_cauchy_schwarz_sq (n t s N : Nat)
    (isType : (Fin t → Fin n) → Bool)
    (flagId : (Fin t → Fin n) → (Fin s → Fin n) → Nat)
    (hId : ∀ θ α, flagId θ α < N)
    (M : Nat → Nat → Int)
    (B : Int) (hB_nn : 0 ≤ B)
    (hBnd : ∀ i, i < N → ∀ j, j < N → -B ≤ M i j ∧ M i j ≤ B)
    (hPSD : ∀ x : Nat → Int,
      0 ≤ listSum (List.range N) (fun i => listSum (List.range N) (fun j => M i j * x i * x j))) :
    sumInj n t (fun θ =>
      if isType θ then
        sumInjFrom n s (tupleToList θ) (fun α =>
          sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun β =>
            M (flagId θ α) (flagId θ β)))
      else 0) ≥
    - ((fallingFact n t : Int) *
       ((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
        (fallingFact (n - t) (s + s) : Int)) * B) := by
  unfold sumInj
  have houter : ∀ θ : Fin t → Fin n, (tupleToList θ ++ []).Nodup →
      - (((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
          (fallingFact (n - t) (s + s) : Int)) * B) ≤
      (if isType θ then
        sumInjFrom n s (tupleToList θ) (fun α =>
          sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun β =>
            M (flagId θ α) (flagId θ β)))
      else 0) := by
    intro θ hndθ
    have hndθ' : (tupleToList θ).Nodup := by simpa using hndθ
    have hlenθ : (tupleToList θ).length = t := tupleToList_length θ
    cases hty : isType θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hff : fallingFact (n - t) (s + s) ≤ fallingFact (n - t) s * fallingFact (n - t) s := by
        rw [fallingFact_add]
        have hmono : ∀ a b k, a ≤ b → fallingFact a k ≤ fallingFact b k := by
          intro a b k hab; induction k generalizing a b with
          | zero => exact Nat.le_refl 1
          | succ k ih =>
            simp only [fallingFact]
            exact Nat.mul_le_mul hab (ih (a - 1) (b - 1) (by omega))
        exact Nat.mul_le_mul_left _ (hmono (n - t - s) (n - t) s (by omega))
      have hdiff_nn : 0 ≤ (fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
          (fallingFact (n - t) (s + s) : Int) := by
        have : (fallingFact (n - t) (s + s) : Int) ≤
            (fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) := by
          exact_mod_cast hff
        omega
      have hprod_nn : 0 ≤ ((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
          (fallingFact (n - t) (s + s) : Int)) * B := Int.mul_nonneg hdiff_nn hB_nn
      omega
    · simp only [↓reduceIte]
      -- Define flag multiplicity vector x i = #{α : flagId θ α == i}
      let x : Nat → Int := fun i => sumInjFrom n s (tupleToList θ) (fun α => if flagId θ α == i then 1 else 0)
      have hpsd_x : 0 ≤ listSum (List.range N) (fun i => listSum (List.range N) (fun j => M i j * x i * x j)) :=
        hPSD x
      -- Show ∑_α ∑_β M (flagId θ α) (flagId θ β) = ∑_i ∑_j M i j * x i * x j ≥ 0!
      have hquad_eq : sumInjFrom n s (tupleToList θ) (fun α =>
            sumInjFrom n s (tupleToList θ) (fun β => M (flagId θ α) (flagId θ β))) =
          listSum (List.range N) (fun i => listSum (List.range N) (fun j => M i j * x i * x j)) := by
        have hpoint : ∀ α β, M (flagId θ α) (flagId θ β) =
            listSum (List.range N) (fun i =>
              listSum (List.range N) (fun j =>
                M i j * (if flagId θ α == i then 1 else 0) * (if flagId θ β == j then 1 else 0))) := by
          intro α β
          have h1 : listSum (List.range N) (fun j =>
                M (flagId θ α) j * (if flagId θ β == j then 1 else 0)) = M (flagId θ α) (flagId θ β) :=
            indicator_lookup_eq N (fun j => M (flagId θ α) j) (flagId θ β) (hId θ β)
          have h2 : listSum (List.range N) (fun i =>
                (listSum (List.range N) (fun j => M i j * (if flagId θ β == j then 1 else 0))) *
                (if flagId θ α == i then 1 else 0)) =
              listSum (List.range N) (fun j => M (flagId θ α) j * (if flagId θ β == j then 1 else 0)) :=
            indicator_lookup_eq N
              (fun i => listSum (List.range N) (fun j => M i j * (if flagId θ β == j then 1 else 0)))
              (flagId θ α) (hId θ α)
          rw [← h1, ← h2]
          apply listSum_congr; intro i _
          rw [← listSum_mul_right]
          apply listSum_congr; intro j _
          rw [Int.mul_assoc (M i j), Int.mul_comm (if flagId θ β == j then (1 : Int) else 0),
              ← Int.mul_assoc (M i j)]
        calc sumInjFrom n s (tupleToList θ) (fun α =>
              sumInjFrom n s (tupleToList θ) (fun β => M (flagId θ α) (flagId θ β)))
            = sumInjFrom n s (tupleToList θ) (fun α =>
                sumInjFrom n s (tupleToList θ) (fun β =>
                  listSum (List.range N) (fun i =>
                    listSum (List.range N) (fun j =>
                      M i j * (if flagId θ α == i then 1 else 0) * (if flagId θ β == j then 1 else 0))))) := by
              apply sumInjFrom_congr_fun; intro α
              apply sumInjFrom_congr_fun; intro β
              exact hpoint α β
          _ = sumInjFrom n s (tupleToList θ) (fun α =>
                listSum (List.range N) (fun i =>
                  listSum (List.range N) (fun j =>
                    sumInjFrom n s (tupleToList θ) (fun β =>
                      M i j * (if flagId θ α == i then 1 else 0) * (if flagId θ β == j then 1 else 0))))) := by
              apply sumInjFrom_congr_fun; intro α
              rw [sumInjFrom_listSum_comm]
              apply listSum_congr; intro i _
              rw [sumInjFrom_listSum_comm]
          _ = listSum (List.range N) (fun i =>
                listSum (List.range N) (fun j =>
                  sumInjFrom n s (tupleToList θ) (fun α =>
                    sumInjFrom n s (tupleToList θ) (fun β =>
                      M i j * (if flagId θ α == i then 1 else 0) * (if flagId θ β == j then 1 else 0))))) := by
              rw [sumInjFrom_listSum_comm]
              apply listSum_congr; intro i _
              rw [sumInjFrom_listSum_comm]
          _ = listSum (List.range N) (fun i => listSum (List.range N) (fun j => M i j * x i * x j)) := by
              apply listSum_congr; intro i _
              apply listSum_congr; intro j _
              have hstep1 : sumInjFrom n s (tupleToList θ) (fun α =>
                    sumInjFrom n s (tupleToList θ) (fun β =>
                      M i j * (if flagId θ α == i then 1 else 0) * (if flagId θ β == j then 1 else 0))) =
                  sumInjFrom n s (tupleToList θ) (fun α =>
                    (M i j * (if flagId θ α == i then 1 else 0)) * x j) := by
                apply sumInjFrom_congr_fun; intro α
                rw [sumInjFrom_mul_left]
              rw [hstep1]
              have hstep2 : sumInjFrom n s (tupleToList θ) (fun α => (M i j * (if flagId θ α == i then 1 else 0)) * x j) =
                  (M i j * x j) * x i := by
                have hcomm : sumInjFrom n s (tupleToList θ) (fun α => (M i j * (if flagId θ α == i then 1 else 0)) * x j) =
                    sumInjFrom n s (tupleToList θ) (fun α => (M i j * x j) * (if flagId θ α == i then 1 else 0)) := by
                  apply sumInjFrom_congr_fun; intro α
                  rw [Int.mul_assoc (M i j), Int.mul_comm (if flagId θ α == i then (1 : Int) else 0) (x j),
                      ← Int.mul_assoc (M i j)]
                rw [hcomm, sumInjFrom_mul_left]
              rw [hstep2, Int.mul_assoc (M i j), Int.mul_comm (x j) (x i), ← Int.mul_assoc]
      -- Bound diagSum - disjointSum via sumInjFrom_subset_bound
      have hdiff : sumInjFrom n s (tupleToList θ) (fun α =>
            sumInjFrom n s (tupleToList θ) (fun β => M (flagId θ α) (flagId θ β)) -
            sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun β => M (flagId θ α) (flagId θ β))) ≤
          ((fallingFact (n - t) s : Int) *
           ((fallingFact (n - t) s : Int) - (fallingFact (n - t - s) s : Int))) * B := by
        have hstep := sumInjFrom_le_nodup n s (tupleToList θ)
          (fun α => sumInjFrom n s (tupleToList θ) (fun β => M (flagId θ α) (flagId θ β)) -
                    sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun β => M (flagId θ α) (flagId θ β)))
          (fun _ => ((fallingFact (n - t) s : Int) - (fallingFact (n - t - s) s : Int)) * B)
          hndθ' (fun α hndα => by
            have hb := sumInjFrom_subset_bound n s (tupleToList θ) (tupleToList α ++ tupleToList θ)
              (fun β => M (flagId θ α) (flagId θ β)) B hndθ' hndα
              (fun z hz => List.mem_append_right _ hz)
              (fun β => (hBnd (flagId θ α) (hId θ α) (flagId θ β) (hId θ β)).2)
            have hl1 : (tupleToList θ).length = t := hlenθ
            have hl2 : (tupleToList α ++ tupleToList θ).length = s + t := by
              rw [List.length_append, tupleToList_length, hlenθ]
            rw [hl1, hl2] at hb
            have hsub : n - (s + t) = n - t - s := by omega
            rw [hsub] at hb
            exact hb)
        rw [sumInjFrom_const n s (tupleToList θ) _ hndθ', hlenθ, ← Int.mul_assoc] at hstep
        exact hstep
      rw [sumInjFrom_sub, hquad_eq] at hdiff
      have hff_eq : (fallingFact (n - t) (s + s) : Int) =
          (fallingFact (n - t) s : Int) * (fallingFact (n - t - s) s : Int) := by
        rw [fallingFact_add]; exact Int.natCast_mul ..
      rw [hff_eq, ← Int.mul_sub]
      omega
  have htot := sumInjFrom_le_nodup n t [] _ _ List.nodup_nil houter
  rw [sumInjFrom_const n t [] _ List.nodup_nil] at htot
  simp only [List.length_nil, Nat.sub_zero] at htot
  have hneg : (fallingFact n t : Int) *
      (- (((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
          (fallingFact (n - t) (s + s) : Int)) * B)) =
      - ((fallingFact n t : Int) *
         ((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
          (fallingFact (n - t) (s + s) : Int)) * B) := by
    rw [Int.mul_neg, Int.mul_assoc]
  rw [hneg] at htot
  exact htot

/-! ## Section 3: `MatBlock` Structure & Exact Lifting to `TwoColoring n` -/

/-- A certified exact integer PSD flag-algebra matrix block for any of the 4 `N=8` families! -/
structure MatBlock where
  fam : FlagFam
  typeMask : Nat
  N : Nat
  mapFn : Nat → Nat
  M : Nat → Nat → Int
  M_max : Int
  hMap : ∀ m, mapFn m < N
  hMmax : 0 ≤ M_max
  hBnd : ∀ i, i < N → ∀ j, j < N → -M_max ≤ M i j ∧ M i j ≤ M_max
  hPSD : ∀ x : Nat → Int,
    0 ≤ listSum (List.range N) (fun i => listSum (List.range N) (fun j => M i j * x i * x j))

/-- Extract the raw extension mask for a family (independent of weights). -/
def rawExtMask {n : Nat} (G : TwoColoring n) :
    (fam : FlagFam) → (Fin fam.t → Fin n) → (Fin fam.s → Fin n) → Nat
  | .fam04, _, u => mask4 G u
  | .fam25, r, u => extMask25 G r u
  | .fam46, r, u => extMask46 G r u
  | .fam67, r, u => extMask67 G r u

def rawTypeMatch {n : Nat} (G : TwoColoring n) (typeMask : Nat) :
    (fam : FlagFam) → (Fin fam.t → Fin n) → Bool
  | .fam04, _ => true
  | .fam25, r => G.adj (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)
  | .fam46, r => decide (mask4 G r = typeMask)
  | .fam67, r => decide (mask6 G r = typeMask)

theorem rawExtMask_induced8 {n : Nat} (G : TwoColoring n) (h : Fin 8 → Fin n)
    (fam : FlagFam) (r : Fin fam.t → Fin 8) (u : Fin fam.s → Fin 8) :
    rawExtMask (induced8 G h) fam r u = rawExtMask G fam (fun i => h (r i)) (fun i => h (u i)) := by
  cases fam <;> rfl

theorem rawTypeMatch_induced8 {n : Nat} (G : TwoColoring n) (h : Fin 8 → Fin n)
    (typeMask : Nat) (fam : FlagFam) (r : Fin fam.t → Fin 8) :
    rawTypeMatch (induced8 G h) typeMask fam r = rawTypeMatch G typeMask fam (fun i => h (r i)) := by
  cases fam <;> rfl

/-- Evaluate a `MatBlock` at a fixed 8-vertex ordering `H`. -/
def quadMat8 (blk : MatBlock) (H : TwoColoring 8) : Int :=
  let t := blk.fam.t
  let s := blk.fam.s
  let r : Fin t → Fin 8 := fun i => ⟨i.val, by have := blk.fam.t_add_2s; omega⟩
  let u1 : Fin s → Fin 8 := fun i => ⟨t + i.val, by have := blk.fam.t_add_2s; omega⟩
  let u2 : Fin s → Fin 8 := fun i => ⟨t + s + i.val, by have := blk.fam.t_add_2s; omega⟩
  if rawTypeMatch H blk.typeMask blk.fam r then
    blk.M (blk.mapFn (rawExtMask H blk.fam r u1)) (blk.mapFn (rawExtMask H blk.fam r u2))
  else 0

/-- Symmetrized over all `8! = 40320` vertex permutations of `H`. -/
def quadMatSym8 (blk : MatBlock) (H : TwoColoring 8) : Int :=
  sumInj 8 8 (fun σ => quadMat8 blk (induced8 H σ))

/-- Symmetrized over both `8!` vertex permutations and color swap `H ↔ H.comp`. -/
def quadMatSym8Color (blk : MatBlock) (H : TwoColoring 8) : Int :=
  quadMatSym8 blk H + quadMatSym8 blk H.comp

theorem quadMatSym8_iso (blk : MatBlock) {H1 H2 : TwoColoring 8} (hiso : Iso8 H1 H2) :
    quadMatSym8 blk H1 = quadMatSym8 blk H2 := by
  rcases hiso with ⟨π, πinv, hinv1, hinv2, hpres⟩
  unfold quadMatSym8
  rw [← sumInj_bij_codomain 8 8 π πinv hinv1 hinv2 (fun σ => quadMat8 blk (induced8 H2 σ))]
  apply sumInjFrom_congr_fun
  intro σ
  have heq : induced8 H1 σ = induced8 H2 (fun i => π (σ i)) := by
    cases H1; cases H2
    simp only [induced8, TwoColoring.mk.injEq]
    funext i j; exact hpres (σ i) (σ j)
  rw [heq]

theorem quadMatSym8Color_isoOrComp (blk : MatBlock) {H1 H2 : TwoColoring 8}
    (h : IsoOrComp8 H1 H2) : quadMatSym8Color blk H1 = quadMatSym8Color blk H2 := by
  unfold quadMatSym8Color
  rcases h with hiso | hcomp
  · rw [quadMatSym8_iso blk hiso, quadMatSym8_iso blk (iso8_comp_of_iso8 hiso)]
  · have h1 := quadMatSym8_iso blk hcomp
    have h2 := quadMatSym8_iso blk (iso8_comp_of_iso8 hcomp)
    rw [comp_comp_eq] at h2
    omega

def matOverlapErr (blk : MatBlock) (n : Nat) : Int :=
  let t := blk.fam.t
  let s := blk.fam.s
  (fallingFact n t : Int) *
    ((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
     (fallingFact (n - t) (s + s) : Int)) * blk.M_max

theorem sumInj_quadMat8_ge (n : Nat) (G : TwoColoring n) (blk : MatBlock) :
    sumInj n 8 (fun h => quadMat8 blk (induced8 G h)) ≥ - matOverlapErr blk n := by
  have hts : blk.fam.t + (blk.fam.s + blk.fam.s) = 8 := blk.fam.t_add_2s
  unfold sumInj
  rw [← sumInjFrom_cast n hts [] (fun h => quadMat8 blk (induced8 G h))]
  rw [sumInjFrom_split n blk.fam.t (blk.fam.s + blk.fam.s) []]
  have hinner : sumInjFrom n blk.fam.t [] (fun r =>
      sumInjFrom n (blk.fam.s + blk.fam.s) (tupleToList r ++ []) (fun u12 =>
        quadMat8 blk (induced8 G (fun i => finAppend r u12 (Fin.cast hts.symm i))))) =
      sumInj n blk.fam.t (fun r =>
        if rawTypeMatch G blk.typeMask blk.fam r then
          sumInjFrom n blk.fam.s (tupleToList r) (fun u1 =>
            sumInjFrom n blk.fam.s (tupleToList u1 ++ tupleToList r) (fun u2 =>
              blk.M (blk.mapFn (rawExtMask G blk.fam r u1)) (blk.mapFn (rawExtMask G blk.fam r u2))))
        else 0) := by
    unfold sumInj
    apply sumInjFrom_congr_fun; intro r
    simp only [List.append_nil]
    rw [sumInjFrom_split n blk.fam.s blk.fam.s (tupleToList r)]
    cases htm : rawTypeMatch G blk.typeMask blk.fam r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hzero : ∀ u1 : Fin blk.fam.s → Fin n,
          sumInjFrom n blk.fam.s (tupleToList u1 ++ tupleToList r) (fun u2 =>
            quadMat8 blk (induced8 G (fun i => finAppend r (finAppend u1 u2) (Fin.cast hts.symm i)))) = 0 := by
        intro u1
        have hz2 : ∀ u2 : Fin blk.fam.s → Fin n,
            quadMat8 blk (induced8 G (fun i => finAppend r (finAppend u1 u2) (Fin.cast hts.symm i))) = 0 := by
          intro u2
          simp only [quadMat8]
          rw [rawTypeMatch_induced8]
          have hreq : (fun i : Fin blk.fam.t =>
              finAppend r (finAppend u1 u2) (Fin.cast hts.symm ⟨i.val, by have := blk.fam.t_add_2s; omega⟩)) = r := by
            funext i; simp only [Fin.cast, finAppend, i.isLt, ↓reduceDIte]
          rw [hreq, htm]; rfl
        rw [sumInjFrom_congr_fun n blk.fam.s _ _ (fun _ => 0) hz2]
        have hconst : ∀ (k : Nat) (used : List (Fin n)), sumInjFrom n k used (fun _ => (0 : Int)) = 0 := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro used; simp only [sumInjFrom]
            rw [listSum_congr _ _ (fun _ => 0) (fun a _ => ih (a :: used)), listSum_const]; omega
        exact hconst blk.fam.s _
      rw [sumInjFrom_congr_fun n blk.fam.s _ _ (fun _ => 0) hzero]
      have hconst : ∀ (k : Nat) (used : List (Fin n)), sumInjFrom n k used (fun _ => (0 : Int)) = 0 := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro used; simp only [sumInjFrom]
          rw [listSum_congr _ _ (fun _ => 0) (fun a _ => ih (a :: used)), listSum_const]; omega
      exact hconst blk.fam.s _
    · simp only [↓reduceIte]
      apply sumInjFrom_congr_fun; intro u1
      apply sumInjFrom_congr_fun; intro u2
      simp only [quadMat8]
      rw [rawTypeMatch_induced8, rawExtMask_induced8, rawExtMask_induced8]
      have hreq : (fun i : Fin blk.fam.t =>
          finAppend r (finAppend u1 u2) (Fin.cast hts.symm ⟨i.val, by have := blk.fam.t_add_2s; omega⟩)) = r := by
        funext i; simp only [Fin.cast, finAppend, i.isLt, ↓reduceDIte]
      have hu1eq : (fun i : Fin blk.fam.s =>
          finAppend r (finAppend u1 u2) (Fin.cast hts.symm ⟨blk.fam.t + i.val, by have := blk.fam.t_add_2s; omega⟩)) = u1 := by
        funext i
        have hnot : ¬(blk.fam.t + i.val < blk.fam.t) := by omega
        have hsub : blk.fam.t + i.val - blk.fam.t = i.val := by omega
        simp only [Fin.cast, finAppend, hnot, ↓reduceDIte, hsub, i.isLt]
      have hu2eq : (fun i : Fin blk.fam.s =>
          finAppend r (finAppend u1 u2) (Fin.cast hts.symm ⟨blk.fam.t + blk.fam.s + i.val, by have := blk.fam.t_add_2s; omega⟩)) = u2 := by
        funext i
        have hnot1 : ¬(blk.fam.t + blk.fam.s + i.val < blk.fam.t) := by omega
        have hsub1 : blk.fam.t + blk.fam.s + i.val - blk.fam.t = blk.fam.s + i.val := by omega
        have hnot2 : ¬(blk.fam.s + i.val < blk.fam.s) := by omega
        have hsub2 : blk.fam.s + i.val - blk.fam.s = i.val := by omega
        simp only [Fin.cast, finAppend, hnot1, hnot2, ↓reduceDIte, hsub1, hsub2]
      rw [hreq, hu1eq, hu2eq, htm]; rfl
  rw [hinner]
  exact mat_cauchy_schwarz_sq n blk.fam.t blk.fam.s blk.N
    (fun r => rawTypeMatch G blk.typeMask blk.fam r)
    (fun r u => blk.mapFn (rawExtMask G blk.fam r u))
    (fun r u => blk.hMap (rawExtMask G blk.fam r u))
    blk.M blk.M_max blk.hMmax blk.hBnd blk.hPSD

theorem quadMatSym8Color_lift (n : Nat) (G : TwoColoring n) (blk : MatBlock) :
    sumInj n 8 (fun h => quadMatSym8Color blk (induced8 G h)) ≥
    - (80640 * matOverlapErr blk n) := by
  have h1 : ∀ (G0 : TwoColoring n),
      sumInj n 8 (fun h => quadMatSym8 blk (induced8 G0 h)) =
      40320 * sumInj n 8 (fun h => quadMat8 blk (induced8 G0 h)) := by
    intro G0
    unfold quadMatSym8 sumInj
    rw [sumInjFrom_comm n 8 [] 8 8 [] (fun h σ => quadMat8 blk (induced8 (induced8 G0 h) σ))]
    have hperm : ∀ σ : Fin 8 → Fin 8, (tupleToList σ ++ []).Nodup →
        sumInjFrom n 8 [] (fun h => quadMat8 blk (induced8 (induced8 G0 h) σ)) =
        sumInjFrom n 8 [] (fun h => quadMat8 blk (induced8 G0 h)) := by
      intro σ hndσ
      have hndσ' : (tupleToList σ).Nodup := by simpa using hndσ
      have hinj : ∀ a b : Fin 8, σ a = σ b → a = b := by
        intro a b hab
        have hnodup_fn : ∀ {k : Nat} (f : Fin k → Fin 8), (tupleToList f).Nodup →
            ∀ x y : Fin k, f x = f y → x = y := by
          intro k f hnd; induction k with
          | zero => intro x; exact Fin.elim0 x
          | succ k ih =>
            simp only [tupleToList, List.nodup_cons] at hnd
            intro x y hxy
            cases x using Fin.cases with
            | zero =>
              cases y using Fin.cases with
              | zero => rfl
              | succ y' =>
                exfalso; apply hnd.1
                rw [hxy]
                have hmem : ∀ {m : Nat} (g : Fin m → Fin 8) (i : Fin m), g i ∈ tupleToList g := by
                  intro m g i; induction m with
                  | zero => exact Fin.elim0 i
                  | succ m ihm =>
                    cases i using Fin.cases with
                    | zero => exact List.mem_cons_self ..
                    | succ i' => exact List.mem_cons_of_mem _ (ihm (fun j => g j.succ) i')
                exact hmem (fun j => f j.succ) y'
            | succ x' =>
              cases y using Fin.cases with
              | zero =>
                exfalso; apply hnd.1
                rw [← hxy]
                have hmem : ∀ {m : Nat} (g : Fin m → Fin 8) (i : Fin m), g i ∈ tupleToList g := by
                  intro m g i; induction m with
                  | zero => exact Fin.elim0 i
                  | succ m ihm =>
                    cases i using Fin.cases with
                    | zero => exact List.mem_cons_self ..
                    | succ i' => exact List.mem_cons_of_mem _ (ihm (fun j => g j.succ) i')
                exact hmem (fun j => f j.succ) x'
              | succ y' =>
                congr 1; exact ih (fun j => f j.succ) hnd.2 x' y' hxy
        exact hnodup_fn σ hndσ' a b hab
      rcases inj_fin_exists_inv 8 σ hinj with ⟨σinv, h1inv, h2inv⟩
      have hre : sumInjFrom n 8 [] (fun h => quadMat8 blk (induced8 (induced8 G0 h) σ)) =
          sumInjFrom n 8 [] (fun h => quadMat8 blk (induced8 G0 (fun i => h (σ i)))) := rfl
      rw [hre]
      exact sumInj_perm n 8 σ σinv h1inv h2inv (fun h => quadMat8 blk (induced8 G0 h))
    have hconst_eq : sumInjFrom 8 8 [] (fun σ => sumInjFrom n 8 [] (fun h => quadMat8 blk (induced8 (induced8 G0 h) σ))) =
        sumInjFrom 8 8 [] (fun _ => sumInjFrom n 8 [] (fun h => quadMat8 blk (induced8 G0 h))) := by
      have hle1 := sumInjFrom_le_nodup 8 8 [] _ _ List.nodup_nil (fun σ hnd => Int.le_of_eq (hperm σ hnd))
      have hle2 := sumInjFrom_le_nodup 8 8 [] _ _ List.nodup_nil (fun σ hnd => Int.le_of_eq (hperm σ hnd).symm)
      omega
    rw [hconst_eq, sumInjFrom_const 8 8 [] _ List.nodup_nil]
    have hff8 : (fallingFact (8 - ([] : List (Fin 8)).length) 8 : Int) = 40320 := by
      simp only [List.length_nil, Nat.sub_zero]; decide
    rw [hff8]
  unfold quadMatSym8Color sumInj
  rw [sumInjFrom_add]
  have hcomp_eq : sumInj n 8 (fun h => quadMatSym8 blk (induced8 G h).comp) =
      sumInj n 8 (fun h => quadMatSym8 blk (induced8 G.comp h)) :=
    sumInj_congr_inj n 8 _ _ (fun h hinj => by rw [induced8_comp_eq G h hinj])
  unfold sumInj at hcomp_eq
  rw [hcomp_eq]
  have hg1_lift := h1 G
  have hg2_lift := h1 G.comp
  unfold sumInj at hg1_lift hg2_lift
  rw [hg1_lift, hg2_lift]
  have hg1 := sumInj_quadMat8_ge n G blk
  have hg2 := sumInj_quadMat8_ge n G.comp blk
  unfold sumInj at hg1 hg2
  omega

def evalMatBlocksSymColor (blks : List MatBlock) (H : TwoColoring 8) : Int :=
  listSum blks (fun blk => quadMatSym8Color blk H)

def totalMatOverlapErr (blks : List MatBlock) (n : Nat) : Int :=
  listSum blks (fun blk => matOverlapErr blk n)

theorem evalMatBlocksSymColor_isoOrComp (blks : List MatBlock) {H1 H2 : TwoColoring 8}
    (h : IsoOrComp8 H1 H2) : evalMatBlocksSymColor blks H1 = evalMatBlocksSymColor blks H2 := by
  unfold evalMatBlocksSymColor
  apply listSum_congr; intro blk _
  exact quadMatSym8Color_isoOrComp blk h

theorem sumInj_evalMatBlocksSymColor_ge (n : Nat) (G : TwoColoring n) (blks : List MatBlock) :
    sumInj n 8 (fun h => evalMatBlocksSymColor blks (induced8 G h)) ≥
    - (80640 * totalMatOverlapErr blks n) := by
  induction blks with
  | nil =>
    unfold evalMatBlocksSymColor totalMatOverlapErr listSum sumInj
    have hconst : ∀ (k : Nat) (used : List (Fin n)), sumInjFrom n k used (fun _ => (0 : Int)) = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro used; simp only [sumInjFrom]
        rw [listSum_congr _ _ (fun _ => 0) (fun a _ => ih (a :: used)), listSum_const]; omega
    rw [hconst 8 []]; omega
  | cons blk rest ih =>
    unfold evalMatBlocksSymColor totalMatOverlapErr at ih ⊢
    simp only [listSum]
    unfold sumInj at ih ⊢
    rw [sumInjFrom_add]
    have hb := quadMatSym8Color_lift n G blk
    unfold sumInj at hb
    omega

/-! ## Section 4: Master Universal Finite-`n` Ramsey Multiplicity Lower Bounds (`K_5` & `K_7`) -/

/-- **MASTER UNIVERSAL FINITE-`n` `K_5` MATRIX-FLAG-ALGEBRA THEOREM!**
    For ANY `n : Nat` and ANY 2-edge-coloring `G : TwoColoring n`, if every one of the 6,178
    color-swap classes of 8-vertex graphs satisfies
      `C_DEN * 6 * k5Ordered8 (Rep8 c) - evalMatBlocksSymColor blks (Rep8 c) ≥ C_NUM`,
    then unconditionally:
      `40320 * C_DEN * P(n - 5, 3) * monoK5Ordered G + 80640 * totalMatOverlapErr blks n ≥ C_NUM * P(n, 8)`.
    Dividing by `40320 * C_DEN * P(n, 8)` proves `k_5(G) / C(n, 5) ≥ C_NUM / (40320 * C_DEN) - O(1/n)`! -/
theorem mat_master_ramsey_k5_lower_bound
    (blks : List MatBlock)
    (C_DEN C_NUM : Int)
    (Rep8 : Fin 6178 → TwoColoring 8)
    (hComp : ∀ H : TwoColoring 8, ∃ c : Fin 6178, IsoOrComp8 H (Rep8 c))
    (hCert : ∀ c : Fin 6178,
      C_DEN * 6 * k5Ordered8 (Rep8 c) - evalMatBlocksSymColor blks (Rep8 c) ≥ C_NUM)
    (n : Nat) (G : TwoColoring n) :
    40320 * C_DEN * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G +
      80640 * totalMatOverlapErr blks n ≥ C_NUM * (fallingFact n 8 : Int) := by
  have hpt : ∀ h : Fin 8 → Fin n,
      C_NUM ≤ C_DEN * 6 * k5Ordered8 (induced8 G h) - evalMatBlocksSymColor blks (induced8 G h) := by
    intro h
    rcases hComp (induced8 G h) with ⟨c, hc⟩
    rw [k5Ordered8_isoOrComp hc, evalMatBlocksSymColor_isoOrComp blks hc]
    exact hCert c
  have hsum := sumInjFrom_le n 8 [] (fun _ => C_NUM)
    (fun h => C_DEN * 6 * k5Ordered8 (induced8 G h) - evalMatBlocksSymColor blks (induced8 G h)) hpt
  rw [sumInjFrom_const n 8 [] C_NUM List.nodup_nil] at hsum
  simp only [List.length_nil, Nat.sub_zero] at hsum
  rw [sumInjFrom_sub, sumInjFrom_mul_left] at hsum
  have hdc := double_count_K5_ordered n G
  have hsq := sumInj_evalMatBlocksSymColor_ge n G blks
  unfold sumInj at hdc hsq
  have hk5_scale : (C_DEN * 6) * sumInjFrom n 8 [] (fun h => k5Ordered8 (induced8 G h)) =
      40320 * C_DEN * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G := by
    rw [← hdc]
    have h1 : C_DEN * 6 * (6720 * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G) =
              C_DEN * (6 * 6720) * (fallingFact (n - 5) 3 : Int) * monoK5Ordered G := by
      simp only [Int.mul_assoc]
    have h2 : (6 : Int) * 6720 = 40320 := rfl
    have h3 : C_DEN * 40320 = 40320 * C_DEN := Int.mul_comm ..
    rw [h1, h2, h3]
  have hcomm_c : (fallingFact n 8 : Int) * C_NUM = C_NUM * (fallingFact n 8 : Int) := Int.mul_comm ..
  omega

/-- **MASTER UNIVERSAL FINITE-`n` `K_7` MATRIX-FLAG-ALGEBRA THEOREM!**
    For ANY `n : Nat` and ANY 2-edge-coloring `G : TwoColoring n`, if every one of the 6,178
    color-swap classes of 8-vertex graphs satisfies
      `C_DEN * 5040 * k7Count8 (Rep8 c) - evalMatBlocksSymColor blks (Rep8 c) ≥ C_NUM`,
    then unconditionally:
      `40320 * C_DEN * (n - 7) * monoK7Ordered G + 80640 * totalMatOverlapErr blks n ≥ C_NUM * P(n, 8)`.
    Dividing by `40320 * C_DEN * P(n, 8)` proves `k_7(G) / C(n, 7) ≥ C_NUM / (40320 * C_DEN) - O(1/n)`! -/
theorem mat_master_ramsey_k7_lower_bound
    (blks : List MatBlock)
    (C_DEN C_NUM : Int)
    (Rep8 : Fin 6178 → TwoColoring 8)
    (hComp : ∀ H : TwoColoring 8, ∃ c : Fin 6178, IsoOrComp8 H (Rep8 c))
    (hCert : ∀ c : Fin 6178,
      C_DEN * 5040 * k7Count8 (Rep8 c) - evalMatBlocksSymColor blks (Rep8 c) ≥ C_NUM)
    (n : Nat) (G : TwoColoring n) :
    40320 * C_DEN * (fallingFact (n - 7) 1 : Int) * monoK7Ordered G +
      80640 * totalMatOverlapErr blks n ≥ C_NUM * (fallingFact n 8 : Int) := by
  have hpt : ∀ h : Fin 8 → Fin n,
      C_NUM ≤ C_DEN * 5040 * k7Count8 (induced8 G h) - evalMatBlocksSymColor blks (induced8 G h) := by
    intro h
    rcases hComp (induced8 G h) with ⟨c, hc⟩
    rw [k7Count8_isoOrComp hc, evalMatBlocksSymColor_isoOrComp blks hc]
    exact hCert c
  have hsum := sumInjFrom_le n 8 [] (fun _ => C_NUM)
    (fun h => C_DEN * 5040 * k7Count8 (induced8 G h) - evalMatBlocksSymColor blks (induced8 G h)) hpt
  rw [sumInjFrom_const n 8 [] C_NUM List.nodup_nil] at hsum
  simp only [List.length_nil, Nat.sub_zero] at hsum
  rw [sumInjFrom_sub, sumInjFrom_mul_left] at hsum
  have hdc := double_count_K7 n G
  have hsq := sumInj_evalMatBlocksSymColor_ge n G blks
  unfold sumInj at hdc hsq
  have hk7_scale : (C_DEN * 5040) * sumInjFrom n 8 [] (fun h => k7Count8 (induced8 G h)) =
      40320 * C_DEN * (fallingFact (n - 7) 1 : Int) * monoK7Ordered G := by
    rw [← hdc]
    have hff1 : (fallingFact (n - 7) 1 : Int) = (n - 7 : Nat) := by simp [fallingFact]
    rw [hff1]
    have h1 : C_DEN * 5040 * (8 * (n - 7 : Nat) * monoK7Ordered G) =
              C_DEN * (5040 * 8) * (n - 7 : Nat) * monoK7Ordered G := by
      simp only [Int.mul_assoc]
    have h2 : (5040 : Int) * 8 = 40320 := rfl
    have h3 : C_DEN * 40320 = 40320 * C_DEN := Int.mul_comm ..
    rw [h1, h2, h3]
  have hcomm_c : (fallingFact n 8 : Int) * C_NUM = C_NUM * (fallingFact n 8 : Int) := Int.mul_comm ..
  omega

#print axioms mat_cauchy_schwarz_sq
#print axioms quadMatSym8Color_lift
#print axioms mat_master_ramsey_k5_lower_bound
#print axioms mat_master_ramsey_k7_lower_bound

end FlagAlgebra
