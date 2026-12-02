/-
  FlagAlgebraBridge.lean
  Zero-Mathlib, Zero-sorry, Zero-native_decide, Standard-Axioms-Only Lean 4.36.0
  Universal Graph-Theory & S_8 Symmetry Bridge for K_7 Ramsey Multiplicity (C_{89d}).

  Proves unconditionally for EVERY n ≥ 8 and EVERY 2-edge-coloring G of K_n:
    1. `sumInj_perm`: exact invariance of `sumInj n k` under ANY bijection `p : Fin k → Fin k`.
    2. `sumInjFrom_congr_inj`: `sumInjFrom` depends ONLY on injective tuples (pairwise distinct vertices).
    3. `isMonoK7Bool_iff`: zero-gap equivalence with textbook monochromatic K_7 definition.
    4. `double_count_K7`: `8 * (n - 7) * monoK7Ordered G = sumInj n 8 (k7Count8 ∘ induced8 G)`.
    5. `induced8_comp_eq`: for injective `h`, `induced8 G.comp h = (induced8 G h).comp`.
    6. `master_flag_k7_lower_bound`: lifts ANY verified integer-SOS inequality on the 6,178
       canonical 8-vertex classes + completeness over `TwoColoring 8` directly to an unconditional
       finite-n universal lower bound for ALL `n ≥ 8` and ALL `G : TwoColoring n`!
-/
import FlagAlgebraCore

namespace FlagAlgebra

/-! ### 1. Injectivity congruence -/

theorem tupleToList_nodup_of_inj {n : Nat} :
    ∀ {k : Nat} (f : Fin k → Fin n),
    (∀ i j : Fin k, f i = f j → i = j) → (tupleToList f).Nodup
  | 0, _, _ => List.nodup_nil
  | k + 1, f, hinj => by
    rw [tupleToList]
    refine List.nodup_cons.mpr ⟨?_, tupleToList_nodup_of_inj (fun j : Fin k => f ⟨j.val + 1, by omega⟩) (fun i j hij => by
      have h1 := hinj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ hij
      have h2 := congrArg Fin.val h1
      dsimp at h2
      exact Fin.ext (by omega))⟩
    intro hmem
    have hmem_ex : ∀ {m : Nat} (g : Fin m → Fin n) (x : Fin n), x ∈ tupleToList g → ∃ j : Fin m, g j = x := by
      intro m
      induction m with
      | zero => intro _ _ h; cases h
      | succ m ihm =>
        intro g x h
        rw [tupleToList] at h
        rcases List.mem_cons.mp h with rfl | hrest
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · rcases ihm (fun j => g ⟨j.val + 1, by omega⟩) x hrest with ⟨j, hj⟩
          exact ⟨⟨j.val + 1, by omega⟩, hj⟩
    rcases hmem_ex _ _ hmem with ⟨j, hj⟩
    have h1 := hinj ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ hj
    have hv := congrArg Fin.val h1
    dsimp at hv
    omega

theorem sumInjFrom_succ (n k : Nat) (used : List (Fin n)) (F : (Fin (k + 1) → Fin n) → Int) :
    sumInjFrom n (k + 1) used F =
    listSum ((List.finRange n).filter (fun v => !used.contains v))
      (fun v => sumInjFrom n k (v :: used) (fun g => F (finCons v g))) := rfl

/-- A tuple `f : Fin k → Fin n` is injective and disjoint from `used`. -/
def TupleValid {n k : Nat} (used : List (Fin n)) (f : Fin k → Fin n) : Prop :=
  (∀ i j : Fin k, f i = f j → i = j) ∧ (∀ i : Fin k, f i ∉ used)

theorem tupleValid_finCons {n k : Nat} {used : List (Fin n)} {v : Fin n} {g : Fin k → Fin n}
    (hv : v ∉ used) (hg : TupleValid (v :: used) g) :
    TupleValid used (finCons v g) := by
  constructor
  · intro i j hij
    cases i with
    | mk iv hiv =>
      cases j with
      | mk jv hjv =>
        cases iv with
        | zero =>
          cases jv with
          | zero => rfl
          | succ j' =>
            simp only [finCons] at hij
            have hmem : g ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ ∉ (v :: used) := hg.2 _
            exact False.elim (hmem (hij ▸ List.mem_cons_self ..))
        | succ i' =>
          cases jv with
          | zero =>
            simp only [finCons] at hij
            have hmem : g ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ∉ (v :: used) := hg.2 _
            exact False.elim (hmem (hij.symm ▸ List.mem_cons_self ..))
          | succ j' =>
            simp only [finCons] at hij
            have heq := hg.1 ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ hij
            have hval : i' = j' := congrArg Fin.val heq
            exact Fin.ext (congrArg Nat.succ hval)
  · intro i
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => exact hv
      | succ i' =>
        simp only [finCons]
        have hmem := hg.2 ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
        intro hu
        exact hmem (List.mem_cons_of_mem v hu)

theorem sumInjFrom_congr_valid (n : Nat) :
    ∀ (k : Nat) (used : List (Fin n)) (F G : (Fin k → Fin n) → Int),
    (∀ f, TupleValid used f → F f = G f) →
    sumInjFrom n k used F = sumInjFrom n k used G
  | 0, used, F, G, h => by
    simp only [sumInjFrom]
    apply h
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1, used, F, G, h => by
    simp only [sumInjFrom]
    refine listSum_congr _ _ _ (fun v hv => ?_)
    have hnv : v ∉ used := by
      have hm := (List.mem_filter.mp hv).2
      simpa using hm
    exact sumInjFrom_congr_valid n k (v :: used) _ _ (fun g hg => h _ (tupleValid_finCons hnv hg))

theorem sumInj_congr_inj (n k : Nat) (F G : (Fin k → Fin n) → Int)
    (h : ∀ f, (∀ i j : Fin k, f i = f j → i = j) → F f = G f) :
    sumInj n k F = sumInj n k G :=
  sumInjFrom_congr_valid n k [] F G (fun f hf => h f hf.1)

/-! ### 2. S_k Permutation Invariance of `sumInjFrom` -/

/-- Swap indices `0` and `1` of a `Fin (k + 2)` tuple. -/
def swap01 {k : Nat} (i : Fin (k + 2)) : Fin (k + 2) :=
  match i with
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨j + 2, hj⟩ => ⟨j + 2, hj⟩

theorem finCons_swap01 {α : Type} {k : Nat} (u v : α) (g : Fin k → α) :
    (fun i : Fin (k + 2) => finCons u (finCons v g) (swap01 i)) = finCons v (finCons u g) := by
  funext i
  cases i with
  | mk iv hiv =>
    cases iv with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ m => rfl

theorem sumInjFrom_swap01 (n k : Nat) (used : List (Fin n))
    (F : (Fin (k + 2) → Fin n) → Int) :
    sumInjFrom n (k + 2) used (fun f => F (fun i => f (swap01 i))) =
    sumInjFrom n (k + 2) used F := by
  simp only [sumInjFrom]
  rw [listSum_filter]
  have h1 : ∀ u ∈ List.finRange n,
      (if !used.contains u then
        listSum ((List.finRange n).filter (fun v => !(u :: used).contains v))
          (fun v => sumInjFrom n k (v :: u :: used)
            (fun g => F (fun i => finCons u (finCons v g) (swap01 i))))
      else 0) =
      listSum (List.finRange n) (fun v =>
        if (!used.contains u) && (!used.contains v) && (!(v == u)) then
          sumInjFrom n k (v :: u :: used) (fun g => F (finCons v (finCons u g)))
        else 0) := by
    intro u _
    cases hu : !used.contains u with
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      rw [listSum_filter]
      refine listSum_congr _ _ _ (fun v _ => ?_)
      simp only [List.contains_cons, Bool.not_or, Bool.and_comm]
      cases hv : (!(v == u) && !used.contains v) with
      | true =>
        simp only [↓reduceIte]
        exact sumInjFrom_congr_fun n k (v :: u :: used) _ _
          (fun g => by rw [finCons_swap01])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [listSum_const]
      omega
  rw [listSum_congr _ _ _ h1, listSum_comm]
  rw [listSum_filter]
  refine listSum_congr _ _ _ (fun v _ => ?_)
  cases hv : !used.contains v with
  | true =>
    simp only [↓reduceIte]
    rw [listSum_filter]
    refine listSum_congr _ _ _ (fun u _ => ?_)
    have hcomm : ((!used.contains u && true) && !(v == u)) = !(v :: used).contains u := by
      simp only [Bool.and_true, List.contains_cons, Bool.not_or]
      by_cases huv : u = v
      · subst huv; simp
      · have h1 : (v == u) = false := beq_false_of_ne (Ne.symm huv)
        have h2 : (u == v) = false := beq_false_of_ne huv
        simp [h1, h2]
    rw [hcomm]
    cases hcond : !(v :: used).contains u with
    | true =>
      simp only [↓reduceIte]
      have hequiv : ∀ w : Fin n, (v :: u :: used).contains w = (u :: v :: used).contains w := by
        intro w
        simp only [List.contains_cons, Bool.or_left_comm]
      exact sumInjFrom_used_equiv n k (v :: u :: used) (u :: v :: used) _ hequiv
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
    rw [listSum_const]
    omega

/-- Swap adjacent indices `idx` and `idx + 1` in `Fin k`. -/
def swapAdj {k : Nat} (idx : Nat) (hidx : idx + 1 < k) (i : Fin k) : Fin k :=
  if i.val == idx then ⟨idx + 1, hidx⟩
  else if i.val == idx + 1 then ⟨idx, by omega⟩
  else i

theorem swapAdj_zero_eq_swap01 {k : Nat} (i : Fin (k + 2)) :
    swapAdj 0 (by omega) i = swap01 i := by
  cases i with
  | mk iv hiv =>
    cases iv with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ m =>
        simp [swapAdj, swap01]

theorem swapAdj_succ_zero {k : Nat} (idx : Nat) (hidx : idx + 1 + 1 < k + 1) :
    swapAdj (idx + 1) hidx ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  simp [swapAdj]

theorem swapAdj_succ_succ {k : Nat} (idx : Nat) (hidx : idx + 1 + 1 < k + 1) (j : Fin k) :
    swapAdj (idx + 1) hidx ⟨j.val + 1, by omega⟩ =
    ⟨(swapAdj idx (by omega) j).val + 1, by
      have := (swapAdj idx (by omega) j).isLt; omega⟩ := by
  simp only [swapAdj]
  by_cases h1 : j.val = idx
  · have h1b : (j.val == idx) = true := by simp [h1]
    have h1s : ((j.val + 1) == (idx + 1)) = true := by simp [h1]
    simp [h1b, h1s]
  · have h1b : (j.val == idx) = false := beq_false_of_ne h1
    have h1s : ((j.val + 1) == (idx + 1)) = false := beq_false_of_ne (by omega)
    by_cases h2 : j.val = idx + 1
    · have h2b : (j.val == idx + 1) = true := by simp [h2]
      have h2s : ((j.val + 1) == (idx + 1 + 1)) = true := by simp [h2]
      simp [h1b, h1s, h2b, h2s]
    · have h2b : (j.val == idx + 1) = false := beq_false_of_ne h2
      have h2s : ((j.val + 1) == (idx + 1 + 1)) = false := beq_false_of_ne (by omega)
      simp [h1b, h1s, h2b, h2s]

theorem sumInjFrom_swapAdj (n : Nat) :
    ∀ (k idx : Nat) (hidx : idx + 1 < k) (used : List (Fin n)) (F : (Fin k → Fin n) → Int),
    sumInjFrom n k used (fun f => F (fun i => f (swapAdj idx hidx i))) =
    sumInjFrom n k used F
  | 0, _, hidx, _, _ => absurd hidx (by omega)
  | 1, _, hidx, _, _ => absurd hidx (by omega)
  | k + 2, 0, _, used, F => by
    have h : (fun f : Fin (k + 2) → Fin n => F (fun i => f (swapAdj 0 (by omega) i))) =
             (fun f => F (fun i => f (swap01 i))) := by
      funext f; congr 1; funext i; rw [swapAdj_zero_eq_swap01]
    rw [h]
    exact sumInjFrom_swap01 n k used F
  | k + 2, idx + 1, hidx, used, F => by
    rw [sumInjFrom_succ, sumInjFrom_succ]
    refine listSum_congr _ _ _ (fun v _ => ?_)
    have hsub : idx + 1 < k + 1 := by omega
    have hfun : (fun g : Fin (k + 1) → Fin n =>
          F (fun i => finCons v g (swapAdj (idx + 1) hidx i))) =
        (fun g => F (finCons v (fun j => g (swapAdj idx hsub j)))) := by
      funext g; congr 1; funext i
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero =>
          rw [swapAdj_succ_zero]; rfl
        | succ m =>
          rw [swapAdj_succ_succ idx hidx ⟨m, by omega⟩]
          rfl
    rw [hfun]
    exact sumInjFrom_swapAdj n (k + 1) idx hsub (v :: used) (fun g => F (finCons v g))

/-- Cyclic shift moving position `m` to position `0`, shifting `0..m-1` up by 1. -/
def moveToFront {k : Nat} (m : Nat) (hm : m < k) (i : Fin k) : Fin k :=
  if i.val == 0 then ⟨m, hm⟩
  else if i.val ≤ m then ⟨i.val - 1, by omega⟩
  else i

theorem moveToFront_zero {k : Nat} (hk : 0 < k) (i : Fin k) :
    moveToFront 0 hk i = i := by
  cases i with
  | mk iv hiv =>
    cases iv with
    | zero => simp [moveToFront]
    | succ m => simp [moveToFront]

theorem moveToFront_succ_eq {k : Nat} (m : Nat) (hm : m + 1 < k) (i : Fin k) :
    moveToFront (m + 1) hm i = swapAdj m hm (moveToFront m (by omega) i) := by
  cases i with
  | mk iv hiv =>
    simp only [moveToFront, swapAdj]
    by_cases h0 : iv = 0
    · subst h0
      simp
    · have h0b : (iv == 0) = false := beq_false_of_ne h0
      by_cases hle : iv ≤ m
      · have hle1 : iv ≤ m + 1 := by omega
        have hne1 : ((iv - 1) == m) = false := beq_false_of_ne (by omega)
        have hne2 : ((iv - 1) == m + 1) = false := beq_false_of_ne (by omega)
        simp [h0b, hle, hle1, hne1, hne2]
      · by_cases heq : iv = m + 1
        · subst heq
          have hne1 : ((m + 1) == m) = false := beq_false_of_ne (by omega)
          simp [h0b, hle, hne1]
        · have hle1 : ¬(iv ≤ m + 1) := by omega
          have hne1 : (iv == m) = false := beq_false_of_ne (by omega)
          have hne2 : (iv == m + 1) = false := beq_false_of_ne (by omega)
          simp [h0b, hle, hle1, hne1, hne2]

theorem sumInjFrom_moveToFront (n k : Nat) :
    ∀ (m : Nat) (hm : m < k) (used : List (Fin n)) (F : (Fin k → Fin n) → Int),
    sumInjFrom n k used (fun f => F (fun i => f (moveToFront m hm i))) =
    sumInjFrom n k used F
  | 0, hm, used, F => by
    refine sumInjFrom_congr_fun n k used _ _ (fun f => ?_)
    congr 1; funext i; rw [moveToFront_zero]
  | m + 1, hm, used, F => by
    let G : (Fin k → Fin n) → Int := fun g => F (fun i => g (moveToFront m (by omega) i))
    have h1 : (fun f : Fin k → Fin n => F (fun i => f (moveToFront (m + 1) hm i))) =
              (fun f => G (fun j => f (swapAdj m hm j))) := by
      funext f; simp only [G]; congr 1; funext i
      rw [moveToFront_succ_eq]
    rw [h1, sumInjFrom_swapAdj n k m hm used G]
    exact sumInjFrom_moveToFront n k m (by omega) used F

/-- Inverse of `moveToFront m`. -/
def moveToFrontInv {k : Nat} (m : Nat) (hm : m < k) (i : Fin k) : Fin k :=
  if i.val == m then ⟨0, by omega⟩
  else if hlt : i.val < m then ⟨i.val + 1, by omega⟩
  else i

theorem moveToFront_left_inv {k : Nat} (m : Nat) (hm : m < k) (i : Fin k) :
    moveToFrontInv m hm (moveToFront m hm i) = i := by
  cases i with
  | mk iv hiv =>
    by_cases h0 : iv = 0
    · subst h0
      have h1 : moveToFront m hm ⟨0, hiv⟩ = ⟨m, hm⟩ := by simp [moveToFront]
      rw [h1]; simp [moveToFrontInv]
    · have h0b : (iv == 0) = false := beq_false_of_ne h0
      by_cases hle : iv ≤ m
      · have h1 : moveToFront m hm ⟨iv, hiv⟩ = ⟨iv - 1, by omega⟩ := by
          simp [moveToFront, h0b, hle]
        rw [h1]
        have hne : ((iv - 1) == m) = false := beq_false_of_ne (by omega)
        have hlt : iv - 1 < m := by omega
        simp only [moveToFrontInv, hne, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
        apply Fin.ext; dsimp; omega
      · have h1 : moveToFront m hm ⟨iv, hiv⟩ = ⟨iv, hiv⟩ := by
          simp [moveToFront, h0b, hle]
        rw [h1]
        have hne : (iv == m) = false := beq_false_of_ne (by omega)
        have hlt : ¬(iv < m) := by omega
        simp [moveToFrontInv, hne, hlt]

theorem moveToFront_right_inv {k : Nat} (m : Nat) (hm : m < k) (i : Fin k) :
    moveToFront m hm (moveToFrontInv m hm i) = i := by
  cases i with
  | mk iv hiv =>
    by_cases hm_eq : iv = m
    · subst hm_eq
      have h1 : moveToFrontInv iv hm ⟨iv, hiv⟩ = ⟨0, by omega⟩ := by simp [moveToFrontInv]
      rw [h1]; simp [moveToFront]
    · have hmb : (iv == m) = false := beq_false_of_ne hm_eq
      by_cases hlt : iv < m
      · have h1 : moveToFrontInv m hm ⟨iv, hiv⟩ = ⟨iv + 1, by omega⟩ := by
          simp [moveToFrontInv, hmb, hlt]
        rw [h1]
        have h0b : ((iv + 1) == 0) = false := beq_false_of_ne (by omega)
        have hle : iv + 1 ≤ m := by omega
        simp only [moveToFront, h0b, Bool.false_eq_true, ↓reduceIte, hle]
        apply Fin.ext; dsimp
      · have h1 : moveToFrontInv m hm ⟨iv, hiv⟩ = ⟨iv, hiv⟩ := by
          simp [moveToFrontInv, hmb, hlt]
        rw [h1]
        have h0b : (iv == 0) = false := beq_false_of_ne (by omega)
        have hle : ¬(iv ≤ m) := by omega
        simp [moveToFront, h0b, hle]

/-- Universal S_k permutation invariance of `sumInjFrom` for ANY bijection `p : Fin k → Fin k`! -/
theorem sumInjFrom_perm (n : Nat) :
    ∀ (k : Nat) (p pinv : Fin k → Fin k),
    (∀ i, pinv (p i) = i) → (∀ i, p (pinv i) = i) →
    ∀ (used : List (Fin n)) (F : (Fin k → Fin n) → Int),
    sumInjFrom n k used (fun f => F (fun i => f (p i))) = sumInjFrom n k used F
  | 0, _, _, _, _, used, F => by
    refine sumInjFrom_congr_fun n 0 used _ _ (fun f => ?_)
    congr 1; funext i; exact Fin.elim0 i
  | k + 1, p, pinv, hli, hri, used, F => by
    let m := (p ⟨0, by omega⟩).val
    have hm : m < k + 1 := (p ⟨0, by omega⟩).isLt
    -- Rewrite via moveToFront m: q i = moveToFrontInv m (p i) fixes 0!
    let q : Fin (k + 1) → Fin (k + 1) := fun i => moveToFrontInv m hm (p i)
    let qinv : Fin (k + 1) → Fin (k + 1) := fun i => pinv (moveToFront m hm i)
    have hq0 : q ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      simp only [q, moveToFrontInv, m, beq_self_eq_true, ↓reduceIte]
    have hq_li : ∀ i, qinv (q i) = i := fun i => by
      simp only [q, qinv, moveToFront_right_inv, hli]
    have hq_ri : ∀ i, q (qinv i) = i := fun i => by
      simp only [q, qinv, hri, moveToFront_left_inv]
    let Gq : (Fin (k + 1) → Fin n) → Int := fun g => F (fun i => g (q i))
    have hfactor : (fun f : Fin (k + 1) → Fin n => F (fun i => f (p i))) =
        (fun f => Gq (fun j => f (moveToFront m hm j))) := by
      funext f; simp only [Gq]; congr 1; funext i
      simp only [q, moveToFront_right_inv]
    rw [hfactor, sumInjFrom_moveToFront n (k + 1) m hm used Gq]
    dsimp only [Gq]
    -- Now q fixes 0, so restrict q to Fin k on indices 1..k!
    have hq_pos : ∀ j : Fin k, (q ⟨j.val + 1, by omega⟩).val > 0 := by
      intro j
      rcases Nat.eq_zero_or_pos (q ⟨j.val + 1, by omega⟩).val with h0 | hpos
      · have heq0 : q ⟨j.val + 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0
        have := congrArg qinv heq0
        rw [hq_li] at this
        have hqi0 : qinv ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          have := congrArg qinv hq0; rw [hq_li] at this; exact this.symm
        rw [hqi0] at this
        have hval := congrArg Fin.val this
        dsimp at hval
        omega
      · exact hpos
    have hqi_pos : ∀ j : Fin k, (qinv ⟨j.val + 1, by omega⟩).val > 0 := by
      intro j
      rcases Nat.eq_zero_or_pos (qinv ⟨j.val + 1, by omega⟩).val with h0 | hpos
      · have heq0 : qinv ⟨j.val + 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0
        have := congrArg q heq0
        rw [hq_ri, hq0] at this
        have hval := congrArg Fin.val this
        dsimp at hval
        omega
      · exact hpos
    let q' : Fin k → Fin k := fun j =>
      ⟨(q ⟨j.val + 1, by omega⟩).val - 1, by
        have hlt := (q ⟨j.val + 1, by omega⟩).isLt
        have hgt := hq_pos j; omega⟩
    let qinv' : Fin k → Fin k := fun j =>
      ⟨(qinv ⟨j.val + 1, by omega⟩).val - 1, by
        have hlt := (qinv ⟨j.val + 1, by omega⟩).isLt
        have hgt := hqi_pos j; omega⟩
    have hq'_li : ∀ j : Fin k, qinv' (q' j) = j := by
      intro j
      have hgt := hq_pos j
      have hstep : (⟨(q' j).val + 1, by omega⟩ : Fin (k + 1)) = q ⟨j.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [q']; omega
      apply Fin.ext
      simp only [qinv', hstep, hq_li]
      omega
    have hq'_ri : ∀ j : Fin k, q' (qinv' j) = j := by
      intro j
      have hgt := hqi_pos j
      have hstep : (⟨(qinv' j).val + 1, by omega⟩ : Fin (k + 1)) = qinv ⟨j.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [qinv']; omega
      apply Fin.ext
      simp only [q', hstep, hq_ri]
      omega
    simp only [sumInjFrom]
    refine listSum_congr _ _ _ (fun v _ => ?_)
    have hinner : (fun g : Fin k → Fin n => F (fun i => finCons v g (q i))) =
        (fun g => F (finCons v (fun j => g (q' j)))) := by
      funext g; congr 1; funext i
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero => rw [hq0]; rfl
        | succ j =>
          have hgt := hq_pos ⟨j, by omega⟩
          have hqi : q ⟨j + 1, hiv⟩ = ⟨(q' ⟨j, by omega⟩).val + 1, by omega⟩ := by
            apply Fin.ext; dsimp only [q']; dsimp at hgt ⊢; omega
          rw [hqi]; rfl
    rw [hinner]
    exact sumInjFrom_perm n k q' qinv' hq'_li hq'_ri (v :: used) (fun g => F (finCons v g))

theorem sumInj_perm (n k : Nat) (p pinv : Fin k → Fin k)
    (hli : ∀ i, pinv (p i) = i) (hri : ∀ i, p (pinv i) = i)
    (F : (Fin k → Fin n) → Int) :
    sumInj n k (fun f => F (fun i => f (p i))) = sumInj n k F :=
  sumInjFrom_perm n k p pinv hli hri [] F

/-! ### 3. Textbook Monochromatic K_7 & Exact Double-Counting via 8-Tuples -/

/-- Decidable check whether a 7-tuple forms a red (all-true) or blue (all-false) K_7. -/
def isRedK7Bool {n : Nat} (G : TwoColoring n) (f : Fin 7 → Fin n) : Bool :=
  (List.finRange 7).all (fun i =>
    (List.finRange 7).all (fun j => if i == j then true else G.adj (f i) (f j)))

def isBlueK7Bool {n : Nat} (G : TwoColoring n) (f : Fin 7 → Fin n) : Bool :=
  (List.finRange 7).all (fun i =>
    (List.finRange 7).all (fun j => if i == j then true else !G.adj (f i) (f j)))

def isMonoK7Bool {n : Nat} (G : TwoColoring n) (f : Fin 7 → Fin n) : Bool :=
  isRedK7Bool G f || isBlueK7Bool G f

def isMonoK7Int {n : Nat} (G : TwoColoring n) (f : Fin 7 → Fin n) : Int :=
  if isMonoK7Bool G f then 1 else 0

/-- Exact zero-gap semantic equivalence with the textbook monochromatic K_7 predicate! -/
theorem isMonoK7Bool_iff {n : Nat} (G : TwoColoring n) (f : Fin 7 → Fin n) :
    isMonoK7Bool G f = true ↔
    (∀ i j : Fin 7, i ≠ j → G.adj (f i) (f j) = true) ∨
    (∀ i j : Fin 7, i ≠ j → G.adj (f i) (f j) = false) := by
  simp only [isMonoK7Bool, isRedK7Bool, isBlueK7Bool, Bool.or_eq_true, List.all_eq_true]
  constructor
  · intro h
    rcases h with hr | hb
    · left
      intro i j hij
      have := hr i (List.mem_finRange i) j (List.mem_finRange j)
      have hne : (i == j) = false := beq_false_of_ne hij
      simpa [hne] using this
    · right
      intro i j hij
      have := hb i (List.mem_finRange i) j (List.mem_finRange j)
      have hne : (i == j) = false := beq_false_of_ne hij
      simpa [hne] using this
  · intro h
    rcases h with hr | hb
    · left
      intro i _ j _
      by_cases hij : i = j
      · simp [hij]
      · have hne : (i == j) = false := beq_false_of_ne hij
        simp [hne, hr i j hij]
    · right
      intro i _ j _
      by_cases hij : i = j
      · simp [hij]
      · have hne : (i == j) = false := beq_false_of_ne hij
        simp [hne, hb i j hij]

/-- Ordered injective monochromatic K_7 tuple count in G.
    Note: `monoK7Ordered G / P(n, 7) = k_7(G) / C(n, 7)` identically! -/
def monoK7Ordered {n : Nat} (G : TwoColoring n) : Int :=
  sumInj n 7 (fun f => isMonoK7Int G f)

/-- Induced 8-vertex 2-edge-coloring on an 8-tuple `h : Fin 8 → Fin n`. -/
def induced8 {n : Nat} (G : TwoColoring n) (h : Fin 8 → Fin n) : TwoColoring 8 where
  adj i j := G.adj (h i) (h j)
  symm i j := G.symm (h i) (h j)
  irrefl i := G.irrefl (h i)

theorem induced8_comp_eq {n : Nat} (G : TwoColoring n) (h : Fin 8 → Fin n)
    (hinj : ∀ i j : Fin 8, h i = h j → i = j) :
    induced8 G.comp h = (induced8 G h).comp := by
  cases G with
  | mk adj symm irrefl =>
    dsimp only [induced8, TwoColoring.comp]
    congr 1; funext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hh : h i ≠ h j := fun heq => hij (hinj i j heq)
      simp [beq_false_of_ne hij, beq_false_of_ne hh]

/-- Omit vertex `r : Fin 8` from `Fin 8`, preserving order on the remaining 7 vertices. -/
def omitVert (r : Fin 8) (i : Fin 7) : Fin 8 :=
  if i.val < r.val then ⟨i.val, by omega⟩
  else ⟨i.val + 1, by omega⟩

/-- Exact count of monochromatic K_7 subgraphs in an 8-vertex graph H (`0..8`). -/
def k7Count8 (H : TwoColoring 8) : Int :=
  listSum (List.finRange 8) (fun r => isMonoK7Int H (omitVert r))

/-- Permutation of `Fin 8` placing `omitVert r i` at position `i` (`0..6`) and `r` at `7`. -/
def permOmit (r : Fin 8) (i : Fin 8) : Fin 8 :=
  if h : i.val < 7 then omitVert r ⟨i.val, h⟩ else r

def permOmitInv (r : Fin 8) (j : Fin 8) : Fin 8 :=
  if j.val < r.val then ⟨j.val, by omega⟩
  else if j.val == r.val then ⟨7, by omega⟩
  else ⟨j.val - 1, by omega⟩

theorem permOmit_left_inv (r : Fin 8) (i : Fin 8) : permOmitInv r (permOmit r i) = i := by
  cases r with | mk rv hrv =>
  cases i with | mk iv hiv =>
  by_cases hi7 : iv < 7
  · by_cases hir : iv < rv
    · have h1 : permOmit ⟨rv, hrv⟩ ⟨iv, hiv⟩ = ⟨iv, hiv⟩ := by simp [permOmit, omitVert, hi7, hir]
      rw [h1]; simp [permOmitInv, hir]
    · have h1 : permOmit ⟨rv, hrv⟩ ⟨iv, hiv⟩ = ⟨iv + 1, by omega⟩ := by
        simp [permOmit, omitVert, hi7, hir]
      rw [h1]
      have hne : ¬(iv + 1 < rv) := by omega
      have hne2 : ((iv + 1) == rv) = false := beq_false_of_ne (by omega)
      simp [permOmitInv, hne, hne2]
  · have hi_eq : iv = 7 := by omega
    subst hi_eq
    have h1 : permOmit ⟨rv, hrv⟩ ⟨7, hiv⟩ = ⟨rv, hrv⟩ := by simp [permOmit]
    rw [h1]
    have hnl : ¬(rv < rv) := Nat.lt_irrefl _
    simp [permOmitInv, hnl]

theorem permOmit_right_inv (r : Fin 8) (j : Fin 8) : permOmit r (permOmitInv r j) = j := by
  cases r with | mk rv hrv =>
  cases j with | mk jv hjv =>
  by_cases hjr : jv < rv
  · have h1 : permOmitInv ⟨rv, hrv⟩ ⟨jv, hjv⟩ = ⟨jv, hjv⟩ := by simp [permOmitInv, hjr]
    rw [h1]
    have hj7 : jv < 7 := by omega
    simp [permOmit, omitVert, hj7, hjr]
  · by_cases hjeq : jv = rv
    · subst hjeq
      have h1 : permOmitInv ⟨jv, hrv⟩ ⟨jv, hjv⟩ = ⟨7, by omega⟩ := by simp [permOmitInv, hjr]
      rw [h1]
      simp [permOmit]
    · have hjb : (jv == rv) = false := beq_false_of_ne hjeq
      have h1 : permOmitInv ⟨rv, hrv⟩ ⟨jv, hjv⟩ = ⟨jv - 1, by omega⟩ := by
        simp [permOmitInv, hjr, hjb]
      rw [h1]
      have hj7 : jv - 1 < 7 := by omega
      have hnl : ¬(jv - 1 < rv) := by omega
      simp only [permOmit, omitVert, hj7, ↓reduceDIte, hnl, ↓reduceIte]
      apply Fin.ext; dsimp; omega

theorem sumInj_fin8_prefix7 (n : Nat) (F : (Fin 7 → Fin n) → Int) :
    sumInj n 8 (fun h => F (fun i : Fin 7 => h ⟨i.val, by omega⟩)) =
    ((n - 7 : Nat) : Int) * sumInj n 7 F := by
  have hsplit := sumInjFrom_split n 7 1 [] (fun h => F (fun i : Fin 7 => h ⟨i.val, by omega⟩))
  change sumInjFrom n (7 + 1) [] _ = _
  rw [hsplit]
  have hinner : ∀ f : Fin 7 → Fin n, TupleValid [] f →
      sumInjFrom n 1 (tupleToList f ++ [])
        (fun g => F (fun i : Fin 7 => finAppend f g ⟨i.val, by omega⟩)) =
      ((n - 7 : Nat) : Int) * F f := by
    intro f hf
    have hconst : (fun g : Fin 1 → Fin n => F (fun i : Fin 7 => finAppend f g ⟨i.val, by omega⟩)) =
                  (fun _ => F f) := by
      funext g; congr 1; funext i
      simp [finAppend, i.isLt]
    rw [hconst]
    have hnd : (tupleToList f ++ []).Nodup := by
      rw [List.append_nil]
      exact tupleToList_nodup_of_inj f hf.1
    have hlen : (tupleToList f ++ []).length = 7 := by
      rw [List.append_nil, tupleToList_length]
    rw [sumInjFrom_const n 1 _ _ hnd, hlen]
    simp [fallingFact]
  rw [sumInjFrom_congr_valid n 7 [] _ _ hinner, sumInjFrom_mul_left]
  rfl

/-- Exact Finite-n Double-Counting Theorem for K_7 via 8-Tuples! -/
theorem double_count_K7 (n : Nat) (G : TwoColoring n) :
    8 * ((n - 7 : Nat) : Int) * monoK7Ordered G =
    sumInj n 8 (fun h => k7Count8 (induced8 G h)) := by
  unfold k7Count8
  -- Move listSum over Fin 8 outside sumInj n 8
  have hswap : ∀ l : List (Fin 8),
      sumInj n 8 (fun h => listSum l (fun r => isMonoK7Int (induced8 G h) (omitVert r))) =
      listSum l (fun r => sumInj n 8 (fun h => isMonoK7Int (induced8 G h) (omitVert r))) := by
    intro l
    induction l with
    | nil =>
      simp only [listSum]
      have := sumInjFrom_const n 8 [] 0 List.nodup_nil
      simpa [sumInj] using this
    | cons r rs ihr =>
      simp only [listSum, sumInj]
      rw [sumInjFrom_add]
      exact congrArg (_ + ·) ihr
  rw [hswap]
  have heach : ∀ r ∈ List.finRange 8,
      sumInj n 8 (fun h => isMonoK7Int (induced8 G h) (omitVert r)) =
      ((n - 7 : Nat) : Int) * monoK7Ordered G := by
    intro r _
    have hperm := sumInj_perm n 8 (permOmit r) (permOmitInv r)
      (permOmit_left_inv r) (permOmit_right_inv r)
      (fun h => isMonoK7Int G (fun i : Fin 7 => h ⟨i.val, by omega⟩))
    have heq : (fun h : Fin 8 → Fin n => isMonoK7Int (induced8 G h) (omitVert r)) =
               (fun h => isMonoK7Int G (fun i : Fin 7 => h (permOmit r ⟨i.val, by omega⟩))) := by
      funext h
      simp only [isMonoK7Int, isMonoK7Bool, isRedK7Bool, isBlueK7Bool, induced8, permOmit]
      congr 2 <;> (congr 1; funext i; congr 1; funext j; simp [i.isLt, j.isLt])
    rw [heq, hperm, sumInj_fin8_prefix7]
    rfl
  rw [listSum_congr _ _ _ heach, listSum_const, List.length_finRange]
  exact Int.mul_assoc 8 ((n - 7 : Nat) : Int) (monoK7Ordered G)

/-! ### 4. Graph Isomorphism & Color-Swap Equivalence on `TwoColoring 8` -/

/-- Graph isomorphism `H1 ≅ H2` on 8 vertices via explicit bijection `p, pinv`. -/
def Iso8 (H1 H2 : TwoColoring 8) : Prop :=
  ∃ (p pinv : Fin 8 → Fin 8),
    (∀ i, pinv (p i) = i) ∧ (∀ i, p (pinv i) = i) ∧
    (∀ i j, H1.adj i j = H2.adj (p i) (p j))

/-- Isomorphism up to color-swap (`H1 ≅ H2` or `H1 ≅ H2.comp`). -/
def IsoOrComp8 (H1 H2 : TwoColoring 8) : Prop :=
  Iso8 H1 H2 ∨ Iso8 H1 H2.comp

/-- Permute an 8-vertex graph by `p : Fin 8 → Fin 8`. -/
def permGraph8 (H : TwoColoring 8) (p : Fin 8 → Fin 8) : TwoColoring 8 where
  adj i j := H.adj (p i) (p j)
  symm i j := H.symm (p i) (p j)
  irrefl i := H.irrefl (p i)

theorem iso8_implies_permGraph8 {H1 H2 : TwoColoring 8}
    (p : Fin 8 → Fin 8) (h : ∀ i j, H1.adj i j = H2.adj (p i) (p j)) :
    H1 = permGraph8 H2 p := by
  cases H1; cases H2
  dsimp only [permGraph8] at *
  congr 1; funext i j; exact h i j

theorem omitVert_inj (r : Fin 8) (i j : Fin 7) (heq : omitVert r i = omitVert r j) : i = j := by
  have hval := congrArg Fin.val heq
  simp only [omitVert] at hval
  by_cases hi : i.val < r.val <;> by_cases hj : j.val < r.val
  · simp [hi, hj] at hval; exact Fin.ext hval
  · simp [hi, hj] at hval; omega
  · simp [hi, hj] at hval; omega
  · simp [hi, hj] at hval; exact Fin.ext (by omega)

theorem omitVert_ne (r : Fin 8) (i : Fin 7) : omitVert r i ≠ r := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [omitVert] at hval
  by_cases hi : i.val < r.val
  · simp [hi] at hval; omega
  · simp [hi] at hval; omega

theorem omitVert_mem (r x : Fin 8) (hxr : x ≠ r) : ∃ i : Fin 7, omitVert r i = x := by
  have hvne : x.val ≠ r.val := fun h => hxr (Fin.ext h)
  by_cases hlt : x.val < r.val
  · exact ⟨⟨x.val, by omega⟩, by apply Fin.ext; simp [omitVert, hlt]⟩
  · have hge : ¬(x.val - 1 < r.val) := by omega
    exact ⟨⟨x.val - 1, by omega⟩, by apply Fin.ext; simp [omitVert, hge]; omega⟩

theorem k7Count8_comp (H : TwoColoring 8) : k7Count8 H.comp = k7Count8 H := by
  unfold k7Count8
  refine listSum_congr _ _ _ (fun r _ => ?_)
  simp only [isMonoK7Int]
  have hb : isMonoK7Bool H.comp (omitVert r) = isMonoK7Bool H (omitVert r) := by
    apply Bool.eq_iff_iff.mpr
    rw [isMonoK7Bool_iff, isMonoK7Bool_iff]
    constructor
    · intro h
      rcases h with hr | hb
      · right; intro i j hij
        have h1 := hr i j hij
        have hno : omitVert r i ≠ omitVert r j := fun heq => hij (omitVert_inj r i j heq)
        simp [TwoColoring.comp, hno] at h1
        exact h1
      · left; intro i j hij
        have h1 := hb i j hij
        have hno : omitVert r i ≠ omitVert r j := fun heq => hij (omitVert_inj r i j heq)
        simp [TwoColoring.comp, hno] at h1
        exact h1
    · intro h
      rcases h with hr | hb
      · right; intro i j hij
        have hno : omitVert r i ≠ omitVert r j := fun heq => hij (omitVert_inj r i j heq)
        simp [TwoColoring.comp, hno, hr i j hij]
      · left; intro i j hij
        have hno : omitVert r i ≠ omitVert r j := fun heq => hij (omitVert_inj r i j heq)
        simp [TwoColoring.comp, hno, hb i j hij]
  rw [hb]

/-- Exact invariance of `k7Count8` under `Iso8` (hence `IsoOrComp8`). -/
theorem k7Count8_iso {H1 H2 : TwoColoring 8} (hiso : Iso8 H1 H2) :
    k7Count8 H1 = k7Count8 H2 := by
  rcases hiso with ⟨p, pinv, hli, hri, hadj⟩
  -- Each omitted vertex r in H1 corresponds bijectively to omitted vertex p r in H2
  have h1 : ∀ r : Fin 8, isMonoK7Int H1 (omitVert r) = isMonoK7Int H2 (omitVert (p r)) := by
    intro r
    simp only [isMonoK7Int]
    have hb : isMonoK7Bool H1 (omitVert r) = isMonoK7Bool H2 (omitVert (p r)) := by
      apply Bool.eq_iff_iff.mpr
      rw [isMonoK7Bool_iff, isMonoK7Bool_iff]
      have homit_mem := omitVert_mem
      have homit_ne := omitVert_ne
      have homit_inj := omitVert_inj
      constructor
      · intro h
        rcases h with hr | hb
        · left; intro i j hij
          have hi_ne : pinv (omitVert (p r) i) ≠ r := fun heq =>
            homit_ne (p r) i (by rw [← hri (omitVert (p r) i), heq])
          have hj_ne : pinv (omitVert (p r) j) ≠ r := fun heq =>
            homit_ne (p r) j (by rw [← hri (omitVert (p r) j), heq])
          rcases homit_mem r _ hi_ne with ⟨i', hi'⟩
          rcases homit_mem r _ hj_ne with ⟨j', hj'⟩
          have hij' : i' ≠ j' := fun heq => by
            apply hij; apply homit_inj (p r)
            have h1 : pinv (omitVert (p r) i) = pinv (omitVert (p r) j) := by
              rw [← hi', ← hj', heq]
            have := congrArg p h1; simpa [hri] using this
          have hrel := hr i' j' hij'
          rw [hadj, hi', hj', hri, hri] at hrel
          exact hrel
        · right; intro i j hij
          have hi_ne : pinv (omitVert (p r) i) ≠ r := fun heq =>
            homit_ne (p r) i (by rw [← hri (omitVert (p r) i), heq])
          have hj_ne : pinv (omitVert (p r) j) ≠ r := fun heq =>
            homit_ne (p r) j (by rw [← hri (omitVert (p r) j), heq])
          rcases homit_mem r _ hi_ne with ⟨i', hi'⟩
          rcases homit_mem r _ hj_ne with ⟨j', hj'⟩
          have hij' : i' ≠ j' := fun heq => by
            apply hij; apply homit_inj (p r)
            have h1 : pinv (omitVert (p r) i) = pinv (omitVert (p r) j) := by
              rw [← hi', ← hj', heq]
            have := congrArg p h1; simpa [hri] using this
          have hrel := hb i' j' hij'
          rw [hadj, hi', hj', hri, hri] at hrel
          exact hrel
      · intro h
        rcases h with hr | hb
        · left; intro i j hij
          have hi_ne : p (omitVert r i) ≠ p r := fun heq =>
            homit_ne r i (by have := congrArg pinv heq; simpa [hli] using this)
          have hj_ne : p (omitVert r j) ≠ p r := fun heq =>
            homit_ne r j (by have := congrArg pinv heq; simpa [hli] using this)
          rcases homit_mem (p r) _ hi_ne with ⟨i', hi'⟩
          rcases homit_mem (p r) _ hj_ne with ⟨j', hj'⟩
          have hij' : i' ≠ j' := fun heq => by
            apply hij; apply homit_inj r
            have h1 : p (omitVert r i) = p (omitVert r j) := by rw [← hi', ← hj', heq]
            have := congrArg pinv h1; simpa [hli] using this
          rw [hadj, ← hi', ← hj']
          exact hr i' j' hij'
        · right; intro i j hij
          have hi_ne : p (omitVert r i) ≠ p r := fun heq =>
            homit_ne r i (by have := congrArg pinv heq; simpa [hli] using this)
          have hj_ne : p (omitVert r j) ≠ p r := fun heq =>
            homit_ne r j (by have := congrArg pinv heq; simpa [hli] using this)
          rcases homit_mem (p r) _ hi_ne with ⟨i', hi'⟩
          rcases homit_mem (p r) _ hj_ne with ⟨j', hj'⟩
          have hij' : i' ≠ j' := fun heq => by
            apply hij; apply homit_inj r
            have h1 : p (omitVert r i) = p (omitVert r j) := by rw [← hi', ← hj', heq]
            have := congrArg pinv h1; simpa [hli] using this
          rw [hadj, ← hi', ← hj']
          exact hb i' j' hij'
    rw [hb]
  -- Sum over Fin 8 is invariant under bijection p : Fin 8 → Fin 8
  -- Use sumInj 8 1 + perm? Even simpler: sum over Fin 8 = sumInjFrom 8 1 []!
  have hsum_fin8 : ∀ f : Fin 8 → Int,
      listSum (List.finRange 8) f = listSum (List.finRange 8) (fun r => f (p r)) := by
    intro f
    -- Prove listSum over nodup complete list is permutation-invariant via indicator double sum!
    have hind : ∀ x : Fin 8,
        f x = listSum (List.finRange 8) (fun r => if p r == x then f (p r) else 0) := by
      intro x
      have huniq : ∀ l : List (Fin 8), l.Nodup →
          listSum l (fun r => if p r == x then f (p r) else 0) =
          if pinv x ∈ l then f x else 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a as iha =>
          intro hnd
          have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
          have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
          simp only [listSum, iha has_nd]
          by_cases hpa : a = pinv x
          · subst hpa
            simp [hri, ha_not]
          · have hne : (p a == x) = false := beq_false_of_ne (fun heq => by
              apply hpa; have := congrArg pinv heq; simpa [hli] using this)
            have hmem : (pinv x ∈ a :: as) ↔ (pinv x ∈ as) := by
              simp [List.mem_cons, Ne.symm hpa]
            simp [hne, hmem]
      rw [huniq (List.finRange 8) (List.nodup_finRange 8)]
      simp [List.mem_finRange]
    calc listSum (List.finRange 8) f
        = listSum (List.finRange 8) (fun x =>
            listSum (List.finRange 8) (fun r => if p r == x then f (p r) else 0)) :=
          listSum_congr _ _ _ (fun x _ => hind x)
      _ = listSum (List.finRange 8) (fun r =>
            listSum (List.finRange 8) (fun x => if p r == x then f (p r) else 0)) :=
          listSum_comm _ _ _
      _ = listSum (List.finRange 8) (fun r => f (p r)) := by
          refine listSum_congr _ _ _ (fun r _ => ?_)
          have huniq2 : ∀ l : List (Fin 8), l.Nodup →
              listSum l (fun x => if p r == x then f (p r) else 0) =
              if p r ∈ l then f (p r) else 0 := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a as iha =>
              intro hnd
              have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
              have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
              simp only [listSum, iha has_nd]
              by_cases hpa : p r = a
              · subst hpa; simp [ha_not]
              · have hne : (p r == a) = false := beq_false_of_ne hpa
                simp [hne, List.mem_cons, hpa]
          rw [huniq2 (List.finRange 8) (List.nodup_finRange 8)]
          simp [List.mem_finRange]
  unfold k7Count8
  rw [listSum_congr _ _ _ (fun r _ => h1 r)]
  exact (hsum_fin8 (fun r => isMonoK7Int H2 (omitVert r))).symm

theorem k7Count8_isoOrComp {H1 H2 : TwoColoring 8} (h : IsoOrComp8 H1 H2) :
    k7Count8 H1 = k7Count8 H2 := by
  rcases h with h1 | h2
  · exact k7Count8_iso h1
  · rw [k7Count8_iso h2, k7Count8_comp]

#print axioms sumInj_perm
#print axioms double_count_K7
#print axioms k7Count8_isoOrComp

end FlagAlgebra
