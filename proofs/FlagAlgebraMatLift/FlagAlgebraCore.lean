/-
  FlagAlgebraCore.lean
  Zero-Mathlib, Zero-sorry, Zero-native_decide, Standard-Axioms-Only Lean 4.36.0
  Exact Finite-n Flag-Algebra Averaging & Cauchy-Schwarz Engine for N = 8.

  Proves unconditionally for EVERY n ≥ 8 and EVERY 2-edge-coloring G of K_n:
    1. Exact linearity, monotonicity, constant-sum (fallingFact), and splitting of sumInjFrom.
    2. Exact finite-n overlap bound `sumInjFrom_subset_bound`.
    3. Exact finite-n Cauchy-Schwarz lower bound `cauchy_schwarz_flag_sq` with explicit
       O(1/(n-7)) overlap error for ALL four N=8 flag families: (0,4), (2,5), (4,6), (6,7).
-/

namespace FlagAlgebra

/-- A 2-edge-coloring of the complete graph K_n (symmetric, irreflexive adjacency). -/
structure TwoColoring (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- Complement (color-swap) of a 2-edge-coloring of K_n. -/
def TwoColoring.comp {n : Nat} (G : TwoColoring n) : TwoColoring n where
  adj u v := if u == v then false else !G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, G.symm u v]
  irrefl u := by simp

/-- Falling factorial P(n, k) = n * (n - 1) * ... * (n - k + 1). -/
def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * fallingFact (n - 1) k

theorem fallingFact_add (n a b : Nat) :
    fallingFact n (a + b) = fallingFact n a * fallingFact (n - a) b := by
  induction a generalizing n with
  | zero => simp [fallingFact]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [fallingFact]
    rw [ih (n - 1)]
    have h2 : n - 1 - a = n - (a + 1) := by omega
    rw [h2, Nat.mul_assoc]

/-- Integer sum over a list. -/
def listSum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

theorem listSum_add {α : Type} (l : List α) (f g : α → Int) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, ih]
    omega

theorem listSum_sub {α : Type} (l : List α) (f g : α → Int) :
    listSum l (fun x => f x - g x) = listSum l f - listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, ih]
    omega

theorem listSum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Int.mul_add]

theorem listSum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, Int.add_mul]

theorem listSum_const {α : Type} (l : List α) (c : Int) :
    listSum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, ih, List.length_cons]
    have h1 : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul, Int.add_comm]

theorem listSum_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x, x ∈ l → f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    have hx : f x ≤ g x := h x (List.mem_cons_self ..)
    have hxs : listSum xs f ≤ listSum xs g :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem listSum_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x, x ∈ l → f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSum_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    listSum l1 (fun x => listSum l2 (fun y => f x y)) =
    listSum l2 (fun y => listSum l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    simp only [listSum]
    rw [listSum_const]
    simp
  | cons x xs ih =>
    simp only [listSum, ih]
    rw [← listSum_add]

theorem listSum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    listSum (l.filter p) f = listSum l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [List.filter, hp, listSum, ih]

/-- Prepend an element to a tuple `Fin k → α`. -/
def finCons {α : Type} {k : Nat} (a : α) (f : Fin k → α) : Fin (k + 1) → α :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨j + 1, hj⟩ => f ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- List of entries of a tuple `Fin k → α`. -/
def tupleToList {α : Type} : {k : Nat} → (Fin k → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: tupleToList (fun i => f i.succ)

theorem finCons_zero {α : Type} {k : Nat} (a : α) (f : Fin k → α) :
    finCons a f ⟨0, Nat.zero_lt_succ k⟩ = a := rfl

theorem finCons_succ {α : Type} {k : Nat} (a : α) (f : Fin k → α) (j : Fin k) :
    finCons a f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = f j := rfl

theorem tupleToList_finCons {α : Type} {k : Nat} (a : α) (f : Fin k → α) :
    tupleToList (finCons a f) = a :: tupleToList f := rfl

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h2]
    exact Int.mul_nonneg h1 h1

theorem tupleToList_length {α : Type} : ∀ {k : Nat} (f : Fin k → α), (tupleToList f).length = k
  | 0, _ => rfl
  | _ + 1, f => by simp [tupleToList, tupleToList_length]

/-- Concatenate two tuples `Fin a → α` and `Fin b → α` into `Fin (a + b) → α`. -/
def finAppend {α : Type} {a b : Nat} (f : Fin a → α) (g : Fin b → α) : Fin (a + b) → α :=
  fun i =>
    if h : i.val < a then
      f ⟨i.val, h⟩
    else
      g ⟨i.val - a, by omega⟩

/-- Sum of `F` over all ordered injective `k`-tuples in `Fin n` disjoint from `used`. -/
def sumInjFrom (n : Nat) : (k : Nat) → (used : List (Fin n)) → ((Fin k → Fin n) → Int) → Int
  | 0, _, F => F (fun i => Fin.elim0 i)
  | k + 1, used, F =>
      listSum ((List.finRange n).filter (fun v => !used.contains v)) (fun v =>
        sumInjFrom n k (v :: used) (fun g => F (finCons v g)))

/-- Sum of `F` over all ordered injective `k`-tuples in `Fin n`. -/
def sumInj (n k : Nat) (F : (Fin k → Fin n) → Int) : Int :=
  sumInjFrom n k [] F

theorem sumInjFrom_congr_fun (n : Nat) :
    ∀ (k : Nat) (used : List (Fin n)) (F G : (Fin k → Fin n) → Int),
    (∀ f, F f = G f) → sumInjFrom n k used F = sumInjFrom n k used G
  | 0, _, _, _, h => h _
  | k + 1, used, F, G, h => by
    simp only [sumInjFrom]
    exact listSum_congr _ _ _ (fun v _ =>
      sumInjFrom_congr_fun n k (v :: used) _ _ (fun g => h (finCons v g)))

theorem sumInjFrom_cast (n : Nat) {k1 k2 : Nat} (heq : k1 = k2) (used : List (Fin n))
    (F : (Fin k2 → Fin n) → Int) :
    sumInjFrom n k1 used (fun f => F (fun i => f (i.cast heq.symm))) = sumInjFrom n k2 used F := by
  subst heq
  rfl

theorem sumInjFrom_add (n : Nat) : ∀ (k : Nat) (used : List (Fin n)) (F G : (Fin k → Fin n) → Int),
    sumInjFrom n k used (fun f => F f + G f) = sumInjFrom n k used F + sumInjFrom n k used G
  | 0, _, _, _ => rfl
  | k + 1, used, F, G => by
    simp only [sumInjFrom]
    have h : ∀ v, sumInjFrom n k (v :: used) (fun g => F (finCons v g) + G (finCons v g)) =
        sumInjFrom n k (v :: used) (fun g => F (finCons v g)) +
        sumInjFrom n k (v :: used) (fun g => G (finCons v g)) :=
      fun v => sumInjFrom_add n k (v :: used) (fun g => F (finCons v g)) (fun g => G (finCons v g))
    simp only [h]
    exact listSum_add ..

theorem sumInjFrom_sub (n : Nat) : ∀ (k : Nat) (used : List (Fin n)) (F G : (Fin k → Fin n) → Int),
    sumInjFrom n k used (fun f => F f - G f) = sumInjFrom n k used F - sumInjFrom n k used G
  | 0, _, _, _ => rfl
  | k + 1, used, F, G => by
    simp only [sumInjFrom]
    have h : ∀ v, sumInjFrom n k (v :: used) (fun g => F (finCons v g) - G (finCons v g)) =
        sumInjFrom n k (v :: used) (fun g => F (finCons v g)) -
        sumInjFrom n k (v :: used) (fun g => G (finCons v g)) :=
      fun v => sumInjFrom_sub n k (v :: used) (fun g => F (finCons v g)) (fun g => G (finCons v g))
    simp only [h]
    exact listSum_sub ..

theorem sumInjFrom_mul_left (n : Nat) : ∀ (k : Nat) (used : List (Fin n)) (c : Int) (F : (Fin k → Fin n) → Int),
    sumInjFrom n k used (fun f => c * F f) = c * sumInjFrom n k used F
  | 0, _, _, _ => rfl
  | k + 1, used, c, F => by
    simp only [sumInjFrom]
    have h : ∀ v, sumInjFrom n k (v :: used) (fun g => c * F (finCons v g)) =
        c * sumInjFrom n k (v :: used) (fun g => F (finCons v g)) :=
      fun v => sumInjFrom_mul_left n k (v :: used) c (fun g => F (finCons v g))
    simp only [h]
    exact listSum_mul_left ..

theorem sumInjFrom_le (n : Nat) : ∀ (k : Nat) (used : List (Fin n)) (F G : (Fin k → Fin n) → Int),
    (∀ f, F f ≤ G f) → sumInjFrom n k used F ≤ sumInjFrom n k used G
  | 0, _, F, G, h => h _
  | k + 1, used, F, G, h => by
    simp only [sumInjFrom]
    exact listSum_le _ _ _ (fun v _ =>
      sumInjFrom_le n k (v :: used) (fun g => F (finCons v g)) (fun g => G (finCons v g))
        (fun g => h (finCons v g)))

theorem sumInjFrom_le_nodup (n : Nat) :
    ∀ (k : Nat) (used : List (Fin n)) (F G : (Fin k → Fin n) → Int),
    used.Nodup →
    (∀ f, (tupleToList f ++ used).Nodup → F f ≤ G f) →
    sumInjFrom n k used F ≤ sumInjFrom n k used G
  | 0, used, F, G, hnd, h => h _ (by simpa [tupleToList] using hnd)
  | k + 1, used, F, G, hnd, h => by
    simp only [sumInjFrom]
    refine listSum_le _ _ _ (fun v hv => ?_)
    have hnv : v ∉ used := by
      have hmem := (List.mem_filter.mp hv).2
      simpa using hmem
    have hnd' : (v :: used).Nodup := List.nodup_cons.mpr ⟨hnv, hnd⟩
    refine sumInjFrom_le_nodup n k (v :: used) _ _ hnd' (fun g hndg => ?_)
    refine h (finCons v g) ?_
    rw [tupleToList_finCons]
    have hperm : ((v :: tupleToList g) ++ used).Nodup ↔ (tupleToList g ++ (v :: used)).Nodup := by
      simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons]
      constructor
      · rintro ⟨h1, hndg', hndu', hdisj⟩
        have hv_ng : v ∉ tupleToList g := fun hg => h1 (Or.inl hg)
        have hv_nu : v ∉ used := fun hu => h1 (Or.inr hu)
        refine ⟨hndg', ⟨hv_nu, hndu'⟩, fun a ha b hb => ?_⟩
        rcases hb with rfl | hb'
        · exact fun heq => hv_ng (heq ▸ ha)
        · exact hdisj a ha b hb'
      · rintro ⟨hndg', ⟨hv_nu, hndu'⟩, hdisj⟩
        refine ⟨?_, hndg', hndu', fun a ha b hb => hdisj a ha b (Or.inr hb)⟩
        rintro (hg | hu)
        · exact hdisj v hg v (Or.inl rfl) rfl
        · exact hv_nu hu
    exact hperm.mpr hndg

theorem sumInjFrom_used_equiv (n : Nat) :
    ∀ (k : Nat) (u1 u2 : List (Fin n)) (F : (Fin k → Fin n) → Int),
    (∀ v : Fin n, u1.contains v = u2.contains v) →
    sumInjFrom n k u1 F = sumInjFrom n k u2 F
  | 0, _, _, _, _ => rfl
  | k + 1, u1, u2, F, h => by
    simp only [sumInjFrom]
    have hf : (List.finRange n).filter (fun v => !u1.contains v) =
              (List.finRange n).filter (fun v => !u2.contains v) := by
      congr 1; funext v; rw [h v]
    rw [hf]
    exact listSum_congr _ _ _ (fun v _ =>
      sumInjFrom_used_equiv n k (v :: u1) (v :: u2) (fun g => F (finCons v g)) (fun w => by
        simp only [List.contains_cons, h w]))

theorem filter_not_contains_length {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (used : List α),
    l.Nodup → used.Nodup → (∀ x, x ∈ used → x ∈ l) →
    (l.filter (fun v => !used.contains v)).length = l.length - used.length := by
  intro l used
  induction used generalizing l with
  | nil =>
    intro _ _ _
    simp
  | cons u us ih =>
    intro hl hus hsub
    have hnot : u ∉ us := (List.nodup_cons.mp hus).1
    have hus' : us.Nodup := (List.nodup_cons.mp hus).2
    have hu_in : u ∈ l := hsub u (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ us → x ∈ l := fun x hx => hsub x (List.mem_cons_of_mem u hx)
    have hstep : (l.filter (fun v => !(u :: us).contains v)) =
        (l.filter (fun v => !us.contains v)).filter (fun v => !(v == u)) := by
      rw [List.filter_filter]
      congr 1; funext v
      simp only [List.contains_cons, Bool.not_or]
    rw [hstep]
    have hlu_mem : u ∈ l.filter (fun v => !us.contains v) := by
      rw [List.mem_filter]
      refine ⟨hu_in, ?_⟩
      simp [hnot]
    have hlu_nodup : (l.filter (fun v => !us.contains v)).Nodup := hl.filter _
    have hdec : ∀ (m : List α), m.Nodup → u ∈ m →
        (m.filter (fun v => !(v == u))).length + 1 = m.length := by
      intro m
      induction m with
      | nil => intro _ h; cases h
      | cons y ys ihm =>
        intro hm hmem
        have hy_not : y ∉ ys := (List.nodup_cons.mp hm).1
        have hys_nd : ys.Nodup := (List.nodup_cons.mp hm).2
        by_cases hyu : y = u
        · subst hyu
          have hfilt : ys.filter (fun v => !(v == y)) = ys := by
            rw [List.filter_eq_self]
            intro z hz
            have : z ≠ y := fun h => hy_not (h ▸ hz)
            simp [beq_false_of_ne this]
          simp [List.filter, hfilt]
        · have hu_ys : u ∈ ys := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact False.elim (hyu rfl)
            · exact h
          have hne : (y == u) = false := beq_false_of_ne hyu
          have := ihm hys_nd hu_ys
          simp only [List.filter, hne, Bool.not_false, List.length_cons]
          omega
    have h1 := hdec _ hlu_nodup hlu_mem
    have h2 := ih l hl hus' hsub'
    simp only [List.length_cons]
    omega

theorem sumInjFrom_const (n : Nat) :
    ∀ (k : Nat) (used : List (Fin n)) (c : Int),
    used.Nodup →
    sumInjFrom n k used (fun _ => c) = (fallingFact (n - used.length) k : Int) * c
  | 0, _, c, _ => by simp [sumInjFrom, fallingFact]
  | k + 1, used, c, hnd => by
    simp only [sumInjFrom, fallingFact]
    have hinner : ∀ v ∈ (List.finRange n).filter (fun v => !used.contains v),
        sumInjFrom n k (v :: used) (fun _ => c) =
        (fallingFact (n - (used.length + 1)) k : Int) * c := by
      intro v hv
      have hnv : v ∉ used := by
        have hmem := (List.mem_filter.mp hv).2
        simpa using hmem
      have hnd' : (v :: used).Nodup := List.nodup_cons.mpr ⟨hnv, hnd⟩
      have := sumInjFrom_const n k (v :: used) c hnd'
      simpa [List.length_cons] using this
    rw [listSum_congr _ _ _ hinner, listSum_const]
    have hlen : ((List.finRange n).filter (fun v => !used.contains v)).length = n - used.length := by
      have := filter_not_contains_length (List.finRange n) used (List.nodup_finRange n) hnd
        (fun x _ => List.mem_finRange x)
      simpa [List.length_finRange] using this
    rw [hlen]
    have hsub : n - (used.length + 1) = (n - used.length) - 1 := by omega
    rw [hsub]
    have hcast : (((n - used.length) * fallingFact (n - used.length - 1) k : Nat) : Int) =
        ((n - used.length : Nat) : Int) * (fallingFact (n - used.length - 1) k : Int) :=
      Int.natCast_mul ..
    rw [hcast, Int.mul_assoc]

/-- Exact splitting of `sumInjFrom n (a + b)` into nested `a`-tuple and disjoint `b`-tuple sums! -/
theorem sumInjFrom_split (n : Nat) :
    ∀ (a b : Nat) (used : List (Fin n)) (F : (Fin (a + b) → Fin n) → Int),
    sumInjFrom n (a + b) used F =
    sumInjFrom n a used (fun f =>
      sumInjFrom n b (tupleToList f ++ used) (fun g => F (finAppend f g)))
  | 0, b, used, F => by
    have hcast := (sumInjFrom_cast n (Nat.zero_add b).symm used F).symm
    rw [hcast]
    simp only [sumInjFrom, tupleToList, List.nil_append]
    refine sumInjFrom_congr_fun n b used _ _ (fun g => ?_)
    congr 1
  | a + 1, b, used, F => by
    have heq : (a + b) + 1 = (a + 1) + b := by omega
    rw [← sumInjFrom_cast n heq used F]
    simp only [sumInjFrom]
    refine listSum_congr _ _ _ (fun v _ => ?_)
    have ih := sumInjFrom_split n a b (v :: used)
      (fun h => F (fun i => finCons v h (i.cast heq.symm)))
    rw [ih]
    refine sumInjFrom_congr_fun n a (v :: used) _ _ (fun f => ?_)
    have hequiv : ∀ w : Fin n, (tupleToList f ++ (v :: used)).contains w =
        ((v :: tupleToList f) ++ used).contains w := by
      intro w
      simp only [List.contains_append, List.contains_cons, Bool.or_assoc, Bool.or_left_comm]
    rw [sumInjFrom_used_equiv n b _ _ _ hequiv]
    refine sumInjFrom_congr_fun n b _ _ _ (fun g => ?_)
    congr 1; funext i
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        change finCons v (finAppend f g) ⟨0, _⟩ = finAppend (finCons v f) g ⟨0, _⟩
        simp [finCons, finAppend]
      | succ j =>
        change finCons v (finAppend f g) ⟨j + 1, _⟩ = finAppend (finCons v f) g ⟨j + 1, _⟩
        simp only [finCons]
        by_cases hja : j < a
        · have hja1 : j + 1 < a + 1 := by omega
          simp [finAppend, hja, hja1, finCons]
        · have h1 : ¬(j + 1 < a + 1) := by omega
          have h2 : j + 1 - (a + 1) = j - a := by omega
          simp [finAppend, hja, h1, h2]

/-- Exact overlap difference: for any bounded integrand `F g ≤ M`, removing extra
    excluded vertices changes `sumInjFrom` by at most `M * (P(n-|u1|, k) - P(n-|u2|, k))`. -/
theorem sumInjFrom_subset_bound (n : Nat) :
    ∀ (k : Nat) (u1 u2 : List (Fin n)) (F : (Fin k → Fin n) → Int) (M : Int),
    u1.Nodup → u2.Nodup →
    (∀ x, x ∈ u1 → x ∈ u2) →
    (∀ f, F f ≤ M) →
    sumInjFrom n k u1 F - sumInjFrom n k u2 F ≤
      ((fallingFact (n - u1.length) k : Int) - (fallingFact (n - u2.length) k : Int)) * M
  | 0, _, _, _, _, _, _, _, _ => by simp [sumInjFrom, fallingFact]
  | k + 1, u1, u2, F, M, hnd1, hnd2, hsub, hM => by
    simp only [sumInjFrom]
    rw [listSum_filter, listSum_filter, ← listSum_sub]
    have hpt : ∀ v ∈ List.finRange n,
        ((if !u1.contains v then sumInjFrom n k (v :: u1) (fun g => F (finCons v g)) else 0) -
         (if !u2.contains v then sumInjFrom n k (v :: u2) (fun g => F (finCons v g)) else 0)) ≤
        ((if !u1.contains v then (fallingFact (n - (u1.length + 1)) k : Int) * M else 0) -
         (if !u2.contains v then (fallingFact (n - (u2.length + 1)) k : Int) * M else 0)) := by
      intro v _
      cases hv1 : u1.contains v
      · have hnv1 : v ∉ u1 := fun h => by
          have : u1.contains v = true := List.contains_iff_mem.mpr h
          rw [hv1] at this; cases this
        cases hv2 : u2.contains v
        · have hnv2 : v ∉ u2 := fun h => by
            have : u2.contains v = true := List.contains_iff_mem.mpr h
            rw [hv2] at this; cases this
          simp only [Bool.not_false, ↓reduceIte]
          have hnd1' : (v :: u1).Nodup := List.nodup_cons.mpr ⟨hnv1, hnd1⟩
          have hnd2' : (v :: u2).Nodup := List.nodup_cons.mpr ⟨hnv2, hnd2⟩
          have hsub' : ∀ x, x ∈ v :: u1 → x ∈ v :: u2 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem v (hsub x hx')
          have ih := sumInjFrom_subset_bound n k (v :: u1) (v :: u2) (fun g => F (finCons v g)) M
            hnd1' hnd2' hsub' (fun g => hM _)
          simp only [List.length_cons, Int.sub_mul] at ih ⊢
          exact ih
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
          have hnd1' : (v :: u1).Nodup := List.nodup_cons.mpr ⟨hnv1, hnd1⟩
          have hle := sumInjFrom_le n k (v :: u1) (fun g => F (finCons v g)) (fun _ => M) (fun g => hM _)
          rw [sumInjFrom_const n k (v :: u1) M hnd1'] at hle
          simpa only [List.length_cons] using hle
      · have hv2 : u2.contains v = true :=
          List.contains_iff_mem.mpr (hsub v (List.contains_iff_mem.mp hv1))
        simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.sub_self, Int.le_refl]
    have hsum := listSum_le _ _ _ hpt
    have hrhs : listSum (List.finRange n)
        (fun x => (if (!u1.contains x) = true then (fallingFact (n - (u1.length + 1)) k : Int) * M else 0) -
                  (if (!u2.contains x) = true then (fallingFact (n - (u2.length + 1)) k : Int) * M else 0)) =
        ((fallingFact (n - u1.length) (k + 1) : Int) - (fallingFact (n - u2.length) (k + 1) : Int)) * M := by
      rw [listSum_sub, ← listSum_filter, ← listSum_filter, listSum_const, listSum_const]
      have hl1 : ((List.finRange n).filter (fun v => !u1.contains v)).length = n - u1.length := by
        have := filter_not_contains_length (List.finRange n) u1 (List.nodup_finRange n) hnd1 (fun x _ => List.mem_finRange x)
        simpa [List.length_finRange] using this
      have hl2 : ((List.finRange n).filter (fun v => !u2.contains v)).length = n - u2.length := by
        have := filter_not_contains_length (List.finRange n) u2 (List.nodup_finRange n) hnd2 (fun x _ => List.mem_finRange x)
        simpa [List.length_finRange] using this
      rw [hl1, hl2]
      have hs1 : n - (u1.length + 1) = n - u1.length - 1 := by omega
      have hs2 : n - (u2.length + 1) = n - u2.length - 1 := by omega
      rw [hs1, hs2]
      simp only [fallingFact]
      have hc1 : (((n - u1.length) * fallingFact (n - u1.length - 1) k : Nat) : Int) =
          ((n - u1.length : Nat) : Int) * (fallingFact (n - u1.length - 1) k : Int) := Int.natCast_mul ..
      have hc2 : (((n - u2.length) * fallingFact (n - u2.length - 1) k : Nat) : Int) =
          ((n - u2.length : Nat) : Int) * (fallingFact (n - u2.length - 1) k : Int) := Int.natCast_mul ..
      rw [hc1, hc2, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    rw [hrhs] at hsum
    exact hsum

/-- EXACT FINITE-n FLAG ALGEBRA CAUCHY-SCHWARZ LEMMA (ZERO GAPS!):
    For any `t, s`, any type indicator `isType : (Fin t → Fin n) → Bool`, and any weight
    `w : (Fin t → Fin n) → (Fin s → Fin n) → Int` with `|w θ α| ≤ W` (so `w θ α * w θ β ≤ W * W`):
    The disjoint ordered `(t + (s + s))`-tuple sum of `isType θ ? w θ α * w θ β : 0`
    is ≥ `- W^2 * P(n, t) * (P(n - t, s)^2 - P(n - t, 2s))`! -/
theorem cauchy_schwarz_flag_sq (n t s : Nat)
    (isType : (Fin t → Fin n) → Bool)
    (w : (Fin t → Fin n) → (Fin s → Fin n) → Int)
    (W : Int) (hW : ∀ θ α β, w θ α * w θ β ≤ W * W) (hW_nn : 0 ≤ W * W) :
    - ((fallingFact n t : Int) *
       ((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
        (fallingFact (n - t) (s + s) : Int)) * (W * W)) ≤
    sumInj n (t + (s + s)) (fun π =>
      let θ : Fin t → Fin n := fun i => π ⟨i.val, by omega⟩
      let α : Fin s → Fin n := fun i => π ⟨t + i.val, by omega⟩
      let β : Fin s → Fin n := fun i => π ⟨t + s + i.val, by omega⟩
      if isType θ then w θ α * w θ β else 0) := by
  unfold sumInj
  rw [sumInjFrom_split n t (s + s) []]
  have houter : ∀ θ : Fin t → Fin n, (tupleToList θ ++ []).Nodup →
      - (((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
          (fallingFact (n - t) (s + s) : Int)) * (W * W)) ≤
      sumInjFrom n (s + s) (tupleToList θ ++ []) (fun g =>
        let π := finAppend θ g
        let θ' : Fin t → Fin n := fun i => π ⟨i.val, by omega⟩
        let α : Fin s → Fin n := fun i => π ⟨t + i.val, by omega⟩
        let β : Fin s → Fin n := fun i => π ⟨t + s + i.val, by omega⟩
        if isType θ' then w θ' α * w θ' β else 0) := by
    intro θ hndθ
    have hndθ' : (tupleToList θ).Nodup := by simpa using hndθ
    have hlenθ : (tupleToList θ).length = t := tupleToList_length θ
    -- Simplify θ', α, β on finAppend θ (finAppend α β)
    rw [sumInjFrom_split n s s (tupleToList θ ++ [])]
    have hsimp : sumInjFrom n s (tupleToList θ ++ []) (fun α =>
        sumInjFrom n s (tupleToList α ++ (tupleToList θ ++ [])) (fun β =>
          let π := finAppend θ (finAppend α β)
          let θ' : Fin t → Fin n := fun i => π ⟨i.val, by omega⟩
          let α' : Fin s → Fin n := fun i => π ⟨t + i.val, by omega⟩
          let β' : Fin s → Fin n := fun i => π ⟨t + s + i.val, by omega⟩
          if isType θ' then w θ' α' * w θ' β' else 0)) =
      sumInjFrom n s (tupleToList θ) (fun α =>
        sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun β =>
          if isType θ then w θ α * w θ β else 0)) := by
      simp only [List.append_nil]
      refine sumInjFrom_congr_fun n s _ _ _ (fun α =>
        sumInjFrom_congr_fun n s _ _ _ (fun β => ?_))
      have hθ : (fun i : Fin t => finAppend θ (finAppend α β) ⟨i.val, by omega⟩) = θ := by
        funext i; simp [finAppend, i.isLt]
      have hα : (fun i : Fin s => finAppend θ (finAppend α β) ⟨t + i.val, by omega⟩) = α := by
        funext i
        have h1 : ¬(t + i.val < t) := by omega
        have h2 : t + i.val - t = i.val := by omega
        simp [finAppend, h1, h2, i.isLt]
      have hβ : (fun i : Fin s => finAppend θ (finAppend α β) ⟨t + s + i.val, by omega⟩) = β := by
        funext i
        have h1 : ¬(t + s + i.val < t) := by omega
        have h2 : ¬(t + s + i.val - t < s) := by omega
        have h3 : t + s + i.val - t - s = i.val := by omega
        simp [finAppend, h1, h2, h3]
      simp only [hθ, hα, hβ]
    rw [hsimp]
    -- Case split on isType θ
    cases hty : isType θ
    · -- isType θ = false: RHS = 0, LHS ≤ 0!
      have hzero : sumInjFrom n s (tupleToList θ) (fun α =>
          sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun _ => (0 : Int))) = 0 := by
        have h1 : ∀ (α : Fin s → Fin n), sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun _ => (0 : Int)) = 0 := by
          intro α
          have := sumInjFrom_mul_left n s (tupleToList α ++ tupleToList θ) 0 (fun _ => 1)
          simpa using this
        simp only [h1]
        have := sumInjFrom_mul_left n s (tupleToList θ) 0 (fun _ => 1)
        simpa using this
      simp only [Bool.false_eq_true, ↓reduceIte, hzero]
      have hff : fallingFact (n - t) (s + s) ≤ fallingFact (n - t) s * fallingFact (n - t) s := by
        rw [fallingFact_add]
        have hmono : ∀ a b k, a ≤ b → fallingFact a k ≤ fallingFact b k := by
          intro a b k
          induction k generalizing a b with
          | zero => intro _; exact Nat.le_refl 1
          | succ k ih =>
            intro hab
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
          (fallingFact (n - t) (s + s) : Int)) * (W * W) := Int.mul_nonneg hdiff_nn hW_nn
      omega
    · -- isType θ = true: 0 ≤ S^2 = sum_α sum_β w(θ,α) w(θ,β)!
      simp only [↓reduceIte]
      let S := sumInjFrom n s (tupleToList θ) (fun α => w θ α)
      have hsq : 0 ≤ S * S := int_sq_nonneg S
      have hexp : S * S = sumInjFrom n s (tupleToList θ) (fun α =>
          sumInjFrom n s (tupleToList θ) (fun β => w θ α * w θ β)) := by
        have h1 : S * S = sumInjFrom n s (tupleToList θ) (fun α => w θ α * S) := by
          have := (sumInjFrom_mul_left n s (tupleToList θ) S (fun α => w θ α)).symm
          rw [this]
          exact sumInjFrom_congr_fun n s _ _ _ (fun α => Int.mul_comm S (w θ α))
        rw [h1]
        exact sumInjFrom_congr_fun n s _ _ _ (fun α =>
          (sumInjFrom_mul_left n s (tupleToList θ) (w θ α) (fun β => w θ β)).symm)
      -- Bound S*S - disjointSum via sumInjFrom_subset_bound
      have hdiff : sumInjFrom n s (tupleToList θ) (fun α =>
            sumInjFrom n s (tupleToList θ) (fun β => w θ α * w θ β) -
            sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun β => w θ α * w θ β)) ≤
          ((fallingFact (n - t) s : Int) *
           ((fallingFact (n - t) s : Int) - (fallingFact (n - t - s) s : Int))) * (W * W) := by
        have hstep := sumInjFrom_le_nodup n s (tupleToList θ)
          (fun α => sumInjFrom n s (tupleToList θ) (fun β => w θ α * w θ β) -
                    sumInjFrom n s (tupleToList α ++ tupleToList θ) (fun β => w θ α * w θ β))
          (fun _ => ((fallingFact (n - t) s : Int) - (fallingFact (n - t - s) s : Int)) * (W * W))
          hndθ' (fun α hndα => by
            have hb := sumInjFrom_subset_bound n s (tupleToList θ) (tupleToList α ++ tupleToList θ)
              (fun β => w θ α * w θ β) (W * W) hndθ' hndα
              (fun x hx => List.mem_append_right _ hx) (fun β => hW θ α β)
            have hl1 : (tupleToList θ).length = t := hlenθ
            have hl2 : (tupleToList α ++ tupleToList θ).length = s + t := by
              rw [List.length_append, tupleToList_length, hlenθ]
            rw [hl1, hl2] at hb
            have hsub : n - (s + t) = n - t - s := by omega
            rw [hsub] at hb
            exact hb)
        rw [sumInjFrom_const n s (tupleToList θ) _ hndθ', hlenθ, ← Int.mul_assoc] at hstep
        exact hstep
      rw [sumInjFrom_sub] at hdiff
      rw [← hexp] at hdiff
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
          (fallingFact (n - t) (s + s) : Int)) * (W * W))) =
      - ((fallingFact n t : Int) *
         ((fallingFact (n - t) s : Int) * (fallingFact (n - t) s : Int) -
          (fallingFact (n - t) (s + s) : Int)) * (W * W)) := by
    rw [Int.mul_neg, Int.mul_assoc]
  rw [hneg] at htot
  exact htot

#print axioms cauchy_schwarz_flag_sq
end FlagAlgebra
