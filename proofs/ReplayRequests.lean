/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Requests for a first-occurrence stream. A word is stored in reverse order.
Ranks 1 through p have already been emitted.
-/
namespace ReplayRequests

def fresh (p : Nat) : List Nat → List Nat
  | [] => []
  | x :: w => if x ≤ p then fresh p w else x :: fresh p w

def stairs (p : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if n+1 ≤ p then [] else (n+1) :: stairs p n

def left : Nat → List Nat → Nat
  | r, [] => r
  | r, x :: w => left (if x = r then r-1 else r) w

def Bounded (w : List Nat) (r : Nat) : Prop := ∀ x ∈ w, 0 < x ∧ x ≤ r

theorem erase_old {w p} (h : ∀ x ∈ w, x ≤ p) : fresh p w = [] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x (by simp)
    simp [fresh, hx]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem stairs_empty {r p} (h : r ≤ p) : stairs p r = [] := by
  cases r with
  | zero => rfl
  | succ r => simp [stairs, h]

theorem stairs_ne {r p} (h : p < r) : stairs p r ≠ [] := by
  cases r with
  | zero => omega
  | succ r => simp [stairs, Nat.not_le.mpr h]

theorem left_le (w : List Nat) (r : Nat) : left r w ≤ r := by
  induction w generalizing r with
  | nil => simp [left]
  | cons x w ih =>
    rw [left]
    exact Nat.le_trans (ih _) (by split <;> omega)

theorem missing {t r : Nat} {w : List Nat}
    (h : t ≤ r) (absent : t ∉ w) : t ≤ left r w := by
  induction w generalizing r with
  | nil => exact h
  | cons x w ih =>
    simp only [List.mem_cons, not_or] at absent
    rw [left]
    exact ih (by split <;> omega) absent.2

theorem tail_bound {x r w} (h : Bounded (x :: w) r) : Bounded w r :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem lower_ceiling {r w} (h : Bounded (r :: w) r) (nd : (r :: w).Nodup) :
    Bounded w (r-1) := by
  intro y hy
  have m := tail_bound h y hy
  have ne : y ≠ r := by
    intro e
    subst y
    exact (List.nodup_cons.mp nd).1 hy
  omega

theorem threshold {r p : Nat} {w : List Nat} (h : Bounded w r) (nd : w.Nodup)
    (hr : p ≤ r) : fresh p w = stairs p r ↔ left r w ≤ p := by
  induction w generalizing r with
  | nil =>
    simp only [fresh, left]
    by_cases e : r ≤ p
    · simp [stairs_empty e, e]
    · have m := stairs_ne (Nat.lt_of_not_ge e)
      simp [e, Ne.symm m]
  | cons x w ih =>
    have hx := h x (by simp)
    have hn := List.nodup_cons.mp nd
    by_cases eq : r ≤ p
    · have a := erase_old (w := x :: w) (p := p)
        (fun y hy => Nat.le_trans (h y hy).2 eq)
      exact iff_of_true (a.trans (stairs_empty eq).symm) (Nat.le_trans (left_le _ _) eq)
    cases r with
    | zero => omega
    | succ r =>
      by_cases top : x = r+1
      · subst x
        have ib := lower_ceiling h nd
        simp only [Nat.add_sub_cancel] at ib
        simp [left, fresh, stairs, eq]
        exact ih ib hn.2 (by omega)
      · simp [left, top]
        by_cases old : x ≤ p
        · simp [fresh, old]
          exact ih (tail_bound h) hn.2 hr
        · have lo := missing hx.2 hn.1
          have bad : ¬ left (r+1) w ≤ p := by omega
          simp [fresh, old, stairs, eq, top, bad]

theorem threshold_extend {w r p q} (h : Bounded w r) (nd : w.Nodup)
    (ok : fresh p w = stairs p r) (le : p ≤ q) (bound : q ≤ r) :
    fresh q w = stairs q r :=
  (threshold h nd bound).mpr <| Nat.le_trans
    ((threshold h nd (Nat.le_trans le bound)).mp ok) le

theorem ready_at_left {w r} (h : Bounded w r) (nd : w.Nodup) :
    fresh (left r w) w = stairs (left r w) r :=
  (threshold h nd (left_le _ _)).mpr (Nat.le_refl _)

theorem nonempty_interval {w r} (pos : 0 < r) (m : r ∈ w) : left r w < r := by
  induction w with
  | nil => simp at m
  | cons x w ih =>
    rw [left]
    by_cases e : x = r
    · simp only [e, ↓reduceIte]
      have h := left_le w (r-1)
      omega
    · simp [e]
      exact ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))

/-- A request with identifier and half-open progress interval [lo,hi). -/
structure Arc where
  tag : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Ready (a : Arc) (p : Nat) : Prop := a.lo ≤ p ∧ p < a.hi
def Hits (a : Arc) (t : Nat) : Prop := a.lo < t ∧ t ≤ a.hi
instance (a p) : Decidable (Ready a p) := by unfold Ready; infer_instance
instance (a t) : Decidable (Hits a t) := by unfold Hits; infer_instance

def step (a : Arc) (p : Nat) : Nat := if Ready a p then a.hi else p

theorem step_ok {a p} (u : Ready a p) : step a p = a.hi := by simp [step, u]

theorem step_ge (a p) : p ≤ step a p := by
  by_cases u : Ready a p <;> simp [step, u]
  exact Nat.le_of_lt u.2

theorem step_mono {p q} (le : p ≤ q) (a : Arc) : step a p ≤ step a q := by
  by_cases u : Ready a p
  · by_cases v : Ready a q
    · rw [step_ok u, step_ok v]
      exact Nat.le_refl _
    · rw [step_ok u]
      have l : a.hi ≤ q := by unfold Ready at u v; omega
      exact Nat.le_trans l (step_ge _ _)
  · rw [show step a p = p by simp [step, u]]
    exact Nat.le_trans le (step_ge _ _)

theorem step_le {p q} (le : p ≤ q) {a : Arc} (h : a.hi ≤ q) : step a p ≤ q := by
  unfold step
  split <;> omega

theorem step_word {r p w} (i : Nat) (h : Bounded w r) (nd : w.Nodup)
    (hr : p < r) :
    step ⟨i,left r w,r⟩ p = r ↔ fresh p w = stairs p r := by
  rw [threshold h nd (Nat.le_of_lt hr)]
  simp [step, Ready, hr]
  omega

theorem step_old {r p w} (i : Nat) (h : Bounded w r) (hr : r ≤ p) :
    fresh p w = [] ∧ step ⟨i,left r w,r⟩ p = p :=
  ⟨erase_old (fun x hx => Nat.le_trans (h x hx).2 hr),
    Nat.le_antisymm (step_le (Nat.le_refl _) hr) (step_ge _ _)⟩

/-- The head is the most recent request. Steps that emit nothing can be dropped. -/
inductive Path : List Arc → Nat → Prop where
  | base : Path [] 0
  | add {s p a} : Path s p → Ready a p → Path (a :: s) a.hi

theorem Path.hits {s p} (h : Path s p) {t} (pos : 0 < t) (le : t ≤ p) :
    ∃ a ∈ s, Hits a t := by
  induction h with
  | base => omega
  | @add s q a old u ih =>
    by_cases m : t ≤ q
    · obtain ⟨b,hb,w⟩ := ih m
      exact ⟨b,List.mem_cons_of_mem _ hb,w⟩
    · exact ⟨a,by simp,Nat.lt_of_le_of_lt u.1 (Nat.lt_of_not_ge m),le⟩

theorem Path.bound {s p} (h : Path s p) {n} (endpoints : ∀ a ∈ s, a.hi ≤ n) :
    p ≤ n := by
  cases h with
  | base => exact Nat.zero_le _
  | add _ _ => exact endpoints _ (by simp)

theorem Path.contains_le {s p} (h : Path s p) : ∀ a ∈ s, a.hi ≤ p := by
  induction h with
  | base => simp
  | @add s q a old u ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | m
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih b m) (Nat.le_of_lt u.2)

theorem Path.distinct {s p} (h : Path s p) : s.Nodup := by
  induction h with
  | base => exact List.nodup_nil
  | @add s q a old u ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun m => Nat.not_le.mpr u.2 (old.contains_le a m),ih⟩

/-- Every arc in the plan has an exclusive rank within the whole pool. -/
def Forced (pool plan : List Arc) (n : Nat) : Prop :=
  ∀ a ∈ plan, ∃ t, 0 < t ∧ t ≤ n ∧ Hits a t ∧ ∀ b ∈ pool, Hits b t → b = a

theorem forced_subset {pool plan other n} (f : Forced pool plan n)
    (sub : other ⊆ pool) (runs : Path other n) : plan ⊆ other := by
  intro a ha
  obtain ⟨t,pos,le,_,only⟩ := f a ha
  obtain ⟨b,m,g⟩ := runs.hits pos le
  rw [← only b (sub m) g]
  exact m

theorem count_subset {α : Type} [DecidableEq α] {s r : List α}
    (nd : s.Nodup) (sub : s ⊆ r) : s.length ≤ r.length := by
  induction s generalizing r with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    have m : a ∈ r := sub (by simp)
    have h := List.nodup_cons.mp nd
    have incl : s ⊆ r.erase a := by
      intro b hb
      have ne : b ≠ a := by
        intro e
        subst b
        exact h.1 hb
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    have le := ih h.2 incl
    rw [List.length_erase_of_mem m] at le
    have pos := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem forced_lower {pool plan other n} (f : Forced pool plan n)
    (works : Path plan n) (sub : other ⊆ pool) (runs : Path other n) :
    plan.length ≤ other.length :=
  count_subset works.distinct (forced_subset f sub runs)

theorem path_last {a s p} (h : Path (a :: s) p) :
    a.hi = p ∧ ∃ q, Path s q ∧ Ready a q := by
  cases h with
  | add prev u => exact ⟨rfl,_,prev,u⟩

theorem forced_only {pool plan other n} (f : Forced pool plan n)
    (works : Path plan n) (sub : other ⊆ pool) (runs : Path other n)
    (len : other.length ≤ plan.length) : other = plan := by
  have inc := forced_subset f sub runs
  clear f sub
  induction plan generalizing other n with
  | nil => simpa using len
  | cons a s ih =>
    cases other with
    | nil => have z : a ∈ ([] : List Arc) := inc (by simp); simp at z
    | cons b t =>
      obtain ⟨ha,q,hq,aq⟩ := path_last works
      obtain ⟨hb,r,hr,br⟩ := path_last runs
      have eq : a = b := by
        rcases List.mem_cons.mp (inc (by simp : a ∈ a :: s)) with e|m
        · exact e
        · have h := hr.contains_le a m
          unfold Ready at br
          omega
      subst b
      have tail : s ⊆ t := by
        intro x hx
        have hx' := hq.contains_le x hx
        rcases List.mem_cons.mp (inc (List.mem_cons_of_mem _ hx)) with e|g
        · subst x
          exact False.elim (Nat.not_le.mpr aq.2 hx')
        · exact g
      have le := count_subset hq.distinct tail
      simp only [List.length_cons] at len
      have upper : r ≤ q := by
        apply Nat.le_of_not_gt
        intro bad
        have ne : t ≠ [] := by
          intro e
          subst t
          cases hr
          omega
        obtain ⟨c,cs,e⟩ := List.exists_cons_of_ne_nil ne
        subst t
        have first := (path_last hr).1
        have shrink : s ⊆ cs := by
          intro x hx
          rcases List.mem_cons.mp (tail hx) with e | g
          · subst x
            have v := hq.contains_le c hx
            omega
          · exact g
        have a1 := count_subset hq.distinct shrink
        simp only [List.length_cons] at len
        omega
      have lower := hq.bound (fun x hx => hr.contains_le x (tail hx))
      have e : q = r := by omega
      subst r
      exact congrArg (List.cons a) (ih hq hr (by omega) tail)

/-- An order-preserving selection of at most k useful requests. -/
def Can (pool : List Arc) (k p : Nat) : Prop :=
  ∃ s, s.Sublist pool ∧ s.length ≤ k ∧ Path s p

theorem can_zero (pool k) : Can pool k 0 :=
  ⟨[],List.nil_sublist _,Nat.zero_le _,Path.base⟩

theorem can_skip {pool k p} (a) (h : Can pool k p) : Can (a :: pool) k p := by
  obtain ⟨s,m,le,q⟩ := h
  exact ⟨s,m.cons _,le,q⟩

theorem can_add {pool k p} (a) (h : Can pool k p) :
    Can (a :: pool) (k+1) (step a p) := by
  obtain ⟨s,m,le,q⟩ := h
  by_cases u : Ready a p
  · rw [step_ok u]
    exact ⟨a :: s,m.cons_cons _,Nat.succ_le_succ le,Path.add q u⟩
  · rw [show step a p = p by simp [step, u]]
    exact ⟨s,m.cons _,Nat.le_succ_of_le le,q⟩

def best : List Arc → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: r, k+1 => max (best r (k+1)) (step a (best r k))

theorem best_possible (r k) : Can r k (best r k) := by
  induction r generalizing k with
  | nil => exact can_zero _ _
  | cons a r ih =>
    cases k with
    | zero => exact can_zero _ _
    | succ k =>
      rw [best, Nat.max_def]
      split
      · exact can_add _ (ih k)
      · exact can_skip _ (ih (k+1))

theorem best_upper {r k p} (h : Can r k p) : p ≤ best r k := by
  obtain ⟨s,m,le,q⟩ := h
  induction m generalizing p k with
  | slnil => cases q; exact Nat.le_refl _
  | @cons s r a m ih =>
    cases k with
    | zero =>
      have e : s = [] := by simpa using le
      subst s
      cases q
      exact Nat.le_refl _
    | succ k =>
      rw [best]
      exact Nat.le_trans (ih le q) (Nat.le_max_left _ _)
  | @cons_cons s r a m ih =>
    obtain ⟨e,t,old,u⟩ := path_last q
    cases k with
    | zero => simp at le
    | succ k =>
      rw [best, ← e, ← step_ok u]
      have cap : s.length ≤ k := by simpa using le
      exact Nat.le_trans (step_mono (ih cap old) a) (Nat.le_max_right _ _)

theorem best_iff {pool n k} (bounds : ∀ a ∈ pool, a.hi ≤ n) :
    Can pool k n ↔ best pool k = n := by
  constructor
  · intro h
    obtain ⟨s,m,_,q⟩ := best_possible pool k
    exact Nat.le_antisymm (q.bound (fun x hx => bounds x (m.subset hx))) (best_upper h)
  · intro e
    rw [← e]
    exact best_possible _ _

theorem best_mono {i j} (h : i ≤ j) (pool) : best pool i ≤ best pool j := by
  obtain ⟨s,m,le,q⟩ := best_possible pool i
  exact best_upper ⟨s,m,Nat.le_trans le h,q⟩

theorem ordered_minimum {pool n k} (bounds : ∀ a ∈ pool, a.hi ≤ n)
    (last : best pool (k+1) = n) (short : best pool k < n) :
    Can pool (k+1) n ∧ ∀ j, Can pool j n → k+1 ≤ j := by
  refine ⟨(best_iff bounds).mpr last, ?_⟩
  intro j h
  by_cases le : j ≤ k
  · have a := best_mono le pool
    rw [(best_iff bounds).mp h] at a
    omega
  · omega

def reach (p : Nat) : List Arc → Nat
  | [] => p
  | a :: s => max (step a p) (reach p s)

def greedy (pool : List Arc) : Nat → Nat
  | 0 => 0
  | k+1 => reach (greedy pool k) pool

theorem reach_ge (p s) : p ≤ reach p s := by
  cases s with
  | nil => exact Nat.le_refl _
  | cons a s => exact Nat.le_trans (step_ge a p) (Nat.le_max_left _ _)

theorem hit_le {a s} (h : a ∈ s) (p) : step a p ≤ reach p s := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    rw [reach]
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

theorem reach_attained {p s} (g : p < reach p s) :
    ∃ a ∈ s, Ready a p ∧ reach p s = a.hi := by
  induction s with
  | nil => simp [reach] at g
  | cons a s ih =>
    rw [reach, Nat.max_def] at *
    split at g
    · rename_i h
      obtain ⟨b,m,u,e⟩ := ih g
      exact ⟨b,List.mem_cons_of_mem _ m,u,by simp [e,show step a p ≤ b.hi from e ▸ h]⟩
    · rename_i h
      have ok : Ready a p := by
        by_cases r : Ready a p
        · exact r
        · simp [step,r] at g
      exact ⟨a,by simp,ok,by rw [show
        (if step a p ≤ reach p s then reach p s else step a p) = step a p by simp [h],
          step_ok ok]⟩

def AnyPlan (pool : List Arc) (k p : Nat) : Prop :=
  ∃ s, s ⊆ pool ∧ s.length ≤ k ∧ Path s p

theorem greedy_attained (pool k) : AnyPlan pool k (greedy pool k) := by
  induction k with
  | zero => exact ⟨[],List.nil_subset _,Nat.le_refl _,Path.base⟩
  | succ k ih =>
    obtain ⟨s,m,le,q⟩ := ih
    rw [greedy]
    rcases Nat.eq_or_lt_of_le (reach_ge (greedy pool k) pool) with e | g
    · rw [← e]
      exact ⟨s,m,Nat.le_succ_of_le le,q⟩
    · obtain ⟨a,ma,u,e⟩ := reach_attained g
      rw [e]
      refine ⟨a :: s,?_,Nat.succ_le_succ le,Path.add q u⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ma
      · exact m h

theorem greedy_bound {s p} (q : Path s p) {pool} (sub : s ⊆ pool) :
    p ≤ greedy pool s.length := by
  induction q with
  | base => exact Nat.le_refl _
  | @add s t a old u ih =>
    have l := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [List.length_cons,greedy,← step_ok u]
    exact Nat.le_trans (step_mono l a) (hit_le (sub (by simp)) _)

theorem greedy_mono (pool) {i j} (h : i ≤ j) : greedy pool i ≤ greedy pool j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (reach_ge _ _)

theorem greedy_iff {pool k n} (bounds : ∀ a ∈ pool, a.hi ≤ n) :
    AnyPlan pool k n ↔ greedy pool k = n := by
  constructor
  · rintro ⟨s,sub,l,q⟩
    obtain ⟨t,m,_,path⟩ := greedy_attained pool k
    exact Nat.le_antisymm (path.bound (fun x hx => bounds x (m hx)))
      (Nat.le_trans (greedy_bound q sub) (greedy_mono pool l))
  · intro e
    rw [← e]
    exact greedy_attained pool k

theorem greedy_minimum {pool n k} (bounds : ∀ a ∈ pool, a.hi ≤ n)
    (last : greedy pool (k+1) = n) (short : greedy pool k < n) :
    AnyPlan pool (k+1) n ∧ ∀ j, AnyPlan pool j n → k+1 ≤ j := by
  refine ⟨(greedy_iff bounds).mpr last, ?_⟩
  intro j h
  by_cases le : j ≤ k
  · have a := greedy_mono pool le
    rw [(greedy_iff bounds).mp h] at a
    omega
  · omega

theorem distinct_cuts {pool i j a} (ma : a ∈ pool) (lt : i < j)
    (hit : Hits a (greedy pool i + 1)) : ¬ Hits a (greedy pool j + 1) := by
  have ready : Ready a (greedy pool i) := by unfold Ready; unfold Hits at hit; omega
  have h := hit_le ma (greedy pool i)
  rw [step_ok ready,← greedy] at h
  have l := greedy_mono pool lt
  unfold Hits
  omega

theorem relax_order {pool k p} (h : Can pool k p) : AnyPlan pool k p := by
  obtain ⟨s,m,l,q⟩ := h
  exact ⟨s,m.subset,l,q⟩

theorem ordered_le_free (pool k) : best pool k ≤ greedy pool k := by
  obtain ⟨s,m,l,q⟩ := relax_order (best_possible pool k)
  exact Nat.le_trans (greedy_bound q m) (greedy_mono pool l)

/-- Replay of all selected requests, including requests that become silent. -/
def peak : List Arc → Nat
  | [] => 0
  | a :: s => max (peak s) a.hi

def Valid : List Arc → Prop
  | [] => True
  | a :: s => Valid s ∧ a.lo ≤ peak s

def Sorted (s : List Arc) := s.Pairwise (fun a b => b.tag < a.tag)

def Enabled (s : List Arc) (a : Arc) : Prop :=
  a.lo = 0 ∨ ∃ b ∈ s, b.tag < a.tag ∧ a.lo ≤ b.hi

def Rules (s : List Arc) : Prop := ∀ a ∈ s, Enabled s a

theorem peak_member {a s} (m : a ∈ s) : a.hi ≤ peak s := by
  induction s with
  | nil => simp at m
  | cons b s ih =>
    rw [peak]
    rcases List.mem_cons.mp m with rfl | k
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih k) (Nat.le_max_left _ _)

theorem peak_some {s : List Arc} (pos : 0 < peak s) : ∃ b ∈ s, b.hi = peak s := by
  induction s with
  | nil => simp [peak] at pos
  | cons a s ih =>
    rw [peak] at pos ⊢
    by_cases e : peak s ≤ a.hi
    · exact ⟨a,by simp,by omega⟩
    · obtain ⟨b,m,g⟩ := ih (by omega)
      exact ⟨b,List.mem_cons_of_mem _ m,by omega⟩

theorem sorted_head {a s} (h : Sorted (a :: s)) : ∀ b ∈ s, b.tag < a.tag :=
  (List.pairwise_cons.mp h).1

theorem sorted_tail {a s} (h : Sorted (a :: s)) : Sorted s :=
  (List.pairwise_cons.mp h).2

theorem enabled_mono {s t a} (st : s ⊆ t) (h : Enabled s a) : Enabled t a := by
  rcases h with e | ⟨b,m,u,v⟩
  · exact Or.inl e
  · exact Or.inr ⟨b,st m,u,v⟩

theorem rules_of_valid {s} (h : Sorted s) (v : Valid s) : Rules s := by
  induction s with
  | nil => simp [Rules]
  | cons a s ih =>
    rw [Valid] at v
    intro b m
    rcases List.mem_cons.mp m with rfl | k
    · by_cases e : b.lo = 0
      · exact Or.inl e
      · obtain ⟨c,mc,u⟩ := peak_some (s := s) (by omega)
        exact Or.inr ⟨c,List.mem_cons_of_mem _ mc,sorted_head h c mc,by omega⟩
    · exact enabled_mono (fun _ x => List.mem_cons_of_mem _ x) (ih (sorted_tail h) v.1 b k)

theorem inherited_rules {a s} (h : Sorted (a :: s)) (r : Rules (a :: s)) : Rules s := by
  intro b mb
  rcases r b (List.mem_cons_of_mem _ mb) with e | ⟨c,mc,u,v⟩
  · exact Or.inl e
  · rcases List.mem_cons.mp mc with e | k
    · subst c
      have l := sorted_head h b mb
      omega
    · exact Or.inr ⟨c,k,u,v⟩

theorem valid_of_rules {s} (h : Sorted s) (r : Rules s) : Valid s := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    refine ⟨ih (sorted_tail h) (inherited_rules h r),?_⟩
    rcases r a (by simp) with e | ⟨b,m,u,v⟩
    · omega
    · rcases List.mem_cons.mp m with e | k
      · subst b
        omega
      · exact Nat.le_trans v (peak_member k)

theorem rule_equivalence {s} (h : Sorted s) : Valid s ↔ Rules s :=
  ⟨rules_of_valid h,valid_of_rules h⟩

theorem union_valid {s t u} (a : Sorted s) (b : Sorted t) (c : Sorted u)
    (m : ∀ x, x ∈ u ↔ x ∈ s ∨ x ∈ t) (p : Valid s) (q : Valid t) : Valid u := by
  apply valid_of_rules c
  intro x hx
  rcases (m x).mp hx with l | r
  · exact enabled_mono (fun y hy => (m y).mpr (.inl hy)) (rules_of_valid a p x l)
  · exact enabled_mono (fun y hy => (m y).mpr (.inr hy)) (rules_of_valid b q x r)

theorem prune_silent {s} (v : Valid s) : ∃ t, t.Sublist s ∧ Path t (peak s) := by
  induction s with
  | nil => exact ⟨[],.slnil,.base⟩
  | cons a s ih =>
    rw [Valid] at v
    obtain ⟨t,m,u⟩ := ih v.1
    rw [peak]
    by_cases e : a.hi ≤ peak s
    · rw [Nat.max_eq_left e]
      exact ⟨t,m.cons _,u⟩
    · rw [Nat.max_eq_right (by omega)]
      exact ⟨a :: t,m.cons_cons _,Path.add u ⟨v.2,by omega⟩⟩

theorem path_valid {s p} (h : Path s p) : Valid s ∧ peak s = p := by
  induction h with
  | base => exact ⟨trivial,rfl⟩
  | @add s p a old u ih =>
    rw [Valid,peak,ih.2]
    exact ⟨⟨ih.1,u.1⟩,Nat.max_eq_right (Nat.le_of_lt u.2)⟩

theorem mandatory {pool plan other n} (f : Forced pool plan n)
    (sub : other ⊆ pool) (v : Valid other) (e : peak other = n) :
    plan ⊆ other := by
  obtain ⟨t,m,u⟩ := prune_silent v
  rw [e] at u
  exact List.Subset.trans (forced_subset f (List.Subset.trans m.subset sub) u) m.subset

theorem positive_any_order {pool plan other n} (f : Forced pool plan n)
    (good : Path plan n) (sub : other ⊆ pool) (v : Valid other) (e : peak other = n) :
    plan.length ≤ other.length := count_subset good.distinct (mandatory f sub v e)

/-- Consecutive blocks with a unique request that reaches the right endpoint.
The other arcs can be listed in any order within each block. -/
structure Block where
  owner : Arc
  rest : List Arc
  deriving Repr

def owners (bs : List Block) := bs.map Block.owner

def allArcs : List Block → List Arc
  | [] => []
  | b :: bs => b.owner :: (b.rest ++ allArcs bs)

def edge : List Block → Nat
  | [] => 0
  | b :: _ => b.owner.hi

def clean : List Block → Bool
  | [] => true
  | b :: bs => clean bs && decide (b.owner.lo = edge bs ∧ edge bs < b.owner.hi) &&
      b.rest.all (fun a => decide (edge bs ≤ a.lo ∧ a.lo < a.hi ∧ a.hi < b.owner.hi))

theorem clean_step {b bs} (c : clean (b :: bs) = true) :
    clean bs = true ∧ b.owner.lo = edge bs ∧ edge bs < b.owner.hi ∧
    ∀ a ∈ b.rest, edge bs ≤ a.lo ∧ a.lo < a.hi ∧ a.hi < b.owner.hi := by
  simp [clean, List.all_eq_true] at c
  exact ⟨c.1.1,c.1.2.1,c.1.2.2,c.2⟩

theorem all_low {bs} (c : clean bs = true) :
    ∀ a ∈ allArcs bs, a.hi ≤ edge bs := by
  induction bs with
  | nil => simp [allArcs]
  | cons b bs ih =>
    obtain ⟨old,_,h,restr⟩ := clean_step c
    intro a m
    simp only [allArcs,List.mem_cons,List.mem_append] at m
    rw [edge]
    rcases m with e | g | k
    · rw [e]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (restr a g).2.2
    · exact Nat.le_trans (ih old a k) (Nat.le_of_lt h)

theorem owner_path {bs} (c : clean bs = true) : Path (owners bs) (edge bs) := by
  induction bs with
  | nil => exact .base
  | cons b bs ih =>
    have h := clean_step c
    exact Path.add (ih h.1) ⟨Nat.le_of_eq h.2.1,h.2.2.1⟩

theorem owner_subset (bs : List Block) : owners bs ⊆ allArcs bs := by
  induction bs with
  | nil => exact fun _ h => h
  | cons b bs ih =>
    intro a m
    change a ∈ b.owner :: owners bs at m
    simp only [allArcs,List.mem_cons,List.mem_append]
    rcases List.mem_cons.mp m with e | h
    · exact Or.inl e
    · exact Or.inr (.inr (ih h))

theorem owner_exclusive {bs} (c : clean bs = true) :
    Forced (allArcs bs) (owners bs) (edge bs) := by
  induction bs with
  | nil => simp [Forced,owners]
  | cons b bs ih =>
    obtain ⟨old,lo,lt,inside⟩ := clean_step c
    intro a m
    change a ∈ b.owner :: owners bs at m
    rw [edge]
    rcases List.mem_cons.mp m with e | w
    · subst a
      refine ⟨b.owner.hi,by omega,Nat.le_refl _,⟨by omega,Nat.le_refl _⟩,?_⟩
      intro y hy hit
      simp only [allArcs,List.mem_cons,List.mem_append] at hy
      rcases hy with g | h | k
      · exact g
      · exact False.elim ((Nat.not_le.mpr (inside y h).2.2) hit.2)
      · have le := all_low old y k
        unfold Hits at hit
        omega
    · obtain ⟨t,pos,le,h,must⟩ := ih old a w
      refine ⟨t,pos,by omega,h,?_⟩
      intro y hy hit
      simp only [allArcs,List.mem_cons,List.mem_append] at hy
      rcases hy with e | g | k
      · subst y
        unfold Hits at hit
        omega
      · have lower := (inside y g).1
        unfold Hits at hit
        omega
      · exact must y k hit

theorem clean_minimum {bs s} (c : clean bs = true) (m : s ⊆ allArcs bs)
    (v : Valid s) (e : peak s = edge bs) : bs.length ≤ s.length := by
  have a := positive_any_order (owner_exclusive c) (owner_path c) m v e
  simpa [owners] using a

theorem mask_unique {pool plan s n} (f : Forced pool plan n)
    (good : Path plan n) (m : s ⊆ pool) (v : Valid s) (e : peak s = n)
    (l : s.length ≤ plan.length) : s = plan := by
  obtain ⟨t,h,q⟩ := prune_silent v
  rw [e] at q
  have sub := List.Subset.trans h.subset m
  have le := forced_lower f good sub q
  have eq := h.eq_of_length_le (Nat.le_trans l le)
  exact eq.symm.trans (forced_only f good sub q (Nat.le_trans h.length_le l))

theorem clean_unique {bs s} (c : clean bs = true) (m : s ⊆ allArcs bs)
    (v : Valid s) (e : peak s = edge bs) (l : s.length ≤ bs.length) : s = owners bs :=
  mask_unique (owner_exclusive c) (owner_path c) m v e (by simpa [owners] using l)

/-- The selected requests have their original tags. A pair (a,b) means
keeping a requires keeping b. -/
def Before (b a : Arc) := b.tag < a.tag ∧ a.lo ≤ b.hi

def Follows (links : List (Arc × Arc)) (s : List Arc) :=
  ∀ a b, (a,b) ∈ links → a ∈ s → b ∈ s

def Necessary (pool : List Arc) (links : List (Arc × Arc)) :=
  ∀ a b, (a,b) ∈ links → 0 < a.lo ∧
    ∀ c ∈ pool, Before c a → c = b ∨ (c,b) ∈ links

def Sufficient (pool core : List Arc) (links : List (Arc × Arc)) :=
  ∀ a ∈ pool, Enabled core a ∨ ∃ b, (a,b) ∈ links ∧ Before b a

theorem follows_of_rules {pool links s}
    (h : Necessary pool links) (m : s ⊆ pool) (ord : Sorted s) (r : Rules s) :
    Follows links s := by
  induction s with
  | nil => simp [Follows]
  | cons x s ih =>
    have sub : s ⊆ pool := fun _ e => m (List.mem_cons_of_mem _ e)
    have prev := ih sub (sorted_tail ord) (inherited_rules ord r)
    intro a b l ma
    rcases List.mem_cons.mp ma with e | u
    · subst a
      obtain ⟨pos,req⟩ := h x b l
      rcases r x (by simp) with zero | ⟨c,mc,t,le⟩
      · omega
      rcases List.mem_cons.mp mc with e | k
      · subst c
        omega
      rcases req c (sub k) ⟨t,le⟩ with eq | link
      · subst c
        exact List.mem_cons_of_mem _ k
      · exact List.mem_cons_of_mem _ (prev _ _ link k)
    · exact List.mem_cons_of_mem _ (prev _ _ l u)

theorem rules_of_follows {pool core links s} (h : Sufficient pool core links)
    (m : s ⊆ pool) (base : core ⊆ s) (f : Follows links s) : Rules s := by
  intro a ma
  rcases h a (m ma) with e | ⟨b,l,u⟩
  · exact enabled_mono base e
  · exact Or.inr ⟨b,f a b l ma,u⟩

theorem peak_mono {s t} (m : s ⊆ t) : peak s ≤ peak t := by
  by_cases pos : 0 < peak s
  · obtain ⟨x,h,e⟩ := peak_some pos
    rw [← e]
    exact peak_member (m h)
  · omega

theorem bounded_peak {s n} (h : ∀ a ∈ s, a.hi ≤ n) : peak s ≤ n := by
  by_cases pos : 0 < peak s
  · obtain ⟨x,m,e⟩ := peak_some pos
    rw [← e]
    exact h x m
  · omega

theorem exact_choices {pool core n links s} (ok : Path core n)
    (forced : Forced pool core n) (bounds : ∀ a ∈ pool, a.hi ≤ n)
    (nec : Necessary pool links) (suf : Sufficient pool core links)
    (ord : Sorted s) (m : s ⊆ pool) :
    Valid s ∧ peak s = n ↔ core ⊆ s ∧ Follows links s := by
  constructor
  · rintro ⟨v,e⟩
    exact ⟨mandatory forced m v e, follows_of_rules nec m ord (rules_of_valid ord v)⟩
  · rintro ⟨inc,g⟩
    have lower := peak_mono inc
    rw [(path_valid ok).2] at lower
    exact ⟨valid_of_rules ord (rules_of_follows suf m inc g),
      Nat.le_antisymm (bounded_peak (fun a h => bounds a (m h))) lower⟩

theorem closure_intersection {links s t u} (p : Follows links s) (q : Follows links t)
    (m : ∀ a, a ∈ u ↔ a ∈ s ∧ a ∈ t) : Follows links u := by
  intro a b l h
  obtain ⟨x,y⟩ := (m a).mp h
  exact (m b).mpr ⟨p a b l x,q a b l y⟩

theorem closure_union {links s t u} (p : Follows links s) (q : Follows links t)
    (m : ∀ a, a ∈ u ↔ a ∈ s ∨ a ∈ t) : Follows links u := by
  intro a b l h
  apply (m b).mpr
  exact ((m a).mp h).imp (p a b l) (q a b l)

/-- For set coverage, an exclusive symbol gives a weaker obligation. -/
def Covers (s : List Arc) (w : Arc → List Nat) (n : Nat) :=
  ∀ i, 0 < i → i ≤ n → ∃ a ∈ s, i ∈ w a

def Exclusive (pool plan : List Arc) (w : Arc → List Nat) (n : Nat) :=
  ∀ a ∈ plan, ∃ i, 0 < i ∧ i ≤ n ∧ i ∈ w a ∧ ∀ b ∈ pool, i ∈ w b → b = a

theorem set_necessary {pool plan s w n} (f : Exclusive pool plan w n)
    (sub : s ⊆ pool) (c : Covers s w n) : plan ⊆ s := by
  intro a ma
  obtain ⟨i,pos,le,_,unique⟩ := f a ma
  obtain ⟨b,mb,r⟩ := c i pos le
  rw [← unique b (sub mb) r]
  exact mb

theorem set_minimum {pool plan s w n} (f : Exclusive pool plan w n)
    (nd : plan.Nodup) (sub : s ⊆ pool) (c : Covers s w n) :
    plan.length ≤ s.length := count_subset nd (set_necessary f sub c)

theorem hits_are_members {a w i} (e : a.lo = left a.hi w) (h : Hits a i) : i ∈ w := by
  by_cases m : i ∈ w
  · exact m
  · have l := missing h.2 m
    rw [← e] at l
    exact False.elim (Nat.not_le.mpr h.1 l)

theorem covers_of_path {s p} {w : Arc → List Nat}
    (h : Path s p) (e : ∀ a ∈ s, a.lo = left a.hi (w a)) : Covers s w p := by
  intro i pos le
  obtain ⟨a,m,q⟩ := h.hits pos le
  exact ⟨a,m,hits_are_members (e a m) q⟩

instance (a b : Arc) : Decidable (Before b a) := by unfold Before; infer_instance

def needCheck (pool : List Arc) (ls : List (Arc × Arc)) : Bool :=
  ls.all fun l => decide (0 < l.1.lo) && pool.all fun b =>
    decide (Before b l.1 → b = l.2 ∨ (b,l.2) ∈ ls)

theorem need_ok {pool ls} (h : needCheck pool ls = true) : Necessary pool ls := by
  simp only [needCheck,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun a b m => h (a,b) m

def supplied (s : List Block) (a : Arc) : Bool :=
  decide (a.lo = 0) || match s with
    | [] => false
    | b :: _ => decide (Before b.owner a)

theorem supplied_ok {s a} (h : supplied s a = true) : Enabled (owners s) a := by
  cases s with
  | nil =>
    simp [supplied] at h
    exact Or.inl h
  | cons b s =>
    simp [supplied] at h
    exact h.imp_right (fun e => ⟨b.owner,by simp [owners],e⟩)

def enoughCheck (ls : List (Arc × Arc)) : List Block → Bool
  | [] => true
  | b :: s => enoughCheck ls s && supplied s b.owner && b.rest.all fun a =>
      supplied s a || supplied (b :: s) a ||
        ls.any fun l => decide (l.1 = a ∧ Before l.2 a)

theorem enough_ok {bs ls} (h : enoughCheck ls bs = true) :
    Sufficient (allArcs bs) (owners bs) ls := by
  induction bs with
  | nil => simp [Sufficient,allArcs]
  | cons b bs ih =>
    rw [enoughCheck] at h
    simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,
      decide_eq_true_eq] at h
    have m : owners bs ⊆ owners (b :: bs) := List.subset_cons_of_subset _ (fun _ x => x)
    intro a ha
    simp only [allArcs,List.mem_cons,List.mem_append] at ha
    rcases ha with e | x | y
    · subst a
      exact Or.inl (enabled_mono m (supplied_ok h.1.2))
    · rcases h.2 a x with (prior|now) | ⟨⟨c,d⟩,w,eq,u⟩
      · exact Or.inl (enabled_mono m (supplied_ok prior))
      · exact Or.inl (supplied_ok now)
      · change c = a at eq
        subst c
        exact Or.inr ⟨d,w,u⟩
    · exact (ih h.1.1 a y).imp_left (enabled_mono m)

def links : List (Arc × Arc) :=
  [(⟨195,2057,2059⟩,⟨194,2053,2057⟩),
   (⟨673,4594,4595⟩,⟨672,4593,4596⟩),
   (⟨674,4596,4597⟩,⟨672,4593,4596⟩),
   (⟨740,4699,4700⟩,⟨739,4692,4699⟩),
   (⟨742,4697,4698⟩,⟨739,4692,4699⟩)]

set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

def table : List Block := [
    Block.mk (Arc.mk 821 4811 4814) [(Arc.mk 822 4811 4812)],
    Block.mk (Arc.mk 820 4810 4811) [],
    Block.mk (Arc.mk 818 4809 4810) [],
    Block.mk (Arc.mk 817 4808 4809) [],
    Block.mk (Arc.mk 816 4805 4808) [(Arc.mk 819 4805 4806)],
    Block.mk (Arc.mk 815 4803 4805) [],
    Block.mk (Arc.mk 814 4801 4803) [],
    Block.mk (Arc.mk 813 4799 4801) [],
    Block.mk (Arc.mk 810 4797 4799) [],
    Block.mk (Arc.mk 807 4794 4797) [(Arc.mk 808 4795 4796), (Arc.mk 811 4794 4795)],
    Block.mk (Arc.mk 806 4791 4794) [(Arc.mk 809 4791 4792), (Arc.mk 812 4792 4793)],
    Block.mk (Arc.mk 805 4789 4791) [],
    Block.mk (Arc.mk 799 4782 4789) [(Arc.mk 800 4784 4785), (Arc.mk 801 4785 4786), (Arc.mk 802 4783 4784), (Arc.mk 803 4782 4783), (Arc.mk 804 4786 4787)],
    Block.mk (Arc.mk 796 4780 4782) [],
    Block.mk (Arc.mk 793 4773 4780) [(Arc.mk 792 4773 4774), (Arc.mk 794 4774 4775), (Arc.mk 795 4776 4777), (Arc.mk 797 4777 4778), (Arc.mk 798 4775 4776)],
    Block.mk (Arc.mk 789 4772 4773) [],
    Block.mk (Arc.mk 788 4771 4772) [],
    Block.mk (Arc.mk 781 4768 4771) [],
    Block.mk (Arc.mk 776 4764 4768) [],
    Block.mk (Arc.mk 775 4762 4764) [(Arc.mk 772 4762 4763)],
    Block.mk (Arc.mk 771 4761 4762) [],
    Block.mk (Arc.mk 770 4760 4761) [],
    Block.mk (Arc.mk 769 4754 4760) [(Arc.mk 779 4754 4758), (Arc.mk 783 4754 4755), (Arc.mk 784 4756 4757), (Arc.mk 790 4755 4756)],
    Block.mk (Arc.mk 767 4753 4754) [],
    Block.mk (Arc.mk 766 4746 4753) [(Arc.mk 778 4748 4749), (Arc.mk 782 4746 4747), (Arc.mk 786 4749 4750), (Arc.mk 787 4750 4751), (Arc.mk 791 4747 4748)],
    Block.mk (Arc.mk 765 4745 4746) [],
    Block.mk (Arc.mk 763 4744 4745) [],
    Block.mk (Arc.mk 762 4736 4744) [(Arc.mk 764 4736 4739), (Arc.mk 768 4736 4741), (Arc.mk 773 4736 4739), (Arc.mk 774 4736 4740), (Arc.mk 777 4736 4742), (Arc.mk 780 4736 4739), (Arc.mk 785 4736 4743)],
    Block.mk (Arc.mk 757 4732 4736) [],
    Block.mk (Arc.mk 756 4730 4732) [],
    Block.mk (Arc.mk 755 4728 4730) [],
    Block.mk (Arc.mk 753 4726 4728) [],
    Block.mk (Arc.mk 752 4706 4726) [(Arc.mk 751 4706 4707), (Arc.mk 754 4710 4711), (Arc.mk 758 4706 4708), (Arc.mk 759 4711 4712), (Arc.mk 760 4706 4710), (Arc.mk 761 4706 4709)],
    Block.mk (Arc.mk 750 4704 4706) [],
    Block.mk (Arc.mk 747 4702 4704) [],
    Block.mk (Arc.mk 743 4692 4702) [(Arc.mk 739 4692 4699), (Arc.mk 740 4699 4700), (Arc.mk 741 4692 4694), (Arc.mk 742 4697 4698), (Arc.mk 745 4694 4695), (Arc.mk 746 4692 4693), (Arc.mk 748 4692 4697), (Arc.mk 749 4692 4696)],
    Block.mk (Arc.mk 738 4691 4692) [],
    Block.mk (Arc.mk 737 4690 4691) [],
    Block.mk (Arc.mk 735 4687 4690) [(Arc.mk 736 4687 4689), (Arc.mk 744 4687 4688)],
    Block.mk (Arc.mk 734 4685 4687) [],
    Block.mk (Arc.mk 733 4683 4685) [],
    Block.mk (Arc.mk 732 4681 4683) [],
    Block.mk (Arc.mk 731 4679 4681) [],
    Block.mk (Arc.mk 730 4677 4679) [],
    Block.mk (Arc.mk 729 4675 4677) [],
    Block.mk (Arc.mk 728 4673 4675) [],
    Block.mk (Arc.mk 727 4671 4673) [],
    Block.mk (Arc.mk 726 4669 4671) [],
    Block.mk (Arc.mk 725 4667 4669) [],
    Block.mk (Arc.mk 724 4665 4667) [],
    Block.mk (Arc.mk 723 4663 4665) [],
    Block.mk (Arc.mk 722 4661 4663) [],
    Block.mk (Arc.mk 721 4659 4661) [],
    Block.mk (Arc.mk 720 4657 4659) [],
    Block.mk (Arc.mk 719 4655 4657) [],
    Block.mk (Arc.mk 718 4653 4655) [],
    Block.mk (Arc.mk 717 4651 4653) [],
    Block.mk (Arc.mk 716 4649 4651) [],
    Block.mk (Arc.mk 715 4647 4649) [],
    Block.mk (Arc.mk 714 4645 4647) [],
    Block.mk (Arc.mk 713 4643 4645) [],
    Block.mk (Arc.mk 711 4642 4643) [],
    Block.mk (Arc.mk 709 4640 4642) [],
    Block.mk (Arc.mk 705 4639 4640) [],
    Block.mk (Arc.mk 704 4637 4639) [],
    Block.mk (Arc.mk 701 4634 4637) [(Arc.mk 710 4634 4635)],
    Block.mk (Arc.mk 699 4633 4634) [],
    Block.mk (Arc.mk 697 4632 4633) [],
    Block.mk (Arc.mk 695 4631 4632) [],
    Block.mk (Arc.mk 694 4627 4631) [(Arc.mk 702 4627 4629), (Arc.mk 708 4627 4628)],
    Block.mk (Arc.mk 693 4626 4627) [],
    Block.mk (Arc.mk 692 4623 4626) [],
    Block.mk (Arc.mk 691 4622 4623) [],
    Block.mk (Arc.mk 688 4616 4622) [(Arc.mk 690 4616 4617), (Arc.mk 696 4617 4621), (Arc.mk 700 4618 4619), (Arc.mk 707 4617 4618)],
    Block.mk (Arc.mk 687 4611 4616) [(Arc.mk 698 4611 4614), (Arc.mk 703 4611 4615), (Arc.mk 706 4611 4612), (Arc.mk 712 4611 4613)],
    Block.mk (Arc.mk 685 4607 4611) [(Arc.mk 684 4607 4610), (Arc.mk 686 4607 4610), (Arc.mk 689 4607 4610)],
    Block.mk (Arc.mk 683 4606 4607) [],
    Block.mk (Arc.mk 679 4602 4606) [(Arc.mk 678 4602 4603), (Arc.mk 682 4603 4604)],
    Block.mk (Arc.mk 677 4599 4602) [(Arc.mk 680 4599 4600), (Arc.mk 681 4600 4601)],
    Block.mk (Arc.mk 676 4593 4599) [(Arc.mk 672 4593 4596), (Arc.mk 673 4594 4595), (Arc.mk 674 4596 4597), (Arc.mk 675 4593 4594)],
    Block.mk (Arc.mk 671 4592 4593) [],
    Block.mk (Arc.mk 669 4588 4592) [(Arc.mk 668 4588 4589), (Arc.mk 670 4589 4590)],
    Block.mk (Arc.mk 665 4585 4588) [(Arc.mk 666 4585 4586), (Arc.mk 667 4586 4587)],
    Block.mk (Arc.mk 664 4583 4585) [],
    Block.mk (Arc.mk 663 4580 4583) [(Arc.mk 662 4580 4581)],
    Block.mk (Arc.mk 658 4579 4580) [],
    Block.mk (Arc.mk 652 4578 4579) [],
    Block.mk (Arc.mk 649 4576 4578) [],
    Block.mk (Arc.mk 648 4574 4576) [],
    Block.mk (Arc.mk 647 4572 4574) [(Arc.mk 650 4572 4573)],
    Block.mk (Arc.mk 645 4571 4572) [],
    Block.mk (Arc.mk 644 4570 4571) [],
    Block.mk (Arc.mk 643 4567 4570) [],
    Block.mk (Arc.mk 642 4566 4567) [],
    Block.mk (Arc.mk 640 4565 4566) [],
    Block.mk (Arc.mk 639 4563 4565) [],
    Block.mk (Arc.mk 637 4561 4563) [],
    Block.mk (Arc.mk 634 4559 4561) [],
    Block.mk (Arc.mk 632 4548 4559) [(Arc.mk 631 4548 4557), (Arc.mk 633 4550 4551), (Arc.mk 635 4551 4552), (Arc.mk 651 4555 4556), (Arc.mk 655 4548 4549), (Arc.mk 656 4553 4554), (Arc.mk 657 4553 4555), (Arc.mk 659 4552 4553), (Arc.mk 661 4549 4550)],
    Block.mk (Arc.mk 630 4533 4548) [(Arc.mk 629 4533 4536), (Arc.mk 636 4533 4538), (Arc.mk 638 4539 4542), (Arc.mk 641 4533 4536), (Arc.mk 646 4533 4536), (Arc.mk 653 4539 4541), (Arc.mk 654 4533 4537), (Arc.mk 660 4539 4540)],
    Block.mk (Arc.mk 628 4531 4533) [],
    Block.mk (Arc.mk 623 4517 4531) [(Arc.mk 624 4520 4528), (Arc.mk 626 4517 4518), (Arc.mk 627 4521 4522)],
    Block.mk (Arc.mk 622 4512 4517) [],
    Block.mk (Arc.mk 621 4511 4512) [],
    Block.mk (Arc.mk 620 4510 4511) [],
    Block.mk (Arc.mk 619 4508 4510) [],
    Block.mk (Arc.mk 618 4506 4508) [],
    Block.mk (Arc.mk 617 4502 4506) [(Arc.mk 616 4502 4503), (Arc.mk 625 4502 4505)],
    Block.mk (Arc.mk 614 4500 4502) [],
    Block.mk (Arc.mk 613 4493 4500) [(Arc.mk 615 4493 4494)],
    Block.mk (Arc.mk 610 4492 4493) [],
    Block.mk (Arc.mk 609 4489 4492) [],
    Block.mk (Arc.mk 595 4487 4489) [],
    Block.mk (Arc.mk 593 4485 4487) [(Arc.mk 604 4485 4486)],
    Block.mk (Arc.mk 589 4483 4485) [],
    Block.mk (Arc.mk 586 4482 4483) [],
    Block.mk (Arc.mk 583 4481 4482) [],
    Block.mk (Arc.mk 581 4480 4481) [],
    Block.mk (Arc.mk 577 4476 4480) [],
    Block.mk (Arc.mk 576 4475 4476) [],
    Block.mk (Arc.mk 575 4474 4475) [],
    Block.mk (Arc.mk 573 4473 4474) [],
    Block.mk (Arc.mk 572 4472 4473) [],
    Block.mk (Arc.mk 570 4471 4472) [],
    Block.mk (Arc.mk 569 4470 4471) [],
    Block.mk (Arc.mk 564 4469 4470) [],
    Block.mk (Arc.mk 563 4468 4469) [],
    Block.mk (Arc.mk 561 4467 4468) [],
    Block.mk (Arc.mk 560 4466 4467) [],
    Block.mk (Arc.mk 555 4465 4466) [],
    Block.mk (Arc.mk 554 4442 4465) [(Arc.mk 558 4446 4447), (Arc.mk 567 4447 4448), (Arc.mk 578 4446 4449), (Arc.mk 580 4451 4452), (Arc.mk 584 4446 4450), (Arc.mk 588 4452 4453), (Arc.mk 602 4457 4458), (Arc.mk 605 4450 4451)],
    Block.mk (Arc.mk 553 4425 4442) [(Arc.mk 556 4426 4435), (Arc.mk 559 4426 4436), (Arc.mk 571 4425 4426), (Arc.mk 597 4426 4427)],
    Block.mk (Arc.mk 551 4424 4425) [],
    Block.mk (Arc.mk 549 4423 4424) [],
    Block.mk (Arc.mk 548 4418 4423) [],
    Block.mk (Arc.mk 546 4417 4418) [],
    Block.mk (Arc.mk 545 4409 4417) [(Arc.mk 550 4412 4413), (Arc.mk 565 4413 4414), (Arc.mk 566 4414 4415), (Arc.mk 585 4409 4410), (Arc.mk 592 4410 4411), (Arc.mk 596 4411 4412), (Arc.mk 611 4415 4416)],
    Block.mk (Arc.mk 544 4401 4409) [(Arc.mk 543 4401 4404), (Arc.mk 552 4401 4407), (Arc.mk 568 4401 4404), (Arc.mk 574 4401 4405), (Arc.mk 579 4401 4404), (Arc.mk 587 4401 4406), (Arc.mk 598 4401 4408)],
    Block.mk (Arc.mk 542 4392 4401) [(Arc.mk 557 4392 4400), (Arc.mk 590 4392 4399), (Arc.mk 591 4392 4398), (Arc.mk 601 4392 4397), (Arc.mk 603 4392 4395), (Arc.mk 606 4392 4395), (Arc.mk 608 4392 4395), (Arc.mk 612 4392 4396)],
    Block.mk (Arc.mk 541 4388 4392) [(Arc.mk 599 4388 4390)],
    Block.mk (Arc.mk 540 4381 4388) [(Arc.mk 547 4381 4385), (Arc.mk 562 4381 4384), (Arc.mk 582 4381 4387), (Arc.mk 594 4381 4384), (Arc.mk 600 4381 4384), (Arc.mk 607 4381 4386)],
    Block.mk (Arc.mk 520 4380 4381) [],
    Block.mk (Arc.mk 519 4377 4380) [(Arc.mk 525 4377 4378), (Arc.mk 536 4377 4379)],
    Block.mk (Arc.mk 517 4376 4377) [],
    Block.mk (Arc.mk 515 4375 4376) [],
    Block.mk (Arc.mk 513 4372 4375) [],
    Block.mk (Arc.mk 512 4371 4372) [],
    Block.mk (Arc.mk 510 4368 4371) [(Arc.mk 531 4368 4370), (Arc.mk 534 4368 4369)],
    Block.mk (Arc.mk 509 4367 4368) [],
    Block.mk (Arc.mk 506 4366 4367) [],
    Block.mk (Arc.mk 505 4365 4366) [],
    Block.mk (Arc.mk 500 4364 4365) [],
    Block.mk (Arc.mk 498 4363 4364) [],
    Block.mk (Arc.mk 494 4362 4363) [],
    Block.mk (Arc.mk 492 4361 4362) [],
    Block.mk (Arc.mk 491 4360 4361) [],
    Block.mk (Arc.mk 490 4359 4360) [],
    Block.mk (Arc.mk 489 4357 4359) [],
    Block.mk (Arc.mk 488 4356 4357) [],
    Block.mk (Arc.mk 487 4335 4356) [(Arc.mk 493 4354 4355), (Arc.mk 501 4349 4350), (Arc.mk 511 4348 4349), (Arc.mk 522 4350 4351), (Arc.mk 527 4351 4352), (Arc.mk 529 4352 4353)],
    Block.mk (Arc.mk 485 4333 4335) [(Arc.mk 507 4333 4334)],
    Block.mk (Arc.mk 484 4332 4333) [],
    Block.mk (Arc.mk 482 4331 4332) [],
    Block.mk (Arc.mk 481 4330 4331) [],
    Block.mk (Arc.mk 480 4329 4330) [],
    Block.mk (Arc.mk 468 4328 4329) [],
    Block.mk (Arc.mk 467 4307 4328) [(Arc.mk 523 4313 4314), (Arc.mk 526 4326 4327), (Arc.mk 530 4315 4326), (Arc.mk 532 4314 4315)],
    Block.mk (Arc.mk 466 4306 4307) [],
    Block.mk (Arc.mk 465 4305 4306) [],
    Block.mk (Arc.mk 464 4302 4305) [(Arc.mk 535 4302 4303)],
    Block.mk (Arc.mk 463 4286 4302) [],
    Block.mk (Arc.mk 461 4284 4286) [(Arc.mk 470 4284 4285)],
    Block.mk (Arc.mk 460 4283 4284) [],
    Block.mk (Arc.mk 459 4282 4283) [],
    Block.mk (Arc.mk 457 4281 4282) [],
    Block.mk (Arc.mk 456 4280 4281) [],
    Block.mk (Arc.mk 454 4279 4280) [],
    Block.mk (Arc.mk 452 4278 4279) [],
    Block.mk (Arc.mk 451 4229 4278) [(Arc.mk 458 4265 4276)],
    Block.mk (Arc.mk 450 4228 4229) [],
    Block.mk (Arc.mk 447 4227 4228) [],
    Block.mk (Arc.mk 446 4210 4227) [(Arc.mk 448 4210 4217), (Arc.mk 453 4210 4226), (Arc.mk 477 4222 4223), (Arc.mk 483 4218 4219), (Arc.mk 496 4210 4225), (Arc.mk 502 4210 4218), (Arc.mk 503 4210 4211), (Arc.mk 508 4221 4222), (Arc.mk 514 4220 4221), (Arc.mk 516 4219 4220), (Arc.mk 518 4223 4224), (Arc.mk 533 4211 4215)],
    Block.mk (Arc.mk 444 4185 4210) [],
    Block.mk (Arc.mk 443 4160 4185) [(Arc.mk 495 4162 4179), (Arc.mk 521 4162 4167)],
    Block.mk (Arc.mk 441 4151 4160) [],
    Block.mk (Arc.mk 440 4149 4151) [],
    Block.mk (Arc.mk 439 4146 4149) [(Arc.mk 497 4146 4148)],
    Block.mk (Arc.mk 438 3954 4146) [(Arc.mk 442 3956 3957), (Arc.mk 445 4140 4144), (Arc.mk 504 3959 4145)],
    Block.mk (Arc.mk 437 3950 3954) [(Arc.mk 462 3950 3953), (Arc.mk 471 3950 3951)],
    Block.mk (Arc.mk 436 3949 3950) [],
    Block.mk (Arc.mk 435 3946 3949) [],
    Block.mk (Arc.mk 434 3942 3946) [(Arc.mk 449 3942 3943), (Arc.mk 476 3942 3945)],
    Block.mk (Arc.mk 433 3655 3942) [(Arc.mk 455 3661 3670), (Arc.mk 469 3661 3670), (Arc.mk 472 3655 3941), (Arc.mk 473 3661 3673), (Arc.mk 474 3661 3671), (Arc.mk 475 3673 3675), (Arc.mk 478 3661 3672), (Arc.mk 479 3661 3670), (Arc.mk 486 3661 3670), (Arc.mk 499 3661 3670), (Arc.mk 524 3673 3674), (Arc.mk 528 3661 3670), (Arc.mk 537 3661 3670), (Arc.mk 538 3661 3670), (Arc.mk 539 3661 3670)],
    Block.mk (Arc.mk 432 3654 3655) [],
    Block.mk (Arc.mk 430 3653 3654) [],
    Block.mk (Arc.mk 429 3652 3653) [],
    Block.mk (Arc.mk 428 3651 3652) [],
    Block.mk (Arc.mk 427 3650 3651) [],
    Block.mk (Arc.mk 425 3649 3650) [],
    Block.mk (Arc.mk 423 3648 3649) [],
    Block.mk (Arc.mk 422 3647 3648) [],
    Block.mk (Arc.mk 421 3644 3647) [(Arc.mk 424 3645 3646), (Arc.mk 426 3644 3645)],
    Block.mk (Arc.mk 420 3642 3644) [(Arc.mk 431 3642 3643)],
    Block.mk (Arc.mk 419 3641 3642) [],
    Block.mk (Arc.mk 418 3640 3641) [],
    Block.mk (Arc.mk 417 3639 3640) [],
    Block.mk (Arc.mk 416 3638 3639) [],
    Block.mk (Arc.mk 415 3637 3638) [],
    Block.mk (Arc.mk 414 3636 3637) [],
    Block.mk (Arc.mk 413 3635 3636) [],
    Block.mk (Arc.mk 412 3634 3635) [],
    Block.mk (Arc.mk 411 3633 3634) [],
    Block.mk (Arc.mk 410 3627 3633) [],
    Block.mk (Arc.mk 409 3625 3627) [],
    Block.mk (Arc.mk 408 3624 3625) [],
    Block.mk (Arc.mk 407 3623 3624) [],
    Block.mk (Arc.mk 406 3622 3623) [],
    Block.mk (Arc.mk 403 3620 3622) [],
    Block.mk (Arc.mk 402 3619 3620) [],
    Block.mk (Arc.mk 400 3591 3619) [],
    Block.mk (Arc.mk 397 3590 3591) [],
    Block.mk (Arc.mk 393 3589 3590) [],
    Block.mk (Arc.mk 391 3588 3589) [],
    Block.mk (Arc.mk 390 3582 3588) [],
    Block.mk (Arc.mk 388 3574 3582) [],
    Block.mk (Arc.mk 387 3567 3574) [(Arc.mk 384 3567 3571), (Arc.mk 396 3571 3573), (Arc.mk 399 3567 3569)],
    Block.mk (Arc.mk 381 3558 3567) [],
    Block.mk (Arc.mk 378 3557 3558) [],
    Block.mk (Arc.mk 377 3555 3557) [(Arc.mk 392 3555 3556)],
    Block.mk (Arc.mk 376 3554 3555) [],
    Block.mk (Arc.mk 375 3552 3554) [(Arc.mk 380 3552 3553)],
    Block.mk (Arc.mk 373 3551 3552) [],
    Block.mk (Arc.mk 372 3550 3551) [],
    Block.mk (Arc.mk 371 3546 3550) [],
    Block.mk (Arc.mk 370 3442 3546) [],
    Block.mk (Arc.mk 369 3441 3442) [],
    Block.mk (Arc.mk 368 3440 3441) [],
    Block.mk (Arc.mk 367 3436 3440) [(Arc.mk 394 3436 3439), (Arc.mk 405 3436 3437)],
    Block.mk (Arc.mk 366 3422 3436) [(Arc.mk 404 3422 3423)],
    Block.mk (Arc.mk 365 3411 3422) [(Arc.mk 374 3419 3420), (Arc.mk 379 3415 3418), (Arc.mk 382 3416 3417), (Arc.mk 383 3418 3419), (Arc.mk 385 3414 3415), (Arc.mk 386 3413 3414), (Arc.mk 389 3411 3413), (Arc.mk 395 3415 3416), (Arc.mk 398 3411 3412), (Arc.mk 401 3415 3421)],
    Block.mk (Arc.mk 364 2370 3411) [],
    Block.mk (Arc.mk 363 2369 2370) [],
    Block.mk (Arc.mk 360 2368 2369) [],
    Block.mk (Arc.mk 359 2365 2368) [],
    Block.mk (Arc.mk 357 2363 2365) [],
    Block.mk (Arc.mk 356 2361 2363) [],
    Block.mk (Arc.mk 349 2357 2361) [(Arc.mk 354 2357 2358), (Arc.mk 361 2357 2359)],
    Block.mk (Arc.mk 348 2356 2357) [],
    Block.mk (Arc.mk 346 2354 2356) [(Arc.mk 351 2354 2355)],
    Block.mk (Arc.mk 345 2353 2354) [],
    Block.mk (Arc.mk 344 2349 2353) [(Arc.mk 336 2349 2350), (Arc.mk 340 2349 2351), (Arc.mk 347 2351 2352)],
    Block.mk (Arc.mk 332 2348 2349) [],
    Block.mk (Arc.mk 331 2347 2348) [],
    Block.mk (Arc.mk 330 2346 2347) [],
    Block.mk (Arc.mk 329 2344 2346) [(Arc.mk 327 2344 2345)],
    Block.mk (Arc.mk 325 2343 2344) [],
    Block.mk (Arc.mk 324 2341 2343) [(Arc.mk 335 2341 2342)],
    Block.mk (Arc.mk 323 2328 2341) [(Arc.mk 326 2329 2332), (Arc.mk 328 2329 2330), (Arc.mk 334 2329 2331), (Arc.mk 362 2328 2340)],
    Block.mk (Arc.mk 322 2322 2328) [(Arc.mk 337 2325 2326), (Arc.mk 341 2322 2323), (Arc.mk 342 2323 2324), (Arc.mk 353 2322 2325), (Arc.mk 355 2326 2327)],
    Block.mk (Arc.mk 321 2317 2322) [(Arc.mk 338 2317 2318), (Arc.mk 339 2317 2321), (Arc.mk 343 2319 2320), (Arc.mk 352 2318 2319)],
    Block.mk (Arc.mk 320 2312 2317) [(Arc.mk 319 2312 2315), (Arc.mk 333 2312 2316), (Arc.mk 350 2312 2315), (Arc.mk 358 2312 2315)],
    Block.mk (Arc.mk 313 2311 2312) [],
    Block.mk (Arc.mk 301 2310 2311) [],
    Block.mk (Arc.mk 290 2309 2310) [],
    Block.mk (Arc.mk 284 2299 2309) [(Arc.mk 288 2304 2305), (Arc.mk 292 2299 2301), (Arc.mk 293 2301 2302), (Arc.mk 300 2299 2307), (Arc.mk 302 2299 2300), (Arc.mk 306 2299 2306), (Arc.mk 310 2302 2304), (Arc.mk 312 2302 2303)],
    Block.mk (Arc.mk 281 2222 2299) [(Arc.mk 286 2295 2296), (Arc.mk 307 2296 2297), (Arc.mk 309 2294 2295), (Arc.mk 317 2239 2298)],
    Block.mk (Arc.mk 279 2221 2222) [],
    Block.mk (Arc.mk 278 2220 2221) [],
    Block.mk (Arc.mk 277 2216 2220) [(Arc.mk 285 2217 2219), (Arc.mk 298 2216 2217), (Arc.mk 311 2217 2218)],
    Block.mk (Arc.mk 274 2211 2216) [],
    Block.mk (Arc.mk 273 2192 2211) [(Arc.mk 280 2192 2210), (Arc.mk 291 2192 2193)],
    Block.mk (Arc.mk 271 2191 2192) [],
    Block.mk (Arc.mk 270 2190 2191) [],
    Block.mk (Arc.mk 267 2188 2190) [(Arc.mk 269 2188 2189)],
    Block.mk (Arc.mk 265 2183 2188) [(Arc.mk 282 2183 2186), (Arc.mk 299 2183 2187), (Arc.mk 304 2183 2184), (Arc.mk 314 2183 2185)],
    Block.mk (Arc.mk 264 2182 2183) [],
    Block.mk (Arc.mk 263 2181 2182) [],
    Block.mk (Arc.mk 262 2179 2181) [],
    Block.mk (Arc.mk 260 2178 2179) [],
    Block.mk (Arc.mk 259 2172 2178) [(Arc.mk 287 2172 2173), (Arc.mk 305 2175 2177), (Arc.mk 308 2173 2174), (Arc.mk 315 2173 2175), (Arc.mk 316 2175 2176)],
    Block.mk (Arc.mk 258 2170 2172) [(Arc.mk 268 2170 2171)],
    Block.mk (Arc.mk 257 2163 2170) [(Arc.mk 276 2167 2168), (Arc.mk 289 2163 2164), (Arc.mk 295 2168 2169), (Arc.mk 296 2164 2165), (Arc.mk 297 2165 2167), (Arc.mk 303 2165 2166)],
    Block.mk (Arc.mk 256 2159 2163) [(Arc.mk 255 2159 2162), (Arc.mk 261 2159 2162), (Arc.mk 266 2159 2162)],
    Block.mk (Arc.mk 254 2146 2159) [(Arc.mk 272 2148 2149), (Arc.mk 275 2153 2157), (Arc.mk 283 2148 2150), (Arc.mk 294 2146 2148), (Arc.mk 318 2146 2147)],
    Block.mk (Arc.mk 252 2145 2146) [],
    Block.mk (Arc.mk 251 2144 2145) [],
    Block.mk (Arc.mk 250 2141 2144) [],
    Block.mk (Arc.mk 248 2137 2141) [],
    Block.mk (Arc.mk 245 2133 2137) [],
    Block.mk (Arc.mk 244 2132 2133) [],
    Block.mk (Arc.mk 242 2131 2132) [],
    Block.mk (Arc.mk 241 2130 2131) [],
    Block.mk (Arc.mk 240 2129 2130) [],
    Block.mk (Arc.mk 237 2128 2129) [],
    Block.mk (Arc.mk 236 2127 2128) [],
    Block.mk (Arc.mk 235 2126 2127) [],
    Block.mk (Arc.mk 234 2125 2126) [],
    Block.mk (Arc.mk 233 2124 2125) [],
    Block.mk (Arc.mk 231 2115 2124) [(Arc.mk 232 2119 2120), (Arc.mk 238 2116 2117), (Arc.mk 239 2116 2121), (Arc.mk 243 2115 2116), (Arc.mk 246 2116 2118), (Arc.mk 247 2115 2122), (Arc.mk 249 2118 2119), (Arc.mk 253 2115 2123)],
    Block.mk (Arc.mk 230 2114 2115) [],
    Block.mk (Arc.mk 229 2113 2114) [],
    Block.mk (Arc.mk 221 2112 2113) [],
    Block.mk (Arc.mk 220 2110 2112) [],
    Block.mk (Arc.mk 219 2109 2110) [],
    Block.mk (Arc.mk 217 2105 2109) [],
    Block.mk (Arc.mk 212 2100 2105) [],
    Block.mk (Arc.mk 211 2098 2100) [(Arc.mk 204 2098 2099)],
    Block.mk (Arc.mk 203 2097 2098) [],
    Block.mk (Arc.mk 200 2095 2097) [],
    Block.mk (Arc.mk 199 2063 2095) [(Arc.mk 201 2067 2068), (Arc.mk 213 2069 2070), (Arc.mk 215 2063 2067), (Arc.mk 227 2069 2084), (Arc.mk 228 2087 2091)],
    Block.mk (Arc.mk 196 2053 2063) [(Arc.mk 194 2053 2057), (Arc.mk 195 2057 2059), (Arc.mk 197 2053 2054), (Arc.mk 216 2053 2056), (Arc.mk 222 2053 2060), (Arc.mk 223 2053 2062), (Arc.mk 225 2057 2058)],
    Block.mk (Arc.mk 192 2046 2053) [(Arc.mk 224 2047 2051)],
    Block.mk (Arc.mk 191 2045 2046) [],
    Block.mk (Arc.mk 190 2041 2045) [(Arc.mk 198 2041 2044), (Arc.mk 206 2041 2042)],
    Block.mk (Arc.mk 188 1985 2041) [(Arc.mk 202 1985 1986), (Arc.mk 214 1985 1987)],
    Block.mk (Arc.mk 187 1973 1985) [(Arc.mk 189 1974 1975), (Arc.mk 193 1973 1974), (Arc.mk 205 1973 1979), (Arc.mk 207 1975 1976), (Arc.mk 208 1975 1977), (Arc.mk 209 1980 1982), (Arc.mk 210 1973 1980), (Arc.mk 218 1973 1984), (Arc.mk 226 1977 1978)],
    Block.mk (Arc.mk 186 1970 1973) [],
    Block.mk (Arc.mk 183 1969 1970) [],
    Block.mk (Arc.mk 179 1966 1969) [],
    Block.mk (Arc.mk 172 1965 1966) [],
    Block.mk (Arc.mk 171 1959 1965) [],
    Block.mk (Arc.mk 161 1958 1959) [],
    Block.mk (Arc.mk 160 1957 1958) [],
    Block.mk (Arc.mk 154 1945 1957) [],
    Block.mk (Arc.mk 153 1944 1945) [],
    Block.mk (Arc.mk 150 1943 1944) [],
    Block.mk (Arc.mk 145 1942 1943) [],
    Block.mk (Arc.mk 138 1941 1942) [],
    Block.mk (Arc.mk 136 1933 1941) [],
    Block.mk (Arc.mk 133 1932 1933) [],
    Block.mk (Arc.mk 130 1931 1932) [],
    Block.mk (Arc.mk 129 1930 1931) [],
    Block.mk (Arc.mk 127 1922 1930) [],
    Block.mk (Arc.mk 123 1920 1922) [(Arc.mk 147 1920 1921)],
    Block.mk (Arc.mk 122 1904 1920) [(Arc.mk 164 1906 1908)],
    Block.mk (Arc.mk 121 1901 1904) [],
    Block.mk (Arc.mk 120 1900 1901) [],
    Block.mk (Arc.mk 119 1897 1900) [],
    Block.mk (Arc.mk 115 1896 1897) [],
    Block.mk (Arc.mk 114 1895 1896) [],
    Block.mk (Arc.mk 111 1892 1895) [],
    Block.mk (Arc.mk 108 1891 1892) [],
    Block.mk (Arc.mk 107 1890 1891) [],
    Block.mk (Arc.mk 103 1888 1890) [(Arc.mk 156 1888 1889)],
    Block.mk (Arc.mk 100 1887 1888) [],
    Block.mk (Arc.mk 91 1886 1887) [],
    Block.mk (Arc.mk 90 1885 1886) [],
    Block.mk (Arc.mk 89 1884 1885) [],
    Block.mk (Arc.mk 88 1883 1884) [],
    Block.mk (Arc.mk 86 1880 1883) [],
    Block.mk (Arc.mk 85 1878 1880) [(Arc.mk 112 1878 1879)],
    Block.mk (Arc.mk 83 1877 1878) [],
    Block.mk (Arc.mk 80 1876 1877) [],
    Block.mk (Arc.mk 79 1872 1876) [],
    Block.mk (Arc.mk 76 1867 1872) [(Arc.mk 170 1867 1869)],
    Block.mk (Arc.mk 75 1866 1867) [],
    Block.mk (Arc.mk 72 1865 1866) [],
    Block.mk (Arc.mk 69 1855 1865) [],
    Block.mk (Arc.mk 67 1847 1855) [(Arc.mk 71 1850 1851), (Arc.mk 116 1849 1850), (Arc.mk 125 1847 1848), (Arc.mk 128 1848 1849), (Arc.mk 146 1851 1852), (Arc.mk 157 1852 1853), (Arc.mk 182 1853 1854)],
    Block.mk (Arc.mk 59 1790 1847) [(Arc.mk 61 1838 1839), (Arc.mk 62 1797 1798), (Arc.mk 63 1842 1845), (Arc.mk 65 1831 1832), (Arc.mk 66 1817 1818), (Arc.mk 68 1816 1817), (Arc.mk 70 1809 1810), (Arc.mk 78 1818 1819), (Arc.mk 81 1808 1809), (Arc.mk 82 1840 1841), (Arc.mk 84 1815 1816), (Arc.mk 92 1792 1793), (Arc.mk 93 1807 1808), (Arc.mk 94 1796 1797), (Arc.mk 95 1834 1836), (Arc.mk 96 1798 1799), (Arc.mk 98 1842 1843), (Arc.mk 99 1791 1792), (Arc.mk 102 1836 1837), (Arc.mk 109 1800 1801), (Arc.mk 118 1841 1842), (Arc.mk 124 1802 1803), (Arc.mk 126 1811 1812), (Arc.mk 131 1826 1829), (Arc.mk 134 1845 1846), (Arc.mk 137 1795 1796), (Arc.mk 139 1812 1813), (Arc.mk 140 1801 1802), (Arc.mk 143 1793 1794), (Arc.mk 144 1833 1834), (Arc.mk 149 1819 1825), (Arc.mk 152 1827 1828), (Arc.mk 155 1803 1804), (Arc.mk 158 1804 1805), (Arc.mk 162 1790 1791), (Arc.mk 163 1794 1795), (Arc.mk 165 1806 1807), (Arc.mk 166 1805 1806), (Arc.mk 168 1790 1840), (Arc.mk 169 1829 1831), (Arc.mk 173 1799 1800), (Arc.mk 174 1810 1811), (Arc.mk 175 1826 1827), (Arc.mk 178 1790 1838), (Arc.mk 180 1832 1833), (Arc.mk 181 1813 1814), (Arc.mk 184 1814 1815)],
    Block.mk (Arc.mk 57 1789 1790) [],
    Block.mk (Arc.mk 53 1785 1789) [(Arc.mk 54 1785 1788), (Arc.mk 77 1785 1787), (Arc.mk 110 1785 1786)],
    Block.mk (Arc.mk 51 1783 1785) [],
    Block.mk (Arc.mk 50 1769 1783) [(Arc.mk 52 1781 1782), (Arc.mk 58 1769 1770), (Arc.mk 105 1780 1781), (Arc.mk 113 1773 1774), (Arc.mk 132 1775 1777), (Arc.mk 135 1773 1775), (Arc.mk 148 1775 1776), (Arc.mk 176 1770 1772), (Arc.mk 185 1770 1771)],
    Block.mk (Arc.mk 48 1767 1769) [(Arc.mk 56 1767 1768)],
    Block.mk (Arc.mk 47 1766 1767) [],
    Block.mk (Arc.mk 46 1765 1766) [],
    Block.mk (Arc.mk 44 1764 1765) [],
    Block.mk (Arc.mk 43 1762 1764) [(Arc.mk 141 1762 1763)],
    Block.mk (Arc.mk 42 1760 1762) [],
    Block.mk (Arc.mk 41 1759 1760) [],
    Block.mk (Arc.mk 40 1756 1759) [],
    Block.mk (Arc.mk 39 1752 1756) [(Arc.mk 49 1753 1755), (Arc.mk 64 1752 1753)],
    Block.mk (Arc.mk 38 1751 1752) [],
    Block.mk (Arc.mk 37 1750 1751) [],
    Block.mk (Arc.mk 36 1749 1750) [],
    Block.mk (Arc.mk 35 1718 1749) [(Arc.mk 117 1718 1748)],
    Block.mk (Arc.mk 34 1714 1718) [],
    Block.mk (Arc.mk 33 1705 1714) [(Arc.mk 142 1705 1711)],
    Block.mk (Arc.mk 32 1703 1705) [],
    Block.mk (Arc.mk 31 1697 1703) [(Arc.mk 55 1698 1700), (Arc.mk 73 1697 1698), (Arc.mk 101 1698 1699)],
    Block.mk (Arc.mk 29 1692 1697) [(Arc.mk 60 1692 1696), (Arc.mk 74 1692 1696), (Arc.mk 151 1692 1696)],
    Block.mk (Arc.mk 28 1688 1692) [(Arc.mk 87 1688 1691), (Arc.mk 104 1688 1691), (Arc.mk 106 1688 1691)],
    Block.mk (Arc.mk 27 1686 1688) [],
    Block.mk (Arc.mk 26 1658 1686) [(Arc.mk 30 1665 1671), (Arc.mk 45 1658 1660), (Arc.mk 97 1680 1681), (Arc.mk 159 1678 1679), (Arc.mk 167 1660 1672), (Arc.mk 177 1658 1659)],
    Block.mk (Arc.mk 25 1656 1658) [],
    Block.mk (Arc.mk 19 1654 1656) [],
    Block.mk (Arc.mk 18 1653 1654) [],
    Block.mk (Arc.mk 17 1652 1653) [],
    Block.mk (Arc.mk 16 1649 1652) [],
    Block.mk (Arc.mk 15 1647 1649) [(Arc.mk 22 1647 1648)],
    Block.mk (Arc.mk 14 1627 1647) [(Arc.mk 21 1627 1634)],
    Block.mk (Arc.mk 13 1611 1627) [],
    Block.mk (Arc.mk 12 1606 1611) [(Arc.mk 20 1607 1608), (Arc.mk 23 1606 1607), (Arc.mk 24 1606 1610)],
    Block.mk (Arc.mk 11 1605 1606) [],
    Block.mk (Arc.mk 10 1603 1605) [],
    Block.mk (Arc.mk 9 1599 1603) [],
    Block.mk (Arc.mk 8 1556 1599) [],
    Block.mk (Arc.mk 7 1547 1556) [],
    Block.mk (Arc.mk 6 1424 1547) [],
    Block.mk (Arc.mk 5 1423 1424) [],
    Block.mk (Arc.mk 4 1415 1423) [],
    Block.mk (Arc.mk 3 1412 1415) [],
    Block.mk (Arc.mk 2 1411 1412) [],
    Block.mk (Arc.mk 1 0 1411) []
  ]

theorem table_clean : clean table = true := by decide
theorem table_length : table.length = 405 := by decide
theorem table_pool_size : (allArcs table).length = 822 := by decide
theorem table_peak : edge table = 4814 := by decide
theorem table_path : Path (owners table) 4814 := by
  rw [← table_peak]
  exact owner_path table_clean
theorem table_forced : Forced (allArcs table) (owners table) 4814 := by
  rw [← table_peak]
  exact owner_exclusive table_clean
theorem table_minimum {s} (sub : s ⊆ allArcs table) (v : Valid s)
    (h : peak s = 4814) : 405 ≤ s.length := by
  rw [← table_length]
  exact clean_minimum table_clean sub v (h.trans table_peak.symm)
theorem table_unique {s} (sub : s ⊆ allArcs table) (v : Valid s)
    (h : peak s = 4814) (l : s.length ≤ 405) : s = owners table :=
  clean_unique table_clean sub v (h.trans table_peak.symm) (by rw [table_length]; exact l)

theorem links_required : Necessary (allArcs table) links :=
  need_ok (by decide)
theorem links_enough : Sufficient (allArcs table) (owners table) links :=
  enough_ok (by decide)

theorem table_characterization {s} (ord : Sorted s) (m : s ⊆ allArcs table) :
    Valid s ∧ peak s = 4814 ↔ owners table ⊆ s ∧ Follows links s := by
  have high : ∀ a ∈ allArcs table, a.hi ≤ 4814 := by
    rw [← table_peak]
    exact all_low table_clean
  exact exact_choices table_path table_forced high links_required links_enough ord m

def descending : List Arc → Bool
  | [] => true
  | [_] => true
  | a :: b :: s => decide (b.tag < a.tag) && descending (b :: s)

theorem sorted_desc {s} (h : descending s = true) : Sorted s := by
  induction s with
  | nil => exact .nil
  | cons a s ih =>
    cases s with
    | nil => exact .cons (by simp) .nil
    | cons b s =>
      simp only [descending,Bool.and_eq_true,decide_eq_true_eq] at h
      have q := ih h.2
      refine .cons ?_ q
      intro c m
      rcases List.mem_cons.mp m with e | k
      · exact e ▸ h.1
      · exact Nat.lt_trans (sorted_head q c k) h.1

theorem table_sorted : Sorted (owners table) := sorted_desc (by decide)

theorem table_witness : owners table ⊆ allArcs table ∧ Valid (owners table) ∧
    peak (owners table) = 4814 ∧ (owners table).length = 405 := by
  have h := path_valid table_path
  exact ⟨owner_subset table,h.1,h.2,by simp [owners,table_length]⟩

theorem table_silent {s} (m : s ⊆ allArcs table) (g : Sorted s) (c : owners table ⊆ s) :
    (Valid s ∧ peak s = 4814) ↔ Follows links s := by
  rw [table_characterization g m]
  simp [c]

theorem link_iff (s) : Follows links s ↔
    (Arc.mk 195 2057 2059 ∈ s → Arc.mk 194 2053 2057 ∈ s) ∧
    (Arc.mk 673 4594 4595 ∈ s → Arc.mk 672 4593 4596 ∈ s) ∧
    (Arc.mk 674 4596 4597 ∈ s → Arc.mk 672 4593 4596 ∈ s) ∧
    (Arc.mk 740 4699 4700 ∈ s → Arc.mk 739 4692 4699 ∈ s) ∧
    (Arc.mk 742 4697 4698 ∈ s → Arc.mk 739 4692 4699 ∈ s) := by
  constructor
  · intro h
    refine ⟨h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_⟩ <;> decide
  · rintro ⟨a,b,c,d,e⟩ x y m
    simp only [links,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e

/-- The small factor in the count, with the eight flags in increasing ID order. -/
def allows (a b c d e f g h : Bool) : Bool :=
  (!b || a) && (!d || c) && (!e || c) && (!g || f) && (!h || f)

theorem raw_guard_iff (a b c d e f g h : Bool) :
    ((!b || a) && (!d || c) && (!e || c) && (!g || f) && (!h || (f || g))) =
    allows a b c d e f g h := by
  cases f <;> cases g <;> simp [allows]

def both (f : Bool → Nat) := f false + f true

def eightCount : Nat :=
  both fun a => both fun b => both fun c => both fun d =>
  both fun e => both fun f => both fun g => both fun h =>
    if allows a b c d e f g h then 1 else 0

theorem branch_count : eightCount = 75 := by decide

def extensions (cnt : Nat) : Nat → Nat
  | 0 => cnt
  | n+1 => extensions cnt n + extensions cnt n

theorem extra_flags (n cnt) : extensions cnt n = cnt * 2^n := by
  induction n with
  | zero => simp [extensions]
  | succ n ih => rw [extensions,ih,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]

theorem ranks_accounted : 405+409+8 = 822 ∧ 405-284 = 121 ∧ 822-405 = 417 := by decide
theorem stars : 75 = (1+2) * (1+2^2) * (1+2^2) := by decide
theorem total_assignments : extensions eightCount 409 = 75 * 2^409 := by
  rw [extra_flags,branch_count]

def separation : List Arc :=
  [⟨5,0,3⟩,⟨4,3,4⟩,⟨3,2,3⟩,⟨2,1,2⟩,⟨1,0,1⟩]
theorem ordered_four : best separation 4 = 4 := by decide
theorem free_two : greedy separation 2 = 4 := by decide

theorem neg_ctrl_order : best separation 3 < greedy separation 2 := by decide
theorem neg_ctrl_free_one : greedy separation 1 < 4 := by decide
theorem neg_ctrl_set :
    1 ∈ [1,2] ∧ 2 ∈ [1,2] ∧ fresh 0 [1,2] ≠ stairs 0 2 := by decide
theorem neg_ctrl_gap : left 3 [3,1] = 2 ∧ fresh 0 [3,1] ≠ stairs 0 3 := by decide
theorem neg_ctrl_duplicate : left 1 [1,1] = 0 ∧ fresh 0 [1,1] ≠ stairs 0 1 := by decide
theorem neg_ctrl_too_early : step ⟨3,2,5⟩ 1 = 1 := by decide
theorem neg_ctrl_optional : allows false true false false false false false false = false := by decide
theorem neg_ctrl_independent : eightCount ≠ 2^8 := by decide
theorem neg_ctrl_transitive :
    allows true true true true true false true true = false := by decide

def first : Arc := ⟨1,0,1⟩
def second : Arc := ⟨2,0,1⟩
def third : Arc := ⟨3,1,2⟩
def fourth : Arc := ⟨4,0,2⟩

theorem neg_ctrl_intersection :
    Valid [third,first] ∧ Valid [third,second] ∧ ¬ Valid [third] := by
  simp [Valid,peak,first,second,third]
theorem neg_ctrl_insert :
    Valid [fourth] ∧ ¬ Valid [fourth,third] := by
  simp [Valid,peak,third,fourth]
theorem neg_ctrl_delete :
    Valid [fourth,third,first] ∧ ¬ Valid [fourth,third] := by
  simp [Valid,peak,third,fourth,first]
theorem neg_ctrl_shorter {s} (m : s ⊆ allArcs table) (l : s.length ≤ 404) :
    ¬ (Valid s ∧ peak s = 4814) := by
  rintro ⟨v,h⟩
  have t := table_minimum m v h
  omega

#print axioms erase_old
#print axioms stairs_empty
#print axioms stairs_ne
#print axioms left_le
#print axioms missing
#print axioms tail_bound
#print axioms lower_ceiling
#print axioms threshold
#print axioms threshold_extend
#print axioms ready_at_left
#print axioms nonempty_interval
#print axioms step_ok
#print axioms step_ge
#print axioms step_mono
#print axioms step_le
#print axioms step_word
#print axioms step_old
#print axioms Path.hits
#print axioms Path.bound
#print axioms Path.contains_le
#print axioms Path.distinct
#print axioms forced_subset
#print axioms count_subset
#print axioms forced_lower
#print axioms path_last
#print axioms forced_only
#print axioms can_zero
#print axioms can_skip
#print axioms can_add
#print axioms best_possible
#print axioms best_upper
#print axioms best_iff
#print axioms best_mono
#print axioms ordered_minimum
#print axioms reach_ge
#print axioms hit_le
#print axioms reach_attained
#print axioms greedy_attained
#print axioms greedy_bound
#print axioms greedy_mono
#print axioms greedy_iff
#print axioms greedy_minimum
#print axioms distinct_cuts
#print axioms relax_order
#print axioms ordered_le_free
#print axioms peak_member
#print axioms peak_some
#print axioms sorted_head
#print axioms sorted_tail
#print axioms enabled_mono
#print axioms rules_of_valid
#print axioms inherited_rules
#print axioms valid_of_rules
#print axioms rule_equivalence
#print axioms union_valid
#print axioms prune_silent
#print axioms path_valid
#print axioms mandatory
#print axioms positive_any_order
#print axioms clean_step
#print axioms all_low
#print axioms owner_path
#print axioms owner_subset
#print axioms owner_exclusive
#print axioms clean_minimum
#print axioms mask_unique
#print axioms clean_unique
#print axioms follows_of_rules
#print axioms rules_of_follows
#print axioms peak_mono
#print axioms bounded_peak
#print axioms exact_choices
#print axioms closure_intersection
#print axioms closure_union
#print axioms set_necessary
#print axioms set_minimum
#print axioms hits_are_members
#print axioms covers_of_path
#print axioms need_ok
#print axioms supplied_ok
#print axioms enough_ok
#print axioms table_clean
#print axioms table_length
#print axioms table_pool_size
#print axioms table_peak
#print axioms table_path
#print axioms table_forced
#print axioms table_minimum
#print axioms table_unique
#print axioms links_required
#print axioms links_enough
#print axioms table_characterization
#print axioms sorted_desc
#print axioms table_sorted
#print axioms table_witness
#print axioms table_silent
#print axioms link_iff
#print axioms raw_guard_iff
#print axioms branch_count
#print axioms extra_flags
#print axioms ranks_accounted
#print axioms stars
#print axioms total_assignments
#print axioms ordered_four
#print axioms free_two
#print axioms neg_ctrl_order
#print axioms neg_ctrl_free_one
#print axioms neg_ctrl_set
#print axioms neg_ctrl_gap
#print axioms neg_ctrl_duplicate
#print axioms neg_ctrl_too_early
#print axioms neg_ctrl_optional
#print axioms neg_ctrl_independent
#print axioms neg_ctrl_transitive
#print axioms neg_ctrl_intersection
#print axioms neg_ctrl_insert
#print axioms neg_ctrl_delete
#print axioms neg_ctrl_shorter
end ReplayRequests
