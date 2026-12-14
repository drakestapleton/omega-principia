/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Single-resident batch scheduling. Prices are nonnegative integers.
Zero in a boundary slot means no restriction, never an actual specialist.
-/
namespace BatchSchedules

def Compatible (i j : Nat) : Prop := i = 0 ∨ j = 0 ∨ i ≠ j

instance (i j) : Decidable (Compatible i j) := by
  unfold Compatible
  infer_instance

@[simp] theorem free_left (i) : Compatible 0 i := Or.inl rfl
@[simp] theorem free_right (i) : Compatible i 0 := Or.inr (.inl rfl)
theorem flip {i j} (c : Compatible i j) : Compatible j i := by
  unfold Compatible at *
  omega
theorem collision {i j} (c : ¬ Compatible i j) : i = j ∧ 0 < i := by
  unfold Compatible at c
  omega

structure Row where
  first : Nat
  last : Nat
  gain : Nat
  deriving DecidableEq, Repr

def Fits (x y : Nat) (p : Row) : Prop :=
  Compatible x p.first ∧ Compatible y p.last
instance (x y p) : Decidable (Fits x y p) := by
  unfold Fits
  infer_instance

def Wins (s : List Row) (x y : Nat) (p : Row) : Prop :=
  p ∈ s ∧ Fits x y p ∧ ∀ q ∈ s, Fits x y q → q.gain ≤ p.gain

def Represents (t s : List Row) : Prop :=
  t ⊆ s ∧ ∀ x y p, p ∈ s → Fits x y p →
    ∃ q ∈ t, Fits x y q ∧ p.gain ≤ q.gain

theorem refl (s) : Represents s s :=
  ⟨fun _ h => h, fun _ _ p h k => ⟨p,h,k,Nat.le_refl _⟩⟩

theorem trans {r s t} (h : Represents r s) (k : Represents s t) : Represents r t := by
  refine ⟨fun _ a => k.1 (h.1 a), ?_⟩
  intro x y p hp fp
  obtain ⟨q,hq,fq,hpq⟩ := k.2 x y p hp fp
  obtain ⟨v,hv,fv,hqv⟩ := h.2 x y q hq fq
  exact ⟨v,hv,fv,Nat.le_trans hpq hqv⟩

theorem transport {r s x y p} (h : Represents r s) (w : Wins r x y p) :
    Wins s x y p := by
  refine ⟨h.1 w.1, w.2.1, ?_⟩
  intro q hq fq
  obtain ⟨v,hv,fv,hqv⟩ := h.2 x y q hq fq
  exact Nat.le_trans hqv (w.2.2 v hv fv)

theorem strip {s : List Row} {edge : Row → Nat} {keep : Row → Prop}
    {x : Nat} {b c : Row}
    (kb : keep b) (fb : Compatible x (edge b))
    (best : ∀ q ∈ s, keep q → Compatible x (edge q) → q.gain ≤ b.gain)
    (hc : c ∈ s) (kc : keep c) (fc : Compatible (edge b) (edge c))
    (next : ∀ q ∈ s, keep q → Compatible (edge b) (edge q) → q.gain ≤ c.gain)
    (y : Nat) (p : Row) (hp : p ∈ s) (kp : keep p) (fp : Compatible y (edge p)) :
    ∃ q ∈ [b,c], keep q ∧ Compatible y (edge q) ∧ p.gain ≤ q.gain := by
  by_cases f : Compatible y (edge b)
  · by_cases e : Compatible x (edge p)
    · exact ⟨b, by simp, kb, f, best p hp kp e⟩
    · have eq := (collision e).1
      have hp' : Compatible (edge b) (edge p) := eq ▸ flip fb
      have bound := next p hp kp hp'
      by_cases g : Compatible y (edge c)
      · exact ⟨c, by simp, kc, g, bound⟩
      · have eq' := (collision g).1
        have ac : Compatible x (edge c) := by rw [eq, ← eq']; exact flip fp
        exact ⟨b, by simp, kb, f, Nat.le_trans bound (best c hc kc ac)⟩
  · rw [(collision f).1] at fp ⊢
    exact ⟨c, by simp, kc, fc, next p hp kp fp⟩

theorem four {s : List Row} {a b c d : Row}
    (ha : Wins s 0 0 a) (hb : Wins s a.first a.last b)
    (hc : Wins s a.first b.last c) (hd : Wins s b.first a.last d) :
    Represents [a,b,c,d] s := by
  constructor
  · intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ha.1
    · exact hb.1
    · exact hc.1
    · exact hd.1
  intro x y p hp fp
  by_cases l : Compatible x a.first
  · by_cases r : Compatible y a.last
    · exact ⟨a, by simp, ⟨l,r⟩, ha.2.2 p hp (by simp [Fits])⟩
    rw [(collision r).1] at fp ⊢
    obtain ⟨q,h,k,f,z⟩ := strip (keep := fun p => Compatible a.last p.last)
      (edge := Row.first) hb.2.1.2 hb.2.1.1 (fun q i j t => hb.2.2 q i ⟨t,j⟩)
      hd.1 hd.2.1.2 hd.2.1.1 (fun q i j t => hd.2.2 q i ⟨t,j⟩)
      x p hp fp.2 fp.1
    exact ⟨q, by simp at h ⊢; exact .inr (h.imp_right Or.inr), ⟨f,k⟩, z⟩
  · rw [(collision l).1] at fp ⊢
    obtain ⟨q,h,k,f,z⟩ := strip (keep := fun p => Compatible a.first p.first)
      (edge := Row.last) hb.2.1.1 hb.2.1.2 (fun q i j t => hb.2.2 q i ⟨j,t⟩)
      hc.1 hc.2.1.1 hc.2.1.2 (fun q i j t => hc.2.2 q i ⟨j,t⟩)
      y p hp fp.1 fp.2
    exact ⟨q, by simp at h ⊢; exact .inr (h.imp_right Or.inl), ⟨k,f⟩, z⟩

def blank : Row := ⟨0,0,0⟩
def Total (s : List Row) : Prop := ∀ x y, ∃ p ∈ s, Fits x y p

theorem total_of_blank {s} (h : blank ∈ s) : Total s :=
  fun x y => ⟨blank,h,by simp [Fits,blank]⟩

theorem total_of_rep {r s} (h : Represents r s) (k : Total s) : Total r := by
  intro x y
  obtain ⟨p,hp,fp⟩ := k x y
  obtain ⟨q,hq,fq,_⟩ := h.2 x y p hp fp
  exact ⟨q,hq,fq⟩

def pick (x y : Nat) : List Row → Row
  | [] => blank
  | p :: ps =>
    let q := pick x y ps
    if Fits x y p ∧ q.gain ≤ p.gain then p else q

theorem pick_fits (s x y) : Fits x y (pick x y s) := by
  induction s with
  | nil => simp [pick,Fits,blank]
  | cons p ps ih =>
    simp only [pick]
    split
    · exact ‹Fits x y p ∧ _›.1
    · exact ih

theorem pick_best (s x y) (q : Row) (h : q ∈ s) (f : Fits x y q) :
    q.gain ≤ (pick x y s).gain := by
  induction s with
  | nil => simp at h
  | cons p ps ih =>
    simp only [pick]
    simp only [List.mem_cons] at h
    split
    · rename_i t
      rcases h with rfl | i
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih i) t.2
    · rename_i t
      rcases h with rfl | i
      · exact Nat.le_of_not_le (fun z => t ⟨f,z⟩)
      · exact ih i

theorem pick_entry (s x y) :
    pick x y s ∈ s ∨ (pick x y s = blank ∧ ∀ q ∈ s, ¬ Fits x y q) := by
  induction s with
  | nil => simp [pick]
  | cons p ps ih =>
    simp only [pick]
    split
    · exact .inl (by simp)
    rename_i h
    rcases ih with k|⟨e,k⟩
    · exact .inl (List.mem_cons_of_mem _ k)
    refine .inr ⟨e,?_⟩
    intro q i f
    rcases List.mem_cons.mp i with rfl|a
    · exact h ⟨f,by rw [e]; exact Nat.zero_le _⟩
    · exact k q a f

theorem pick_wins {s} (t : Total s) (x y) : Wins s x y (pick x y s) := by
  refine ⟨?_,pick_fits s x y, pick_best s x y⟩
  rcases pick_entry s x y with h|h
  · exact h
  obtain ⟨q,i,f⟩ := t x y
  exact False.elim (h.2 q i f)

def retain (s : List Row) : List Row :=
  let a := pick 0 0 s
  let b := pick a.first a.last s
  [a,b,pick a.first b.last s,pick b.first a.last s]

theorem retained {s} (t : Total s) : Represents (retain s) s :=
  four (pick_wins t _ _) (pick_wins t _ _) (pick_wins t _ _) (pick_wins t _ _)

theorem four_slots (s) : (retain s).length = 4 := rfl

def glue (p q : Row) : Row := ⟨p.first, q.last, p.gain + q.gain⟩

def join (s t : List Row) : List Row := s.flatMap fun p =>
  t.filterMap fun q => if Compatible p.last q.first then some (glue p q) else none

theorem join_iff {s t r} : r ∈ join s t ↔
    ∃ p ∈ s, ∃ q ∈ t, Compatible p.last q.first ∧ glue p q = r := by
  simp only [join,List.mem_flatMap,List.mem_filterMap]
  simp

theorem join_total {s t} (hs : Total s) (ht : Total t) :
    Total (join s t) := by
  intro x y
  obtain ⟨p,hp,fp⟩ := hs x 0
  obtain ⟨q,hq,fq⟩ := ht p.last y
  exact ⟨glue p q,join_iff.mpr ⟨p,hp,q,hq,fq.1,rfl⟩,fp.1,fq.2⟩

theorem join_rep {a b s t : List Row} (ha : Represents a s) (hb : Represents b t) :
    Represents (join a b) (join s t) := by
  constructor
  · intro r hr
    obtain ⟨p,hp,q,hq,e,rfl⟩ := join_iff.mp hr
    exact join_iff.mpr ⟨p,ha.1 hp,q,hb.1 hq,e,rfl⟩
  intro x y r hr fr
  obtain ⟨p,hp,q,hq,e,rfl⟩ := join_iff.mp hr
  obtain ⟨u,hu,fu,pu⟩ := ha.2 x q.first p hp ⟨fr.1, flip e⟩
  obtain ⟨v,hv,fv,qv⟩ := hb.2 u.last y q hq ⟨flip fu.2,fr.2⟩
  exact ⟨glue u v,join_iff.mpr ⟨u,hu,v,hv,fv.1,rfl⟩,
    ⟨fu.1,fv.2⟩,Nat.add_le_add pu qv⟩

theorem join_length (s t) :
    (join s t).length ≤ s.length * t.length := by
  induction s with
  | nil => simp [join]
  | cons p ps ih =>
    unfold join at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (List.length_filterMap_le ..) ih

def combine (s t) := retain (join s t)
theorem combine_rep {a b s t : List Row} (hs : Total s) (ht : Total t)
    (ha : Represents a s) (hb : Represents b t) : Represents (combine a b) (join s t) :=
  trans (retained (join_total (total_of_rep ha hs) (total_of_rep hb ht))) (join_rep ha hb)

inductive Tree where
  | leaf (actual : List Row)
  | node (left right : Tree)

def allRows : Tree → List Row
  | .leaf xs => blank :: xs
  | .node l r => join (allRows l) (allRows r)

def compact : Tree → List Row
  | .leaf xs => retain (blank :: xs)
  | .node l r => combine (compact l) (compact r)

theorem coverage (v : Tree) : Total (allRows v) := by
  induction v with
  | leaf xs => exact total_of_blank (by simp [allRows])
  | node _ _ hl hr => exact join_total hl hr

theorem exact_tree (v : Tree) : Represents (compact v) (allRows v) := by
  induction v with
  | leaf xs => exact retained (coverage (.leaf xs))
  | node l r hl hr => exact combine_rep (coverage l) (coverage r) hl hr

theorem four_at_every_node (v : Tree) : (compact v).length = 4 := by
  cases v <;> rfl

theorem sixteen_pairs (l r : Tree) : (join (compact l) (compact r)).length ≤ 16 := by
  have h := join_length (compact l) (compact r)
  rw [four_at_every_node, four_at_every_node] at h
  exact h

theorem optimum (v : Tree) (x y) : Wins (allRows v) x y (pick x y (compact v)) :=
  transport (exact_tree v) (pick_wins (total_of_rep (exact_tree v) (coverage v)) x y)

def takeIt (i fee : Nat) : Row := ⟨i,i,fee⟩

def tight : Tree :=
  .node (.leaf [takeIt 1 1,takeIt 2 1]) (.leaf [takeIt 3 1,takeIt 4 1])

def needed : List Row := [⟨1,3,2⟩,⟨1,4,2⟩,⟨2,3,2⟩,⟨2,4,2⟩]

def Only (s : List Row) (p : Row) (x y : Nat) : Prop :=
  p ∈ s ∧ Fits x y p ∧ ∀ q ∈ s, Fits x y q → p.gain ≤ q.gain → q = p

instance (s p x y) : Decidable (Only s p x y) := by
  unfold Only
  infer_instance

theorem indispensable {r s p x y} (h : Represents r s) (e : Only s p x y) : p ∈ r := by
  obtain ⟨q,i,f,l⟩ := h.2 x y p e.1 e.2.1
  rw [← e.2.2 q (h.1 i) f l]
  exact i

theorem unique13 : Only (allRows tight) ⟨1,3,2⟩ 2 4 := by decide
theorem unique14 : Only (allRows tight) ⟨1,4,2⟩ 2 3 := by decide
theorem unique23 : Only (allRows tight) ⟨2,3,2⟩ 1 4 := by decide
theorem unique24 : Only (allRows tight) ⟨2,4,2⟩ 1 3 := by decide

theorem all_four {s} (h : Represents s (allRows tight)) : needed ⊆ s := by
  intro p i
  simp [needed] at i
  rcases i with rfl|rfl|rfl|rfl
  · exact indispensable h unique13
  · exact indispensable h unique14
  · exact indispensable h unique23
  · exact indispensable h unique24

theorem tight_bound {s} (h : Represents s (allRows tight)) : 4 ≤ s.length :=
  List.Nodup.length_le_of_subset (show needed.Nodup by decide) (all_four h)

theorem neg_ctrl_three {s : List Row} (h : s.length ≤ 3) :
    ¬ Represents s (allRows tight) := by
  intro a
  have := tight_bound a
  omega

def pin (xs : List Nat) (a : Nat) := if xs.length ≤ 1 then 0 else a
def Present (xs : List Nat) (a : Nat) : Prop := a = 0 ∨ a ∈ xs
def Starts (ys : List Nat) (a : Nat) : Prop := a = 0 ∨ ∃ t, ys = a :: t
def Ends (ys : List Nat) (b : Nat) : Prop := b = 0 ∨ ∃ t, ys = t ++ [b]
def Realizes (xs : List Nat) (a b : Nat) : Prop :=
  ∃ ys, xs.Perm ys ∧ Starts ys a ∧ Ends ys b

theorem end_perm {xs : List Nat} {b} (hb : b ∈ xs) : xs.Perm (xs.erase b ++ [b]) := by
  have swap : ([b] ++ xs.erase b).Perm (xs.erase b ++ [b]) := List.perm_append_comm
  exact (List.perm_cons_erase hb).trans swap

theorem make_order {xs : List Nat} {a b} (ha : Present xs a) (hb : Present xs b)
    (e : Compatible (pin xs a) (pin xs b)) : Realizes xs a b := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact ⟨xs,.refl _, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨_, end_perm hb, Or.inl rfl, Or.inr ⟨_,rfl⟩⟩
  rcases hb with rfl | hb
  · exact ⟨_, List.perm_cons_erase ha, Or.inr ⟨_,rfl⟩, Or.inl rfl⟩
  by_cases h : a = 0
  · exact ⟨_,end_perm hb, Or.inl h, Or.inr ⟨_,rfl⟩⟩
  by_cases eq : a = b
  · subst b
    have one : xs.length ≤ 1 := by
      apply Classical.byContradiction
      intro k
      simp [pin,k,Compatible,h] at e
    have p := List.perm_cons_erase ha
    rw [p.length_eq, List.length_cons] at one
    have z : xs.erase a = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [z] at p
    exact ⟨_,p,Or.inr ⟨[],rfl⟩,Or.inr ⟨[],rfl⟩⟩
  have hb' := (List.mem_erase_of_ne (Ne.symm eq)).mpr hb
  exact ⟨_, (List.perm_cons_erase ha).trans ((end_perm hb').cons a),
    Or.inr ⟨_,rfl⟩, Or.inr ⟨a :: (xs.erase a).erase b,rfl⟩⟩

theorem no_return {a : Nat} {xs t : List Nat}
    (h : (a :: xs).Nodup) (e : a :: xs = t ++ [a]) : xs = [] := by
  cases t with
  | nil => exact (List.cons.inj e).2
  | cons b bs =>
    have k := (List.cons.inj e).2
    have n := (List.nodup_cons.mp h).1
    rw [k] at n
    simp at n

theorem must_fit {xs : List Nat} {a b} (h : xs.Nodup) (r : Realizes xs a b) :
    Compatible (pin xs a) (pin xs b) := by
  obtain ⟨ys,p,k,t⟩ := r
  by_cases one : xs.length ≤ 1
  · simp [pin,one]
  simp only [pin,one,↓reduceIte]
  rcases k with k|⟨u,rfl⟩
  · exact Or.inl k
  rcases t with t|⟨v,r⟩
  · exact Or.inr (Or.inl t)
  right; right
  intro eq
  subst b
  have nil := no_return (p.nodup_iff.mp h) r
  rw [p.length_eq, nil] at one
  simp at one

theorem order_iff {xs : List Nat} {a b} (h : xs.Nodup) (ha : Present xs a)
    (hb : Present xs b) :
    Realizes xs a b ↔ Compatible (pin xs a) (pin xs b) :=
  ⟨must_fit h,make_order ha hb⟩

/- Five definitions copied from TensorGeomLaw.lean, omega-immortal
   f9a86aa09e94c07d081880ce596b25daeaf9d649. The following proofs are new. -/
def rangeFrom : Nat → Nat → List Nat
  | _, 0 => []
  | start, count + 1 => start :: rangeFrom (start + 1) count

def revRangeDown : Nat → Nat → List Nat
  | _, 0 => []
  | top, count + 1 => top :: revRangeDown (top - 1) count

def serpentineBatchSuffix (S batchIdx : Nat) : List Nat :=
  if batchIdx % 2 == 1 then revRangeDown (S - 2) (S - 1)
  else rangeFrom 1 (S - 1)

def serpentineExtraLoads (S : Nat) : Nat → List Nat
  | 0 => []
  | b + 1 => serpentineExtraLoads S b ++ serpentineBatchSuffix S (b + 1)

def serpentineSchedule (S B : Nat) : List Nat :=
  if B == 0 then []
  else if S == 0 then []
  else rangeFrom 0 S ++ serpentineExtraLoads S (B - 1)


theorem up_range (k n) : rangeFrom k n = List.range' k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [rangeFrom, List.range'_succ, ih]

theorem up_zero (n) : rangeFrom 0 n = List.range n := by
  rw [up_range, List.range_eq_range']

theorem down_range (n) : revRangeDown (n - 1) n = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.reverse_append,revRangeDown,Nat.add_sub_cancel,ih]; rfl

theorem up_end (n) : (List.range (n+1)).drop n = [n] := by
  rw [List.range_succ,List.drop_append_of_le_length (by simp)]
  simp

theorem down_end (n) : (List.range (n+1)).reverse.drop n = [0] := by
  rw [List.range_eq_range',List.range'_succ,List.reverse_cons,
    List.drop_append_of_le_length (by simp)]
  simp

theorem suffix_size (n i) : (serpentineBatchSuffix (n+1) i).length = n := by
  simp only [serpentineBatchSuffix,Nat.add_sub_cancel,show n+1-2=n-1 by omega]
  split
  · simp [down_range]
  · simp [up_range]

def word (n i : Nat) := rangeFrom 0 (n+1) ++ serpentineExtraLoads (n+1) i

theorem positive (n i : Nat) : serpentineSchedule (n+1) (i+1) = word n i := by
  simp [serpentineSchedule,word]

theorem extend (n i) : word n (i+1) = word n i ++ serpentineBatchSuffix (n+1) (i+1) := by
  simp [word,serpentineExtraLoads]

theorem size_word (n i : Nat) : (word n i).length = n*i+(n+1) := by
  induction i with
  | zero => simp [word,up_zero,serpentineExtraLoads]
  | succ i ih => rw [extend,List.length_append,ih,suffix_size,Nat.mul_succ]; omega

def tour (n i : Nat) : List Nat :=
  if i % 2 = 1 then (List.range (n+1)).reverse else List.range (n+1)

theorem tour_size (n i) : (tour n i).length = n+1 := by
  unfold tour
  split <;> simp

theorem phase (n i) :
    (tour n i).drop n ++ serpentineBatchSuffix (n+1) (i+1) = tour n (i+1) := by
  by_cases h : i % 2 = 1
  · have e : (i+1)%2 ≠ 1 := by omega
    simp [tour,h,e,serpentineBatchSuffix,down_end,up_range]
    rw [List.range_eq_range',List.range'_succ]
  · have e : (i+1)%2 = 1 := by omega
    simp [tour,h,e,serpentineBatchSuffix,up_end,show n+1-2=n-1 by omega,down_range]
    rw [List.range_succ,List.reverse_append]
    rfl

theorem last_window (n i) : (word n i).drop (n*i) = tour n i := by
  induction i with
  | zero => simp [word, tour, serpentineExtraLoads,up_zero]
  | succ i ih =>
    rw [extend,Nat.mul_succ,List.drop_append_of_le_length (by rw [size_word]; omega),
      ← List.drop_drop,ih,phase]

theorem window (n b i : Nat) (h : i ≤ b) :
    ((word n b).drop (n*i)).take (n+1) = tour n i := by
  induction b with
  | zero =>
    have z : i = 0 := by omega
    subst i
    rw [last_window, List.take_of_length_le (by simp [tour_size])]
  | succ b ih =>
    by_cases e : i = b+1
    · subst i
      rw [last_window, List.take_of_length_le (by simp [tour_size])]
    have l : i ≤ b := by omega
    have d := Nat.mul_le_mul_left n l
    rw [extend,List.drop_append_of_le_length (by rw [size_word]; omega),
      List.take_append_of_le_length (by rw [List.length_drop,size_word]; omega),ih l]

theorem every_batch (n b i : Nat) (h : i ≤ b) :
    (((serpentineSchedule (n+1) (b+1)).drop (i*n)).take (n+1)).Perm (List.range (n+1)) := by
  rw [positive,Nat.mul_comm i,window n b i h]
  unfold tour
  split
  · exact List.reverse_perm _
  · exact .refl _

/- A batch may revisit a specialist. A position in the loaded word may
   remain resident for a later batch, but only the last position can. -/
def Serves (s batches : Nat) (loads : List Nat) : Prop :=
  ∃ start stop : Nat → Nat, ∀ i < batches,
    stop i ≤ loads.length ∧ stop i ≤ start (i+1) + 1 ∧
    List.range s ⊆ (loads.drop (start i)).take (stop i - start i)

theorem span {n : Nat} {z : List Nat} {a e : Nat}
    (h : List.range (n+1) ⊆ (z.drop a).take (e-a)) : a + n + 1 ≤ e := by
  have w := List.nodup_range.length_le_of_subset h
  rw [List.length_range,List.length_take] at w
  omega

theorem loads_bound {n b : Nat} {z : List Nat} (h : Serves (n+1) (b+1) z) :
    1 + n*(b+1) ≤ z.length := by
  obtain ⟨u,v,h⟩ := h
  have claim (i) (k : i ≤ b) : 1 + n*(i+1) ≤ v i := by
    have st := span (h i (by omega)).2.2
    induction i with
    | zero => simp; omega
    | succ i ih =>
      have t := h i (by omega)
      have w := ih (by omega) (span t.2.2)
      have u' := t.2.1
      rw [Nat.mul_succ n (i+1)]
      omega
  exact Nat.le_trans (claim b (Nat.le_refl _)) (h b (by omega)).1

theorem serves (n b) : Serves (n+1) (b+1) (serpentineSchedule (n+1) (b+1)) := by
  refine ⟨fun i => i*n,fun i => i*n+(n+1),?_⟩
  intro i k
  simp only
  have hi : i ≤ b := by omega
  have bound := Nat.mul_le_mul_right n hi
  refine ⟨?_,?_,?_⟩
  · rw [positive,size_word,Nat.mul_comm n b]; omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.add_sub_cancel_left]
    exact (every_batch n b i hi).symm.subset

theorem length_exact (n b) :
    (serpentineSchedule (n+1) (b+1)).length = 1+n*(b+1) := by
  rw [positive,size_word,Nat.mul_succ]
  omega

theorem schedule_optimal (n b) : Serves (n+1) (b+1) (serpentineSchedule (n+1) (b+1)) ∧
    ∀ z, Serves (n+1) (b+1) z → (serpentineSchedule (n+1) (b+1)).length ≤ z.length :=
  ⟨serves n b,fun _ h => by rw [length_exact]; exact loads_bound h⟩

/- Exact interfaces remain exact under grouping and under substitution
   at either child of any larger expression. -/
theorem join_assoc {s t u r} :
    r ∈ join (join s t) u ↔ r ∈ join s (join t u) := by
  constructor
  · intro h
    obtain ⟨ab,i,c,k,f,rfl⟩ := join_iff.mp h
    obtain ⟨a,ha,b,hb,e,rfl⟩ := join_iff.mp i
    exact join_iff.mpr ⟨a,ha,_, join_iff.mpr ⟨b,hb,c,k,f,rfl⟩,e,
      by simp [glue,Nat.add_assoc]⟩
  · intro h
    obtain ⟨a,i,bc,k,f,rfl⟩ := join_iff.mp h
    obtain ⟨b,hb,c,hc,e,rfl⟩ := join_iff.mp k
    exact join_iff.mpr ⟨_, join_iff.mpr ⟨a,i,b,hb,f,rfl⟩,c,hc,e,
      by simp [glue,Nat.add_assoc]⟩

inductive Context where
  | hole
  | left (sub : Context) (right : Tree)
  | right (left : Tree) (sub : Context)

def plug (s : List Row) : Context → List Row
  | .hole => s
  | .left c t => join (plug s c) (allRows t)
  | .right t c => join (allRows t) (plug s c)

theorem substitution (c : Context) {r s} (h : Represents r s) :
    Represents (plug r c) (plug s c) := by
  induction c with
  | hole => exact h
  | left _ _ ih => exact join_rep ih (refl _)
  | right _ _ ih => exact join_rep (refl _) ih

theorem context_total (c : Context) {s} (h : Total s) : Total (plug s c) := by
  induction c with
  | hole => exact h
  | left _ t ih => exact join_total ih (coverage t)
  | right t _ ih => exact join_total (coverage t) ih

theorem same_gain {s t} (h : Represents s t) (ht : Total t) (x y) :
    (pick x y s).gain = (pick x y t).gain := by
  have a := transport h (pick_wins (total_of_rep h ht) x y)
  have b := pick_wins ht x y
  exact Nat.le_antisymm (b.2.2 _ a.1 a.2.1) (a.2.2 _ b.1 b.2.1)

theorem query_anywhere (c : Context) (t : Tree) (x y) :
    (pick x y (plug (compact t) c)).gain = (pick x y (plug (allRows t) c)).gain :=
  same_gain (substitution c (exact_tree t)) (context_total c (coverage t)) x y

def offer (left right : List Nat) (charge : Nat → Nat) (a : Nat) : Row :=
  ⟨pin left a, pin right a, if a = 0 then 0 else charge a⟩

theorem fit_offers (l m r : List Nat) (x y : Nat) (f g : Nat → Nat) (h : m.Nodup)
    (hx : Present m x) (hy : Present m y) :
    Compatible (offer l m f x).last (offer m r g y).first ↔ Realizes m x y :=
  (order_iff h hx hy).symm

theorem reset_offer (l r : List Nat) (f : Nat → Nat) : offer l r f 0 = blank := by
  simp [offer,pin,blank]

theorem empty_request (s) : Realizes s 0 0 :=
  ⟨s,.refl _,Or.inl rfl,Or.inl rfl⟩

theorem keep_single (a) : Realizes [a] a a :=
  ⟨[a],.refl _,Or.inr ⟨[],rfl⟩, Or.inr ⟨[],rfl⟩⟩

theorem neg_ctrl_return : ¬ Realizes [1,2] 1 1 := by
  intro h
  have := must_fit (by decide) h
  exact (by decide : ¬ Compatible (pin [1,2] 1) (pin [1,2] 1)) this

theorem neg_ctrl_single : ¬ (∀ s x, Realizes s x x → x = 0) := by
  intro h
  have := h [1] 1 (keep_single 1)
  omega

def weighted (w : Nat) : Tree :=
  .node (.node (.leaf [⟨0,1,1⟩]) (.leaf [⟨1,1,w⟩])) (.leaf [⟨1,0,1⟩])

theorem first_and_last (w) : (⟨0,0,2⟩ : Row) ∈ allRows (weighted w) := by
  apply join_iff.mpr
  refine ⟨⟨0,0,1⟩,?_,⟨1,0,1⟩,by simp [allRows],by decide,rfl⟩
  exact join_iff.mpr ⟨⟨0,1,1⟩, by simp [allRows], blank, by simp [allRows], by decide, rfl⟩

theorem middle_only (w) : (⟨0,0,w⟩ : Row) ∈ allRows (weighted w) := by
  apply join_iff.mpr
  refine ⟨⟨0,1,w⟩,?_,blank,by simp [allRows],free_right _,rfl⟩
  exact join_iff.mpr ⟨blank,by simp [allRows],⟨1,1,w⟩,by simp [allRows],
    free_left _,by simp [glue,blank]⟩

theorem envelope (w) (p) (h : p ∈ allRows (weighted w)) : p.gain ≤ max 2 w := by
  obtain ⟨q,hq,r,hr,e,rfl⟩ := join_iff.mp h
  obtain ⟨s,hs,t,ht,f,rfl⟩ := join_iff.mp hq
  simp only [allRows, List.mem_cons,List.not_mem_nil,or_false] at hs ht hr
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hr with rfl|rfl <;>
    simp [glue,blank,Compatible] at e f ⊢ <;> omega

theorem weighted_rule (w) :
    (pick 0 0 (compact (weighted w))).gain = max 2 w := by
  have hp := optimum (weighted w) 0 0
  exact Nat.le_antisymm (envelope w _ hp.1)
    (Nat.max_le.mpr ⟨hp.2.2 _ (first_and_last w) (by simp [Fits]),
                     hp.2.2 _ (middle_only w) (by simp [Fits])⟩)

theorem neg_ctrl_load_count :
    (pick 0 0 (compact (weighted 1))).gain = 2 ∧
    (pick 0 0 (compact (weighted 9))).gain = 9 ∧
    6 - 2 < 6 - 1 ∧ 22 - 2 > 22 - 9 := by
  rw [weighted_rule,weighted_rule]
  decide

theorem neg_ctrl_pairwise :
    (∃ x, x ∈ [1] ∧ x ∈ [1,2]) ∧ (∃ y, y ∈ [1,2] ∧ y ∈ [1]) ∧
    ¬ (∃ x ∈ [1], ∃ y ∈ [1], Realizes [1,2] x y) := by
  refine ⟨⟨1,by simp⟩,⟨1,by simp⟩,?_⟩
  rintro ⟨x,h,y,k,z⟩
  simp at h k
  subst x; subst y
  exact neg_ctrl_return z

def oneSide := [blank,takeIt 1 8,takeIt 2 7]

theorem neg_ctrl_highest :
    (pick 0 0 oneSide).gain = 8 ∧ (pick 1 0 oneSide).gain = 7 ∧
    (pick 1 0 [blank,pick 0 0 oneSide]).gain = 0 := by decide

theorem neg_ctrl_reset :
    (join [takeIt 1 7] [takeIt 1 9]) = [] ∧
    (pick 0 0 (join [blank,takeIt 1 7] [blank,takeIt 1 9])).gain = 9 := by decide

theorem neg_ctrl_reprice :
    (pick 0 0 (allRows (weighted 1))).gain = 2 ∧
    (pick 0 0 (allRows (weighted 9))).gain ≠ 2 := by decide

theorem example17 : Serves 17 3 (serpentineSchedule 17 3) ∧
    (serpentineSchedule 17 3).length = 49 ∧ 17 * 3 = 51 ∧ 17 * 8 = 136 :=
  ⟨serves 16 2, length_exact 16 2, by decide, by decide⟩

theorem neg_ctrl_short {z} (h : z.length = 48) : ¬ Serves 17 3 z := by
  intro i
  have b := loads_bound (n:=16) (b:=2) i
  omega

theorem neg_ctrl_length :
    (List.replicate 49 0).length = (serpentineSchedule 17 3).length ∧
    ¬ Serves 17 3 (List.replicate 49 0) := by
  constructor
  · rw [List.length_replicate,example17.2.1]
  rintro ⟨u,v,h⟩
  have a := (h 0 (by decide)).2.2 (show 1 ∈ List.range 17 by decide)
  have b := List.mem_of_mem_take a
  have c := List.mem_of_mem_drop b
  simp at c

theorem neg_ctrl_no_overlap :
    ∃ z, Serves 17 3 z ∧ z.length < 17 * 3 :=
  ⟨_,example17.1,by rw [example17.2.1]; decide⟩

theorem neg_ctrl_constant_stride :
    ((serpentineSchedule 3 2).drop 3).length < 3 ∧
    (((serpentineSchedule 3 2).drop 2).take 3).Perm (List.range 3) :=
  ⟨by decide, every_batch 2 1 1 (by decide)⟩

#print axioms free_left
#print axioms free_right
#print axioms flip
#print axioms collision
#print axioms refl
#print axioms trans
#print axioms transport
#print axioms strip
#print axioms four
#print axioms total_of_blank
#print axioms total_of_rep
#print axioms pick_fits
#print axioms pick_best
#print axioms pick_entry
#print axioms pick_wins
#print axioms retained
#print axioms four_slots
#print axioms join_iff
#print axioms join_total
#print axioms join_rep
#print axioms join_length
#print axioms combine_rep
#print axioms coverage
#print axioms exact_tree
#print axioms four_at_every_node
#print axioms sixteen_pairs
#print axioms optimum
#print axioms indispensable
#print axioms unique13
#print axioms unique14
#print axioms unique23
#print axioms unique24
#print axioms all_four
#print axioms tight_bound
#print axioms neg_ctrl_three
#print axioms end_perm
#print axioms make_order
#print axioms no_return
#print axioms must_fit
#print axioms order_iff
#print axioms up_range
#print axioms up_zero
#print axioms down_range
#print axioms up_end
#print axioms down_end
#print axioms suffix_size
#print axioms positive
#print axioms extend
#print axioms size_word
#print axioms tour_size
#print axioms phase
#print axioms last_window
#print axioms window
#print axioms every_batch
#print axioms span
#print axioms loads_bound
#print axioms serves
#print axioms length_exact
#print axioms schedule_optimal
#print axioms join_assoc
#print axioms substitution
#print axioms context_total
#print axioms same_gain
#print axioms query_anywhere
#print axioms fit_offers
#print axioms reset_offer
#print axioms empty_request
#print axioms keep_single
#print axioms neg_ctrl_return
#print axioms neg_ctrl_single
#print axioms first_and_last
#print axioms middle_only
#print axioms envelope
#print axioms weighted_rule
#print axioms neg_ctrl_load_count
#print axioms neg_ctrl_pairwise
#print axioms neg_ctrl_highest
#print axioms neg_ctrl_reset
#print axioms neg_ctrl_reprice
#print axioms example17
#print axioms neg_ctrl_short
#print axioms neg_ctrl_length
#print axioms neg_ctrl_no_overlap
#print axioms neg_ctrl_constant_stride
end BatchSchedules
