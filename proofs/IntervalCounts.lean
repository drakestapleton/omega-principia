/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Model of the public Immortal Wave 2 prefix checker and interval measurements.
-/
namespace IntervalCounts

def Adjacent : List Nat → Prop
  | [] | [_] => True
  | a :: b :: t => a ≤ b ∧ Adjacent (b :: t)

abbrev Sorted (xs : List Nat) := xs.Pairwise (· ≤ ·)
def Multiplicities (xs ys : List Nat) : Prop := ∀ a ∈ xs, xs.count a = ys.count a
def Accept (n : Nat) (x y : List Nat) : Prop :=
  n ≤ x.length ∧ x.length = y.length ∧ x.drop n = y.drop n ∧
  Adjacent (y.take n) ∧ Multiplicities (x.take n) (y.take n)

theorem adjacent_iff (x : List Nat) : Adjacent x ↔ Sorted x := by
  induction x with
  | nil => simp [Adjacent, Sorted]
  | cons a t ih =>
    cases t with
    | nil => simp [Adjacent, Sorted]
    | cons b l =>
      rw [Adjacent, ih]
      unfold Sorted
      refine Iff.trans ?_ List.pairwise_cons.symm
      constructor
      · rintro ⟨h,hs⟩
        refine ⟨?_,hs⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact Nat.le_trans h ((List.pairwise_cons.mp hs).1 x hx)
      · exact fun h => ⟨h.1 b (by simp),h.2⟩

theorem counted_perm {xs ys : List Nat} (len : xs.length = ys.length)
    (test : Multiplicities xs ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.length_nil, eq_comm (a := 0), List.length_eq_zero_iff] at len
    rw [len]
  | cons a t ih =>
    have ain : a ∈ ys := by
      apply List.count_pos_iff.mp
      rw [← test a (by simp), List.count_cons_self]
      omega
    refine (List.Perm.cons a (ih (ys := ys.erase a) ?_ ?_)).trans (List.perm_cons_erase ain).symm
    · rw [List.length_erase_of_mem ain, ← len, List.length_cons]
      omega
    · intro b hb
      rw [List.count_erase, ← test b (List.mem_cons_of_mem a hb), List.count_cons]
      split <;> omega

theorem checker {n : Nat} {x y : List Nat} (hn : n ≤ x.length) (len : x.length = y.length) :
    Accept n x y ↔ x.drop n = y.drop n ∧ Sorted (y.take n) ∧ (x.take n).Perm (y.take n) := by
  constructor
  · rintro ⟨_,_,tail,ord,counts⟩
    exact ⟨tail,(adjacent_iff _).mp ord, counted_perm (by simp [len]) counts⟩
  · rintro ⟨tail,ord,perm⟩
    exact ⟨hn,len,tail,(adjacent_iff _).mpr ord,fun a _ => perm.count_eq a⟩

theorem unique {n : Nat} {x y z : List Nat} (hy : Accept n x y) (hz : Accept n x z) : y = z := by
  obtain ⟨ty,sy,py⟩ := (checker hy.1 hy.2.1).mp hy
  obtain ⟨tz,sz,pz⟩ := (checker hz.1 hz.2.1).mp hz
  have eq : y.take n = z.take n :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) sy sz (py.symm.trans pz)
  calc
    y = y.take n ++ y.drop n := (List.take_append_drop n y).symm
    _ = z.take n ++ z.drop n := by rw [eq, ←ty, tz]
    _ = z := List.take_append_drop n z

def skipFour (s : Nat → List Nat → List Nat) (n : Nat) (x : List Nat) :=
  if n = 4 then x else s n x

def publicLengths (cap : Nat) : List Nat :=
  [0,1,2,cap,cap,cap,cap,cap,cap,cap,if cap = 32 then 19 else 5,3]

theorem panel_same (s : Nat → List Nat → List Nat) (cap : Nat) (hc : cap = 8 ∨ cap = 32)
    (n : Nat) (hn : n ∈ publicLengths cap) (x : List Nat) : skipFour s n x = s n x := by
  have h : n ≠ 4 := by
    rcases hc with rfl | rfl <;> simp [publicLengths] at hn <;> omega
  simp [skipFour,h]

theorem neg_ctrl_four (s : Nat → List Nat → List Nat) (t : List Nat) :
    ¬ Accept 4 (1::0::0::0::t) (skipFour s 4 (1::0::0::0::t)) := by
  intro h
  have a := h.2.2.2.1
  simp [skipFour,Adjacent] at a

theorem neg_ctrl_order : ([1,0] : List Nat).Perm [0,1] ∧ ¬Adjacent [1,0] :=
  ⟨List.Perm.swap _ _ _, by simp [Adjacent]⟩
theorem neg_ctrl_count : Adjacent [0,0] ∧ ¬ Multiplicities [0,1] [0,0] :=
  ⟨by simp [Adjacent], fun h => by have h' := h 1 (by simp); revert h'; decide⟩
theorem neg_ctrl_length : Multiplicities [0] [0,1] ∧ ¬ ([0] : List Nat).Perm [0,1] :=
  ⟨by simp [Multiplicities], fun h => by have h' := h.length_eq; revert h'; decide⟩
theorem neg_ctrl_suffix : ¬ Accept 1 [2,3] [2,4] := by
  intro h
  have := h.2.2.1
  revert this
  decide

/-- A prefix table on m bins. Entry i is the number of items strictly below i. -/
abbrev Table := Nat → Int
structure Valid (m : Nat) (x : Table) : Prop where
  zero : x 0 = 0
  mono : ∀ i, i < m → x i ≤ x (i+1)
structure Rival (m : Nat) (x y : Table) : Prop extends Valid m y where
  total : y m = x m
def Same (m : Nat) (x y : Table) : Prop := ∀ i, i ≤ m → x i = y i
abbrev Band := Nat × Nat
def Legal (m : Nat) (qs : List Band) : Prop := ∀ q ∈ qs, q.1 ≤ q.2 ∧ q.2 ≤ m
def score (x : Table) (q : Band) : Int := x q.2 - x q.1
def Honest (x y : Table) (qs : List Band) : Prop := ∀ q ∈ qs, score x q = score y q

def rank (a : List Nat) (i : Nat) : Int :=
  match a with
  | [] => 0
  | b :: bs => (if b < i then 1 else 0) + rank bs i

theorem rank_zero (a : List Nat) : rank a 0 = 0 := by
  induction a with
  | nil => rfl
  | cons b bs ih => simp [rank, ih]

theorem atomic (a : List Nat) (i : Nat) : score (rank a) (i,i+1) = a.count i := by
  unfold score
  induction a with
  | nil => simp [rank]
  | cons b bs ih =>
    simp only [rank, List.count_cons, beq_iff_eq] at *
    split <;> split <;> split <;> omega

theorem rank_valid (m : Nat) (a : List Nat) : Valid m (rank a) := by
  refine ⟨rank_zero a,?_⟩
  intro i _
  have h := atomic a i
  unfold score at h
  simp only at h
  omega

theorem rank_total {m : Nat} {a : List Nat} (hb : ∀ v ∈ a, v < m) :
    rank a m = a.length := by
  induction a with
  | nil => rfl
  | cons v vs ih =>
    have h := hb v (by simp)
    simp only [rank, h, ↓reduceIte, ih (fun b h' => hb b (by simp [h'])), List.length_cons]
    omega

theorem ranks_of_counts {m : Nat} {x y : Table} (hx : Valid m x) (hy : Valid m y)
    (hs : ∀ i, i < m → score x (i,i+1) = score y (i,i+1)) : Same m x y := by
  intro i hi
  induction i with
  | zero => rw [hx.zero,hy.zero]
  | succ i ih =>
    have h := hs i hi
    unfold score at h
    simp only at h
    have := ih (by omega)
    omega

theorem counts_of_ranks {m : Nat} {a b : List Nat} (hb : ∀ v ∈ a, v < m)
    (len : a.length = b.length) (e : Same m (rank a) (rank b)) : a.Perm b := by
  apply counted_perm len
  intro v hv
  have t := hb v hv
  have h : score (rank a) (v,v+1) = score (rank b) (v,v+1) := by
    unfold score
    simp only
    rw [e _ t,e v (by omega)]
  rw [atomic,atomic] at h
  omega

theorem permutation_iff {m : Nat} {a b : List Nat} (hb : ∀ v ∈ a, v < m)
    (len : a.length = b.length) : a.Perm b ↔ Same m (rank a) (rank b) := by
  refine ⟨fun h => ranks_of_counts (rank_valid m _) (rank_valid m _) ?_,counts_of_ranks hb len⟩
  intro i _
  rw [atomic,atomic,h.count_eq i]

def Step (m : Nat) (x : Table) (qs : List Band) (i j : Nat) : Prop :=
  (i = 0 ∧ j = m) ∨ (i = m ∧ j = 0) ∨
  (i < m ∧ j = i+1 ∧ x i = x j) ∨ (i,j) ∈ qs ∨ (j,i) ∈ qs

inductive Walk (m : Nat) (x : Table) (qs : List Band) (a : Nat) : Nat → Prop where
  | nil : Walk m x qs a a
  | push {i j : Nat} : Walk m x qs a i → Step m x qs i j → Walk m x qs a j

def Strong (m : Nat) (x : Table) (qs : List Band) : Prop :=
  ∀ i, i ≤ m → ∀ j, j ≤ m → Walk m x qs i j
def Certifies (m : Nat) (x : Table) (qs : List Band) : Prop :=
  ∀ y, Rival m x y → Honest x y qs → Same m x y

variable {m : Nat} {x y : Table} {qs : List Band}
theorem step_rise (hx : Valid m x) (hy : Rival m x y) (hs : Honest x y qs)
    {i j : Nat} (he : Step m x qs i j) : y i - x i ≤ y j - x j := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hi,rfl,h⟩ | h | h
  · rw [hx.zero,hy.zero,hy.total]
    omega
  · rw [hx.zero,hy.zero,hy.total]
    omega
  · have := hy.mono i hi
    omega
  · have g := hs _ h
    simp only [score] at g
    omega
  · have g := hs _ h
    simp only [score] at g
    omega

theorem walk_rise (hx : Valid m x) (hy : Rival m x y) (hs : Honest x y qs)
    {i j : Nat} (hw : Walk m x qs i j) : y i - x i ≤ y j - x j := by
  induction hw with
  | nil => exact Int.le_refl _
  | push _ h ih => exact Int.le_trans ih (step_rise hx hy hs h)

theorem strong_suffices (hx : Valid m x) (h : Strong m x qs) : Certifies m x qs := by
  intro y hy hs i hi
  have a := walk_rise hx hy hs (h i hi 0 (Nat.zero_le _))
  have b := walk_rise hx hy hs (h 0 (Nat.zero_le _) i hi)
  rw [hx.zero,hy.zero] at a b
  omega

structure Cut (m : Nat) (x : Table) (f : Table) : Prop where
  bit : ∀ i, f i = 0 ∨ f i = 1
  wrap : f 0 = f m
  rise : ∀ i, i < m → x i = x (i+1) → f i ≤ f (i+1)
  split : ∃ i, i ≤ m ∧ ∃ j, j ≤ m ∧ f i ≠ f j

def shift (x f : Table) (i : Nat) := x i + f i - f 0
variable {f : Table}

theorem shifted_rival (hx : Valid m x) (hc : Cut m x f) : Rival m x (shift x f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [shift,hx.zero]
  · intro i hi
    have := hx.mono i hi
    unfold shift
    by_cases e : x i = x (i+1)
    · have := hc.rise i hi e
      omega
    · have ha := hc.bit i
      have hb := hc.bit (i+1)
      omega
  · simp [shift,hc.wrap]

theorem shifted_diff (hc : Cut m x f) : ¬ Same m x (shift x f) := by
  intro h
  obtain ⟨i,hi,j,hj,ne⟩ := hc.split
  have a := h _ hi
  have b := h _ hj
  unfold shift at a b
  omega

theorem shifted_score (x f : Table) (q : Band) :
    score x q = score (shift x f) q ↔ f q.1 = f q.2 := by
  unfold score shift
  omega

noncomputable def mark (p : Nat → Prop) (i : Nat) : Int :=
  @ite Int (p i) (Classical.propDecidable _) 1 0

theorem marked {p : Nat → Prop} {i : Nat} (h : p i) : mark p i = 1 := by simp [mark,h]
theorem clear {p : Nat → Prop} {i : Nat} (h : ¬p i) : mark p i = 0 := by simp [mark,h]
theorem bit_mark (p : Nat → Prop) (i : Nat) : mark p i = 0 ∨ mark p i = 1 := by
  by_cases h : p i
  · exact Or.inr (marked h)
  · exact Or.inl (clear h)
theorem mark_le {p : Nat → Prop} {i j : Nat} (h : p i → p j) : mark p i ≤ mark p j := by
  by_cases e : p i
  · rw [marked e,marked (h e)]
    omega
  · rw [clear e]
    have := bit_mark p j
    omega

theorem reached_cut {a b : Nat} (ha : a ≤ m) (hb : b ≤ m) (h : ¬ Walk m x qs a b) :
    Cut m x (mark (Walk m x qs a)) := by
  refine ⟨bit_mark _,?_,?_,a,ha,b,hb,?_⟩
  · apply Int.le_antisymm
    · exact mark_le fun e => e.push (Or.inl ⟨rfl,rfl⟩)
    · exact mark_le fun e => e.push (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · intro i hi e
    exact mark_le fun w => w.push (Or.inr (Or.inr (Or.inl ⟨hi,rfl,e⟩)))
  · rw [clear h, marked (Walk.nil (m:=m) (x:=x) (qs:=qs) (a:=a))]
    decide

theorem reached_honest (a : Nat) :
    Honest x (shift x (mark (Walk m x qs a))) qs := by
  rintro ⟨i,j⟩ h
  apply (shifted_score _ _ _).2
  apply Int.le_antisymm
  · exact mark_le fun e => e.push (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact mark_le fun e => e.push (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem connected_iff (hx : Valid m x) : Certifies m x qs ↔ Strong m x qs := by
  refine ⟨?_,strong_suffices hx⟩
  intro h a ha b hb
  apply Classical.byContradiction
  intro fail
  have hc := reached_cut ha hb fail
  exact shifted_diff hc (h _ (shifted_rival hx hc) (reached_honest a))

def hits (a b : Table) : List Band → Nat
  | [] => 0
  | q::t => (if score a q = score b q then 0 else 1) + hits a b t

def crossings (f : Table) : List Band → Nat
  | [] => 0
  | q::t => (if f q.1 = f q.2 then 0 else 1) + crossings f t

def Resists (m : Nat) (x : Table) (qs : List Band) (k : Nat) : Prop :=
  ∀ y, Rival m x y → hits x y qs ≤ k → Same m x y

theorem honest_iff : Honest x y qs ↔ hits x y qs = 0 := by
  induction qs with
  | nil => simp [Honest,hits]
  | cons q t ih =>
    have split : Honest x y (q::t) ↔ score x q = score y q ∧ Honest x y t := by
      simp [Honest]
    rw [split,ih,hits]
    by_cases h : score x q = score y q <;> simp [h]

theorem hits_shift (x f : Table) (qs : List Band) :
    hits x (shift x f) qs = crossings f qs := by
  induction qs with
  | nil => rfl
  | cons q t ih => simp only [hits,crossings,shifted_score,ih]

theorem cut_cost (qs : List Band)
    (h : ∀ i j, y i - x i = y j - x j → f i = f j) :
    crossings f qs ≤ hits x y qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q t ih =>
    rw [crossings,hits]
    have g : score x q = score y q → f q.1 = f q.2 := by
      unfold score
      intro e
      apply h
      omega
    split <;> split <;> omega

theorem threshold (hx : Valid m x) (hy : Rival m x y) (ne : ¬ Same m x y) :
    ∃ f, Cut m x f ∧ ∀ qs, crossings f qs ≤ hits x y qs := by
  have diff : ∃ i, i ≤ m ∧ x i ≠ y i := by
    apply Classical.byContradiction
    intro hn
    exact ne (fun i hi => Classical.byContradiction fun hh => hn ⟨i,hi,hh⟩)
  obtain ⟨i,hi,d⟩ := diff
  let u := max (y i - x i) 0
  let p : Nat → Prop := fun j => u ≤ y j - x j
  have o : y 0 - x 0 = 0 := by rw [hy.zero,hx.zero]; rfl
  have wrap : p 0 ↔ p m := by simp [p,hy.zero,hx.zero,hy.total]
  refine ⟨mark p,⟨bit_mark _,?_,?_,i,hi,0,Nat.zero_le _,?_⟩,?_⟩
  · exact Int.le_antisymm (mark_le wrap.mp) (mark_le wrap.mpr)
  · intro j hj eq
    apply mark_le
    have := hy.mono j hj
    unfold p
    omega
  · by_cases e : x i < y i
    · have a : p i := by unfold p u; omega
      have b : ¬p 0 := by unfold p u; omega
      rw [marked a, clear b]
      decide
    · have a : ¬p i := by unfold p u; omega
      have b : p 0 := by unfold p u; omega
      rw [clear a,marked b]
      decide
  · intro qs
    apply cut_cost
    intro j l h
    apply Int.le_antisymm <;> apply mark_le <;> unfold p <;> omega

theorem deletion_iff (hx : Valid m x) (k : Nat) :
    Resists m x qs k ↔ ∀ f, Cut m x f → k < crossings f qs := by
  constructor
  · intro h f hc
    apply Nat.lt_of_not_ge
    intro b
    rw [←hits_shift x] at b
    exact shifted_diff hc (h _ (shifted_rival hx hc) b)
  · intro h y hy b
    apply Classical.byContradiction
    intro e
    obtain ⟨f,hc,sub⟩ := threshold hx hy e
    exact Nat.not_lt_of_ge (Nat.le_trans (sub qs) b) (h _ hc)

theorem robust_zero : Resists m x qs 0 ↔ Certifies m x qs := by
  simp only [Resists,Certifies,honest_iff,Nat.le_zero]

theorem thin (hx : Valid m x) (hy : Rival m x y) (ne : ¬ Same m x y) :
    ∃ z, Rival m x z ∧ ¬ Same m x z ∧ (∀ qs, hits x z qs ≤ hits x y qs) ∧
      (∀ q, -1 ≤ score z q - score x q ∧ score z q - score x q ≤ 1) := by
  obtain ⟨f,hc,h⟩ := threshold hx hy ne
  refine ⟨shift x f, shifted_rival hx hc, shifted_diff hc,?_,?_⟩
  · intro qs
    rw [hits_shift]
    exact h qs
  · intro q
    have a := hc.bit q.1
    have b := hc.bit q.2
    unfold score shift
    omega

def draw (x : Table) : Nat → List Nat
  | 0 => []
  | k+1 => draw x k ++ List.replicate (x (k+1) - x k).toNat k

theorem draw_bound (x : Table) (m : Nat) : ∀ a ∈ draw x m, a < m := by
  induction m with
  | zero => simp [draw]
  | succ k ih =>
    intro a h
    rw [draw,List.mem_append,List.mem_replicate] at h
    rcases h with h | ⟨_,rfl⟩
    · have := ih a h
      omega
    · exact Nat.lt_succ_self _

theorem draw_sorted (x : Table) (m : Nat) : Sorted (draw x m) := by
  induction m with
  | zero => simp [draw, Sorted]
  | succ k ih =>
    rw [draw]
    refine List.pairwise_append.mpr ⟨ih,List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)),?_⟩
    intro a h b g
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp g
    exact Nat.le_of_lt (draw_bound x _ a h)

theorem valid_short (hx : Valid (m+1) x) : Valid m x :=
  ⟨hx.zero,fun i hi => hx.mono _ (by omega)⟩

theorem draw_count (hx : Valid m x) {i : Nat} (hi : i < m) :
    ((draw x m).count i : Int) = x (i+1) - x i := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [draw,List.count_append,List.count_replicate]
    by_cases h : k = i
    · subst i
      have hz : k ∉ draw x k := fun g => Nat.lt_irrefl _ (draw_bound _ _ _ g)
      have hle := hx.mono k hi
      simp [List.count_eq_zero.mpr hz]
      omega
    · have eq := ih (valid_short hx) (by omega)
      simp [h,eq]

theorem draw_ranks (hx : Valid m x) : Same m (rank (draw x m)) x := by
  apply ranks_of_counts (rank_valid _ _) hx
  intro i hi
  rw [atomic,draw_count hx hi]
  rfl

theorem draw_total (hx : Valid m x) : ((draw x m).length : Int) = x m := by
  rw [← rank_total (draw_bound x m)]
  exact draw_ranks hx _ (Nat.le_refl m)

theorem table_witness (hx : Valid m x) (hy : Rival m x y) (hne : ¬Same m x y) :
    (draw x m).length = (draw y m).length ∧ Sorted (draw y m) ∧
    ¬ (draw x m).Perm (draw y m) := by
  have h1 := draw_total hx
  have h2 := draw_total hy.toValid
  have e := hy.total
  have hl : (draw x m).length = (draw y m).length := by omega
  refine ⟨hl,draw_sorted _ _,?_⟩
  intro hp
  have h := (permutation_iff (draw_bound _ _) hl).mp hp
  apply hne
  intro i hi
  exact (draw_ranks hx _ hi).symm.trans ((h i hi).trans (draw_ranks hy.toValid _ hi))

theorem score_same (h : Same m x y) {q : Band} (hq : q.1 ≤ q.2 ∧ q.2 ≤ m) :
    score x q = score y q := by
  unfold score
  rw [h _ hq.2,h _ (Nat.le_trans hq.1 hq.2)]

theorem sorting_iff (hx : Valid m x) (hl : Legal m qs) :
    Strong m x qs ↔ ∀ b : List Nat, (∀ a ∈ b, a < m) → Sorted b →
      b.length = (draw x m).length → Honest x (rank b) qs → b = draw x m := by
  rw [←connected_iff hx]
  constructor
  · intro cert b hb hs len tests
    have h : Same m x (rank b) := cert _ ⟨rank_valid m b,by
      rw [rank_total hb,len,draw_total hx]⟩ tests
    have hp := counts_of_ranks (draw_bound x m) len.symm
      (fun i hi => (draw_ranks hx i hi).trans (h i hi))
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) hs (draw_sorted _ _) hp.symm
  · intro h y hy he
    apply Classical.byContradiction
    intro hne
    obtain ⟨len,hs,hp⟩ := table_witness hx hy hne
    have eq := h _ (draw_bound y m) hs len.symm (fun q hq =>
      (he _ hq).trans (score_same (draw_ranks hy.toValid) (hl _ hq)).symm)
    exact hp (eq ▸ List.Perm.refl _)

/-- A list of measured endpoint pairs collapses every labeling of the named vertices. -/
def Collapse (labels : List Nat) (c : Nat → Nat) (qs : List Band) : Prop :=
  ∀ g : Table, (∀ q ∈ qs, g (c q.1) = g (c q.2)) →
    ∀ a ∈ labels, ∀ b ∈ labels, g a = g b

theorem edge_bound {labels : List Nat} {c : Nat → Nat}
    (nd : labels.Nodup) (force : Collapse labels c qs) : labels.length ≤ qs.length+1 := by
  induction qs generalizing labels c with
  | nil =>
    cases labels with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b t =>
        have h := force (fun i => (i : Int)) (by simp) a (by simp) b (by simp)
        have ne := (List.nodup_cons.mp nd).1
        simp at ne
        omega
  | cons q tail ih =>
    let u := c q.1
    let v := c q.2
    let join := fun (i : Nat) => if i = u then v else i
    have hv : join u = join v := by
      by_cases h : v = u <;> simp [join,h]
    have fixed : ∀ a ∈ labels.erase u, join a = a := by
      intro a ha
      have ne : a ≠ u := by
        intro eq
        rw [eq] at ha
        exact nd.not_mem_erase ha
      simp [join,ne]
    have new : Collapse (labels.erase u) (fun i => join (c i)) tail := by
      intro g h a ha b hb
      have prev : ∀ z ∈ q::tail, g (join (c z.1)) = g (join (c z.2)) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | ht
        · exact congrArg g hv
        · exact h _ ht
      have eq := force (fun i => g (join i)) prev a (List.mem_of_mem_erase ha)
        b (List.mem_of_mem_erase hb)
      rw [fixed _ ha,fixed _ hb] at eq
      exact eq
    have small := ih (nd.erase u) new
    rw [List.length_cons]
    by_cases h : u ∈ labels
    · rw [List.length_erase_of_mem h] at small
      omega
    · rw [List.erase_of_not_mem h] at small
      omega

theorem potential_rise {g : Table} (wrap : g 0 = g m)
    (empty : ∀ i, i < m → x i = x (i+1) → g i ≤ g (i+1))
    (pairs : ∀ q ∈ qs, g q.1 = g q.2) {i j : Nat} (path : Walk m x qs i j) : g i ≤ g j := by
  induction path with
  | nil => exact Int.le_refl _
  | push _ e ih =>
    refine Int.le_trans ih ?_
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hi,rfl,eq⟩ | h | h
    · exact Int.le_of_eq wrap
    · exact Int.le_of_eq wrap.symm
    · exact empty _ hi eq
    · exact Int.le_of_eq (pairs _ h)
    · exact Int.le_of_eq (pairs _ h).symm

theorem one_gap {p : Nat} {g : Table} (conn : Strong m x qs)
    (wrap : g 0 = g m)
    (flat : ∀ i, i < m → x i = x (i+1) → i ≠ p → g i = g (i+1))
    (pairs : ∀ q ∈ qs, g q.1 = g q.2) (i j : Nat) (hi : i ≤ m) (hj : j ≤ m) :
    g i = g j := by
  by_cases h : g p ≤ g (p+1)
  · have e : ∀ k, k < m → x k = x (k+1) → g k ≤ g (k+1) := by
      intro k hk z
      by_cases b : k = p
      · exact b.symm ▸ h
      · exact Int.le_of_eq (flat k hk z b)
    exact Int.le_antisymm (potential_rise wrap e pairs (conn i hi j hj))
      (potential_rise wrap e pairs (conn j hj i hi))
  · let f := fun k => -g k
    have w : f 0 = f m := by simp [f,wrap]
    have e : ∀ k, k < m → x k = x (k+1) → f k ≤ f (k+1) := by
      intro k hk z
      unfold f
      by_cases b : k = p
      · subst k
        omega
      · rw [flat k hk z b]
        omega
    have t : ∀ q ∈ qs, f q.1 = f q.2 := fun q hq => congrArg Neg.neg (pairs q hq)
    have h1 := potential_rise w e t (conn i hi j hj)
    have h2 := potential_rise w e t (conn j hj i hi)
    unfold f at *
    omega

/-- The singleton measurements for the occupied bins, retained in increasing order. -/
def singles (x : Table) : Nat → List Band
  | 0 => []
  | k+1 => if x k = x (k+1) then singles x k else (k,k+1)::singles x k

def occupied (x : Table) (k : Nat) : Nat := (singles x k).length
def Hole (m : Nat) (x : Table) : Prop := ∃ p, p < m ∧ x p = x (p+1)
def points (x : Table) (p k : Nat) : Nat := occupied x k + if p < k then 1 else 0

theorem occ_step (x : Table) (k : Nat) :
    occupied x (k+1) = occupied x k + if x k = x (k+1) then 0 else 1 := by
  simp only [occupied,singles]
  split <;> simp

theorem unit_rise {p : Nat} (gap : p ≥ m ∨ x p = x (p+1)) {i : Nat} (hi : i < m) :
    points x p i ≤ points x p (i+1) ∧ points x p (i+1) ≤ points x p i + 1 := by
  unfold points
  rw [occ_step]
  by_cases e : i = p
  · subst i
    rcases gap with h|h
    · omega
    · simp only [h, ↓reduceIte]
      split <;> split <;> omega
  · split <;> split <;> split <;> omega

theorem visit_count {p : Nat} (gap : p ≥ m ∨ x p = x (p+1))
    {k : Nat} (hk : k ≤ m) (v : Nat) (hv : v ≤ points x p k) :
    ∃ i, i ≤ k ∧ points x p i = v := by
  induction k with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    simp [points,occupied,singles] at *
    omega
  | succ k ih =>
    have step := unit_rise gap (i:=k) (by omega)
    by_cases h : v ≤ points x p k
    · obtain ⟨i,hi,e⟩ := ih (by omega) h
      exact ⟨i,by omega,e⟩
    · exact ⟨k+1,by omega,by omega⟩

def classOf (m : Nat) (x : Table) (p i : Nat) : Nat :=
  if points x p i = points x p m then 0 else points x p i

theorem compressed {p : Nat} (gap : p ≥ m ∨ x p = x (p+1))
    (conn : Strong m x qs) :
    Collapse (List.range (points x p m)) (classOf m x p) qs := by
  intro g h a ha b hb
  have cover : ∀ z ∈ List.range (points x p m), ∃ i, i ≤ m ∧ classOf m x p i = z := by
    intro z hz
    have lt := List.mem_range.mp hz
    obtain ⟨i,hi,e⟩ := visit_count gap (Nat.le_refl m) z (Nat.le_of_lt lt)
    exact ⟨i,hi,by simp [classOf,e,Nat.ne_of_lt lt]⟩
  obtain ⟨i,hi,rfl⟩ := cover a ha
  obtain ⟨j,hj,rfl⟩ := cover b hb
  have w : classOf m x p 0 = classOf m x p m := by
    have z : points x p 0 = 0 := by simp [points,occupied,singles]
    simp [classOf,z]
  have fl : ∀ k, k < m → x k = x (k+1) → k ≠ p → classOf m x p k = classOf m x p (k+1) := by
    intro k _ e ne
    have t : points x p (k+1) = points x p k := by
      unfold points
      rw [occ_step]
      simp only [e, ↓reduceIte]
      split <;> split <;> omega
    simp only [classOf,t]
  exact one_gap (g:=fun u => g (classOf m x p u)) (p:=p) conn (congrArg g w)
    (fun k hk e ne => congrArg g (fl k hk e ne)) h i j hi hj

theorem enough_edges (hx : Valid m x) (h : Certifies m x qs) :
    occupied x m ≤ qs.length+1 ∧ (Hole m x → occupied x m ≤ qs.length) := by
  have c := (connected_iff hx).mp h
  constructor
  · have b := edge_bound List.nodup_range (compressed (Or.inl (Nat.le_refl m)) c)
    simpa [points] using b
  · rintro ⟨p,hp,e⟩
    have b := edge_bound List.nodup_range (compressed (p:=p) (Or.inr e) c)
    simpa [points,hp] using b

theorem single_member {i k : Nat} (x : Table) (hi : i < k) (ne : x i ≠ x (i+1)) :
    (i,i+1) ∈ singles x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [singles]
    by_cases e : i = k
    · subst k
      simp [ne]
    · have := ih (by omega)
      split <;> simp [this]

theorem single_legal (x : Table) {k : Nat} (hk : k ≤ m) : Legal m (singles x k) := by
  induction k with
  | zero => simp [Legal,singles]
  | succ k ih =>
    intro q h
    rw [singles] at h
    split at h
    · exact ih (by omega) _ h
    · rcases List.mem_cons.mp h with rfl | he
      · exact ⟨Nat.le_succ _,hk⟩
      · exact ih (by omega) _ he

theorem nondec {g : Table} (h : ∀ i, i < m → g i ≤ g (i+1)) {i j : Nat} (a : i ≤ j) (b : j ≤ m) :
    g i ≤ g j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]; exact Int.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e];exact Int.le_refl _
    · exact Int.le_trans (ih (by omega) (by omega)) (h _ b)

theorem single_cert (hx : Valid m x) : Certifies m x (singles x m) := by
  intro y hy tests i hi
  have h : ∀ j, j < m → y j - x j ≤ y (j+1) - x (j+1) := by
    intro j hj
    by_cases e : x j = x (j+1)
    · have := hy.mono _ hj
      omega
    · have h := tests _ (single_member x hj e)
      simp only [score] at h
      omega
  have a := nondec (g:=fun j => y j - x j) h (Nat.zero_le i) hi
  have b := nondec (g:=fun j => y j - x j) h hi (Nat.le_refl _)
  rw [hy.zero,hx.zero] at a
  rw [hy.total] at b
  omega

theorem no_gap_cert (hx : Valid m x) (full : ¬ Hole m x) :
    Certifies m x (singles x (m-1)) := by
  intro y hy h i hi
  by_cases e : i = m
  · subst i
    exact hy.total.symm
  have lo : Valid (m-1) x := ⟨hx.zero,fun j hj => hx.mono _ (by omega)⟩
  have ly : Valid (m-1) y := ⟨hy.zero,fun j hj => hy.mono _ (by omega)⟩
  have counts : ∀ j, j < m-1 → score x (j,j+1) = score y (j,j+1) :=
    fun j hj => h _ (single_member x hj (fun eq => full ⟨j,by omega,eq⟩))
  exact ranks_of_counts lo ly counts i (by omega)

theorem occupied_full (full : ¬ Hole m x) : occupied x m = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have ne : x k ≠ x (k+1) := fun e => full ⟨k,by omega,e⟩
    have h : ¬ Hole k x := by
      rintro ⟨j,hj,e⟩
      exact full ⟨j,by omega,e⟩
    simp [occ_step,ne,ih h]

def Minimum (m : Nat) (x : Table) (size : Nat) : Prop :=
  (∃ qs, Legal m qs ∧ Certifies m x qs ∧ qs.length = size) ∧
  ∀ qs, Certifies m x qs → size ≤ qs.length

theorem with_hole (hx : Valid m x) (h : Hole m x) : Minimum m x (occupied x m) :=
  ⟨⟨singles x m,single_legal x (Nat.le_refl _),single_cert hx,rfl⟩,
    fun _ cert => (enough_edges hx cert).2 h⟩

theorem without_hole (hx : Valid m x) (h : ¬ Hole m x) : Minimum m x (m-1) := by
  have h' : ¬ Hole (m-1) x := by
    rintro ⟨j,hj,e⟩
    exact h ⟨j,by omega,e⟩
  refine ⟨⟨singles x (m-1),single_legal x (by omega),no_gap_cert hx h,occupied_full h'⟩,?_⟩
  intro qs cert
  have b := (enough_edges hx cert).1
  rw [occupied_full h] at b
  omega

theorem occupied_le (hx : Valid m x) : (occupied x m : Int) ≤ x m := by
  induction m with
  | zero => rw [hx.zero]; exact Int.le_refl _
  | succ k ih =>
    have l := ih (valid_short hx)
    have h := hx.mono k (by omega)
    rw [occ_step]
    split <;> omega

theorem spare (hx : Valid m x) (h : x m < (m : Int)) : Hole m x := by
  apply Classical.byContradiction
  intro f
  have b := occupied_le hx
  rw [occupied_full f] at b
  omega

theorem prefix_budget (a : List Nat) (cap : a.length ≤ 32)
    (bound : ∀ v ∈ a, v < 18446744073709551616) :
    Minimum 18446744073709551616 (rank a) (occupied (rank a) 18446744073709551616) := by
  have hx := rank_valid 18446744073709551616 a
  have e := rank_total bound
  exact with_hole hx (spare hx (by omega))

def repeats (a : List Nat) : List Band := a.map fun i => (i,i+1)
theorem repeated_checks (a b : List Nat) :
    Honest (rank a) (rank b) (repeats a) ↔ Multiplicities a b := by
  constructor
  · intro h i hi
    have ht := h (i,i+1) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    rw [atomic,atomic] at ht
    omega
  · intro h q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    rw [atomic,atomic,h i hi]

theorem repeated_lower (a : List Nat) {i : Nat}
    (h : score x (i,i+1) ≠ score y (i,i+1)) : a.count i ≤ hits x y (repeats a) := by
  induction a with
  | nil => simp [hits,repeats]
  | cons b t ih =>
    change (b::t).count i ≤ hits x y ((b,b+1) :: repeats t)
    rw [hits,List.count_cons]
    by_cases e : b = i
    · subst b
      simp [h]
      omega
    · simp [e]
      split <;> omega

theorem repeated_ok {a : List Nat} (hb : ∀ i ∈ a, i < m) (k : Nat)
    (freq : ∀ i ∈ a, k < a.count i) :
    Resists m (rank a) (repeats a) k := by
  intro y hy miss
  have e : Honest (rank a) y (repeats a) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    apply Classical.byContradiction
    intro ne
    have := repeated_lower a ne
    have := freq i hi
    omega
  have length : a.length = (draw y m).length := by
    have l := draw_total hy.toValid
    rw [hy.total,rank_total hb] at l
    omega
  have truth : Multiplicities a (draw y m) := by
    apply (repeated_checks _ _).mp
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have h := e (i,i+1) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    rw [h,atomic,draw_count hy.toValid (hb _ hi)]
    rfl
  have sa := (permutation_iff hb length).mp (counted_perm length truth)
  exact fun i hi => (sa _ hi).trans (draw_ranks hy.toValid _ hi)

theorem hits_le_count {i : Nat} {a : List Nat}
    (h : ∀ j ∈ a, j ≠ i → score x (j,j+1) = score y (j,j+1)) :
    hits x y (repeats a) ≤ a.count i := by
  induction a with
  | nil => simp [repeats,hits]
  | cons b t ih =>
    have h' := ih (fun j hj => h j (by simp [hj]))
    change hits x y ((b,b+1)::repeats t) ≤ (b::t).count i
    rw [hits,List.count_cons]
    by_cases e : b = i
    · subst b
      simp
      split <;> omega
    · simp [h b (by simp) e,e,h']

theorem repeated_iff {a : List Nat} (hb : ∀ i ∈ a, i < m)
    {z : Nat} (hz : z < m) (empty : z ∉ a) (k : Nat) :
    Resists m (rank a) (repeats a) k ↔ ∀ i ∈ a, k < a.count i := by
  refine ⟨?_,repeated_ok hb k⟩
  intro h i hi
  apply Nat.lt_of_not_ge
  intro le
  let b := z :: a.erase i
  have hb' : ∀ j ∈ b, j < m := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | ht
    · exact hz
    · exact hb j (List.mem_of_mem_erase ht)
  have len : a.length = b.length := by
    have pos := List.length_pos_of_mem hi
    simp only [b,List.length_cons,List.length_erase_of_mem hi]
    omega
  have hy : Rival m (rank a) (rank b) :=
    ⟨rank_valid _ _,by rw [rank_total hb,rank_total hb',len]⟩
  have bd : hits (rank a) (rank b) (repeats a) ≤ a.count i := by
    apply hits_le_count
    intro j hj ne
    have d : z ≠ j := fun e => empty (e ▸ hj)
    unfold b
    rw [atomic,atomic,List.count_cons_of_ne d,List.count_erase_of_ne ne]
  have pe := counts_of_ranks hb len (h _ hy (Nat.le_trans bd le))
  exact empty (pe.mem_iff.mpr (by simp [b]))

/-- Identify boundaries zero and m. A pin is an endpoint of an occupied bin. -/
def rep (m i : Nat) := if i = m then 0 else i
def Pin (m : Nat) (x : Table) (v : Nat) : Prop :=
  ∃ i, i < m ∧ x i ≠ x (i+1) ∧ (v = rep m i ∨ v = rep m (i+1))

def Pins (m : Nat) (x : Table) (t : List Nat) : Prop :=
  t.Nodup ∧ ∀ v, v ∈ t ↔ Pin m x v
variable {t : List Nat}

theorem rep_lt {i : Nat} (hi : i ≤ m) (hm : 0 < m) : rep m i < m := by
  unfold rep
  split <;> omega

theorem pin_lt {v : Nat} (hv : Pin m x v) : v < m := by
  obtain ⟨i,hi,_,rfl|rfl⟩ := hv <;> apply rep_lt <;> omega

theorem pins_exist (m : Nat) (x : Table) : ∃ t, Pins m x t := by
  classical
  refine ⟨(List.range m).filter (fun v => decide (Pin m x v)),
    List.Nodup.sublist List.filter_sublist List.nodup_range,?_⟩
  intro v
  simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨pin_lt h,h⟩⟩

theorem varied (hp : Pins m x t) (hc : Cut m x f) :
    ∃ a ∈ t, ∃ b ∈ t, f a ≠ f b := by
  have w : ∀ i, f (rep m i) = f i := by
    intro i
    unfold rep
    split
    · subst i; exact hc.wrap
    · rfl
  apply Classical.byContradiction
  intro no
  have mono : ∀ i, i < m → f i ≤ f (i+1) := by
    intro i hi
    by_cases e : x i = x (i+1)
    · exact hc.rise i hi e
    · apply Int.le_of_eq
      apply Classical.byContradiction
      intro neq
      exact no ⟨_,(hp.2 _).mpr ⟨i,hi,e,Or.inl rfl⟩,_,(hp.2 _).mpr ⟨i,hi,e,Or.inr rfl⟩,
        by rw [w,w]; exact neq⟩
  obtain ⟨i,hi,j,hj,n⟩ := hc.split
  have a := nondec mono (Nat.zero_le i) hi
  have b := nondec mono hi (Nat.le_refl m)
  have c := nondec mono (Nat.zero_le j) hj
  have d := nondec mono hj (Nat.le_refl m)
  have := hc.wrap
  omega

def pulse (m v i : Nat) : Int := if rep m i = v then 1 else 0

theorem pulse_bit (m v i : Nat) : pulse m v i = 0 ∨ pulse m v i = 1 := by
  unfold pulse
  split <;> simp

theorem pulse_wrap (m v : Nat) : pulse m v 0 = pulse m v m := by
  simp [pulse,rep]

theorem pulse_diff (hp : Pins m x t) (ht : 2 ≤ t.length) {v : Nat} (hv : v ∈ t) :
    ∃ i, i ≤ m ∧ ∃ j, j ≤ m ∧ pulse m v i ≠ pulse m v j := by
  have hw : ∃ w ∈ t, w ≠ v := by
    cases t with
    | nil => simp at ht
    | cons a l =>
      cases l with
      | nil => simp at ht
      | cons b t =>
        by_cases e : a = v
        · subst v
          refine ⟨b,by simp,?_⟩
          intro eq
          exact (List.nodup_cons.mp hp.1).1 (by simp [eq])
        · exact ⟨a,by simp,e⟩
  obtain ⟨w,hw,ne⟩ := hw
  have a := pin_lt ((hp.2 _).mp hv)
  have b := pin_lt ((hp.2 _).mp hw)
  exact ⟨v,by omega,w,by omega,by simp [pulse,rep,Nat.ne_of_lt a,Nat.ne_of_lt b,ne]⟩

theorem pulse_cut (hp : Pins m x t) (ht : 2 ≤ t.length) {v : Nat} (hv : v ∈ t) :
    Cut m x (pulse m v) ∨ Cut m x (fun i => 1 - pulse m v i) := by
  have hd := pulse_diff hp ht hv
  obtain ⟨j,hj,ne,e|e⟩ := (hp.2 _).mp hv
  · left
    refine ⟨pulse_bit _ _,pulse_wrap _ _,?_,hd⟩
    intro i hi eq
    have d : i ≠ j := fun h => ne (h ▸ eq)
    have a : pulse m v i = 0 := by
      simp [pulse,e,rep,Nat.ne_of_lt hi,Nat.ne_of_lt hj,d]
    have := pulse_bit m v (i+1)
    omega
  · right
    refine ⟨fun i => ?_,by rw [pulse_wrap],?_,?_⟩
    · have := pulse_bit m v i
      omega
    · intro i hi eq
      have d : i ≠ j := fun h => ne (h ▸ eq)
      have a : pulse m v (i+1) = 0 := by
        unfold pulse
        rw [e]
        unfold rep
        split <;> split <;> split <;> omega
      have := pulse_bit m v i
      omega
    · obtain ⟨i,hi,l,hl,h⟩ := hd
      exact ⟨i,hi,l,hl,by omega⟩

theorem complement (f : Table) (qs : List Band) :
    crossings (fun i => 1 - f i) qs = crossings f qs := by
  induction qs with
  | nil => rfl
  | cons q t ih =>
    rw [crossings,crossings,ih]
    split <;> split <;> omega

def loadPins (m : Nat) (qs : List Band) : List Nat → Nat
  | [] => 0
  | v::t => crossings (pulse m v) qs + loadPins m qs t

theorem unique_count {v : Nat} (nd : t.Nodup) : t.count v ≤ 1 := by
  induction t with
  | nil => simp
  | cons a l ih =>
    obtain ⟨out,h⟩ := List.nodup_cons.mp nd
    by_cases eq : a = v
    · subst a
      simp [List.count_eq_zero.mpr out]
    · rw [List.count_cons_of_ne eq]
      exact ih h

theorem added_load (m : Nat) (qs : List Band) (q : Band) (t : List Nat) :
    loadPins m (q::qs) t ≤ loadPins m qs t + t.count (rep m q.1) + t.count (rep m q.2) := by
  induction t with
  | nil => simp [loadPins]
  | cons a l ih =>
    rw [loadPins,loadPins,crossings,List.count_cons,List.count_cons]
    simp only [beq_iff_eq]
    by_cases x : a = rep m q.1
    · simp only [x, ↓reduceIte]; split <;> omega
    · by_cases y : a = rep m q.2
      · simp only [y, ↓reduceIte]; split <;> omega
      · have e : pulse m a q.1 = pulse m a q.2 := by simp [pulse,Ne.symm x,Ne.symm y]
        simp only [e, ↓reduceIte]
        omega

theorem total_load (m : Nat) (qs : List Band) (nd : t.Nodup) :
    loadPins m qs t ≤ 2*qs.length := by
  induction qs with
  | nil =>
    have h : ∀ l, loadPins m [] l = 0 := by
      intro l
      induction l <;> simp_all [loadPins,crossings]
    simp [h]
  | cons q qs ih =>
    have a := unique_count (v:=rep m q.1) nd
    have b := unique_count (v:=rep m q.2) nd
    have c := added_load m qs q t
    rw [List.length_cons]
    omega

theorem erasure_bound (hx : Valid m x) (hp : Pins m x t) (ht : 2 ≤ t.length)
    {k : Nat} (ok : Resists m x qs k) : (k+1)*t.length ≤ 2*qs.length := by
  have h := (deletion_iff hx k).mp ok
  have requirement : ∀ v ∈ t, k < crossings (pulse m v) qs := by
    intro v hv
    rcases pulse_cut hp ht hv with hc|hc
    · exact h _ hc
    · have a := h _ hc
      rwa [complement] at a
  apply Nat.le_trans _ (total_load m qs hp.1)
  have lower : ∀ l : List Nat, (∀ v ∈ l, k < crossings (pulse m v) qs) →
      (k+1)*l.length ≤ loadPins m qs l := by
    intro l
    induction l with
    | nil => simp [loadPins]
    | cons a l ih =>
      intro h
      have b := h a (by simp)
      have c := ih fun v hv => h v (by simp [hv])
      rw [loadPins,List.length_cons,Nat.mul_succ]
      omega
  exact lower t requirement

def pair (i j : Nat) : Band := (min i j,max i j)
def line (a : Nat) : List Nat → Nat → List Band
  | [], b => [pair a b]
  | i :: l, b => pair a i :: line i l b

theorem pair_same (f : Table) (a b : Nat) :
    f (pair a b).1 = f (pair a b).2 ↔ f a = f b := by
  by_cases e : a ≤ b
  · simp [pair,Nat.min_eq_left e,Nat.max_eq_right e]
  · have h : b ≤ a := by omega
    simp [pair,Nat.min_eq_right h,Nat.max_eq_left h,eq_comm]

theorem cross_pair (f : Table) (a b : Nat) (q : List Band) :
    crossings f (pair a b :: q) =
      (if f a = f b then 0 else 1) + crossings f q := by
  simp only [crossings,pair_same]

theorem cross_append (f : Table) (q r : List Band) :
    crossings f (q ++ r) = crossings f q + crossings f r := by
  induction q with
  | nil => simp [crossings]
  | cons a q ih => simp [crossings,ih,Nat.add_assoc]

theorem legal_append {u v : List Band} (hu : Legal m u) (hv : Legal m v) :
    Legal m (u ++ v) := by
  intro q h
  rcases List.mem_append.mp h with h|h
  · exact hu _ h
  · exact hv _ h

theorem legal_pair {a b : Nat} {qs : List Band} (ha : a < m) (hb : b < m)
    (h : Legal m qs) : Legal m (pair a b :: qs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · simp only [pair]
    omega
  · exact h _ hq

theorem line_ok {a b : Nat} (ha : a < m) (hb : b < m)
    (ht : ∀ v ∈ t, v < m) : Legal m (line a t b) := by
  induction t generalizing a with
  | nil => exact legal_pair ha hb (by simp [Legal])
  | cons c t ih =>
    have hc := ht c (by simp)
    exact legal_pair ha hc (ih hc (fun i h => ht i (by simp [h])))

theorem line_len (a b : Nat) (t : List Nat) : (line a t b).length = t.length + 1 := by
  induction t generalizing a <;> simp_all [line]

theorem line_cross (f : Table) (a b : Nat) (t : List Nat) :
    (f a ≠ f b → 1 ≤ crossings f (line a t b)) ∧
    (f a = f b → crossings f (line a t b) < 2 → ∀ i ∈ t, f i = f a) := by
  induction t generalizing a with
  | nil => simp only [line,cross_pair,crossings]; split <;> simp_all
  | cons c t ih =>
    obtain ⟨d,e⟩ := ih c
    rw [line,cross_pair]
    by_cases h : f a = f c
    · simp [h]
      exact ⟨d,e⟩
    · have h' : (if f a = f c then 0 else 1) = 1 := by simp [h]
      rw [h']
      constructor
      · intro; omega
      · intro ab small
        have := d (fun eq => h (ab.trans eq.symm))
        omega

theorem line_repeat (f : Table) (a b : Nat) (t : List Nat) :
    crossings f (line a (t ++ [b]) b) = crossings f (line a t b) := by
  induction t generalizing a with
  | nil => simp [line,cross_pair]
  | cons i t ih => simp [line,cross_pair,ih]

theorem line_congr {a b c d : Nat} {l r : List Nat} (f : Table)
    (start : f a = f c) (stop : f b = f d) (e : l.map f = r.map f) :
    crossings f (line a l b) = crossings f (line c r d) := by
  induction l generalizing a c r with
  | nil =>
    cases r with
    | nil => simp [line,cross_pair,start,stop]
    | cons => simp at e
  | cons i l ih =>
    cases r with
    | nil => simp at e
    | cons j r =>
      obtain ⟨hi,he⟩ := List.cons.inj e
      rw [line,line,cross_pair,cross_pair,ih hi he,start,hi]

def ring (a b : Nat) (l r : List Nat) := line a l b ++ line b r a

theorem ring_cross {a b : Nat} {l r : List Nat}
    (hp : Pins m x ((a::l) ++ (b::r))) (hc : Cut m x f) :
    2 ≤ crossings f (ring a b l r) := by
  rw [ring,cross_append]
  by_cases h : f a = f b
  · apply Nat.le_of_not_gt
    intro sm
    have h1 := (line_cross f a b l).2 h (by omega)
    have h2 := (line_cross f b a r).2 h.symm (by omega)
    have same : ∀ v ∈ (a::l) ++ (b::r), f v = f a := by
      intro v hv
      simp only [List.mem_append,List.mem_cons] at hv
      rcases hv with (rfl|he)|(rfl|he)
      · rfl
      · exact h1 v he
      · exact h.symm
      · exact (h2 _ he).trans h.symm
    obtain ⟨i,hi,j,hj,ne⟩ := varied hp hc
    exact ne ((same _ hi).trans (same _ hj).symm)
  · have u := (line_cross f a b l).1 h
    have v := (line_cross f b a r).1 (Ne.symm h)
    omega

def matchEdges (l r : List Nat) := List.zipWith pair l r

theorem match_legal {l r : List Nat} (hl : ∀ i ∈ l, i < m) (hr : ∀ i ∈ r, i < m) :
    Legal m (matchEdges l r) := by
  induction l generalizing r with
  | nil => simp [Legal,matchEdges]
  | cons a l ih =>
    cases r with
    | nil => simp [Legal,matchEdges]
    | cons b r =>
      exact legal_pair (hl _ (by simp)) (hr _ (by simp))
        (ih (fun i h => hl i (by simp [h])) (fun i h => hr i (by simp [h])))

theorem match_zero {l r : List Nat} (len : l.length = r.length)
    (zero : crossings f (matchEdges l r) = 0) : l.map f = r.map f := by
  induction l generalizing r with
  | nil => rw [List.eq_nil_of_length_eq_zero (show r.length = 0 from len.symm)]
  | cons a l ih =>
    cases r with
    | nil => simp at len
    | cons b r =>
      change crossings f (pair a b :: matchEdges l r) = 0 at zero
      rw [cross_pair] at zero
      split at zero
      next he => simp [he,ih (by simpa using len) (by omega)]
      next => omega

def chords (a b : Nat) (l r : List Nat) : List Band :=
  matchEdges (a :: (if l.length = r.length then l else l ++ [b])) (b::r)

theorem chords_len {a b : Nat} {l r : List Nat}
    (bal : l.length = r.length ∨ l.length+1 = r.length) :
    (chords a b l r).length = r.length+1 := by
  unfold chords matchEdges
  rw [List.length_zipWith]
  split <;> simp only [List.length_cons,List.length_append] <;> simp <;> omega

theorem double_ring {a b : Nat} {l r : List Nat}
    (hp : Pins m x ((a::l) ++ (b::r))) (hc : Cut m x f)
    (bal : l.length = r.length ∨ l.length+1 = r.length)
    (h : crossings f (chords a b l r) = 0) : 4 ≤ crossings f (ring a b l r) := by
  have len : (a :: (if l.length = r.length then l else l ++ [b])).length = (b::r).length := by
    split <;> simp <;> omega
  obtain ⟨same,e⟩ := List.cons.inj (match_zero len h)
  have he : crossings f (line a l b) = crossings f (line b r a) := by
    split at e
    · exact line_congr f same same.symm e
    · rw [←line_repeat]
      exact line_congr f same same.symm e
  have g := ring_cross hp hc
  rw [ring,cross_append] at g ⊢
  have g2 : crossings f (line a l b) ≥ 2 := by
    apply Nat.le_of_not_gt
    intro sm
    have f1 := (line_cross f a b l).2 same sm
    have f2 := (line_cross f b a r).2 same.symm (by omega)
    have all : ∀ v ∈ (a::l) ++ (b::r), f v = f a := by
      intro v hv
      simp only [List.mem_append,List.mem_cons] at hv
      rcases hv with (rfl|hz)|(rfl|hz)
      · rfl
      · exact f1 v hz
      · exact same.symm
      · exact (f2 _ hz).trans same.symm
    obtain ⟨i,hi,j,hj,ne⟩ := varied hp hc
    exact ne ((all _ hi).trans (all _ hj).symm)
  omega

def copies (q : List Band) : Nat → List Band
  | 0 => []
  | d+1 => q ++ copies q d

theorem copies_len (qs : List Band) (d : Nat) :
    (copies qs d).length = d * qs.length := by
  induction d with
  | zero => simp [copies]
  | succ d ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_cost (f : Table) (qs : List Band) (d : Nat) :
    crossings f (copies qs d) = d * crossings f qs := by
  induction d with
  | zero => simp [copies,crossings]
  | succ d ih => rw [copies,cross_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_legal (h : Legal m qs) (d : Nat) : Legal m (copies qs d) := by
  induction d with
  | zero => simp [copies,Legal]
  | succ d ih => exact legal_append h ih

theorem pin_lists {a b : Nat} {l r : List Nat}
    (hp : Pins m x ((a::l) ++ (b::r))) :
    Legal m (ring a b l r) ∧ Legal m (chords a b l r) := by
  have node : ∀ v ∈ (a::l) ++ (b::r), v < m :=
    fun v h => pin_lt ((hp.2 v).mp h)
  have ha := node a (by simp)
  have hb := node b (by simp)
  have hl : ∀ v ∈ l, v < m := fun v h => node v (by simp [h])
  have hr : ∀ v ∈ r, v < m := fun v h => node v (by simp [h])
  refine ⟨legal_append (line_ok ha hb hl) (line_ok hb ha hr),?_⟩
  apply match_legal
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|hv
    · exact ha
    · split at hv
      · exact hl _ hv
      · rcases List.mem_append.mp hv with h|h
        · exact hl _ h
        · rw [List.mem_singleton.mp h]
          exact hb
  · intro v hv
    exact node v (List.mem_append.mpr (Or.inr hv))

def protection (a b : Nat) (l r : List Nat) (k : Nat) : List Band :=
  copies (ring a b l r) ((k+1)/2) ++
    if (k+1)%2 = 0 then [] else chords a b l r

theorem protect {a b : Nat} {l r : List Nat}
    (hp : Pins m x ((a::l) ++ (b::r))) (hx : Valid m x)
    (bal : l.length = r.length ∨ l.length+1 = r.length)
    {k : Nat} (hk : 1 ≤ k) :
    Legal m (protection a b l r k) ∧ Resists m x (protection a b l r k) k ∧
    2*(protection a b l r k).length ≤ (k+1)*((a::l) ++ (b::r)).length + 1 := by
  obtain ⟨hr,hc⟩ := pin_lists hp
  unfold protection
  refine ⟨legal_append (copies_legal hr _) ?_,(deletion_iff hx k).mpr ?_,?_⟩
  · split
    · simp [Legal]
    · exact hc
  · intro f cut
    have g := ring_cross hp cut
    rw [cross_append,copies_cost]
    have mul := Nat.mul_le_mul_left ((k+1)/2) g
    split
    · omega
    · by_cases e : crossings f (chords a b l r) = 0
      · have h4 := Nat.mul_le_mul_left ((k+1)/2) (double_ring hp cut bal e)
        omega
      · omega
  · have sz : (ring a b l r).length = ((a::l) ++ (b::r)).length := by
      simp only [ring,List.length_append,line_len,List.length_cons]
    rw [List.length_append,copies_len,sz,Nat.mul_add,←Nat.mul_assoc]
    split
    next h =>
      have d : 2*((k+1)/2) = k+1 := by omega
      rw [d,List.length_nil]
      omega
    next h =>
      have d : k+1 = 2*((k+1)/2)+1 := by omega
      have mul := congrArg (fun z => z*((a::l) ++ (b::r)).length) d
      rw [Nat.add_mul (2*((k+1)/2)) 1,Nat.one_mul] at mul
      rw [chords_len bal]
      simp only [List.length_append,List.length_cons] at mul ⊢
      omega

theorem balanced (t : List Nat) (ht : 2 ≤ t.length) :
    ∃ a b : Nat, ∃ l r : List Nat, t = (a::l) ++ (b::r) ∧
      (l.length = r.length ∨ l.length+1 = r.length) := by
  let h := t.length / 2
  have a : (t.take h).length = h := by rw [List.length_take]; unfold h; omega
  have b : (t.drop h).length = t.length-h := List.length_drop
  generalize e : t.take h = s at *
  generalize g : t.drop h = u at *
  have eq := List.take_append_drop h t
  rw [e,g] at eq
  unfold h at a b
  cases s with
  | nil => simp at a; omega
  | cons i l =>
    cases u with
    | nil => simp at b; omega
    | cons j r =>
      refine ⟨i,j,l,r,eq.symm,?_⟩
      rw [List.length_cons] at a b
      omega

theorem optimal (hx : Valid m x) (hp : Pins m x t) (ht : 2 ≤ t.length)
    {k : Nat} (hk : 1 ≤ k) :
    ∃ qs, Legal m qs ∧ Resists m x qs k ∧
      qs.length = ((k+1)*t.length+1)/2 ∧
      ∀ other, Resists m x other k → qs.length ≤ other.length := by
  obtain ⟨a,b,l,r,rfl,bal⟩ := balanced t ht
  obtain ⟨ok,h,bnd⟩ := protect hp hx bal hk
  have lo := erasure_bound hx hp ht h
  refine ⟨_,ok,h,by omega,?_⟩
  intro other test
  have := erasure_bound hx hp ht test
  omega

theorem trivial_resistance (hx : Valid m x) (hp : Pins m x t)
    (small : t.length ≤ 1) (k : Nat) : Resists m x [] k := by
  apply (deletion_iff hx k).mpr
  intro f cut
  obtain ⟨a,ha,b,hb,ne⟩ := varied hp cut
  cases t with
  | nil => simp at ha
  | cons i t =>
    have e : t = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_cons] at small
      omega
    subst t
    rw [List.mem_singleton.mp ha,List.mem_singleton.mp hb] at ne
    exact (ne rfl).elim

theorem neg_ctrl_reverse_arc :
    let x := rank [0,2]
    let y := rank [0,1]
    Step 3 x [(0,1)] 1 2 ∧ Step 3 x [(0,1)] 0 1 ∧ Step 3 x [(0,1)] 3 0 ∧
      Honest x y [(0,1)] ∧ ¬ Same 3 x y := by
  dsimp only
  refine ⟨Or.inr (Or.inr (Or.inl ⟨by decide,rfl,by decide⟩)),?_,?_,?_,?_⟩
  · simp [Step]
  · simp [Step]
  · intro q h
    rw [List.mem_singleton.mp h]
    decide
  · intro h
    have := h 2 (by decide)
    revert this
    decide

theorem neg_ctrl_redundant : ¬ Resists 3 (rank [0,0,0,2]) (repeats [0,0,0,2]) 1 := by
  rw [repeated_iff (z:=1) (by simp) (by decide) (by decide)]
  intro h
  have := h 2 (by simp)
  revert this
  decide

theorem neg_ctrl_erased : ¬ Resists 3 (rank [0,2]) [(0,1),(2,3)] 1 := by
  intro h
  have rival : Rival 3 (rank [0,2]) (rank [0,1]) := ⟨rank_valid _ _,by decide⟩
  have bad := h _ rival (by decide) 2 (by decide)
  revert bad
  decide

theorem neg_ctrl_touch : Honest (rank [0,1,2]) (rank [1,1,2]) [(0,2),(2,3)] ∧
    ¬Same 3 (rank [0,1,2]) (rank [1,1,2]) := by
  constructor
  · rw [honest_iff]
    decide
  · intro h
    have := h 1 (by decide)
    revert this
    decide

theorem neg_ctrl_late_bin :
    score (rank [0,2]) (2,3) ≠ score (rank [0,1]) (2,3) ∧
    hits (rank [0,2]) (rank [0,1]) [(0,1),(0,1),(0,1)] = 0 := by decide

theorem neg_ctrl_distinct :
    hits (rank [0,0,1]) (rank [0,1,1]) (repeats [0,0,1]) = 3 ∧
    hits (rank [0,0,1]) (rank [0,1,1]) [(0,1),(1,2)] = 2 := by decide

theorem neg_ctrl_size_only :
    (singles (rank [0,1,2]) 5).length = (singles (rank [0,2,4]) 5).length ∧
    (protection 0 2 [1] [3] 1).length ≠ (protection 0 2 [1] [3,4] 1).length := by decide

theorem pin5 (x : Table) (v : Nat) : Pin 5 x v ↔
    (x 0 ≠ x 1 ∧ (v = 0 ∨ v = 1)) ∨ (x 1 ≠ x 2 ∧ (v = 1 ∨ v = 2)) ∨
    (x 2 ≠ x 3 ∧ (v = 2 ∨ v = 3)) ∨ (x 3 ≠ x 4 ∧ (v = 3 ∨ v = 4)) ∨
    (x 4 ≠ x 5 ∧ (v = 4 ∨ v = 0)) := by
  constructor
  · rintro ⟨i,hi,ne,h⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [rep] at h ne <;> omega
  · rintro (h|h|h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨4,by decide,h⟩

theorem first_pins : Pins 5 (rank [0,1,2]) [0,1,2,3] := by
  refine ⟨by decide,?_⟩
  intro v
  rw [pin5]
  simp [rank]
  omega

theorem other_pins : Pins 5 (rank [0,2,4]) [0,1,2,3,4] := by
  refine ⟨by decide,?_⟩
  intro v
  rw [pin5]
  simp [rank]
  omega

theorem one_erasure :
    Resists 5 (rank [0,1,2]) (protection 0 2 [1] [3] 1) 1 ∧
    Resists 5 (rank [0,2,4]) (protection 0 2 [1] [3,4] 1) 1 ∧
    (∀ qs, Resists 5 (rank [0,1,2]) qs 1 → 4 ≤ qs.length) ∧
    (∀ qs, Resists 5 (rank [0,2,4]) qs 1 → 5 ≤ qs.length) := by
  refine ⟨(protect (l:=[1]) (r:=[3]) first_pins (rank_valid _ _) (by decide) (by decide)).2.1,
    (protect (l:=[1]) (r:=[3,4]) other_pins (rank_valid _ _) (by decide) (by decide)).2.1,?_,?_⟩
  · intro qs test
    have h := erasure_bound (rank_valid _ _) first_pins (by decide) test
    simp at h
    omega
  · intro qs test
    have h := erasure_bound (rank_valid _ _) other_pins (by decide) test
    simp at h
    omega

#print axioms adjacent_iff
#print axioms counted_perm
#print axioms checker
#print axioms unique
#print axioms panel_same
#print axioms neg_ctrl_four
#print axioms neg_ctrl_order
#print axioms neg_ctrl_count
#print axioms neg_ctrl_length
#print axioms neg_ctrl_suffix
#print axioms rank_zero
#print axioms atomic
#print axioms rank_valid
#print axioms rank_total
#print axioms ranks_of_counts
#print axioms counts_of_ranks
#print axioms permutation_iff
#print axioms step_rise
#print axioms walk_rise
#print axioms strong_suffices
#print axioms shifted_rival
#print axioms shifted_diff
#print axioms shifted_score
#print axioms marked
#print axioms clear
#print axioms bit_mark
#print axioms mark_le
#print axioms reached_cut
#print axioms reached_honest
#print axioms connected_iff
#print axioms honest_iff
#print axioms hits_shift
#print axioms cut_cost
#print axioms threshold
#print axioms deletion_iff
#print axioms robust_zero
#print axioms thin
#print axioms draw_bound
#print axioms draw_sorted
#print axioms valid_short
#print axioms draw_count
#print axioms draw_ranks
#print axioms draw_total
#print axioms table_witness
#print axioms score_same
#print axioms sorting_iff
#print axioms edge_bound
#print axioms potential_rise
#print axioms one_gap
#print axioms occ_step
#print axioms unit_rise
#print axioms visit_count
#print axioms compressed
#print axioms enough_edges
#print axioms single_member
#print axioms single_legal
#print axioms nondec
#print axioms single_cert
#print axioms no_gap_cert
#print axioms occupied_full
#print axioms with_hole
#print axioms without_hole
#print axioms occupied_le
#print axioms spare
#print axioms prefix_budget
#print axioms repeated_checks
#print axioms repeated_lower
#print axioms repeated_ok
#print axioms hits_le_count
#print axioms repeated_iff
#print axioms rep_lt
#print axioms pin_lt
#print axioms pins_exist
#print axioms varied
#print axioms pulse_bit
#print axioms pulse_wrap
#print axioms pulse_diff
#print axioms pulse_cut
#print axioms complement
#print axioms unique_count
#print axioms added_load
#print axioms total_load
#print axioms erasure_bound
#print axioms pair_same
#print axioms cross_pair
#print axioms cross_append
#print axioms legal_append
#print axioms legal_pair
#print axioms line_ok
#print axioms line_len
#print axioms line_cross
#print axioms line_repeat
#print axioms line_congr
#print axioms ring_cross
#print axioms match_legal
#print axioms match_zero
#print axioms chords_len
#print axioms double_ring
#print axioms copies_len
#print axioms copies_cost
#print axioms copies_legal
#print axioms pin_lists
#print axioms protect
#print axioms balanced
#print axioms optimal
#print axioms trivial_resistance
#print axioms neg_ctrl_reverse_arc
#print axioms neg_ctrl_redundant
#print axioms neg_ctrl_erased
#print axioms neg_ctrl_touch
#print axioms neg_ctrl_late_bin
#print axioms neg_ctrl_distinct
#print axioms neg_ctrl_size_only
#print axioms pin5
#print axioms first_pins
#print axioms other_pins
#print axioms one_erasure
end IntervalCounts
