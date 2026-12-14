import Std
/-! Rechecking a finite observation table. All masks and probes are below 128.
The low nibble is mask zero. Bit positions in each nibble report a changed
winner at 83, 99 and 451. See the full tape and exact codec in the archive.
No inference engine or floating point semantics enter these statements. -/
namespace Strand

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def obs (a : Nat) : Nat :=
  (0x55555755555555555555555555115555555556545555545455555454551154545555575511111010555555551111101055555654111000005555545411110000 >>> (4*a)) % 16

def cap (a : Nat) : Nat :=
  (0x7f7f7f7f7f7a7f787f7f7f7f7f727f707f7f7f7f7f6a7f687f7f65657f6261607f7f7f7f7f5a7f587f7f7f7f7f527f507f7f7f7f7f4a7f487f7f65657f4261407f7f7f7f7f7a7f7837373737373237307f7f7f7f7f6a7f6837372525372221207f7f7f7f7f5a7f5837373714131213107f7f7f7f7f4a7f483737250413020100 >>> (8*a)) % 256

def masks : List Nat := List.range 128
def probes : List Nat := [2,10,16,24,26,64,68]
def leaders : List Nat :=
  [0,1,2,16,18,19,20,32,34,48,50,4,33,37,55,101,64,66,72,74,80,82,88,
   96,97,98,104,106,112,114,120,127,90,122]

def ans (a u : Nat) : Nat := obs (a ||| u)
def sigAt (q : List Nat) (a : Nat) : List Nat :=
  obs a :: q.map (ans a)

def Same (a b : Nat) : Prop := ∀ u < 128, ans a u = ans b u
def Covers (q : List Nat) : Prop :=
  ∀ a < 128, ∀ b < 128, sigAt q a = sigAt q b → Same a b

theorem tabular : masks.all (fun a => decide (cap a ∈ leaders) &&
    decide (cap a < 128) && decide (a ||| cap a = cap a) &&
    decide (obs a = obs (cap a))) = true := by decide +kernel

theorem fixed : leaders.all (fun a => decide (a < 128) &&
    decide (a = cap a)) = true := by decide +kernel

theorem faithful : (leaders.map (sigAt probes)).Nodup := by decide +kernel

theorem coherence : masks.all (fun a => masks.all (fun u =>
    decide (ans a u = ans (cap a) u))) = true := by decide +kernel

theorem canonical {a : Nat} (ha : a < 128) :
    cap a ∈ leaders ∧ cap a < 128 ∧ a ||| cap a = cap a ∧ obs a = obs (cap a) := by
  have h := List.all_eq_true.mp tabular a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem leader {a : Nat} (ha : a ∈ leaders) : a < 128 ∧ a = cap a := by
  have h := List.all_eq_true.mp fixed a ha
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

theorem profile {a : Nat} (ha : a < 128) : Same a (cap a) := by
  intro u hu
  have h := List.all_eq_true.mp coherence a (List.mem_range.mpr ha)
  exact of_decide_eq_true (List.all_eq_true.mp h u (List.mem_range.mpr hu))

theorem observed {a b : Nat} (h : Same a b) : obs a = obs b := by
  simpa only [ans, Nat.or_zero] using h 0 (by decide)

theorem signatures {a b : Nat} (h : Same a b) : sigAt probes a = sigAt probes b := by
  have allP : ∀ u ∈ probes, u < 128 := by decide
  unfold sigAt
  have ht : probes.map (ans a) = probes.map (ans b) :=
    List.map_inj_left.mpr (fun u hu => h u (allP u hu))
  rw [observed h,ht]

theorem injective_on {α β : Type} {f : α → β} {l : List α} {a b : α}
    (nd : (l.map f).Nodup) (ha : a ∈ l) (hb : b ∈ l) (h : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with rfl|ha'
    · rcases List.mem_cons.mp hb with rfl|hb
      · rfl
      · exact (nd.1 (List.mem_map.mpr ⟨b,hb,h.symm⟩)).elim
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (nd.1 (List.mem_map.mpr ⟨a,ha',h⟩)).elim
    exact ih nd.2 ha' hb

theorem tag_iff {a b : Nat} (ha : a < 128) (hb : b < 128) :
    sigAt probes a = sigAt probes b ↔ cap a = cap b := by
  rw [signatures (profile ha), signatures (profile hb)]
  exact ⟨injective_on faithful (canonical ha).1 (canonical hb).1,
    congrArg (sigAt probes)⟩

theorem class_iff {a b : Nat} (ha : a < 128) (hb : b < 128) :
    Same a b ↔ cap a = cap b := by
  refine ⟨fun h => (tag_iff ha hb).mp (signatures h), ?_⟩
  intro h u hu
  rw [profile ha u hu,profile hb u hu,h]

theorem sufficient : Covers probes := by
  intro a ha b hb h
  exact (class_iff ha hb).mpr ((tag_iff ha hb).mp h)

theorem stable {a b v : Nat} (h : Same a b) (hv : v < 128) :
    Same (a ||| v) (b ||| v) := by
  intro u hu
  have hsub := Nat.or_lt_two_pow (n:=7) hv hu
  simpa only [ans,Nat.or_assoc] using h (v ||| u) hsub

theorem coarsest (R : Nat → Nat → Prop)
    (outputs : ∀ a b, R a b → obs a = obs b)
    (step : ∀ a b u, u < 128 → R a b → R (a ||| u) (b ||| u))
    {a b : Nat} (h : R a b) : Same a b :=
  fun u hu => outputs _ _ (step a b u hu h)

theorem greatest {a b : Nat} (ha : a < 128) (hb : b < 128) (h : Same a b) :
    b ||| cap a = cap a := by
  rw [(class_iff ha hb).mp h]
  exact (canonical hb).2.2.1

theorem cap_closure {a b : Nat} (ha : a < 128) (hb : b < 128)
    (h : a ||| b = b) : cap (cap a) = cap a ∧ cap a ||| cap b = cap b := by
  have h1 := (canonical ha).2.1
  have h2 : Same b (cap a ||| b) := by
    have hs := stable (profile ha) hb
    rwa [h] at hs
  have ht := greatest hb (Nat.or_lt_two_pow (n:=7) h1 hb) h2
  rw [Nat.or_assoc,(canonical hb).2.2.1] at ht
  exact ⟨(leader (canonical ha).1).2.symm,ht⟩

/- Fractional packing, scaled by two. It covers arbitrary lists, even with
   repeats. The initial observation is free and all eight parents tie there. -/
def loss (a b u : Nat) : Nat := if ans a u = ans b u then 0 else 1
def timesHit (a b : Nat) (q : List Nat) : Nat := (q.map (loss a b)).sum
def charge (q : List Nat) : Nat :=
  2 * (timesHit 3 1 q + timesHit 5 4 q + timesHit 33 5 q +
       timesHit 80 24 q + timesHit 96 65 q) +
       timesHit 18 2 q + timesHit 48 34 q + timesHit 50 48 q

theorem capacity : masks.all (fun u => decide (charge [u] ≤ 2)) = true := by
  decide +kernel

theorem linear (u : Nat) (q : List Nat) :
    charge (u::q) = charge [u] + charge q := by
  simp only [charge,timesHit,List.map_cons,List.map_nil,List.sum_cons,
             List.sum_nil,Nat.add_zero]
  omega

theorem budget (q : List Nat) (valid : ∀ u ∈ q, u < 128) :
    charge q ≤ 2 * q.length := by
  induction q with
  | nil => decide
  | cons u q ih =>
    have h := valid u List.mem_cons_self
    have h1 := of_decide_eq_true (List.all_eq_true.mp capacity u (List.mem_range.mpr h))
    have h2 := ih (fun v hv => valid v (List.mem_cons_of_mem _ hv))
    rw [linear, List.length_cons]
    omega

theorem missed {a b : Nat} (q : List Nat) (h : timesHit a b q = 0) :
    q.map (ans a) = q.map (ans b) := by
  induction q with
  | nil => rfl
  | cons u q ih =>
    have hs : loss a b u + timesHit a b q = 0 := h
    obtain ⟨h1,h2⟩ := Nat.add_eq_zero_iff.mp hs
    have he : ans a u = ans b u := by
      apply Classical.byContradiction
      intro he
      simp only [loss, ite_eq_right he, Nat.one_ne_zero] at h1
    rw [List.map_cons,List.map_cons,he,ih h2]

theorem must_hit {q : List Nat} (h : Covers q) (a b : Nat)
    (p : a < 128 ∧ b < 128 ∧ obs a = obs b ∧ cap a ≠ cap b) :
    1 ≤ timesHit a b q := by
  obtain ⟨ha,hb,tie,sep⟩ := p
  apply Classical.byContradiction
  intro small
  have hm := missed q (a:=a) (b:=b) (by omega)
  apply sep
  apply (class_iff ha hb).mp
  apply h a ha b hb
  unfold sigAt
  rw [tie,hm]

theorem demand (q : List Nat) (h : Covers q) : 13 ≤ charge q := by
  have h1 := must_hit h 3 1 (by decide)
  have h2 := must_hit h 5 4 (by decide)
  have h3 := must_hit h 33 5 (by decide)
  have h4 := must_hit h 80 24 (by decide)
  have h5 := must_hit h 96 65 (by decide)
  have h6 := must_hit h 18 2 (by decide)
  have h7 := must_hit h 48 34 (by decide)
  have h8 := must_hit h 50 48 (by decide)
  unfold charge
  omega

theorem optimum : (∃ q, (∀ u ∈ q, u < 128) ∧ Covers q ∧ q.length = 7) ∧
    (∀ q, (∀ u ∈ q, u < 128) → Covers q → 7 ≤ q.length) := by
  refine ⟨⟨probes,by decide,sufficient,rfl⟩,?_⟩
  intro q valid h
  have h1 := demand q h
  have h2 := budget q valid
  omega

/- Exact fixed-alphabet coding. The receiver may know side a. If two such
   inputs have identical tags, the decoder must be able to give one profile. -/
def Code (side : Nat → Nat) (k : Nat) (tag : Nat → Nat) : Prop :=
  (∀ a < 128, tag a < k) ∧
  ∀ a < 128, ∀ b < 128, side a = side b → tag a = tag b → Same a b

def bucket (side : Nat → Nat) (s : Nat) : List Nat :=
  leaders.filter (fun x => decide (side x = s))
def index (side : Nat → Nat) (a : Nat) : Nat :=
  (bucket side (side a)).idxOf (cap a)
def blank (_ : Nat) : Nat := 0

theorem bucketCode (side : Nat → Nat) (k : Nat)
    (compat : ∀ a < 128, side (cap a) = side a)
    (sizes : ∀ a < 128, (bucket side (side a)).length ≤ k) :
    Code side k (index side) := by
  have good : ∀ a < 128, index side a < (bucket side (side a)).length := by
    intro a ha
    apply List.idxOf_lt_length_iff.mpr
    exact List.mem_filter.mpr ⟨(canonical ha).1,decide_eq_true (compat a ha)⟩
  refine ⟨fun a ha => Nat.lt_of_lt_of_le (good a ha) (sizes a ha),?_⟩
  intro a ha b hb eqs eqt
  have first : (bucket side (side a))[index side a]'(good a ha) = cap a :=
    List.getElem_idxOf (good a ha)
  have last : (bucket side (side b))[index side b]'(good b hb) = cap b :=
    List.getElem_idxOf (good b hb)
  apply (class_iff ha hb).mpr
  exact first.symm.trans ((getElem_congr (congrArg (bucket side) eqs) eqt (good a ha)).trans last)

theorem countAt {side : Nat → Nat} {k : Nat} {tag : Nat → Nat} {s : Nat}
    (size : ∀ a < 128, tag a < k)
    (sepTags : ∀ a < 128, ∀ b < 128, side a = s → side b = s → tag a = tag b → Same a b) :
    (bucket side s).length ≤ k := by
  have sep : (bucket side s).Pairwise (fun a b => a ≠ b) := by
    have hn : leaders.Nodup := by decide +kernel
    exact List.Pairwise.filter _ (List.nodup_iff_pairwise_ne.mp hn)
  have nd : ((bucket side s).map tag).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    refine sep.imp_of_mem ?_
    intro a b ha hb hn he
    obtain ⟨ha1,ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1,hb2⟩ := List.mem_filter.mp hb
    obtain ⟨ra,fa⟩ := leader ha1
    obtain ⟨rb,fb⟩ := leader hb1
    have same := sepTags a ra b rb (of_decide_eq_true ha2) (of_decide_eq_true hb2) he
    exact hn (fa.trans (((class_iff ra rb).mp same).trans fb.symm))
  have hsub : (bucket side s).map tag ⊆ List.range k := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (size a (leader (List.mem_filter.mp ha).1).1)
  simpa only [List.length_map, List.length_range] using nd.length_le_of_subset hsub

theorem counting {side : Nat → Nat} {k : Nat} {tag : Nat → Nat}
    (h : Code side k tag) (s : Nat) : (bucket side s).length ≤ k :=
  countAt h.1 (fun a ha b hb ea eb => h.2 a ha b hb (ea.trans eb.symm))

theorem conditionalCode : Code obs 11 (index obs) := by
  apply bucketCode
  · exact fun a ha => (observed (profile ha)).symm
  · have t : masks.all (fun a => decide ((bucket obs (obs a)).length ≤ 11)) = true := by
      decide +kernel
    exact fun a ha => of_decide_eq_true (List.all_eq_true.mp t a (List.mem_range.mpr ha))

theorem totalCode : Code blank 34 (index blank) := by
  apply bucketCode
  · exact fun _ _ => rfl
  · intro a _
    change (bucket blank 0).length ≤ 34
    decide +kernel

theorem exactSizes :
    (∀ k tag, Code blank k tag → 34 ≤ k) ∧
    (∀ k tag, Code obs k tag → 11 ≤ k) := by
  constructor
  · intro k tag h
    exact counting h 0
  · intro k tag h
    exact counting h 0

theorem exactBits : 2^3 < 11 ∧ 11 ≤ 2^4 ∧ 2^5 < 34 ∧ 34 ≤ 2^6 := by decide

theorem fibers :
    masks.all (fun a => decide (obs a ∈ [0,1,4,5,6,7])) = true ∧
    ([0,1,4,5,6,7].map fun s => (bucket obs s).length) = [11,5,7,9,1,1] :=
  by decide +kernel

/- A policy receives the response history, most recent answer first, with
   the free current observation last. Queries always reset to the same a.
   Zero pads a branch after it has found its class. -/
abbrev Policy := List Nat → Nat
def query (p : Policy) (h : List Nat) : Nat := p h % 128
def history (p : Policy) (a : Nat) : Nat → List Nat
  | 0 => [obs a]
  | n+1 => let h := history p a n
           ans a (query p h) :: h

def Finds (p : Policy) (n : Nat) : Prop :=
  ∀ a < 128, ∀ b < 128, history p a n = history p b n → Same a b

def plan : Policy
  | [0] => 26
  | [5,0] => 1
  | [0,5,0] => 68
  | [6,0] => 10
  | [4,6,0] => 20
  | [6,6,0] => 4
  | [7,0] => 10
  | [5,7,0] => 24
  | [7,7,0] => 8
  | [1] => 64
  | [1,1] => 16
  | [5,1] => 68
  | [4] => 10
  | [4,4] => 18
  | [4,4,4] => 4
  | [6,4,4] => 16
  | [6,4] => 2
  | [4,6,4] => 8
  | [5] => 4
  | [1,5] => 26
  | [5,5] => 10
  | [5,5,5] => 18
  | [5,5,5,5] => 24
  | [7,5,5,5] => 16
  | [7,5,5] => 2
  | [5,7,5,5] => 8
  | _ => 0

theorem trace_eq {a b : Nat} (h : Same a b) (p : Policy) (n : Nat) :
    history p a n = history p b n := by
  induction n with
  | zero => simp only [history, observed h]
  | succ n ih =>
    simp only [history, ih]
    rw [h (query p (history p b n)) (Nat.mod_lt _ (by decide : 0 < 128))]

theorem adaptiveUpper : Finds plan 4 := by
  have nd : (leaders.map (fun a => history plan a 4)).Nodup := by decide +kernel
  intro a ha b hb h
  apply (class_iff ha hb).mpr
  rw [trace_eq (profile ha) plan 4,trace_eq (profile hb) plan 4] at h
  exact injective_on nd (canonical ha).1 (canonical hb).1 h

/- All possible replies on the nine representatives with observation 5
   belong to {5,g(u)}. Thus one bit per probe records the whole history. -/
def alt (u : Nat) : Nat := if u &&& 4 = 0 then 7 else 1

theorem binary : masks.all (fun a => masks.all (fun u =>
    decide (obs a = 5 → ans a u = 5 ∨ ans a u = alt u))) = true := by
  decide +kernel

def bit (x : Nat) : Nat := if x = 5 then 0 else 1

theorem recover {a b u : Nat} (ha : a < 128) (hb : b < 128)
    (oa : obs a = 5) (ob : obs b = 5) (hu : u < 128)
    (h : bit (ans a u) = bit (ans b u)) : ans a u = ans b u := by
  have aux : ∀ x < 128, obs x = 5 → ans x u = 5 ∨ ans x u = alt u := by
    intro x hx
    have t := List.all_eq_true.mp binary x (List.mem_range.mpr hx)
    exact of_decide_eq_true (List.all_eq_true.mp t u (List.mem_range.mpr hu))
  unfold bit at h
  have p := aux a ha oa
  have q := aux b hb ob
  split at h <;> split at h <;> omega

def transcript (p : Policy) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * transcript p a n + bit (ans a (query p (history p a n)))

theorem bounded (p : Policy) (a n : Nat) : transcript p a n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    rw [transcript, Nat.pow_succ]
    unfold bit
    split <;> omega

theorem decode (p : Policy) (n a b : Nat) (ha : a < 128) (hb : b < 128)
    (oa : obs a = 5) (ob : obs b = 5)
    (he : transcript p a n = transcript p b n) :
    history p a n = history p b n := by
  induction n with
  | zero => simp only [history,oa,ob]
  | succ n ih =>
    rw [transcript,transcript] at he
    have less (x : Nat) : bit x < 2 := by unfold bit; split <;> decide
    have r := less (ans a (query p (history p a n)))
    have s := less (ans b (query p (history p b n)))
    have old := ih (by omega)
    simp only [history,old]
    rw [old] at he r
    exact congrArg (fun x => x :: history p b n)
      (recover ha hb oa ob (Nat.mod_lt _ (by decide : 0 < 128)) (by omega))

theorem adaptiveLower (p : Policy) (n : Nat) (good : Finds p n) : 4 ≤ n := by
  have cap9 : 9 ≤ 2^n := by
    apply countAt (side:=obs) (tag:=fun a => transcript p a n) (s:=5)
    · exact fun a _ => bounded p a n
    · intro a ha b hb oa ob he
      exact good a ha b hb (decode p n a b ha hb oa ob he)
  apply Classical.byContradiction
  intro h
  have small : n ≤ 3 := by omega
  have hh := Nat.pow_le_pow_right (n:=2) (by decide) small
  omega

/- Exact, scaled integer arithmetic on displayed contrasts. The printed
   components and the measured net change were rounded separately. -/
theorem margin_shift (f a b : Int) : (f + a) + b = f + (a + b) := by omega

theorem brackets (m n d : Int) (h : m ≤ 0) (j : 0 < m + d)
    (k : n + d < 0) : 0 ≤ -m ∧ -m < d ∧ d < -n := by omega

theorem measuredSign :
    (-173195 : Int) < 0 ∧ (-1028835 : Int) < 0 ∧
    (17699 : Int) > 0 ∧ (-837940 : Int) < 0 ∧
    (6686488 : Int) > 0 ∧ (503299 : Int) > 0 ∧
    (5960954 : Int) > 0 ∧ (-222235 : Int) < 0 := by decide

theorem neg_ctrl_present_only : obs 4 = obs 68 ∧ ¬ Same 4 68 := by
  refine ⟨by decide,fun h => ?_⟩
  exact (by decide : ans 4 16 ≠ ans 68 16) (h 16 (by decide))

theorem neg_ctrl_three_bits : ¬ ∃ tag, Code obs (2^3) tag := by
  rintro ⟨t,h⟩
  exact (by decide : ¬ 11 ≤ 2^3) (exactSizes.2 _ t h)

theorem neg_ctrl_six_probes : ¬ ∃ q, (∀ u ∈ q, u < 128) ∧ Covers q ∧ q.length ≤ 6 := by
  rintro ⟨q,hv,hc,hn⟩
  have h := optimum.2 q hv hc
  omega

theorem neg_ctrl_shallow : ¬ ∃ p, Finds p 3 := by
  rintro ⟨p,h⟩
  exact (by decide : ¬ 4 ≤ 3) (adaptiveLower p 3 h)

def weight (u : Nat) : Nat := ((List.range 7).filter (fun i => u.testBit i)).length

theorem neg_ctrl_pairs :
    masks.all (fun u => decide (weight u ≤ 2 → ans 96 u = ans 65 u)) = true ∧
    weight 26 = 3 ∧ ans 96 26 ≠ ans 65 26 ∧
    probes.all (fun u => decide (weight u ≤ 3)) = true := by decide +kernel

theorem neg_ctrl_correctness :
    masks.all (fun u => decide ((ans 96 u &&& 5) = (ans 65 u &&& 5))) = true ∧
    ans 96 26 = 7 ∧ ans 65 26 = 5 := by decide +kernel

/- The only variable correctness bits on the tape are 83 and 451. At 99,
   both rival tokens are wrong. A one in bad means a missed prediction. -/
def bad (f : Nat → Nat) (a : Nat) : Nat := f a &&& 5
def retains (f : Nat → Nat) (a b : Nat) : Prop := bad f a &&& bad f b = bad f b
def safe (f : Nat → Nat) (a b : Nat) : Prop :=
  ∀ u < 128, retains f (a ||| u) (b ||| u)
def better (f : Nat → Nat) (a b : Nat) : Bool :=
  decide (bad f a &&& bad f b = bad f b) && decide (bad f a ≠ bad f b)
def stableTest (f : Nat → Nat) (a b : Nat) : Bool :=
  masks.all (fun u => decide
    (bad f (a ||| u) &&& bad f (b ||| u) = bad f (b ||| u)))
def extensions : List (Nat × Nat) := masks.flatMap (fun a =>
  (masks.filter (fun b => decide (a ||| b = b) && decide (a ≠ b))).map (Prod.mk a))
def gains (f : Nat → Nat) := extensions.filter (fun e => better f e.1 e.2)
def fragile (f : Nat → Nat) := (gains f).filter (fun e => !stableTest f e.1 e.2)

theorem stableTest_iff {f a b} : stableTest f a b = true ↔ safe f a b := by
  simp only [stableTest, safe, retains, List.all_eq_true, masks,
    List.mem_range, decide_eq_true_eq]

theorem safeStable {f a b u} (h : safe f a b) (hu : u < 128) :
    safe f (a ||| u) (b ||| u) := by
  intro v hv
  simpa only [Nat.or_assoc] using h (u ||| v) (Nat.or_lt_two_pow (n:=7) hu hv)

theorem safeMaximal (f : Nat → Nat) (R : Nat → Nat → Prop)
    (rs : ∀ a b, R a b → retains f a b)
    (st : ∀ a b u, u < 128 → R a b → R (a ||| u) (b ||| u))
    {a b} (h : R a b) : safe f a b := fun u hu => rs _ _ (st a b u hu h)

theorem properCount : extensions.length = 2059 := by decide +kernel

theorem sixGains :
    gains obs = [(4,20),(65,69),(65,101),(96,100),(96,101),(97,101)] := by
  decide +kernel

theorem oneFragile : fragile obs = [(4,20)] := by
  unfold fragile
  rw [sixGains]
  decide +kernel

theorem neg_ctrl_parent_only : retains obs 4 20 ∧ ¬ safe obs 4 20 := by
  refine ⟨by unfold retains; decide, fun h => ?_⟩
  exact (by unfold retains; decide : ¬ retains obs (4 ||| 64) (20 ||| 64))
    (h 64 (by decide))

/- Least repair of one inclusion. A fact is a correct prediction at a
   particular mask and site. These statements do not assume a network. -/
abbrev Relation := Nat → Nat → Prop
def Extends (P Q : Relation) : Prop := ∀ x t, P x t → Q x t
def Rule (P : Relation) (a b : Nat) : Prop :=
  ∀ u < 128, ∀ t, P (a ||| u) t → P (b ||| u) t
def complete (P : Relation) (a b x t : Nat) : Prop :=
  P x t ∨ ∃ u < 128, x = b ||| u ∧ P (a ||| u) t

theorem leastRepair (P : Relation) (a b : Nat) (sub : a ||| b = b) :
    Extends P (complete P a b) ∧ Rule (complete P a b) a b ∧
    ∀ Q, Extends P Q → Rule Q a b → Extends (complete P a b) Q := by
  refine ⟨fun _ _ h => Or.inl h,?_,?_⟩
  · intro u hu t h
    rcases h with hp | ⟨v,hv,e,hp⟩
    · exact Or.inr ⟨u,hu,rfl,hp⟩
    · have eq : b ||| u = b ||| v := by
        calc
          b ||| u = b ||| (a ||| u) := by
            rw [← Nat.or_assoc, Nat.or_comm b a, sub]
          _ = b ||| (b ||| v) := by rw [e]
          _ = b ||| v := by rw [← Nat.or_assoc,Nat.or_self]
      exact Or.inr ⟨v,hv,eq,hp⟩
  · intro Q ext rule x t hx
    rcases hx with hp | ⟨u,hu,rfl,hp⟩
    · exact ext _ _ hp
    · exact rule u hu t (ext _ _ hp)

def half (a : Nat) : Nat :=
  (0x55555755555555555555555555115555555556545511545455555454551154545555575511111010555555551111101055555654111000005555545411110000 >>> (4*a)) % 16
def quarter (a : Nat) : Nat :=
  (0x55555755551555555555555555115555555556545511545455555454551154545555575511111010555555551111101055555654111000005555545411110000 >>> (4*a)) % 16
def eighth (a : Nat) : Nat :=
  (0x55555755551155555555555555115555555556545511545455555454551154545555575511111010555555551111101055555654111000005555545411110000 >>> (4*a)) % 16

def forced : List Nat := [84,85,116,117]
def changed (g : Nat → Nat) := masks.filter (fun a => decide (obs a ≠ g a))
def extendsTable (g : Nat → Nat) := ∀ a < 128, bad obs a &&& bad g a = bad g a

theorem measuredEdits :
    changed half = [84,85] ∧ changed quarter = [84,85,117] ∧ changed eighth = forced ∧
    forced.all (fun a => decide (obs a = 5 ∧ eighth a = 1)) = true ∧
    masks.all (fun a => decide (bad obs a &&& bad eighth a = bad eighth a)) = true := by
  decide +kernel

theorem scaleTest : stableTest obs 4 20 = false ∧ stableTest half 4 20 = false ∧
    stableTest quarter 4 20 = false ∧ stableTest eighth 4 20 = true ∧
    better eighth 4 20 = true := by decide +kernel

theorem repaired : extendsTable eighth ∧ safe eighth 4 20 := by
  refine ⟨?_,stableTest_iff.mp scaleTest.2.2.2.1⟩
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp measuredEdits.2.2.2.2 a (List.mem_range.mpr ha))

theorem forcedAt (g : Nat → Nat) (ext : extendsTable g) (r : safe g 4 20)
    (u : Nat) (h : u < 128 ∧ bad obs (4 ||| u) = 1 ∧ bad obs (20 ||| u) = 5) :
    obs (20 ||| u) ≠ g (20 ||| u) := by
  intro unchanged
  have x := ext (4 ||| u) (Nat.or_lt_two_pow (n:=7) (by decide) h.1)
  have y := r u h.1
  have z : bad g (20 ||| u) = 5 := by
    rw [← h.2.2]
    exact congrArg (fun v : Nat => v &&& 5) unchanged.symm
  unfold retains at y
  rw [h.2.1] at x
  rw [z] at y
  have e : 1 &&& 5 = (5 : Nat) := by
    calc
      1 &&& 5 = 1 &&& (bad g (4 ||| u) &&& 5) := by rw [y]
      _ = 5 := by rw [← Nat.and_assoc,x,y]
  exact (by decide : ¬ ((1 : Nat) &&& 5 = 5)) e

theorem necessary (g : Nat → Nat) (ext : extendsTable g) (r : safe g 4 20) :
    forced ⊆ changed g := by
  have a : obs 84 ≠ g 84 := forcedAt g ext r 64 (by decide +kernel)
  have b : obs 85 ≠ g 85 := forcedAt g ext r 65 (by decide +kernel)
  have c : obs 116 ≠ g 116 := forcedAt g ext r 96 (by decide +kernel)
  have d : obs 117 ≠ g 117 := forcedAt g ext r 97 (by decide +kernel)
  intro x hx
  simp only [forced,List.mem_cons,List.not_mem_nil,or_false] at hx
  apply List.mem_filter.mpr
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨by decide,decide_eq_true a⟩
  · exact ⟨by decide,decide_eq_true b⟩
  · exact ⟨by decide,decide_eq_true c⟩
  · exact ⟨by decide,decide_eq_true d⟩

theorem minimumSupport :
    extendsTable eighth ∧ safe eighth 4 20 ∧ (changed eighth).length = 4 ∧
    ∀ g, extendsTable g → safe g 4 20 → 4 ≤ (changed g).length := by
  refine ⟨repaired.1,repaired.2,by decide +kernel,?_⟩
  intro g e r
  have nd : forced.Nodup := by decide
  exact nd.length_le_of_subset (necessary g e r)

theorem afterGains :
    gains eighth = [(4,20),(65,69),(65,85),(65,101),(65,117),(81,85),(81,117),
      (96,100),(96,101),(96,116),(96,117),(97,101),(97,117),(112,116),(112,117),
      (113,117)] := by decide +kernel

theorem everyGainStable : (gains eighth).length = 16 ∧ fragile eighth = [] := by
  unfold fragile
  rw [afterGains]
  decide +kernel

theorem lostRule : safe obs 84 86 ∧ ¬ retains eighth 84 86 := by
  refine ⟨stableTest_iff.mp (by decide +kernel),?_⟩
  unfold retains
  decide +kernel

theorem noSingleLoss :
    masks.all (fun x => decide (bad eighth x &&& bad eighth (x ||| 16) =
      bad eighth (x ||| 16))) = true := by decide +kernel

theorem gainedRule (a : Nat) (ha : a < 128) : safe eighth a (a ||| 16) := by
  intro u hu
  have hv := Nat.or_lt_two_pow (n:=7) ha hu
  have h := of_decide_eq_true (List.all_eq_true.mp noSingleLoss
    (a ||| u) (List.mem_range.mpr hv))
  rw [Nat.or_assoc,Nat.or_comm 16 u,← Nat.or_assoc]
  exact h

theorem neg_ctrl_equal_partition :
    Same 84 86 ∧ eighth 84 ≠ eighth 86 ∧ ¬ Same 68 84 ∧
    masks.all (fun u => decide (eighth (68 ||| u) = eighth (84 ||| u))) = true := by
  refine ⟨(class_iff (by decide) (by decide)).mpr (by decide +kernel),
          by decide +kernel,fun h => ?_,by decide +kernel⟩
  exact (by decide : obs 68 ≠ obs 84) (observed h)

/- Numerator of the predicted improvement minus the old deficit.
   h and d are integral bounds in billionths. No claim about an unbounded
   rounding error or a rival outside the tracked contrast is needed. -/
def num (q h d : Int) : Int := (q-1)*h - q*d

theorem dyadicBoundary (h d : Int) (hh : 845910 ≤ h ∧ h ≤ 845912)
    (hd : 719693 ≤ d ∧ d ≤ 719695) :
    num 1 h d < 0 ∧ num 2 h d < 0 ∧ num 4 h d < 0 ∧
    163810 ≤ num 8 h d ∧ num 8 h d ≤ 163840 := by
  unfold num
  omega

theorem dyadicSufficient (h d : Int) (hh : 845910 ≤ h)
    (hd : d ≤ 719695) : 0 < num 8 h d := by
  unfold num
  omega

/- Preserve the entire old family of stable inclusion rules as well as
   every old success. Only the table model is asserted to realize this. -/
def above84 := masks.filter fun a => (84 ||| a) == a
def fill (a : Nat) := if (84 ||| a) = a then 1 else obs a
def protects (g : Nat → Nat) : Prop :=
  ∀ a < 128, ∀ b < 128, a ||| b = b → safe obs a b → safe g a b

theorem conjunction {x y z : Nat} (a : x &&& y = y) (b : y &&& z = z) :
    x &&& z = z := by
  calc
    x &&& z = x &&& (y &&& z) := by rw [b]
    _ = z := by rw [← Nat.and_assoc, a, b]

theorem flat {a : Nat} (ha : a < 128) (h : 84 ||| a = a) :
    bad obs a = 5 ∧ safe obs 84 a := by
  have table : masks.all (fun m => decide (84 ||| m = m →
      bad obs m = 5 ∧ stableTest obs 84 m = true)) = true := by decide +kernel
  have row := of_decide_eq_true (List.all_eq_true.mp table a (List.mem_range.mpr ha)) h
  exact ⟨row.1,stableTest_iff.mp row.2⟩

theorem solidFill : extendsTable fill ∧ safe fill 4 20 := by
  constructor
  · intro x hx
    have table : masks.all (fun m => decide (bad obs m &&& bad fill m = bad fill m)) =
        true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp table x (List.mem_range.mpr hx))
  · exact stableTest_iff.mp (by decide +kernel)

theorem protectsAll : protects fill := by
  intro a ha b hb sub old u hu
  have inc : 84 ||| (a ||| u) = (a ||| u) → 84 ||| (b ||| u) = (b ||| u) := by
    intro yes
    have sub' : (a ||| u) ||| b = b ||| u := by
      rw [Nat.or_assoc, Nat.or_comm u b, ← Nat.or_assoc, sub]
    rw [← sub', ← Nat.or_assoc, yes]
  unfold retains
  by_cases below : 84 ||| (a ||| u) = a ||| u
  · unfold bad fill
    simp [below, inc below]
  · have keep : bad fill (a ||| u) = bad obs (a ||| u) := by
      unfold bad fill
      simp [below]
    rw [keep]
    exact conjunction (old u hu) (solidFill.1 _ (Nat.or_lt_two_pow (n:=7) hb hu))

theorem fullNecessity {g : Nat → Nat} (e : extendsTable g) (r : safe g 4 20)
    (p : protects g) : above84 ⊆ changed g := by
  intro x hx
  have hx' : x < 128 ∧ 84 ||| x = x := by
    simpa only [above84,masks,List.mem_filter,List.mem_range,beq_iff_eq] using hx
  have f := flat hx'.1 hx'.2
  have h68 : 1 &&& bad g 68 = bad g 68 := e 68 (by decide)
  have to84 : retains g 68 84 := r 64 (by decide)
  have tox : retains g 84 x := by
    simpa using p 84 (by decide) x hx'.1 hx'.2 f.2 0 (by decide)
  have z := conjunction (conjunction h68 to84) tox
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hx'.1,decide_eq_true ?_⟩
  intro same
  have h5 : bad g x = 5 := by
    rw [← f.1]
    exact congrArg (fun v : Nat => v &&& 5) same.symm
  rw [h5] at z
  exact (by decide : ¬ ((1 : Nat) &&& 5 = 5)) z

theorem fullMinimum :
    extendsTable fill ∧ safe fill 4 20 ∧ protects fill ∧ (changed fill).length = 16 ∧
    ∀ g, extendsTable g → safe g 4 20 → protects g → 16 ≤ (changed g).length := by
  refine ⟨solidFill.1,solidFill.2,protectsAll,by decide +kernel,?_⟩
  intro g e r p
  have nd : above84.Nodup := by decide +kernel
  have len : above84.length = 16 := by decide +kernel
  rw [← len]
  exact nd.length_le_of_subset (fullNecessity e r p)

theorem neg_ctrl_fifteen :
    ¬ ∃ g, extendsTable g ∧ safe g 4 20 ∧ protects g ∧ (changed g).length ≤ 15 := by
  rintro ⟨g,e,r,p,k⟩
  have h := fullMinimum.2.2.2.2 g e r p
  omega

/- Even removal of the entire adverse group would leave a deficit
   against this one rival, conditional on the stated integer bounds. -/
theorem insufficient86 (d h : Int) (hd : 1979580 ≤ d) (hh : h ≤ 845912)
    (gain : Int) (hg : gain ≤ h) : gain - d ≤ -1133668 := by omega

/- At site 451 the same additive increment g applies whenever the
   variant of 105 is selected. A positive target margin is required at
   84, 92 and 126, while token 32 must still beat or tie 34 at 80 and 28.
   Necessary inequalities use outward-rounded individual deficits. -/
def fires (p : Nat → Bool) (m : Nat) (g : Int) : Int := if p m then g else 0
def separates (p : Nat → Bool) (g : Int) : Prop :=
  222234 < fires p 84 g ∧ 10804774 < fires p 92 g ∧
  13059580 < fires p 126 g ∧ fires p 80 g ≤ 2875436 ∧ fires p 28 g ≤ 4621587

theorem requiredInputs {p : Nat → Bool} {g : Int} (ok : separates p g) :
    p 80 ≠ p (80 ||| 4) ∧ p 28 ≠ p (28 ||| 64) := by
  rcases ok with ⟨a,b,c,d,e⟩
  unfold fires at *
  have high : 13059580 < g := by split at c <;> omega
  constructor
  · change p 80 ≠ p 84
    intro same
    rw [same] at d
    cases h : p 84 <;> simp [h] at a d <;> omega
  · change p 28 ≠ p 92
    intro same
    rw [same] at e
    cases h : p 92 <;> simp [h] at b e <;> omega

theorem neg_ctrl_unconditional :
    ¬ ∃ g, separates (fun _ => true) g := by
  rintro ⟨g,h⟩
  exact (requiredInputs h).1 rfl

def twoBits (m : Nat) := (m &&& 68) == 68
theorem twoBitsSuffice :
    masks.all (fun m => decide ((m &&& 16 = 16 ∧ twoBits m = true) ↔
      84 ||| m = m)) = true ∧ separates twoBits 13968045 := by
  unfold separates
  decide +kernel

theorem chosenScale (h d : Int) (hh : 221715 ≤ h ∧ h ≤ 221717)
    (hd : 13059580 ≤ d ∧ d ≤ 13059582) :
    31*h < d ∧ 908463 ≤ 63*h - d := by omega

theorem fillSupport : changed fill = above84 ∧
    above84.all (fun m => decide (obs m = 5 ∧ fill m = 1)) = true := by decide +kernel

#print axioms tabular
#print axioms fixed
#print axioms faithful
#print axioms coherence
#print axioms canonical
#print axioms leader
#print axioms profile
#print axioms observed
#print axioms signatures
#print axioms injective_on
#print axioms tag_iff
#print axioms class_iff
#print axioms sufficient
#print axioms stable
#print axioms coarsest
#print axioms greatest
#print axioms cap_closure
#print axioms capacity
#print axioms linear
#print axioms budget
#print axioms missed
#print axioms must_hit
#print axioms demand
#print axioms optimum
#print axioms bucketCode
#print axioms countAt
#print axioms counting
#print axioms conditionalCode
#print axioms totalCode
#print axioms exactSizes
#print axioms exactBits
#print axioms fibers
#print axioms trace_eq
#print axioms adaptiveUpper
#print axioms binary
#print axioms recover
#print axioms bounded
#print axioms decode
#print axioms adaptiveLower
#print axioms margin_shift
#print axioms brackets
#print axioms measuredSign
#print axioms neg_ctrl_present_only
#print axioms neg_ctrl_three_bits
#print axioms neg_ctrl_six_probes
#print axioms neg_ctrl_shallow
#print axioms neg_ctrl_pairs
#print axioms neg_ctrl_correctness
#print axioms stableTest_iff
#print axioms safeStable
#print axioms safeMaximal
#print axioms properCount
#print axioms sixGains
#print axioms oneFragile
#print axioms neg_ctrl_parent_only
#print axioms leastRepair
#print axioms measuredEdits
#print axioms scaleTest
#print axioms repaired
#print axioms forcedAt
#print axioms necessary
#print axioms minimumSupport
#print axioms afterGains
#print axioms everyGainStable
#print axioms lostRule
#print axioms noSingleLoss
#print axioms gainedRule
#print axioms neg_ctrl_equal_partition
#print axioms dyadicBoundary
#print axioms dyadicSufficient
#print axioms conjunction
#print axioms flat
#print axioms solidFill
#print axioms protectsAll
#print axioms fullNecessity
#print axioms fullMinimum
#print axioms neg_ctrl_fifteen
#print axioms insufficient86
#print axioms requiredInputs
#print axioms neg_ctrl_unconditional
#print axioms twoBitsSuffice
#print axioms chosenScale
#print axioms fillSupport
end Strand
