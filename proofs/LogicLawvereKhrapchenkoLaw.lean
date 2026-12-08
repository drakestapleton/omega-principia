/-!
# Exact Zero-Float Formal Logic, Diagonalization, and Boolean Circuit Complexity:
# Universal Lawvere Fixed-Point Theorem (Cantor, Russell, Tarski, Halting),
# Universal Khrapchenko Ω(n²) Parity Formula Lower Bound,
# Post's Clones & Shannon Counting Lower Bound,
# and Exact Tseitin & Pigeonhole Unsatisfiability

Standalone zero-Mathlib Lean 4 formalization (`Init` only):
- 0 `sorry`, 0 `native_decide`, 0 custom axioms
- Standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`)
- All pattern matches syntactically disjoint; no deprecated `if_pos`/`if_neg`/`dif_pos`
- Compiles cleanly under `lean -DwarningAsError=true`
-/

namespace LogicLawvereKhrapchenko

-- ============================================================================
-- SECTION 1: UNIVERSAL LAWVERE FIXED-POINT THEOREM & DIAGONALIZATION COROLLARIES
-- ============================================================================

/-- Universal Lawvere Fixed-Point Theorem (1969):
    If `f : A → A → Y` is point-surjective onto `A → Y`, then EVERY endomorphism
    `t : Y → Y` has a fixed point `t y = y`. -/
theorem lawvere_fixed_point {A Y : Type} (f : A → A → Y)
    (hsurj : ∀ g : A → Y, ∃ a : A, f a = g) :
    ∀ t : Y → Y, ∃ y : Y, t y = y := by
  intro t
  obtain ⟨a, ha⟩ := hsurj (fun x => t (f x x))
  refine ⟨f a a, ?_⟩
  exact (congrFun ha a).symm

/-- Pointwise constructive Lawvere Fixed-Point Theorem (requires ZERO axioms). -/
theorem lawvere_pointwise {A Y : Type} (f : A → A → Y)
    (hsurj : ∀ g : A → Y, ∃ a : A, ∀ x : A, f a x = g x) :
    ∀ t : Y → Y, ∃ y : Y, t y = y := by
  intro t
  obtain ⟨a, ha⟩ := hsurj (fun x => t (f x x))
  exact ⟨f a a, (ha a).symm⟩

/-- Contrapositive Lawvere Theorem: any fixed-point-free endomorphism `t : Y → Y`
    obstructs every surjection `A → (A → Y)`. -/
theorem lawvere_contrapositive {A Y : Type} (f : A → A → Y)
    (t : Y → Y) (hfree : ∀ y : Y, t y ≠ y) :
    ¬ ∀ g : A → Y, ∃ a : A, f a = g := by
  intro hsurj
  obtain ⟨y, hy⟩ := lawvere_fixed_point f hsurj t
  exact hfree y hy

theorem lawvere_pointwise_contrapositive {A Y : Type} (f : A → A → Y)
    (t : Y → Y) (hfree : ∀ y : Y, t y ≠ y) :
    ¬ ∀ g : A → Y, ∃ a : A, ∀ x : A, f a x = g x := by
  intro hsurj
  obtain ⟨y, hy⟩ := lawvere_pointwise f hsurj t
  exact hfree y hy

theorem bool_not_no_fixed_point : ∀ b : Bool, (!b) ≠ b := by
  intro b
  cases b <;> decide

/-- Cantor's Theorem (Bool): 1-line corollary of Lawvere's Fixed-Point Theorem. -/
theorem cantor_no_surjection {A : Type} (f : A → A → Bool) :
    ¬ ∀ g : A → Bool, ∃ a : A, f a = g :=
  lawvere_contrapositive f (fun b => !b) bool_not_no_fixed_point

/-- Pointwise Cantor's Theorem (Bool, zero axioms). -/
theorem cantor_no_surjection_pointwise {A : Type} (f : A → A → Bool) :
    ¬ ∀ g : A → Bool, ∃ a : A, ∀ x : A, f a x = g x :=
  lawvere_pointwise_contrapositive f (fun b => !b) bool_not_no_fixed_point

/-- Cantor's Theorem (Prop / Powerset): no surjection `A → (A → Prop)`. -/
theorem cantor_no_surjection_prop {A : Type} (f : A → A → Prop) :
    ¬ ∀ g : A → Prop, ∃ a : A, ∀ x : A, f a x ↔ g x := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (fun x => ¬ f x x)
  have hdiag : f a a ↔ ¬ f a a := ha a
  have hnf : ¬ f a a := fun hf => (hdiag.mp hf) hf
  exact hnf (hdiag.mpr hnf)

theorem cantor_powerset_no_surjection {A : Type} (F : A → (A → Prop)) :
    ¬ ∀ S : A → Prop, ∃ a : A, F a = S := by
  intro hsurj
  apply cantor_no_surjection_prop F
  intro g
  obtain ⟨a, ha⟩ := hsurj g
  exact ⟨a, fun x => by rw [ha]⟩

/-- Russell's Paradox: unrestricted comprehension is inconsistent. -/
theorem russell_paradox {A : Type} :
    ¬ ∃ (mem : A → A → Prop), ∀ P : A → Prop, ∃ s : A, ∀ x : A, mem s x ↔ P x := by
  intro ⟨mem, hcomp⟩
  exact cantor_no_surjection_prop mem hcomp

/-- Barber Paradox: no barber shaves precisely those who do not shave themselves. -/
theorem barber_paradox {P : Type} (shaves : P → P → Prop) :
    ¬ ∃ b : P, ∀ x : P, shaves b x ↔ ¬ shaves x x := by
  intro ⟨b, hb⟩
  have h := hb b
  have hnb : ¬ shaves b b := fun hbb => (h.mp hbb) hbb
  exact hnb (h.mpr hnb)

/-- Abstract Halting Undecidability (Lawvere corollary):
    No total halting predicate `Halt : Prog → Prog → Bool` can represent every
    unary Boolean specification on programs. -/
theorem halting_undecidable_abstract {Prog : Type} (Halt : Prog → Prog → Bool) :
    ¬ ∀ spec : Prog → Bool, ∃ p : Prog, Halt p = spec :=
  cantor_no_surjection Halt

/-- Concrete diagonalization form of Halting Undecidability:
    If a purported halting decider `H : Prog → Prog → Bool` allows synthesizing
    an anti-diagonal program `d` with `∀ p, H d p = !(H p p)`, contradiction. -/
theorem halting_anti_diagonal_contradiction {Prog : Type} (H : Prog → Prog → Bool) :
    ¬ ∃ d : Prog, ∀ p : Prog, H d p = !(H p p) := by
  intro ⟨d, hd⟩
  exact bool_not_no_fixed_point (H d d) (hd d).symm

/-- Tarski's Undefinability of Truth (abstract diagonalization form):
    In any formal system where every definable predicate `P` (closed under negation)
    admits a Gödel diagonal sentence `Eval s ↔ P s`, no definable predicate `Truth`
    can satisfy the T-schema `∀ φ, Truth φ ↔ Eval φ`. -/
theorem tarski_truth_undefinable_abstract {Form : Type}
    (Eval : Form → Prop)
    (Def : (Form → Prop) → Prop)
    (hneg : ∀ P, Def P → Def (fun x => ¬ P x))
    (hdiag : ∀ P, Def P → ∃ s : Form, Eval s ↔ P s) :
    ¬ ∃ Truth : Form → Prop, Def Truth ∧ ∀ φ : Form, Truth φ ↔ Eval φ := by
  intro ⟨Truth, hDefT, hTschema⟩
  obtain ⟨s, hs⟩ := hdiag (fun x => ¬ Truth x) (hneg Truth hDefT)
  have hcontra : Eval s ↔ ¬ Eval s :=
    Iff.trans hs ⟨fun h1 h2 => h1 ((hTschema s).mpr h2), fun h1 h2 => h1 ((hTschema s).mp h2)⟩
  have hne : ¬ Eval s := fun he => (hcontra.mp he) he
  exact hne (hcontra.mpr hne)

/-- Kleene–Gödel Diagonal / Fixed-Point Lemma (derived directly from Lawvere):
    Given substitution `sub : A → A → A` and evaluation `Eval : A → Y` such that
    every `g : A → Y` has a code `e` with `Eval (sub e x) = g x`, every `T : Y → Y`
    has a fixed-point sentence `s` with `Eval s = T (Eval s)`. -/
theorem diagonal_fixed_point_schema {A Y : Type}
    (sub : A → A → A) (Eval : A → Y)
    (hrep : ∀ g : A → Y, ∃ e : A, ∀ x : A, Eval (sub e x) = g x) :
    ∀ T : Y → Y, ∃ s : A, Eval s = T (Eval s) := by
  intro T
  obtain ⟨e, he⟩ := hrep (fun x => T (Eval (sub x x)))
  exact ⟨sub e e, he e⟩

theorem fin3_succ_no_fixed_point : ∀ y : Fin 3, (⟨(y.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) ≠ y := by
  intro ⟨v, hv⟩ heq
  have hv' : (v + 1) % 3 = v := congrArg Fin.val heq
  omega

/-- 3-valued Lawvere obstruction: no surjection `A → (A → Fin 3)` exists. -/
theorem lawvere_fin3_obstruction {A : Type} (f : A → A → Fin 3) :
    ¬ ∀ g : A → Fin 3, ∃ a : A, f a = g :=
  lawvere_contrapositive f (fun y => ⟨(y.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) fin3_succ_no_fixed_point

/-- Finite diagonalization witness: for EVERY `n × n` Boolean table `T`,
    the flipped diagonal `d i := !(T i i)` differs from EVERY row `T r`. -/
theorem finite_diagonal_obstruction (n : Nat) (T : Fin n → Fin n → Bool) :
    ∀ r : Fin n, T r ≠ (fun i => !(T i i)) := by
  intro r hEq
  have h := congrFun hEq r
  exact bool_not_no_fixed_point (T r r) h.symm

-- ============================================================================
-- SECTION 2: FINITE HYPERCUBE BVec n, FLIP INVOLUTION & KHRAPCHENKO'S THEOREM
-- ============================================================================

inductive BVec : Nat → Type where
  | nil : BVec 0
  | cons : {n : Nat} → Bool → BVec n → BVec (n + 1)
  deriving DecidableEq

def bvecGet : {n : Nat} → BVec n → Fin n → Bool
  | 0, BVec.nil, i => Fin.elim0 i
  | _ + 1, BVec.cons b _, ⟨0, _⟩ => b
  | _ + 1, BVec.cons _ v, ⟨k + 1, hk⟩ => bvecGet v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def bvecFlip : {n : Nat} → BVec n → Fin n → BVec n
  | 0, BVec.nil, i => Fin.elim0 i
  | _ + 1, BVec.cons b v, ⟨0, _⟩ => BVec.cons (!b) v
  | _ + 1, BVec.cons b v, ⟨k + 1, hk⟩ => BVec.cons b (bvecFlip v ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

def bvecParity : {n : Nat} → BVec n → Bool
  | 0, BVec.nil => false
  | _ + 1, BVec.cons b v => xor b (bvecParity v)

def allBVec : (n : Nat) → List (BVec n)
  | 0 => [BVec.nil]
  | n + 1 => (allBVec n).map (BVec.cons false) ++ (allBVec n).map (BVec.cons true)

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFin n).map Fin.succ

def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: as => f a + listSum as f

theorem listSum_nil {α : Type} (f : α → Nat) : listSum ([] : List α) f = 0 := rfl

theorem listSum_cons {α : Type} (a : α) (as : List α) (f : α → Nat) :
    listSum (a :: as) f = f a + listSum as f := rfl

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum]
  | cons a as ih =>
    simp [listSum, ih, Nat.add_assoc]

theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    listSum (l.map g) f = listSum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [listSum, ih]

theorem listSum_congr {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x, x ∈ l → f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [listSum_cons, listSum_cons, h a (List.Mem.head _),
        ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [listSum_cons, listSum_cons, listSum_cons, ih]
    omega

theorem listSum_le {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x, x ∈ l → f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    rw [listSum_cons, listSum_cons]
    exact Nat.add_le_add (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons a as ih =>
    rw [listSum_cons, ih, List.length_cons, Nat.succ_mul]
    omega

theorem listSum_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => simp [listSum]
  | cons a as ih =>
    rw [listSum_cons, listSum_cons, ih, Nat.add_mul]

theorem listSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    listSum la (fun a => listSum lb (fun b => f a b)) =
    listSum lb (fun b => listSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    have h0 : listSum lb (fun _ => 0) = 0 := by
      rw [listSum_const]; simp
    exact h0.symm
  | cons a as ih =>
    rw [listSum_cons, ih]
    rw [← listSum_add]
    exact listSum_congr lb (fun b _ => rfl)

theorem bvecGet_flip_eq : {n : Nat} → (x : BVec n) → (i : Fin n) →
    bvecGet (bvecFlip x i) i = !(bvecGet x i)
  | 0, BVec.nil, i => Fin.elim0 i
  | _ + 1, BVec.cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, BVec.cons _ v, ⟨k + 1, hk⟩ => bvecGet_flip_eq v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem bvecGet_flip_ne : {n : Nat} → (x : BVec n) → (i j : Fin n) → i ≠ j →
    bvecGet (bvecFlip x i) j = bvecGet x j
  | 0, BVec.nil, i, _, _ => Fin.elim0 i
  | _ + 1, BVec.cons _ _, ⟨0, _⟩, ⟨0, _⟩, hne => absurd rfl hne
  | _ + 1, BVec.cons _ _, ⟨0, _⟩, ⟨_ + 1, _⟩, _ => rfl
  | _ + 1, BVec.cons _ _, ⟨_ + 1, _⟩, ⟨0, _⟩, _ => rfl
  | _ + 1, BVec.cons _ v, ⟨k + 1, hk⟩, ⟨m + 1, hm⟩, hne =>
    bvecGet_flip_ne v ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      (fun h => hne (by cases h; rfl))

theorem bvecFlip_involutive : {n : Nat} → (x : BVec n) → (i : Fin n) →
    bvecFlip (bvecFlip x i) i = x
  | 0, BVec.nil, i => Fin.elim0 i
  | _ + 1, BVec.cons b v, ⟨0, _⟩ => by
    change BVec.cons (!(!b)) v = BVec.cons b v
    cases b <;> rfl
  | _ + 1, BVec.cons b v, ⟨k + 1, hk⟩ => by
    change BVec.cons b (bvecFlip (bvecFlip v ⟨k, Nat.lt_of_succ_lt_succ hk⟩) ⟨k, Nat.lt_of_succ_lt_succ hk⟩) = BVec.cons b v
    rw [bvecFlip_involutive v ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

theorem bvecFlip_ne_self {n : Nat} (x : BVec n) (i : Fin n) : bvecFlip x i ≠ x := by
  intro h
  have hg : bvecGet (bvecFlip x i) i = bvecGet x i := congrArg (fun v => bvecGet v i) h
  rw [bvecGet_flip_eq] at hg
  exact bool_not_no_fixed_point (bvecGet x i) hg

theorem bvecParity_flip : {n : Nat} → (x : BVec n) → (i : Fin n) →
    bvecParity (bvecFlip x i) = !(bvecParity x)
  | 0, BVec.nil, i => Fin.elim0 i
  | _ + 1, BVec.cons b v, ⟨0, _⟩ => by
    change xor (!b) (bvecParity v) = !(xor b (bvecParity v))
    cases b <;> cases bvecParity v <;> rfl
  | _ + 1, BVec.cons b v, ⟨k + 1, hk⟩ => by
    change xor b (bvecParity (bvecFlip v ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) = !(xor b (bvecParity v))
    rw [bvecParity_flip v ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
    cases b <;> cases bvecParity v <;> rfl

theorem allBVec_length : ∀ n : Nat, (allBVec n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [allBVec, allBVec_length n, Nat.pow_succ]
    omega

theorem allFin_length : ∀ n : Nat, (allFin n).length = n
  | 0 => rfl
  | n + 1 => by
    simp [allFin, allFin_length n]

theorem listSum_allFin_singleton : ∀ (n : Nat) (k : Fin n),
    listSum (allFin n) (fun i => if i = k then 1 else 0) = 1
  | 0, k => Fin.elim0 k
  | n + 1, ⟨0, _⟩ => by
    rw [allFin, listSum_cons, listSum_map]
    have h0 : (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd rfl h)
    have hrest : listSum (allFin n) (fun x => if Fin.succ x = (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) then 1 else 0) = 0 := by
      have hc : listSum (allFin n) (fun x => if Fin.succ x = (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) then 1 else 0) =
                listSum (allFin n) (fun _ => 0) := by
        apply listSum_congr
        intro x _
        have hne : ¬ (Fin.succ x = (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.succ] at hv
        rw [ite_eq_right_iff]
        intro h; exact absurd h hne
      rw [hc, listSum_const]; simp
    rw [h0, hrest]
  | n + 1, ⟨k + 1, hk⟩ => by
    rw [allFin, listSum_cons, listSum_map]
    have hne : ¬ ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    have h0 : (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩ then 1 else 0) = 0 := by
      rw [ite_eq_right_iff]; intro h; exact absurd h hne
    have hrest : listSum (allFin n) (fun x => if Fin.succ x = (⟨k + 1, hk⟩ : Fin (n + 1)) then 1 else 0) =
                 listSum (allFin n) (fun x => if x = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ then 1 else 0) := by
      apply listSum_congr
      intro x _
      by_cases hx : x = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · subst hx
        have hs : Fin.succ (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = ⟨k + 1, hk⟩ := rfl
        simp [hs]
      · have hns : ¬ (Fin.succ x = (⟨k + 1, hk⟩ : Fin (n + 1))) := by
          intro h
          apply hx
          have hv := congrArg Fin.val h
          simp [Fin.succ] at hv
          exact Fin.ext hv
        rw [ite_eq_right_iff.mpr (fun h => absurd h hns),
            ite_eq_right_iff.mpr (fun h => absurd h hx)]
    rw [h0, hrest, listSum_allFin_singleton n ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

/-- Core flip-invariance over the hypercube `{0,1}^n`: summing `f (bvecFlip x i)`
    over all `x ∈ {0,1}^n` equals summing `f x`. -/
theorem listSum_bvecFlip_invariance : ∀ (n : Nat) (i : Fin n) (f : BVec n → Nat),
    listSum (allBVec n) (fun x => f (bvecFlip x i)) = listSum (allBVec n) f
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, f => by
    simp only [allBVec, listSum_append, listSum_map]
    have hL : listSum (allBVec n) (fun a => f (bvecFlip (BVec.cons false a) ⟨0, Nat.zero_lt_succ n⟩)) =
              listSum (allBVec n) (fun a => f (BVec.cons true a)) :=
      listSum_congr (allBVec n) (fun _ _ => rfl)
    have hR : listSum (allBVec n) (fun a => f (bvecFlip (BVec.cons true a) ⟨0, Nat.zero_lt_succ n⟩)) =
              listSum (allBVec n) (fun a => f (BVec.cons false a)) :=
      listSum_congr (allBVec n) (fun _ _ => rfl)
    rw [hL, hR, Nat.add_comm]
  | n + 1, ⟨k + 1, hk⟩, f => by
    simp only [allBVec, listSum_append, listSum_map]
    have hL : listSum (allBVec n) (fun a => f (bvecFlip (BVec.cons false a) ⟨k + 1, hk⟩)) =
              listSum (allBVec n) (fun a => f (BVec.cons false a)) :=
      listSum_bvecFlip_invariance n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun v => f (BVec.cons false v))
    have hR : listSum (allBVec n) (fun a => f (bvecFlip (BVec.cons true a) ⟨k + 1, hk⟩)) =
              listSum (allBVec n) (fun a => f (BVec.cons true a)) :=
      listSum_bvecFlip_invariance n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun v => f (BVec.cons true v))
    rw [hL, hR]

def cardSet {n : Nat} (A : BVec n → Bool) : Nat :=
  listSum (allBVec n) (fun x => if A x then 1 else 0)

def edgeCount {n : Nat} (A B : BVec n → Bool) : Nat :=
  listSum (allBVec n) (fun x => listSum (allFin n) (fun i => if A x && B (bvecFlip x i) then 1 else 0))

theorem edgeCount_symm {n : Nat} (A B : BVec n → Bool) :
    edgeCount A B = edgeCount B A := by
  unfold edgeCount
  rw [listSum_swap]
  have hstep : listSum (allFin n) (fun i => listSum (allBVec n) (fun x => if A x && B (bvecFlip x i) then 1 else 0)) =
               listSum (allFin n) (fun i => listSum (allBVec n) (fun x => if B x && A (bvecFlip x i) then 1 else 0)) := by
    apply listSum_congr
    intro i _
    rw [← listSum_bvecFlip_invariance n i (fun x => if A x && B (bvecFlip x i) then 1 else 0)]
    apply listSum_congr
    intro x _
    rw [bvecFlip_involutive]
    cases A (bvecFlip x i) <;> cases B x <;> rfl
  rw [hstep, listSum_swap]

theorem cardSet_partition {n : Nat} (A p : BVec n → Bool) :
    cardSet A = cardSet (fun x => A x && p x) + cardSet (fun x => A x && !(p x)) := by
  unfold cardSet
  rw [← listSum_add]
  apply listSum_congr
  intro x _
  by_cases hA : A x = true <;> by_cases hp : p x = true <;> simp [hA, hp]

theorem edgeCount_partition_left {n : Nat} (A B p : BVec n → Bool) :
    edgeCount A B = edgeCount (fun x => A x && p x) B + edgeCount (fun x => A x && !(p x)) B := by
  unfold edgeCount
  rw [← listSum_add]
  apply listSum_congr
  intro x _
  rw [← listSum_add]
  apply listSum_congr
  intro i _
  by_cases hA : A x = true <;> by_cases hp : p x = true <;> by_cases hB : B (bvecFlip x i) = true <;> simp [hA, hp, hB]

theorem edgeCount_partition_right {n : Nat} (A B p : BVec n → Bool) :
    edgeCount A B = edgeCount A (fun y => B y && p y) + edgeCount A (fun y => B y && !(p y)) := by
  rw [edgeCount_symm A B, edgeCount_partition_left B A p, edgeCount_symm _ A, edgeCount_symm _ A]

/-- Natural-number square monotonicity inversion: `u^2 ≤ v^2 → u ≤ v`. -/
theorem nat_le_of_sq_le_sq (u v : Nat) (h : u * u ≤ v * v) : u ≤ v := by
  by_cases huv : u ≤ v
  · exact huv
  · have hlt : v < u := Nat.lt_of_not_le huv
    have hsq : v * v < u * u := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

/-- Exact integer AM-GM: `4 * X * Y ≤ (X + Y)^2` for all `X Y : Nat`. -/
theorem am_gm_nat_4 (X Y : Nat) : 4 * (X * Y) ≤ (X + Y) * (X + Y) := by
  have hsq : ∀ a b : Nat, 4 * (a * (a + b)) ≤ (a + (a + b)) * (a + (a + b)) := by
    intro a b
    have h1 : (a + (a + b)) * (a + (a + b)) =
              a * a + a * a + a * a + a * a + (a * b + a * b + a * b + a * b) + b * b := by
      have hba : b * a = a * b := Nat.mul_comm b a
      simp only [Nat.add_mul, Nat.mul_add, hba]
      omega
    have h2 : 4 * (a * (a + b)) =
              a * a + a * a + a * a + a * a + (a * b + a * b + a * b + a * b) := by
      rw [Nat.mul_add]
      omega
    rw [h1, h2]
    omega
  by_cases hxy : X ≤ Y
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    exact hsq X d
  · have hyx : Y ≤ X := Nat.le_of_lt (Nat.lt_of_not_le hxy)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
    rw [Nat.mul_comm (Y + d) Y, Nat.add_comm (Y + d) Y]
    exact hsq Y d

/-- Exact zero-division Khrapchenko/Cauchy–Schwarz combining inequality over `Nat`:
    If `e1^2 ≤ s1*a1*b` and `e2^2 ≤ s2*a2*b`, then `(e1 + e2)^2 ≤ (s1 + s2)*(a1 + a2)*b`. -/
theorem khrapchenko_combine_nat (e1 e2 a1 a2 b s1 s2 : Nat)
    (h1 : e1 * e1 ≤ s1 * a1 * b)
    (h2 : e2 * e2 ≤ s2 * a2 * b) :
    (e1 + e2) * (e1 + e2) ≤ (s1 + s2) * (a1 + a2) * b := by
  let X := s1 * a2 * b
  let Y := s2 * a1 * b
  have hprod : (2 * (e1 * e2)) * (2 * (e1 * e2)) ≤ (X + Y) * (X + Y) := by
    have hlhs : (2 * (e1 * e2)) * (2 * (e1 * e2)) = 4 * ((e1 * e1) * (e2 * e2)) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hmid : (e1 * e1) * (e2 * e2) ≤ (s1 * a1 * b) * (s2 * a2 * b) :=
      Nat.mul_le_mul h1 h2
    have hrearr : (s1 * a1 * b) * (s2 * a2 * b) = X * Y := by
      simp only [X, Y]
      simp [Nat.mul_comm, Nat.mul_left_comm]
    have h4 : 4 * ((e1 * e1) * (e2 * e2)) ≤ 4 * (X * Y) := by
      rw [← hrearr]
      exact Nat.mul_le_mul_left 4 hmid
    rw [hlhs]
    exact Nat.le_trans h4 (am_gm_nat_4 X Y)
  have hcross : 2 * (e1 * e2) ≤ X + Y := nat_le_of_sq_le_sq (2 * (e1 * e2)) (X + Y) hprod
  have hexpL : (e1 + e2) * (e1 + e2) = e1 * e1 + 2 * (e1 * e2) + e2 * e2 := by
    have hc : e2 * e1 = e1 * e2 := Nat.mul_comm e2 e1
    simp only [Nat.add_mul, Nat.mul_add, hc]
    omega
  have hexpR : (s1 + s2) * (a1 + a2) * b = s1 * a1 * b + (X + Y) + s2 * a2 * b := by
    simp only [X, Y, Nat.add_mul, Nat.mul_add]
    omega
  rw [hexpL, hexpR]
  omega

/-- De Morgan Boolean formula over `n` variables (literals `x_i`, `¬x_i`, `AND`, `OR`). -/
inductive DMFormula (n : Nat) : Type where
  | posLit : Fin n → DMFormula n
  | negLit : Fin n → DMFormula n
  | andF : DMFormula n → DMFormula n → DMFormula n
  | orF : DMFormula n → DMFormula n → DMFormula n

def evalDM {n : Nat} : DMFormula n → BVec n → Bool
  | DMFormula.posLit k, x => bvecGet x k
  | DMFormula.negLit k, x => !(bvecGet x k)
  | DMFormula.andF f1 f2, x => evalDM f1 x && evalDM f2 x
  | DMFormula.orF f1 f2, x => evalDM f1 x || evalDM f2 x

def formulaSize {n : Nat} : DMFormula n → Nat
  | DMFormula.posLit _ => 1
  | DMFormula.negLit _ => 1
  | DMFormula.andF f1 f2 => formulaSize f1 + formulaSize f2
  | DMFormula.orF f1 f2 => formulaSize f1 + formulaSize f2

theorem formulaSize_pos {n : Nat} (F : DMFormula n) : 1 ≤ formulaSize F := by
  induction F with
  | posLit _ => exact Nat.le_refl 1
  | negLit _ => exact Nat.le_refl 1
  | andF _ _ ih1 _ => simp [formulaSize]; omega
  | orF _ _ ih1 _ => simp [formulaSize]; omega

theorem khrapchenko_edge_le_card_of_sep {n : Nat} (k : Fin n) (A B : BVec n → Bool)
    (hsep : ∀ x y, A x = true → B y = true → bvecGet x k ≠ bvecGet y k) :
    edgeCount A B ≤ cardSet A := by
  unfold edgeCount cardSet
  apply listSum_le
  intro x _
  by_cases hAx : A x = true
  · have hinner : listSum (allFin n) (fun i => if A x && B (bvecFlip x i) then 1 else 0) ≤
                  listSum (allFin n) (fun i => if i = k then 1 else 0) := by
      apply listSum_le
      intro i _
      by_cases hBi : B (bvecFlip x i) = true
      · have hik : i = k := by
          by_cases heq : i = k
          · exact heq
          · exfalso
            have hne := hsep x (bvecFlip x i) hAx hBi
            rw [bvecGet_flip_ne x i k heq] at hne
            exact hne rfl
        rw [hAx, hBi, hik]
        simp
      · simp [hBi]
    rw [listSum_allFin_singleton] at hinner
    have hrhs : (if A x = true then 1 else 0) = 1 := by simp [hAx]
    rw [hrhs]
    exact hinner
  · have hzero : listSum (allFin n) (fun i => if A x && B (bvecFlip x i) then 1 else 0) = 0 := by
      have hc : listSum (allFin n) (fun i => if A x && B (bvecFlip x i) then 1 else 0) =
                listSum (allFin n) (fun _ => 0) := by
        apply listSum_congr
        intro i _
        simp [hAx]
      rw [hc, listSum_const]; simp
    rw [hzero]
    exact Nat.zero_le _

theorem khrapchenko_literal_bound {n : Nat} (k : Fin n) (A B : BVec n → Bool)
    (hsep : ∀ x y, A x = true → B y = true → bvecGet x k ≠ bvecGet y k) :
    edgeCount A B * edgeCount A B ≤ 1 * cardSet A * cardSet B := by
  have hL : edgeCount A B ≤ cardSet A := khrapchenko_edge_le_card_of_sep k A B hsep
  have hsepR : ∀ y x, B y = true → A x = true → bvecGet y k ≠ bvecGet x k :=
    fun y x hBy hAx heq => hsep x y hAx hBy heq.symm
  have hR : edgeCount A B ≤ cardSet B := by
    rw [edgeCount_symm]
    exact khrapchenko_edge_le_card_of_sep k B A hsepR
  simp [Nat.one_mul]
  exact Nat.mul_le_mul hL hR

/-- **FLAGSHIP THEOREM: Universal Khrapchenko's Theorem (1971)**:
    For ANY `n`, ANY De Morgan formula `F : DMFormula n`, and ANY `A ⊆ F⁻¹(1)`
    and `B ⊆ F⁻¹(0)`, `|E(A, B)|² ≤ formulaSize(F) · |A| · |B|`. -/
theorem khrapchenko_lower_bound_universal {n : Nat} (F : DMFormula n)
    (A B : BVec n → Bool)
    (hA : ∀ x, A x = true → evalDM F x = true)
    (hB : ∀ y, B y = true → evalDM F y = false) :
    edgeCount A B * edgeCount A B ≤ formulaSize F * cardSet A * cardSet B := by
  induction F generalizing A B with
  | posLit k =>
    apply khrapchenko_literal_bound k A B
    intro x y hAx hBy
    have hx := hA x hAx
    have hy := hB y hBy
    simp [evalDM] at hx hy
    rw [hx, hy]
    decide
  | negLit k =>
    apply khrapchenko_literal_bound k A B
    intro x y hAx hBy
    have hx := hA x hAx
    have hy := hB y hBy
    simp [evalDM] at hx hy
    rw [hx, hy]
    decide
  | orF f1 f2 ih1 ih2 =>
    let A1 : BVec n → Bool := fun x => A x && evalDM f1 x
    let A2 : BVec n → Bool := fun x => A x && !(evalDM f1 x)
    have hA1 : ∀ x, A1 x = true → evalDM f1 x = true := by
      intro x hx; simp [A1] at hx; exact hx.2
    have hB1 : ∀ y, B y = true → evalDM f1 y = false := by
      intro y hy
      have h := hB y hy
      simp [evalDM] at h
      exact h.1
    have hA2 : ∀ x, A2 x = true → evalDM f2 x = true := by
      intro x hx
      simp [A2] at hx
      have h := hA x hx.1
      simp [evalDM, hx.2] at h
      exact h
    have hB2 : ∀ y, B y = true → evalDM f2 y = false := by
      intro y hy
      have h := hB y hy
      simp [evalDM] at h
      exact h.2
    have h1 := ih1 A1 B hA1 hB1
    have h2 := ih2 A2 B hA2 hB2
    rw [edgeCount_partition_left A B (evalDM f1), cardSet_partition A (evalDM f1), formulaSize]
    exact khrapchenko_combine_nat (edgeCount A1 B) (edgeCount A2 B)
      (cardSet A1) (cardSet A2) (cardSet B) (formulaSize f1) (formulaSize f2) h1 h2
  | andF f1 f2 ih1 ih2 =>
    let B1 : BVec n → Bool := fun y => B y && !(evalDM f1 y)
    let B2 : BVec n → Bool := fun y => B y && evalDM f1 y
    have hA1 : ∀ x, A x = true → evalDM f1 x = true := by
      intro x hx
      have h := hA x hx
      simp [evalDM] at h
      exact h.1
    have hB1 : ∀ y, B1 y = true → evalDM f1 y = false := by
      intro y hy; simp [B1] at hy; exact hy.2
    have hA2 : ∀ x, A x = true → evalDM f2 x = true := by
      intro x hx
      have h := hA x hx
      simp [evalDM] at h
      exact h.2
    have hB2 : ∀ y, B2 y = true → evalDM f2 y = false := by
      intro y hy
      simp [B2] at hy
      have h := hB y hy.1
      simp [evalDM, hy.2] at h
      exact h
    have h1 := ih1 A B1 hA1 hB1
    have h2 := ih2 A B2 hA2 hB2
    have h1' : edgeCount A B1 * edgeCount A B1 ≤ formulaSize f1 * cardSet B1 * cardSet A := by
      have : formulaSize f1 * cardSet A * cardSet B1 = formulaSize f1 * cardSet B1 * cardSet A := by
        simp [Nat.mul_assoc, Nat.mul_comm]
      omega
    have h2' : edgeCount A B2 * edgeCount A B2 ≤ formulaSize f2 * cardSet B2 * cardSet A := by
      have : formulaSize f2 * cardSet A * cardSet B2 = formulaSize f2 * cardSet B2 * cardSet A := by
        simp [Nat.mul_assoc, Nat.mul_comm]
      omega
    have hcomb := khrapchenko_combine_nat (edgeCount A B1) (edgeCount A B2)
      (cardSet B1) (cardSet B2) (cardSet A) (formulaSize f1) (formulaSize f2) h1' h2'
    have hEB : edgeCount A B = edgeCount A B1 + edgeCount A B2 := by
      rw [edgeCount_partition_right A B (fun y => !(evalDM f1 y))]
      have hdn : (fun y => B y && !(!(evalDM f1 y))) = B2 := by
        funext y; simp [B2]
      rw [hdn]
    have hCB : cardSet B = cardSet B1 + cardSet B2 := by
      rw [cardSet_partition B (fun y => !(evalDM f1 y))]
      have hdn : (fun y => B y && !(!(evalDM f1 y))) = B2 := by
        funext y; simp [B2]
      rw [hdn]
    rw [hEB, hCB, formulaSize]
    have hrearr : (formulaSize f1 + formulaSize f2) * (cardSet B1 + cardSet B2) * cardSet A =
                  (formulaSize f1 + formulaSize f2) * cardSet A * (cardSet B1 + cardSet B2) := by
      simp [Nat.mul_assoc, Nat.mul_comm]
    omega

-- Parity hypercube counts
theorem cardSet_parity_pair : ∀ n : Nat,
    cardSet (bvecParity (n := n)) + cardSet (fun x : BVec n => !(bvecParity x)) = 2 ^ n := by
  intro n
  unfold cardSet
  rw [← listSum_add]
  have h1 : listSum (allBVec n) (fun x => (if bvecParity x then 1 else 0) + (if !bvecParity x then 1 else 0)) =
            listSum (allBVec n) (fun _ => 1) := by
    apply listSum_congr
    intro x _
    cases bvecParity x <;> rfl
  rw [h1, listSum_const, allBVec_length, Nat.mul_one]

theorem cardSet_parity_eq_not (n : Nat) :
    cardSet (bvecParity (n := n + 1)) = cardSet (fun x : BVec (n + 1) => !(bvecParity x)) := by
  unfold cardSet
  rw [← listSum_bvecFlip_invariance (n + 1) ⟨0, Nat.zero_lt_succ n⟩ (fun x => if bvecParity x then 1 else 0)]
  apply listSum_congr
  intro x _
  rw [bvecParity_flip]

theorem cardSet_parity_succ (n : Nat) :
    cardSet (bvecParity (n := n + 1)) = 2 ^ n := by
  have hsum := cardSet_parity_pair (n + 1)
  have heq := cardSet_parity_eq_not n
  rw [Nat.pow_succ] at hsum
  omega

theorem cardSet_not_parity_succ (n : Nat) :
    cardSet (fun x : BVec (n + 1) => !(bvecParity x)) = 2 ^ n := by
  rw [← cardSet_parity_eq_not n, cardSet_parity_succ n]

theorem edgeCount_parity_succ (n : Nat) :
    edgeCount (bvecParity (n := n + 1)) (fun x => !(bvecParity x)) = (n + 1) * 2 ^ n := by
  unfold edgeCount
  have hinner : listSum (allBVec (n + 1))
      (fun x => listSum (allFin (n + 1)) (fun i => if bvecParity x && !(bvecParity (bvecFlip x i)) then 1 else 0)) =
      listSum (allBVec (n + 1)) (fun x => (if bvecParity x then 1 else 0) * (n + 1)) := by
    apply listSum_congr
    intro x _
    by_cases hp : bvecParity x = true
    · have hc : listSum (allFin (n + 1)) (fun i => if bvecParity x && !(bvecParity (bvecFlip x i)) then 1 else 0) =
                listSum (allFin (n + 1)) (fun _ => 1) := by
        apply listSum_congr
        intro i _
        rw [bvecParity_flip, hp]
        rfl
      rw [hc, listSum_const, allFin_length, hp]
      simp
    · have hpf : bvecParity x = false := Bool.eq_false_iff.mpr hp
      have hc : listSum (allFin (n + 1)) (fun i => if bvecParity x && !(bvecParity (bvecFlip x i)) then 1 else 0) =
                listSum (allFin (n + 1)) (fun _ => 0) := by
        apply listSum_congr
        intro i _
        rw [hpf]; rfl
      rw [hc, listSum_const, hpf]
      simp
  rw [hinner, listSum_mul_right]
  change cardSet (bvecParity (n := n + 1)) * (n + 1) = (n + 1) * 2 ^ n
  rw [cardSet_parity_succ, Nat.mul_comm]

def computesParity (n : Nat) (F : DMFormula n) : Prop :=
  ∀ x : BVec n, evalDM F x = bvecParity x

/-- **FLAGSHIP COROLLARY: Exact Ω(n²) De Morgan Formula Lower Bound for Parity (ALL n)**:
    Every De Morgan formula computing `n`-variable parity has leaf-size at least `n²`. -/
theorem khrapchenko_parity_n_sq : ∀ (n : Nat) (F : DMFormula n),
    computesParity n F → n * n ≤ formulaSize F
  | 0, _, _ => Nat.zero_le _
  | n + 1, F, hcomp => by
    have hk := khrapchenko_lower_bound_universal F
      (bvecParity (n := n + 1)) (fun x => !(bvecParity x))
      (fun x hx => by rw [hcomp x]; exact hx)
      (fun y hy => by rw [hcomp y]; simp at hy; exact hy)
    rw [edgeCount_parity_succ n, cardSet_parity_succ n, cardSet_not_parity_succ n] at hk
    have hpos : 0 < 2 ^ n * 2 ^ n := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hrearrL : (n + 1) * 2 ^ n * ((n + 1) * 2 ^ n) = (n + 1) * (n + 1) * (2 ^ n * 2 ^ n) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hrearrR : formulaSize F * 2 ^ n * 2 ^ n = formulaSize F * (2 ^ n * 2 ^ n) := by
      rw [Nat.mul_assoc]
    rw [hrearrL, hrearrR] at hk
    exact Nat.le_of_mul_le_mul_right hk hpos

-- Optimal matching quadratic upper bound for ALL powers of 2 (n = 2^k)
def bvecRangeParity {n : Nat} (x : BVec n) (v0 : Nat) : (w : Nat) → v0 + w ≤ n → Bool
  | 0, _ => false
  | w + 1, hw =>
    xor (bvecGet x ⟨v0, by omega⟩) (bvecRangeParity x (v0 + 1) w (by omega))

theorem bvecRangeParity_congr {n : Nat} (x : BVec n) :
    ∀ {v1 v2 w1 w2 : Nat} (h1 : v1 + w1 ≤ n) (h2 : v2 + w2 ≤ n),
    v1 = v2 → w1 = w2 → bvecRangeParity x v1 w1 h1 = bvecRangeParity x v2 w2 h2 := by
  intro v1 v2 w1 w2 h1 h2 hv hw
  subst hv; subst hw; rfl

theorem bvecRangeParity_add {n : Nat} (x : BVec n) (v0 w1 w2 : Nat) (hw : v0 + (w1 + w2) ≤ n) :
    bvecRangeParity x v0 (w1 + w2) hw =
    xor (bvecRangeParity x v0 w1 (by omega)) (bvecRangeParity x (v0 + w1) w2 (by omega)) := by
  induction w1 generalizing v0 with
  | zero =>
    simp [bvecRangeParity]
  | succ m ih =>
    have h1 : bvecRangeParity x v0 (m + 1 + w2) hw =
              bvecRangeParity x v0 ((m + w2) + 1) (by omega) :=
      bvecRangeParity_congr x hw (by omega) rfl (by omega)
    rw [h1]
    simp only [bvecRangeParity]
    rw [ih (v0 + 1) (by omega)]
    have h2 : bvecRangeParity x (v0 + 1 + m) w2 (by omega) =
              bvecRangeParity x (v0 + (m + 1)) w2 (by omega) :=
      bvecRangeParity_congr x (by omega) (by omega) (by omega) rfl
    rw [h2]
    cases bvecGet x ⟨v0, by omega⟩ <;>
      cases bvecRangeParity x (v0 + 1) m (by omega) <;>
      cases bvecRangeParity x (v0 + (m + 1)) w2 (by omega) <;> rfl

theorem bvecRangeParity_cons {n : Nat} (b : Bool) (v : BVec n) (v0 w : Nat) (hw : v0 + 1 + w ≤ n + 1) :
    bvecRangeParity (BVec.cons b v) (v0 + 1) w hw = bvecRangeParity v v0 w (by omega) := by
  induction w generalizing v0 with
  | zero => rfl
  | succ m ih =>
    simp only [bvecRangeParity, bvecGet]
    rw [ih (v0 + 1) (by omega)]

theorem bvecRangeParity_full : ∀ {n : Nat} (x : BVec n),
    bvecRangeParity x 0 n (by omega) = bvecParity x
  | 0, BVec.nil => rfl
  | n + 1, BVec.cons b v => by
    simp only [bvecRangeParity, bvecGet, bvecParity]
    rw [bvecRangeParity_cons b v 0 n (by omega), bvecRangeParity_full v]

def optParBlock {n : Nat} (v0 : Nat) : (k : Nat) → (v0 + 2 ^ k ≤ n) → Bool → DMFormula n
  | 0, hk, false => DMFormula.posLit ⟨v0, by simp at hk; omega⟩
  | 0, hk, true => DMFormula.negLit ⟨v0, by simp at hk; omega⟩
  | k + 1, hk, false =>
    let half := 2 ^ k
    have hpos : 0 < half := Nat.pow_pos (by omega)
    have hsplit : 2 ^ (k + 1) = half + half := by simp [half, Nat.pow_succ]; omega
    have hL : v0 + half ≤ n := by omega
    have hR : v0 + half + half ≤ n := by omega
    DMFormula.orF
      (DMFormula.andF (optParBlock v0 k hL false) (optParBlock (v0 + half) k hR true))
      (DMFormula.andF (optParBlock v0 k hL true) (optParBlock (v0 + half) k hR false))
  | k + 1, hk, true =>
    let half := 2 ^ k
    have hpos : 0 < half := Nat.pow_pos (by omega)
    have hsplit : 2 ^ (k + 1) = half + half := by simp [half, Nat.pow_succ]; omega
    have hL : v0 + half ≤ n := by omega
    have hR : v0 + half + half ≤ n := by omega
    DMFormula.orF
      (DMFormula.andF (optParBlock v0 k hL false) (optParBlock (v0 + half) k hR false))
      (DMFormula.andF (optParBlock v0 k hL true) (optParBlock (v0 + half) k hR true))

theorem optParBlock_size {n : Nat} (v0 : Nat) : ∀ (k : Nat) (hk : v0 + 2 ^ k ≤ n) (nf : Bool),
    formulaSize (optParBlock v0 k hk nf) = 2 ^ k * 2 ^ k
  | 0, _, false => rfl
  | 0, _, true => rfl
  | k + 1, hk, false => by
    simp only [optParBlock, formulaSize]
    rw [optParBlock_size v0 k _ false, optParBlock_size (v0 + 2 ^ k) k _ true,
        optParBlock_size v0 k _ true, optParBlock_size (v0 + 2 ^ k) k _ false]
    have hsp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hsp]
    simp only [Nat.add_mul, Nat.mul_add]
  | k + 1, hk, true => by
    simp only [optParBlock, formulaSize]
    rw [optParBlock_size v0 k _ false, optParBlock_size (v0 + 2 ^ k) k _ false,
        optParBlock_size v0 k _ true, optParBlock_size (v0 + 2 ^ k) k _ true]
    have hsp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hsp]
    simp only [Nat.add_mul, Nat.mul_add]

theorem optParBlock_eval {n : Nat} (x : BVec n) (v0 : Nat) :
    ∀ (k : Nat) (hk : v0 + 2 ^ k ≤ n) (nf : Bool),
    evalDM (optParBlock v0 k hk nf) x = xor nf (bvecRangeParity x v0 (2 ^ k) hk)
  | 0, hk, false => by
    simp [optParBlock, evalDM, bvecRangeParity]
  | 0, hk, true => by
    simp [optParBlock, evalDM, bvecRangeParity]
  | k + 1, hk, false => by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hL : v0 + 2 ^ k ≤ n := by omega
    have hR : v0 + 2 ^ k + 2 ^ k ≤ n := by omega
    simp only [optParBlock, evalDM]
    rw [optParBlock_eval x v0 k hL false, optParBlock_eval x (v0 + 2 ^ k) k hR true,
        optParBlock_eval x v0 k hL true, optParBlock_eval x (v0 + 2 ^ k) k hR false]
    have hr : bvecRangeParity x v0 (2 ^ (k + 1)) hk =
              bvecRangeParity x v0 (2 ^ k + 2 ^ k) (by omega) :=
      bvecRangeParity_congr x hk (by omega) rfl hsplit
    rw [hr, bvecRangeParity_add x v0 (2 ^ k) (2 ^ k) (by omega)]
    cases bvecRangeParity x v0 (2 ^ k) hL <;>
      cases bvecRangeParity x (v0 + 2 ^ k) (2 ^ k) hR <;> rfl
  | k + 1, hk, true => by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hL : v0 + 2 ^ k ≤ n := by omega
    have hR : v0 + 2 ^ k + 2 ^ k ≤ n := by omega
    simp only [optParBlock, evalDM]
    rw [optParBlock_eval x v0 k hL false, optParBlock_eval x (v0 + 2 ^ k) k hR false,
        optParBlock_eval x v0 k hL true, optParBlock_eval x (v0 + 2 ^ k) k hR true]
    have hr : bvecRangeParity x v0 (2 ^ (k + 1)) hk =
              bvecRangeParity x v0 (2 ^ k + 2 ^ k) (by omega) :=
      bvecRangeParity_congr x hk (by omega) rfl hsplit
    rw [hr, bvecRangeParity_add x v0 (2 ^ k) (2 ^ k) (by omega)]
    cases bvecRangeParity x v0 (2 ^ k) hL <;>
      cases bvecRangeParity x (v0 + 2 ^ k) (2 ^ k) hR <;> rfl

def optParityPow2 (k : Nat) : DMFormula (2 ^ k) :=
  optParBlock 0 k (by omega) false

/-- **SHARP MATCHING UPPER BOUND**: For every `k`, `optParityPow2 k` computes `PAR_{2^k}`
    with exact leaf-size `(2^k)²`, proving Khrapchenko's lower bound is SHARP! -/
theorem optParityPow2_computes (k : Nat) : computesParity (2 ^ k) (optParityPow2 k) := by
  intro x
  unfold optParityPow2
  rw [optParBlock_eval x 0 k (by omega) false, bvecRangeParity_full x]
  cases bvecParity x <;> rfl

theorem khrapchenko_parity_pow2_tight (k : Nat) :
    formulaSize (optParityPow2 k) = 2 ^ k * 2 ^ k :=
  optParBlock_size 0 k (by omega) false

-- Concrete Majority MAJ_3 Khrapchenko lower bound >= 4
def bvecWeight : {n : Nat} → BVec n → Nat
  | 0, BVec.nil => 0
  | _ + 1, BVec.cons b v => (if b then 1 else 0) + bvecWeight v

def maj3 (x : BVec 3) : Bool := decide (2 ≤ bvecWeight x)

theorem khrapchenko_maj3_ge_4 (F : DMFormula 3) (hcomp : ∀ x, evalDM F x = maj3 x) :
    4 ≤ formulaSize F := by
  let A : BVec 3 → Bool := fun x => decide (bvecWeight x = 2)
  let B : BVec 3 → Bool := fun x => decide (bvecWeight x = 1)
  have hA : ∀ x, A x = true → evalDM F x = true := by
    intro x hx; rw [hcomp x]; simp [A, maj3] at hx ⊢; omega
  have hB : ∀ y, B y = true → evalDM F y = false := by
    intro y hy; rw [hcomp y]; simp [B, maj3] at hy ⊢; omega
  have hk := khrapchenko_lower_bound_universal F A B hA hB
  have hca : cardSet A = 3 := by decide
  have hcb : cardSet B = 3 := by decide
  have hed : edgeCount A B = 6 := by decide
  rw [hca, hcb, hed] at hk
  omega

-- ============================================================================
-- SECTION 3: POST'S CLONES, FUNCTIONAL COMPLETENESS & SHANNON COUNTING BOUND
-- ============================================================================

inductive MonoFormula (n : Nat) : Type where
  | constF : Bool → MonoFormula n
  | varF : Fin n → MonoFormula n
  | andF : MonoFormula n → MonoFormula n → MonoFormula n
  | orF : MonoFormula n → MonoFormula n → MonoFormula n

def evalMono {n : Nat} : MonoFormula n → BVec n → Bool
  | MonoFormula.constF b, _ => b
  | MonoFormula.varF i, x => bvecGet x i
  | MonoFormula.andF f1 f2, x => evalMono f1 x && evalMono f2 x
  | MonoFormula.orF f1 f2, x => evalMono f1 x || evalMono f2 x

def bvecLe {n : Nat} (x y : BVec n) : Prop :=
  ∀ i : Fin n, bvecGet x i = true → bvecGet y i = true

theorem bvecLe_refl {n : Nat} (x : BVec n) : bvecLe x x := fun _ h => h

theorem bvecLe_trans {n : Nat} {x y z : BVec n} (h1 : bvecLe x y) (h2 : bvecLe y z) :
    bvecLe x z := fun i hi => h2 i (h1 i hi)

/-- Universal Monotone Clone Closure: every `{AND, OR, 0, 1}` formula is monotone. -/
theorem monotone_formula_preserves_le {n : Nat} (F : MonoFormula n) {x y : BVec n}
    (hle : bvecLe x y) (hx : evalMono F x = true) : evalMono F y = true := by
  induction F with
  | constF b => exact hx
  | varF i => exact hle i hx
  | andF f1 f2 ih1 ih2 =>
    simp [evalMono] at hx ⊢
    exact ⟨ih1 hx.1, ih2 hx.2⟩
  | orF f1 f2 ih1 ih2 =>
    simp [evalMono] at hx ⊢
    cases hx with
    | inl h1 => exact Or.inl (ih1 h1)
    | inr h2 => exact Or.inr (ih2 h2)

theorem not_not_monotone :
    ¬ ∃ F : MonoFormula 1, ∀ x : BVec 1, evalMono F x = !(bvecGet x ⟨0, by omega⟩) := by
  intro ⟨F, hF⟩
  let x0 : BVec 1 := BVec.cons false BVec.nil
  let x1 : BVec 1 := BVec.cons true BVec.nil
  have hle : bvecLe x0 x1 := by
    intro ⟨i, hi⟩ h
    match i with
    | 0 => exact Bool.noConfusion h
    | _ + 1 => omega
  have hx0 : evalMono F x0 = true := by rw [hF x0]; rfl
  have hx1 : evalMono F x1 = true := monotone_formula_preserves_le F hle hx0
  rw [hF x1] at hx1
  exact Bool.noConfusion hx1

theorem xor_not_monotone :
    ¬ ∃ F : MonoFormula 2, ∀ x : BVec 2, evalMono F x = bvecParity x := by
  intro ⟨F, hF⟩
  let x10 : BVec 2 := BVec.cons true (BVec.cons false BVec.nil)
  let x11 : BVec 2 := BVec.cons true (BVec.cons true BVec.nil)
  have hle : bvecLe x10 x11 := by
    intro ⟨i, hi⟩ h
    match i with
    | 0 => rfl
    | 1 => exact Bool.noConfusion h
    | _ + 2 => omega
  have h1 : evalMono F x10 = true := by rw [hF x10]; rfl
  have h2 : evalMono F x11 = true := monotone_formula_preserves_le F hle h1
  rw [hF x11] at h2
  exact Bool.noConfusion h2

theorem nand_not_monotone :
    ¬ ∃ F : MonoFormula 2, ∀ x : BVec 2,
      evalMono F x = !(bvecGet x ⟨0, by omega⟩ && bvecGet x ⟨1, by omega⟩) := by
  intro ⟨F, hF⟩
  let x00 : BVec 2 := BVec.cons false (BVec.cons false BVec.nil)
  let x11 : BVec 2 := BVec.cons true (BVec.cons true BVec.nil)
  have hle : bvecLe x00 x11 := by
    intro ⟨i, hi⟩ h
    match i with
    | 0 => exact Bool.noConfusion h
    | 1 => exact Bool.noConfusion h
    | _ + 2 => omega
  have h1 : evalMono F x00 = true := by rw [hF x00]; rfl
  have h2 : evalMono F x11 = true := monotone_formula_preserves_le F hle h1
  rw [hF x11] at h2
  exact Bool.noConfusion h2

-- Affine Clone Closure `{XOR, 0, 1}`
inductive AffineFormula (n : Nat) : Type where
  | constF : Bool → AffineFormula n
  | varF : Fin n → AffineFormula n
  | xorF : AffineFormula n → AffineFormula n → AffineFormula n

def evalAffine {n : Nat} : AffineFormula n → BVec n → Bool
  | AffineFormula.constF b, _ => b
  | AffineFormula.varF i, x => bvecGet x i
  | AffineFormula.xorF f1 f2, x => xor (evalAffine f1 x) (evalAffine f2 x)

def bvecXor : {n : Nat} → BVec n → BVec n → BVec n
  | 0, BVec.nil, BVec.nil => BVec.nil
  | _ + 1, BVec.cons a u, BVec.cons b v => BVec.cons (xor a b) (bvecXor u v)

theorem bvecGet_xor : {n : Nat} → (x y : BVec n) → (i : Fin n) →
    bvecGet (bvecXor x y) i = xor (bvecGet x i) (bvecGet y i)
  | 0, BVec.nil, BVec.nil, i => Fin.elim0 i
  | _ + 1, BVec.cons _ _, BVec.cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, BVec.cons _ u, BVec.cons _ v, ⟨k + 1, hk⟩ =>
    bvecGet_xor u v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Universal Affine Clone Invariant: every `{XOR, 0, 1}` formula satisfies
    `f(x ⊕ y ⊕ z) = f(x) ⊕ f(y) ⊕ f(z)`. -/
theorem affine_formula_xor_law {n : Nat} (F : AffineFormula n) (x y z : BVec n) :
    evalAffine F (bvecXor x (bvecXor y z)) =
    xor (evalAffine F x) (xor (evalAffine F y) (evalAffine F z)) := by
  induction F with
  | constF b =>
    simp [evalAffine]
  | varF i =>
    simp [evalAffine, bvecGet_xor]
  | xorF f1 f2 ih1 ih2 =>
    simp only [evalAffine, ih1, ih2]
    cases evalAffine f1 x <;> cases evalAffine f1 y <;> cases evalAffine f1 z <;>
      cases evalAffine f2 x <;> cases evalAffine f2 y <;> cases evalAffine f2 z <;> rfl

theorem and_not_affine :
    ¬ ∃ F : AffineFormula 2, ∀ x : BVec 2,
      evalAffine F x = (bvecGet x ⟨0, by omega⟩ && bvecGet x ⟨1, by omega⟩) := by
  intro ⟨F, hF⟩
  let x00 : BVec 2 := BVec.cons false (BVec.cons false BVec.nil)
  let x01 : BVec 2 := BVec.cons false (BVec.cons true BVec.nil)
  let x10 : BVec 2 := BVec.cons true (BVec.cons false BVec.nil)
  have hlaw := affine_formula_xor_law F x00 x01 x10
  rw [hF, hF, hF, hF] at hlaw
  exact Bool.noConfusion hlaw

theorem or_not_affine :
    ¬ ∃ F : AffineFormula 2, ∀ x : BVec 2,
      evalAffine F x = (bvecGet x ⟨0, by omega⟩ || bvecGet x ⟨1, by omega⟩) := by
  intro ⟨F, hF⟩
  let x00 : BVec 2 := BVec.cons false (BVec.cons false BVec.nil)
  let x01 : BVec 2 := BVec.cons false (BVec.cons true BVec.nil)
  let x10 : BVec 2 := BVec.cons true (BVec.cons false BVec.nil)
  have hlaw := affine_formula_xor_law F x00 x01 x10
  rw [hF, hF, hF, hF] at hlaw
  exact Bool.noConfusion hlaw

-- Functional completeness of {NAND} and {NOR} (Sheffer strokes)
inductive NandFormula (n : Nat) : Type where
  | varN : Fin n → NandFormula n
  | nandN : NandFormula n → NandFormula n → NandFormula n

def evalNand {n : Nat} : NandFormula n → BVec n → Bool
  | NandFormula.varN i, x => bvecGet x i
  | NandFormula.nandN a b, x => !(evalNand a x && evalNand b x)

def nandNot {n : Nat} (a : NandFormula n) : NandFormula n := NandFormula.nandN a a
def nandAnd {n : Nat} (a b : NandFormula n) : NandFormula n := nandNot (NandFormula.nandN a b)
def nandOr {n : Nat} (a b : NandFormula n) : NandFormula n := NandFormula.nandN (nandNot a) (nandNot b)

def dmToNand {n : Nat} : DMFormula n → NandFormula n
  | DMFormula.posLit k => NandFormula.varN k
  | DMFormula.negLit k => nandNot (NandFormula.varN k)
  | DMFormula.andF f1 f2 => nandAnd (dmToNand f1) (dmToNand f2)
  | DMFormula.orF f1 f2 => nandOr (dmToNand f1) (dmToNand f2)

theorem dmToNand_sound {n : Nat} (F : DMFormula n) (x : BVec n) :
    evalNand (dmToNand F) x = evalDM F x := by
  induction F with
  | posLit k => rfl
  | negLit k => simp [dmToNand, nandNot, evalNand, evalDM]
  | andF f1 f2 ih1 ih2 =>
    simp [dmToNand, nandAnd, nandNot, evalNand, evalDM, ih1, ih2]
  | orF f1 f2 ih1 ih2 =>
    simp [dmToNand, nandOr, nandNot, evalNand, evalDM, ih1, ih2]

inductive NorFormula (n : Nat) : Type where
  | varR : Fin n → NorFormula n
  | norR : NorFormula n → NorFormula n → NorFormula n

def evalNor {n : Nat} : NorFormula n → BVec n → Bool
  | NorFormula.varR i, x => bvecGet x i
  | NorFormula.norR a b, x => !(evalNor a x || evalNor b x)

def norNot {n : Nat} (a : NorFormula n) : NorFormula n := NorFormula.norR a a
def norOr {n : Nat} (a b : NorFormula n) : NorFormula n := norNot (NorFormula.norR a b)
def norAnd {n : Nat} (a b : NorFormula n) : NorFormula n := NorFormula.norR (norNot a) (norNot b)

def dmToNor {n : Nat} : DMFormula n → NorFormula n
  | DMFormula.posLit k => NorFormula.varR k
  | DMFormula.negLit k => norNot (NorFormula.varR k)
  | DMFormula.andF f1 f2 => norAnd (dmToNor f1) (dmToNor f2)
  | DMFormula.orF f1 f2 => norOr (dmToNor f1) (dmToNor f2)

theorem dmToNor_sound {n : Nat} (F : DMFormula n) (x : BVec n) :
    evalNor (dmToNor F) x = evalDM F x := by
  induction F with
  | posLit k => rfl
  | negLit k => simp [dmToNor, norNot, evalNor, evalDM]
  | andF f1 f2 ih1 ih2 =>
    simp [dmToNor, norAnd, norNot, evalNor, evalDM, ih1, ih2]
  | orF f1 f2 ih1 ih2 =>
    simp [dmToNor, norOr, norNot, evalNor, evalDM, ih1, ih2]

-- Universal Shannon Counting Lower Bound
def listFilterCount (L : List Nat) (M : Nat) : Nat :=
  (L.filter (fun x => decide (x < M))).length

theorem exists_nat_not_mem_of_length_lt :
    ∀ (M : Nat) (L : List Nat), L.length < M → ∃ k : Nat, k < M ∧ k ∉ L
  | 0, _, hlt => by omega
  | M + 1, L, hlt => by
    by_cases hM : M ∈ L
    · let L' := L.erase M
      have hpos : 0 < L.length := List.length_pos_of_mem hM
      have hlen : L'.length < M := by
        have he : L'.length = L.length - 1 := List.length_erase_of_mem hM
        omega
      obtain ⟨k, hkM, hkn⟩ := exists_nat_not_mem_of_length_lt M L' hlen
      refine ⟨k, Nat.lt_succ_of_lt hkM, ?_⟩
      intro hkL
      apply hkn
      have hne : k ≠ M := by omega
      exact (List.mem_erase_of_ne hne).mpr hkL
    · exact ⟨M, Nat.lt_succ_self M, hM⟩

def bvecToNat : {n : Nat} → BVec n → Nat
  | 0, BVec.nil => 0
  | n + 1, BVec.cons b v => (if b then 2 ^ n else 0) + bvecToNat v

theorem bvecToNat_lt : {n : Nat} → (x : BVec n) → bvecToNat x < 2 ^ n
  | 0, BVec.nil => by simp [bvecToNat]
  | n + 1, BVec.cons b v => by
    have ih := bvecToNat_lt v
    rw [bvecToNat, Nat.pow_succ]
    cases b <;> simp <;> omega

def tableBitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * tableBitsToNat bs

def natToTableBits : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, k => decide (k % 2 = 1) :: natToTableBits m (k / 2)

theorem tableBitsToNat_natToTableBits : ∀ (m k : Nat), k < 2 ^ m →
    tableBitsToNat (natToTableBits m k) = k
  | 0, k, hk => by simp at hk; simp [natToTableBits, tableBitsToNat, hk]
  | m + 1, k, hk => by
    have hdiv : k / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hk
      omega
    have ih := tableBitsToNat_natToTableBits m (k / 2) hdiv
    simp only [natToTableBits, tableBitsToNat, ih]
    by_cases hodd : k % 2 = 1
    · simp [hodd]; omega
    · have hev : k % 2 = 0 := by omega
      simp [hodd]; omega

def fnOfNatCode (n k : Nat) (x : BVec n) : Bool :=
  (k / 2 ^ (bvecToNat x)) % 2 = 1

theorem tableBitsToNat_map_allBVec_shift : ∀ (n shift k : Nat),
    tableBitsToNat ((allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat x)) % 2 = 1))) =
    (k / 2 ^ shift) % 2 ^ (2 ^ n)
  | 0, shift, k => by
    simp [allBVec, bvecToNat, tableBitsToNat]
    by_cases h : (k / 2 ^ shift) % 2 = 1
    · simp [h]
    · have h0 : (k / 2 ^ shift) % 2 = 0 := by omega
      simp [h0]
  | n + 1, shift, k => by
    simp only [allBVec, List.map_append, List.map_map]
    have happ : ∀ (l1 l2 : List Bool),
        tableBitsToNat (l1 ++ l2) = tableBitsToNat l1 + 2 ^ l1.length * tableBitsToNat l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [tableBitsToNat]
      | cons a as ih =>
        simp only [List.cons_append, List.length_cons, tableBitsToNat, ih, Nat.pow_succ]
        have hmul : 2 * (tableBitsToNat as + 2 ^ as.length * tableBitsToNat l2) =
                    2 * tableBitsToNat as + (2 ^ as.length * 2) * tableBitsToNat l2 := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ as.length)]
        omega
    rw [happ]
    have hlen : ((allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat (BVec.cons false x))) % 2 = 1))).length = 2 ^ n := by
      simp [allBVec_length]
    have hL : (allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat (BVec.cons false x))) % 2 = 1)) =
              (allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat x)) % 2 = 1)) := by
      simp [bvecToNat]
    have hR : (allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat (BVec.cons true x))) % 2 = 1)) =
              (allBVec n).map (fun x => decide ((k / 2 ^ ((shift + 2 ^ n) + bvecToNat x)) % 2 = 1)) := by
      congr 1; funext x; simp [bvecToNat, Nat.add_assoc]
    change tableBitsToNat ((allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat (BVec.cons false x))) % 2 = 1))) +
           2 ^ ((allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat (BVec.cons false x))) % 2 = 1))).length *
           tableBitsToNat ((allBVec n).map (fun x => decide ((k / 2 ^ (shift + bvecToNat (BVec.cons true x))) % 2 = 1))) =
           (k / 2 ^ shift) % 2 ^ (2 ^ (n + 1))
    rw [hlen, hL, hR]
    rw [tableBitsToNat_map_allBVec_shift n shift k]
    rw [tableBitsToNat_map_allBVec_shift n (shift + 2 ^ n) k]
    have hpow : 2 ^ (shift + 2 ^ n) = 2 ^ shift * 2 ^ (2 ^ n) := Nat.pow_add 2 shift (2 ^ n)
    have hpow2 : 2 ^ (2 ^ (n + 1)) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by
      rw [Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, hpow2]
    let q := k / 2 ^ shift
    let M := 2 ^ (2 ^ n)
    have hMpos : 0 < M := Nat.pow_pos (by omega)
    have h1 : q = M * (q / M) + q % M := (Nat.div_add_mod q M).symm
    have h2 : q / M = M * (q / M / M) + (q / M) % M := (Nat.div_add_mod (q / M) M).symm
    have hlt : q % M + M * ((q / M) % M) < M * M := by
      have ha : q % M < M := Nat.mod_lt q hMpos
      have hb : (q / M) % M < M := Nat.mod_lt (q / M) hMpos
      have hb1 : (q / M) % M + 1 ≤ M := hb
      have hmul : M * ((q / M) % M + 1) ≤ M * M := Nat.mul_le_mul_left M hb1
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have heq : q = M * M * (q / M / M) + (q % M + M * ((q / M) % M)) := by
      calc q = M * (M * (q / M / M) + (q / M) % M) + q % M := by rw [← h2]; exact h1
           _ = M * M * (q / M / M) + (q % M + M * ((q / M) % M)) := by
               rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    have hmod : q % (M * M) = q % M + M * ((q / M) % M) := by
      have hstep : (M * M * (q / M / M) + (q % M + M * ((q / M) % M))) % (M * M) =
                   q % M + M * ((q / M) % M) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [← heq] at hstep
      exact hstep
    exact hmod.symm

def fnCode {n : Nat} (f : BVec n → Bool) : Nat :=
  tableBitsToNat ((allBVec n).map f)

theorem fnCode_fnOfNatCode (n k : Nat) (hk : k < 2 ^ (2 ^ n)) :
    fnCode (fnOfNatCode n k) = k := by
  unfold fnCode fnOfNatCode
  have h := tableBitsToNat_map_allBVec_shift n 0 k
  simp only [Nat.zero_add, Nat.pow_zero, Nat.div_one] at h
  rw [Nat.mod_eq_of_lt hk] at h
  exact h

/-- **FLAGSHIP THEOREM: Universal Shannon Counting Lower Bound**:
    For ANY `n` and ANY list `L` of `< 2^(2^n)` Boolean functions on `{0,1}^n`,
    there exists a Boolean function `f : BVec n → Bool` distinct from EVERY `g ∈ L`. -/
theorem shannon_counting_lower_bound_universal (n : Nat) (L : List (BVec n → Bool))
    (hlen : L.length < 2 ^ (2 ^ n)) :
    ∃ f : BVec n → Bool, ∀ g, g ∈ L → ∃ x : BVec n, f x ≠ g x := by
  let codes := L.map fnCode
  have hclen : codes.length < 2 ^ (2 ^ n) := by simp [codes, hlen]
  obtain ⟨k, hk, hkn⟩ := exists_nat_not_mem_of_length_lt (2 ^ (2 ^ n)) codes hclen
  refine ⟨fnOfNatCode n k, ?_⟩
  intro g hg
  by_cases heq : ∀ x, fnOfNatCode n k x = g x
  · exfalso
    have hfun : fnOfNatCode n k = g := funext heq
    have hcode : fnCode g = k := by rw [← hfun, fnCode_fnOfNatCode n k hk]
    apply hkn
    rw [← hcode]
    exact List.mem_map_of_mem hg
  · exact Classical.not_forall.mp heq

theorem shannon_n3_size2_insufficient : 78 < 2 ^ (2 ^ 3) := by decide
theorem shannon_n4_size3_insufficient : 4232 < 2 ^ (2 ^ 4) := by decide
theorem shannon_n5_size6_insufficient : 1366808210 < 2 ^ (2 ^ 5) := by decide
theorem shannon_n5_nand5_insufficient : 145814540 < 2 ^ (2 ^ 5) := by decide

-- ============================================================================
-- SECTION 4: UNIVERSAL ODD-CHARGE TSEITIN UNSATISFIABILITY & HANDSHAKING LEMMA
-- ============================================================================

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩) (xorFin n (fun i => f i.succ))

theorem xorFin_zero (f : Fin 0 → Bool) : xorFin 0 f = false := rfl

theorem xorFin_congr : ∀ (n : Nat) (f g : Fin n → Bool),
    (∀ i, f i = g i) → xorFin n f = xorFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [xorFin, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [xorFin_congr n (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

theorem xorFin_const_false : ∀ n : Nat, xorFin n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by simp [xorFin, xorFin_const_false n]

theorem xorFin_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [xorFin]
    rw [xorFin_xor n (fun i => f i.succ) (fun i => g i.succ)]
    cases f ⟨0, Nat.zero_lt_succ n⟩ <;> cases g ⟨0, Nat.zero_lt_succ n⟩ <;>
      cases xorFin n (fun i => f i.succ) <;> cases xorFin n (fun i => g i.succ) <;> rfl

theorem xorFin_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Bool),
    xorFin m (fun i => xorFin n (fun j => f i j)) =
    xorFin n (fun j => xorFin m (fun i => f i j))
  | 0, n, _ => by
    simp [xorFin, xorFin_const_false]
  | m + 1, n, f => by
    simp only [xorFin]
    rw [xorFin_swap m n (fun i j => f i.succ j)]
    rw [← xorFin_xor]

theorem xorFin_indicator : ∀ (n : Nat) (u : Fin n) (b : Bool),
    xorFin n (fun v => if u = v then b else false) = b
  | 0, u, _ => Fin.elim0 u
  | n + 1, ⟨0, _⟩, b => by
    simp only [xorFin]
    have hrest : xorFin n (fun i => if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i.succ then b else false) = false := by
      rw [xorFin_congr n _ (fun _ => false) (fun i => by
        have hne : ¬ ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i.succ) := by
          intro h; have hv := congrArg Fin.val h; simp [Fin.succ] at hv
        exact ite_eq_right_iff.mpr (fun h => absurd h hne))]
      exact xorFin_const_false n
    rw [hrest]
    cases b <;> rfl
  | n + 1, ⟨k + 1, hk⟩, b => by
    simp only [xorFin]
    have hne : ¬ ((⟨k + 1, hk⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩) := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have h0 : (if (⟨k + 1, hk⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then b else false) = false :=
      ite_eq_right_iff.mpr (fun h => absurd h hne)
    have hrest : xorFin n (fun i => if (⟨k + 1, hk⟩ : Fin (n + 1)) = i.succ then b else false) =
                 xorFin n (fun i => if (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = i then b else false) := by
      apply xorFin_congr
      intro i
      by_cases hi : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = i
      · subst hi
        have hs : (⟨k + 1, hk⟩ : Fin (n + 1)) = Fin.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := rfl
        rw [ite_eq_left_iff.mpr (fun h => absurd hs h),
            ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · have hns : ¬ ((⟨k + 1, hk⟩ : Fin (n + 1)) = i.succ) := by
          intro h; apply hi
          have hv := congrArg Fin.val h; simp [Fin.succ] at hv
          exact Fin.ext hv
        rw [ite_eq_right_iff.mpr (fun h => absurd h hns),
            ite_eq_right_iff.mpr (fun h => absurd h hi)]
    rw [h0, hrest, xorFin_indicator n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ b]
    cases b <;> rfl

/-- Vertex parity in a finite graph `(V, E)` under edge assignment `x : Fin m → Bool`. -/
def vertexParity (V m : Nat) (E : Fin m → Fin V × Fin V) (x : Fin m → Bool) (v : Fin V) : Bool :=
  xorFin m (fun e =>
    let p := E e
    xor (if p.1 = v then x e else false) (if p.2 = v then x e else false))

/-- Universal Handshaking Parity Identity over GF(2):
    The XOR of vertex parities across all vertices is ALWAYS `false` (every edge contributes twice). -/
theorem tseitin_handshaking_xor_zero (V m : Nat) (E : Fin m → Fin V × Fin V) (x : Fin m → Bool) :
    xorFin V (vertexParity V m E x) = false := by
  unfold vertexParity
  rw [xorFin_swap]
  have hzero : xorFin m (fun e => xorFin V (fun v =>
      xor (if (E e).1 = v then x e else false) (if (E e).2 = v then x e else false))) =
      xorFin m (fun _ => false) := by
    apply xorFin_congr
    intro e
    rw [xorFin_xor, xorFin_indicator V (E e).1 (x e), xorFin_indicator V (E e).2 (x e)]
    cases x e <;> rfl
  rw [hzero, xorFin_const_false]

/-- **FLAGSHIP THEOREM: Universal Odd-Charge Tseitin Unsatisfiability**:
    For ANY finite graph `(V, E)` and ANY vertex charge `c : Fin V → Bool` with
    odd total charge `xorFin V c = true`, NO edge assignment satisfies all vertex parity equations. -/
theorem tseitin_odd_charge_unsat (V m : Nat) (E : Fin m → Fin V × Fin V)
    (c : Fin V → Bool) (hodd : xorFin V c = true) :
    ¬ ∃ x : Fin m → Bool, ∀ v : Fin V, vertexParity V m E x v = c v := by
  intro ⟨x, hx⟩
  have h1 : xorFin V (vertexParity V m E x) = xorFin V c := xorFin_congr V _ _ hx
  rw [tseitin_handshaking_xor_zero, hodd] at h1
  exact Bool.noConfusion h1

theorem tseitin_vertexParity_xor (V m : Nat) (E : Fin m → Fin V × Fin V)
    (x y : Fin m → Bool) (v : Fin V) :
    vertexParity V m E (fun e => xor (x e) (y e)) v =
    xor (vertexParity V m E x v) (vertexParity V m E y v) := by
  unfold vertexParity
  rw [← xorFin_xor]
  apply xorFin_congr
  intro e
  by_cases h1 : (E e).1 = v <;> by_cases h2 : (E e).2 = v <;>
    simp [h1, h2] <;> cases x e <;> cases y e <;> rfl

theorem tseitin_zero_charge_solvable (V m : Nat) (E : Fin m → Fin V × Fin V) :
    ∃ x : Fin m → Bool, ∀ v : Fin V, vertexParity V m E x v = false := by
  refine ⟨fun _ => false, fun v => ?_⟩
  unfold vertexParity
  have hc : xorFin m (fun e => xor (if (E e).1 = v then false else false)
                                   (if (E e).2 = v then false else false)) =
            xorFin m (fun _ => false) := by
    apply xorFin_congr; intro e; simp
  rw [hc, xorFin_const_false]

/-- Affine coset structure of Tseitin solution spaces over GF(2):
    If `x0` solves charge `c`, then `x` solves `c` iff `x ⊕ x0` lies in the cycle space. -/
theorem tseitin_coset_characterization (V m : Nat) (E : Fin m → Fin V × Fin V)
    (c : Fin V → Bool) (x0 x : Fin m → Bool)
    (hx0 : ∀ v, vertexParity V m E x0 v = c v) :
    (∀ v, vertexParity V m E x v = c v) ↔
    (∀ v, vertexParity V m E (fun e => xor (x e) (x0 e)) v = false) := by
  constructor
  · intro hx v
    rw [tseitin_vertexParity_xor, hx v, hx0 v]
    cases c v <;> rfl
  · intro hcyc v
    have h := hcyc v
    rw [tseitin_vertexParity_xor, hx0 v] at h
    cases hv : vertexParity V m E x v <;> cases hc : c v <;> simp [hv, hc] at h ⊢

-- ============================================================================
-- SECTION 5: UNIVERSAL PIGEONHOLE PRINCIPLE & PROPOSITIONAL PHP UNSATISFIABILITY
-- ============================================================================

def finRemove (n : Nat) (v w : Fin (n + 1)) (h : w ≠ v) : Fin n :=
  if hlt : w.val < v.val then
    ⟨w.val, by omega⟩
  else
    ⟨w.val - 1, by
      have hne : w.val ≠ v.val := fun hv => h (Fin.ext hv)
      omega⟩

theorem finRemove_inj (n : Nat) (v w1 w2 : Fin (n + 1)) (h1 : w1 ≠ v) (h2 : w2 ≠ v)
    (heq : finRemove n v w1 h1 = finRemove n v w2 h2) : w1 = w2 := by
  have hval := congrArg Fin.val heq
  have hne1 : w1.val ≠ v.val := fun hv => h1 (Fin.ext hv)
  have hne2 : w2.val ≠ v.val := fun hv => h2 (Fin.ext hv)
  unfold finRemove at hval
  by_cases c1 : w1.val < v.val <;> by_cases c2 : w2.val < v.val
  · simp [c1, c2] at hval; exact Fin.ext hval
  · simp [c1, c2] at hval; omega
  · simp [c1, c2] at hval; omega
  · simp [c1, c2] at hval; exact Fin.ext (by omega)

/-- **FLAGSHIP THEOREM: Universal Pigeonhole Principle**:
    For ALL `n` and ANY `f : Fin (n + 1) → Fin n`, two distinct pigeons share a hole. -/
theorem pigeonhole_unsat_universal :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    by_cases hhit : ∃ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
    · obtain ⟨i, hi⟩ := hhit
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp [last] at hv
      omega
    · have hne : ∀ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last := by
        intro i heq; exact hhit ⟨i, heq⟩
      let g : Fin (n + 1) → Fin n :=
        fun i => finRemove n (f last) (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne i)
      obtain ⟨i, j, hij, hgij⟩ := pigeonhole_unsat_universal n g
      have hfij : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        finRemove_inj n (f last) _ _ (hne i) (hne j) hgij
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, hfij⟩
      intro heq
      apply hij
      exact Fin.ext (congrArg (fun x : Fin (n + 2) => x.val) heq)

theorem pigeonhole_no_injective (n : Nat) (f : Fin (n + 1) → Fin n) :
    ¬ (∀ i j : Fin (n + 1), f i = f j → i = j) := by
  intro hinj
  obtain ⟨i, j, hne, heq⟩ := pigeonhole_unsat_universal n f
  exact hne (hinj i j heq)

/-- Propositional Matrix Pigeonhole Unsatisfiability (`PHP_n^{n+1}` UNSAT for ALL `n`):
    If every pigeon occupies at least one hole, two distinct pigeons must share a hole. -/
theorem php_cnf_unsat_universal (n : Nat) (M : Fin (n + 1) → Fin n → Bool)
    (hpigeons : ∀ i : Fin (n + 1), ∃ j : Fin n, M i j = true) :
    ∃ (j : Fin n) (i1 i2 : Fin (n + 1)), i1 ≠ i2 ∧ M i1 j = true ∧ M i2 j = true := by
  let f : Fin (n + 1) → Fin n := fun i => Classical.choose (hpigeons i)
  have hf : ∀ i, M i (f i) = true := fun i => Classical.choose_spec (hpigeons i)
  obtain ⟨i1, i2, hne, heq⟩ := pigeonhole_unsat_universal n f
  refine ⟨f i1, i1, i2, hne, hf i1, ?_⟩
  rw [heq]
  exact hf i2

/-- Every injective `f : Fin n → Fin n` is surjective (`PHP_n^n` bijectivity). -/
theorem fin_surjective_of_injective : ∀ (n : Nat) (f : Fin n → Fin n),
    (∀ i j, f i = f j → i = j) → ∀ y : Fin n, ∃ x : Fin n, f x = y
  | 0, _, _, y => Fin.elim0 y
  | n + 1, f, hinj, y => by
    by_cases hhit : ∃ x : Fin (n + 1), f x = y
    · exact hhit
    · exfalso
      have hne : ∀ x : Fin (n + 1), f x ≠ y := fun x hx => hhit ⟨x, hx⟩
      let g : Fin (n + 1) → Fin n := fun x => finRemove n y (f x) (hne x)
      obtain ⟨i, j, hij, hgij⟩ := pigeonhole_unsat_universal n g
      have hfij : f i = f j := finRemove_inj n y (f i) (f j) (hne i) (hne j) hgij
      exact hij (hinj i j hfij)

/-- In `PHP_n^n`, satisfying pigeon clauses + hole clauses forces EVERY pigeon into
    at most 1 hole (so valid assignments are strictly permutations, explaining `|PHP_n^n| = n!`). -/
theorem php_nn_matrix_unique_hole (n : Nat) (M : Fin n → Fin n → Bool)
    (hpigeons : ∀ i : Fin n, ∃ j : Fin n, M i j = true)
    (hholes : ∀ (j : Fin n) (i1 i2 : Fin n), M i1 j = true → M i2 j = true → i1 = i2) :
    ∀ (i : Fin n) (j1 j2 : Fin n), M i j1 = true → M i j2 = true → j1 = j2 := by
  let f : Fin n → Fin n := fun i => Classical.choose (hpigeons i)
  have hf : ∀ i, M i (f i) = true := fun i => Classical.choose_spec (hpigeons i)
  have hinj : ∀ a b, f a = f b → a = b := fun a b hab =>
    hholes (f a) a b (hf a) (by rw [hab]; exact hf b)
  have hsurj := fin_surjective_of_injective n f hinj
  intro i j1 j2 h1 h2
  obtain ⟨k1, hk1⟩ := hsurj j1
  obtain ⟨k2, hk2⟩ := hsurj j2
  have eq1 : i = k1 := hholes j1 i k1 h1 (by rw [← hk1]; exact hf k1)
  have eq2 : i = k2 := hholes j2 i k2 h2 (by rw [← hk2]; exact hf k2)
  rw [← hk1, ← hk2, ← eq1, ← eq2]

-- ============================================================================
-- SECTION 6: DE MORGAN DUALITY, PROPOSITIONAL LAWS & TSEITIN 3-SAT EQUISAT
-- ============================================================================

def dmNeg {n : Nat} : DMFormula n → DMFormula n
  | DMFormula.posLit k => DMFormula.negLit k
  | DMFormula.negLit k => DMFormula.posLit k
  | DMFormula.andF f1 f2 => DMFormula.orF (dmNeg f1) (dmNeg f2)
  | DMFormula.orF f1 f2 => DMFormula.andF (dmNeg f1) (dmNeg f2)

theorem dmNeg_involutive {n : Nat} (F : DMFormula n) : dmNeg (dmNeg F) = F := by
  induction F with
  | posLit _ => rfl
  | negLit _ => rfl
  | andF _ _ ih1 ih2 => simp [dmNeg, ih1, ih2]
  | orF _ _ ih1 ih2 => simp [dmNeg, ih1, ih2]

theorem formulaSize_dmNeg {n : Nat} (F : DMFormula n) : formulaSize (dmNeg F) = formulaSize F := by
  induction F with
  | posLit _ => rfl
  | negLit _ => rfl
  | andF _ _ ih1 ih2 => simp [dmNeg, formulaSize, ih1, ih2]
  | orF _ _ ih1 ih2 => simp [dmNeg, formulaSize, ih1, ih2]

theorem evalDM_dmNeg {n : Nat} (F : DMFormula n) (x : BVec n) :
    evalDM (dmNeg F) x = !(evalDM F x) := by
  induction F with
  | posLit _ => rfl
  | negLit _ => simp [dmNeg, evalDM]
  | andF _ _ ih1 ih2 =>
    simp [dmNeg, evalDM, ih1, ih2]
  | orF _ _ ih1 ih2 =>
    simp [dmNeg, evalDM, ih1, ih2]

theorem dm_and_comm {n : Nat} (F1 F2 : DMFormula n) (x : BVec n) :
    evalDM (DMFormula.andF F1 F2) x = evalDM (DMFormula.andF F2 F1) x := by
  simp [evalDM, Bool.and_comm]

theorem dm_or_comm {n : Nat} (F1 F2 : DMFormula n) (x : BVec n) :
    evalDM (DMFormula.orF F1 F2) x = evalDM (DMFormula.orF F2 F1) x := by
  simp [evalDM, Bool.or_comm]

theorem dm_distrib_and_or {n : Nat} (F1 F2 F3 : DMFormula n) (x : BVec n) :
    evalDM (DMFormula.andF F1 (DMFormula.orF F2 F3)) x =
    evalDM (DMFormula.orF (DMFormula.andF F1 F2) (DMFormula.andF F1 F3)) x := by
  simp [evalDM]; cases evalDM F1 x <;> cases evalDM F2 x <;> cases evalDM F3 x <;> rfl

theorem dm_absorption_and_or {n : Nat} (F1 F2 : DMFormula n) (x : BVec n) :
    evalDM (DMFormula.andF F1 (DMFormula.orF F1 F2)) x = evalDM F1 x := by
  simp only [evalDM]; cases evalDM F1 x <;> cases evalDM F2 x <;> rfl

theorem dm_tautology_unsat_dual {n : Nat} (F : DMFormula n) :
    (∀ x, evalDM F x = true) ↔ (∀ x, evalDM (dmNeg F) x = false) := by
  constructor
  · intro h x; rw [evalDM_dmNeg, h x]; rfl
  · intro h x; have hx := h x; rw [evalDM_dmNeg] at hx; cases hv : evalDM F x <;> simp [hv] at hx ⊢

-- CNF & Tseitin 3-SAT gate semantics
def cnfNot (x z : Bool) : Bool := (!x || !z) && (x || z)
def cnfAnd (x y z : Bool) : Bool := (!x || !y || z) && (x || !z) && (y || !z)
def cnfOr (x y z : Bool) : Bool := (x || y || !z) && (!x || z) && (!y || z)
def cnfXor (x y z : Bool) : Bool :=
  (!x || !y || !z) && (x || y || !z) && (x || !y || z) && (!x || y || z)
def cnfNand (x y z : Bool) : Bool := (!x || !y || !z) && (x || z) && (y || z)

theorem tseitin_not_3sat_equiv (x z : Bool) :
    cnfNot x z = true ↔ z = !x := by
  cases x <;> cases z <;> decide

theorem tseitin_and_3sat_equiv (x y z : Bool) :
    cnfAnd x y z = true ↔ z = (x && y) := by
  cases x <;> cases y <;> cases z <;> decide

theorem tseitin_or_3sat_equiv (x y z : Bool) :
    cnfOr x y z = true ↔ z = (x || y) := by
  cases x <;> cases y <;> cases z <;> decide

theorem tseitin_xor_3sat_equiv (x y z : Bool) :
    cnfXor x y z = true ↔ z = xor x y := by
  cases x <;> cases y <;> cases z <;> decide

theorem tseitin_nand_3sat_equiv (x y z : Bool) :
    cnfNand x y z = true ↔ z = !(x && y) := by
  cases x <;> cases y <;> cases z <;> decide

theorem tseitin_circuit_xor_and_equisat (a b c z : Bool) :
    (∃ w : Bool, cnfXor a b w = true ∧ cnfAnd w c z = true) ↔ z = (xor a b && c) := by
  constructor
  · intro ⟨w, hw, hz⟩
    rw [tseitin_xor_3sat_equiv] at hw
    rw [tseitin_and_3sat_equiv] at hz
    rw [hz, hw]
  · intro hz
    refine ⟨xor a b, ?_, ?_⟩
    · exact (tseitin_xor_3sat_equiv a b (xor a b)).mpr rfl
    · exact (tseitin_and_3sat_equiv (xor a b) c z).mpr hz

-- Propositional logic classical tautologies
theorem prop_peirce (P Q : Prop) : ((P → Q) → P) → P := by
  intro h
  by_cases hp : P
  · exact hp
  · exact h (fun hp' => absurd hp' hp)

theorem prop_contraposition (P Q : Prop) : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  · intro h hnq hp; exact hnq (h hp)
  · intro h hp
    by_cases hq : Q
    · exact hq
    · exact absurd hp (h hq)

theorem prop_demorgan_not_or (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  · intro h; exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩
  · intro ⟨hnp, hnq⟩ hpq
    cases hpq with
    | inl hp => exact hnp hp
    | inr hq => exact hnq hq

theorem prop_demorgan_not_and (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  constructor
  · intro h
    by_cases hp : P
    · exact Or.inr (fun hq => h ⟨hp, hq⟩)
    · exact Or.inl hp
  · intro h ⟨hp, hq⟩
    cases h with
    | inl hnp => exact hnp hp
    | inr hnq => exact hnq hq

-- ============================================================================
-- SECTION 7: 20 FORMAL BROKEN-MODEL NEGATIVE CONTROL THEOREMS (neg_ctrl_*)
-- ============================================================================

theorem neg_ctrl_01_lawvere_no_surjection_bool :
    ¬ ∃ f : Bool → Bool → Bool, ∀ g : Bool → Bool, ∃ a, f a = g := by
  intro ⟨f, hf⟩; exact cantor_no_surjection f hf

theorem neg_ctrl_02_lawvere_no_surjection_nat :
    ¬ ∃ f : Nat → Nat → Bool, ∀ g : Nat → Bool, ∃ a, f a = g := by
  intro ⟨f, hf⟩; exact cantor_no_surjection f hf

theorem neg_ctrl_03_lawvere_fin3_fixed_point_free :
    ¬ ∃ f : Fin 2 → Fin 2 → Fin 3, ∀ g : Fin 2 → Fin 3, ∃ a, f a = g := by
  intro ⟨f, hf⟩; exact lawvere_fin3_obstruction f hf

theorem neg_ctrl_04_russell_nat_membership_impossible :
    ¬ ∃ mem : Nat → Nat → Prop, ∀ P : Nat → Prop, ∃ s, ∀ x, mem s x ↔ P x :=
  russell_paradox

theorem neg_ctrl_05_khrapchenko_par2_size3_impossible :
    ¬ ∃ F : DMFormula 2, computesParity 2 F ∧ formulaSize F ≤ 3 := by
  intro ⟨F, hcomp, hsz⟩
  have hlb := khrapchenko_parity_n_sq 2 F hcomp
  omega

theorem neg_ctrl_06_khrapchenko_par4_size15_impossible :
    ¬ ∃ F : DMFormula 4, computesParity 4 F ∧ formulaSize F ≤ 15 := by
  intro ⟨F, hcomp, hsz⟩
  have hlb := khrapchenko_parity_n_sq 4 F hcomp
  omega

theorem neg_ctrl_07_khrapchenko_par8_size63_impossible :
    ¬ ∃ F : DMFormula 8, computesParity 8 F ∧ formulaSize F ≤ 63 := by
  intro ⟨F, hcomp, hsz⟩
  have hlb := khrapchenko_parity_n_sq 8 F hcomp
  omega

theorem neg_ctrl_08_khrapchenko_par12_size143_impossible :
    ¬ ∃ F : DMFormula 12, computesParity 12 F ∧ formulaSize F ≤ 143 := by
  intro ⟨F, hcomp, hsz⟩
  have hlb := khrapchenko_parity_n_sq 12 F hcomp
  omega

theorem neg_ctrl_09_khrapchenko_maj3_size3_impossible :
    ¬ ∃ F : DMFormula 3, (∀ x, evalDM F x = maj3 x) ∧ formulaSize F ≤ 3 := by
  intro ⟨F, hcomp, hsz⟩
  have hlb := khrapchenko_maj3_ge_4 F hcomp
  omega

theorem neg_ctrl_10_not_in_monotone_clone_impossible :
    ¬ ∃ F : MonoFormula 1, ∀ x : BVec 1, evalMono F x = !(bvecGet x ⟨0, by omega⟩) :=
  not_not_monotone

theorem neg_ctrl_11_xor_in_monotone_clone_impossible :
    ¬ ∃ F : MonoFormula 2, ∀ x : BVec 2, evalMono F x = bvecParity x :=
  xor_not_monotone

theorem neg_ctrl_12_and_in_affine_clone_impossible :
    ¬ ∃ F : AffineFormula 2, ∀ x : BVec 2,
      evalAffine F x = (bvecGet x ⟨0, by omega⟩ && bvecGet x ⟨1, by omega⟩) :=
  and_not_affine

theorem neg_ctrl_13_or_in_affine_clone_impossible :
    ¬ ∃ F : AffineFormula 2, ∀ x : BVec 2,
      evalAffine F x = (bvecGet x ⟨0, by omega⟩ || bvecGet x ⟨1, by omega⟩) :=
  or_not_affine

theorem neg_ctrl_14_shannon_n3_size2_cover_impossible :
    ¬ ∃ L : List (BVec 3 → Bool), L.length = 78 ∧ ∀ f : BVec 3 → Bool, ∃ g, g ∈ L ∧ ∀ x, f x = g x := by
  intro ⟨L, hlen, hcov⟩
  have hlt : L.length < 2 ^ (2 ^ 3) := by rw [hlen]; decide
  obtain ⟨f, hf⟩ := shannon_counting_lower_bound_universal 3 L hlt
  obtain ⟨g, hg, hfg⟩ := hcov f
  obtain ⟨x, hx⟩ := hf g hg
  exact hx (hfg x)

theorem neg_ctrl_15_shannon_n5_size6_bound_impossible :
    ¬ (2 ^ (2 ^ 5) ≤ 1366808210) := by
  decide

theorem neg_ctrl_16_php3_2_injective_impossible :
    ¬ ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j := by
  intro ⟨f, hf⟩; exact pigeonhole_no_injective 2 f hf

theorem neg_ctrl_17_php5_4_injective_impossible :
    ¬ ∃ f : Fin 5 → Fin 4, ∀ i j : Fin 5, f i = f j → i = j := by
  intro ⟨f, hf⟩; exact pigeonhole_no_injective 4 f hf

def k4Edges : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨3, by omega⟩)
  | ⟨3, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | ⟨4, _⟩ => (⟨1, by omega⟩, ⟨3, by omega⟩)
  | ⟨5, _⟩ => (⟨2, by omega⟩, ⟨3, by omega⟩)

def k4OddCharge : Fin 4 → Bool
  | ⟨0, _⟩ => true
  | ⟨_ + 1, _⟩ => false

theorem neg_ctrl_18_tseitin_k4_odd_charge_sat_impossible :
    ¬ ∃ x : Fin 6 → Bool, ∀ v : Fin 4, vertexParity 4 6 k4Edges x v = k4OddCharge v :=
  tseitin_odd_charge_unsat 4 6 k4Edges k4OddCharge (by decide)

def triEdges : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | ⟨1, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | ⟨2, _⟩ => (⟨2, by omega⟩, ⟨0, by omega⟩)

def triOddCharge : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

theorem neg_ctrl_19_tseitin_triangle_odd_charge_sat_impossible :
    ¬ ∃ x : Fin 3 → Bool, ∀ v : Fin 3, vertexParity 3 3 triEdges x v = triOddCharge v :=
  tseitin_odd_charge_unsat 3 3 triEdges triOddCharge (by decide)

/-- Tampered Tseitin XOR 3-CNF (dropping the first clause `¬x ∨ ¬y ∨ ¬z`) is UNSOUND:
    it falsely accepts `(x=true, y=true, z=true)` even though `true ≠ xor true true`. -/
def cnfXorTampered (x y z : Bool) : Bool :=
  (x || y || !z) && (x || !y || z) && (!x || y || z)

theorem neg_ctrl_20_tampered_tseitin_xor_clause_unsound :
    ¬ (∀ x y z : Bool, cnfXorTampered x y z = true ↔ z = xor x y) := by
  intro h
  have h1 := (h true true true).mp (by decide)
  exact Bool.noConfusion h1

end LogicLawvereKhrapchenko
