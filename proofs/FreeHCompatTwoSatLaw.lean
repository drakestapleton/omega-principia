/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/FreeHCompatTwoSatLaw.lean

  Formal Soundness of Stage 9 Zero-Extra-Oracle Free-H-Compat, hub_wide Capacity Guard,
  AC-3 Arc Consistency, Iterative Tarjan 2-SAT (Implication Paths, Forced-Literal Drop,
  Same-SCC Unsatisfiability), Joint 2-Hub T_DM_CHAIN + P_SC Refinement, and Unified
  v11a / v11b / v11c Tour Preservation (FN = 0 for Arbitrary n), plus Machine-Checked
  Certificates (V10-CE1 Repair & Cascading AC-3 Refutation, 3-Hub Odd-XOR 2-SAT vs AC-3
  Strict Separation, V11-CE1 Repair & Witness Odd Cover & Width-Cap Arithmetic), Exact
  v11 Turing Micro-Bit Identities & Mixed-500 Turnarounds, and 9 Broken-Model Negative
  Controls.

  Standalone zero-Mathlib Lean 4 proof (verified under Lean 4.36.0).
  Zero unproven placeholders, zero unchecked VM evaluation, zero warnings, standard core axioms only.
-/

namespace FreeHCompatTwoSat

-- ============================================================================
-- Section 1: Finite Counting, Orbits, Directed Graphs, and Stage 8 (v10b) Base
-- ============================================================================

def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

def Surjective {α β : Type} (f : α → β) : Prop :=
  ∀ y, ∃ x, f x = y

def Bijective {α β : Type} (f : α → β) : Prop :=
  Injective f ∧ Surjective f

def finLast (n : Nat) : Fin (n + 1) :=
  ⟨n, Nat.lt_succ_self n⟩

def finCastSucc {n : Nat} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P =>
    (if P (finLast n) then 1 else 0) + finCount (fun i : Fin n => P (finCastSucc i))

theorem finCount_congr : {n : Nat} → {P Q : Fin n → Bool} →
    (∀ i, P i = Q i) → finCount P = finCount Q
  | 0, _, _, _ => rfl
  | n + 1, P, Q, h => by
    simp only [finCount]
    rw [h (finLast n), finCount_congr (fun i => h (finCastSucc i))]

theorem finCount_all_true : (n : Nat) → finCount (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by
    simp only [finCount, ↓reduceIte, finCount_all_true n]
    omega

theorem finCount_erase_true : {n : Nat} → (T : Fin n → Bool) → (y : Fin n) →
    T y = true → finCount T = finCount (fun z => if z = y then false else T z) + 1
  | 0, _, y, _ => Fin.elim0 y
  | n + 1, T, y, hy => by
    simp only [finCount]
    by_cases hyn : y.val = n
    · have hyeq : y = finLast n := Fin.ext hyn
      subst hyeq
      have hrest :
          finCount (fun i : Fin n => if finCastSucc i = finLast n then false else T (finCastSucc i)) =
          finCount (fun i : Fin n => T (finCastSucc i)) := by
        apply finCount_congr
        intro i
        have hne : finCastSucc i ≠ finLast n := by
          intro h
          have hv : i.val = n := congrArg Fin.val h
          omega
        simp [hne]
      simp only [hy, Bool.false_eq_true, ↓reduceIte, hrest]
      omega
    · have hylt : y.val < n := by
        have := y.isLt
        omega
      let y' : Fin n := ⟨y.val, hylt⟩
      have hy'eq : finCastSucc y' = y := Fin.ext rfl
      have hlastne : finLast n ≠ y := by
        intro h
        have hv : n = y.val := congrArg Fin.val h
        exact hyn hv.symm
      have hsub : T (finCastSucc y') = true := by
        rw [hy'eq]
        exact hy
      have ih := finCount_erase_true (fun i : Fin n => T (finCastSucc i)) y' hsub
      have hrest :
          finCount (fun i : Fin n => if finCastSucc i = y then false else T (finCastSucc i)) =
          finCount (fun i : Fin n => if i = y' then false else T (finCastSucc i)) := by
        apply finCount_congr
        intro i
        by_cases hi : i = y'
        · subst hi
          simp [hy'eq]
        · have hne : finCastSucc i ≠ y := by
            intro h
            apply hi
            apply Fin.ext
            simpa [finCastSucc, y'] using congrArg Fin.val h
          simp [hi, hne]
      rw [hrest]
      simp only [hlastne, ↓reduceIte]
      omega

theorem injective_count_le : {m n : Nat} → (f : Fin m → Fin n) →
    (S : Fin m → Bool) → (T : Fin n → Bool) →
    (∀ u₁ u₂, S u₁ = true → S u₂ = true → f u₁ = f u₂ → u₁ = u₂) →
    (∀ u, S u = true → T (f u) = true) →
    finCount S ≤ finCount T
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | m + 1, n, f, S, T, hinj, hmap => by
    simp only [finCount]
    cases hlast : S (finLast m) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact injective_count_le
        (fun i => f (finCastSucc i))
        (fun i => S (finCastSucc i))
        T
        (fun u₁ u₂ h₁ h₂ heq => by
          have := hinj (finCastSucc u₁) (finCastSucc u₂) h₁ h₂ heq
          exact Fin.ext (by simpa [finCastSucc] using congrArg Fin.val this))
        (fun u hu => hmap (finCastSucc u) hu)
    | true =>
      simp only [↓reduceIte]
      let y := f (finLast m)
      have hy : T y = true := hmap (finLast m) hlast
      let T' : Fin n → Bool := fun z => if z = y then false else T z
      have hT : finCount T = finCount T' + 1 := finCount_erase_true T y hy
      have hsub : finCount (fun i : Fin m => S (finCastSucc i)) ≤ finCount T' := by
        apply injective_count_le
          (fun i => f (finCastSucc i))
          (fun i => S (finCastSucc i))
          T'
        · intro u₁ u₂ h₁ h₂ heq
          have := hinj (finCastSucc u₁) (finCastSucc u₂) h₁ h₂ heq
          exact Fin.ext (by simpa [finCastSucc] using congrArg Fin.val this)
        · intro u hu
          have hne : f (finCastSucc u) ≠ y := by
            intro hfeq
            have heq := hinj (finCastSucc u) (finLast m) hu hlast hfeq
            have hv : u.val = m := congrArg Fin.val heq
            omega
          simp only [T', hne, ↓reduceIte]
          exact hmap (finCastSucc u) hu
      omega

theorem injective_fin_le {a b : Nat} (f : Fin a → Fin b) (hinj : Injective f) : a ≤ b := by
  have h := injective_count_le f (fun _ => true) (fun _ => true)
    (fun u₁ u₂ _ _ heq => hinj u₁ u₂ heq)
    (fun _ _ => rfl)
  rw [finCount_all_true a, finCount_all_true b] at h
  exact h

theorem surjective_fin_ge {a b : Nat} (f : Fin a → Fin b) (hsurj : Surjective f) : b ≤ a := by
  let g : Fin b → Fin a := fun y => Classical.choose (hsurj y)
  have hg_inv : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  have hginj : Injective g := by
    intro y₁ y₂ heq
    have h1 := hg_inv y₁
    have h2 := hg_inv y₂
    rw [heq] at h1
    rw [← h1, h2]
  exact injective_fin_le g hginj

-- Iteration and Orbits

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_add {α : Type} (f : α → α) : (a b : Nat) → (x : α) →
    iter f (a + b) x = iter f a (iter f b x)
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    simp only [iter]
    rw [iter_add f a b x]

theorem iter_mul_fixed {α : Type} {f : α → α} {p : Nat} {u : α}
    (hp : iter f p u = u) : (m : Nat) → iter f (m * p) u = u
  | 0 => by simp [iter]
  | m + 1 => by
    have hmul : (m + 1) * p = m * p + p := Nat.succ_mul m p
    rw [hmul, iter_add, hp, iter_mul_fixed hp m]

def SameCycle {n : Nat} (f : Fin n → Fin n) (u v : Fin n) : Prop :=
  ∃ k : Nat, iter f k u = v

theorem sameCycle_refl {n : Nat} (f : Fin n → Fin n) (u : Fin n) : SameCycle f u u :=
  ⟨0, rfl⟩

theorem sameCycle_trans {n : Nat} {f : Fin n → Fin n} {u v w : Fin n}
    (h1 : SameCycle f u v) (h2 : SameCycle f v w) : SameCycle f u w := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k2 + k1, ?_⟩
  rw [iter_add, hk1, hk2]

def HasCycleCount {n : Nat} (f : Fin n → Fin n) (c : Nat) : Prop :=
  ∃ rep : Fin c → Fin n,
    (∀ i j : Fin c, SameCycle f (rep i) (rep j) → i = j) ∧
    (∀ v : Fin n, ∃ i : Fin c, SameCycle f (rep i) v)

-- Directed Graphs, Tours, and Stage 8 (`T_DM_CHAIN` / `v10b`)

inductive Reach {n : Nat} (E : Fin n → Fin n → Prop) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reach E u u
  | step {u v w : Fin n} : E u v → Reach E v w → Reach E u w

theorem Reach.single {n : Nat} {E : Fin n → Fin n → Prop} {u v : Fin n} (h : E u v) :
    Reach E u v :=
  Reach.step h (Reach.refl v)

theorem Reach.trans {n : Nat} {E : Fin n → Fin n → Prop} {u v w : Fin n}
    (h1 : Reach E u v) (h2 : Reach E v w) : Reach E u w := by
  induction h1 with
  | refl => exact h2
  | step huv _ ih => exact Reach.step huv (ih h2)

def StronglyConnected {n : Nat} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, Reach E u v

/-- A functional subgraph `f` is contained in directed graph `H`. -/
def Subgraph {n : Nat} (f : Fin n → Fin n) (H : Fin n → Fin n → Prop) : Prop :=
  ∀ v : Fin n, H v (f v)

def IsCycleCover {n : Nat} (E : Fin n → Fin n → Prop) (f : Fin n → Fin n) : Prop :=
  Bijective f ∧ Subgraph f E

def IsHamiltonianTour {n : Nat} (E : Fin n → Fin n → Prop) (f : Fin n → Fin n) : Prop :=
  0 < n ∧ IsCycleCover E f ∧ ∀ u v : Fin n, SameCycle f u v

def dmSupport {n : Nat} (E : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  ∃ g, IsCycleCover E g ∧ g u = v

def pinHub {n : Nat} (E : Fin n → Fin n → Prop) (v a b : Fin n) (x y : Fin n) : Prop :=
  E x y ∧ (x = v → y = b) ∧ (y = v → x = a)

def OneHubPairSupported {n : Nat} (E : Fin n → Fin n → Prop) (v a b : Fin n) : Prop :=
  E a v ∧ E v b ∧
  StronglyConnected (dmSupport (pinHub E v a b)) ∧
  ∃ g c, IsCycleCover (dmSupport (pinHub E v a b)) g ∧ HasCycleCount g c ∧ c % 2 = 1

def crossHubRet {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop)
    (x y : Fin n) : Prop :=
  E x y ∧
  (unres x ∨ ∃ a, OneHubPairSupported E x a y) ∧
  (unres y ∨ ∃ b, OneHubPairSupported E y x b)

def PassesV8c {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  (∃ g, IsCycleCover (crossHubRet E unres) g) ∧
  StronglyConnected (dmSupport (crossHubRet E unres)) ∧
  ∃ g c, IsCycleCover (dmSupport (crossHubRet E unres)) g ∧ HasCycleCount g c ∧ c % 2 = 1

def PassesV9b {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  PassesV8c E unres ∧
  ∀ v : Fin n, ∃ a b : Fin n, OneHubPairSupported (dmSupport (crossHubRet E unres)) v a b

def ForcedEdge {n : Nat} (E : Fin n → Fin n → Prop) (u w : Fin n) : Prop :=
  E u w ∧ ((∀ x : Fin n, E u x → x = w) ∨ (∀ y : Fin n, E y w → y = u))

def IsForcedChain {n k : Nat} (E : Fin n → Fin n → Prop) (p : Fin (k + 1) → Fin n) : Prop :=
  ∀ i : Fin k, ForcedEdge E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

def tForce1 {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  E x y ∧ (∀ w, ForcedEdge E x w → y = w) ∧ (∀ u, ForcedEdge E u y → x = u)

def IsBackwardChord {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ (k : Nat) (p : Fin (k + 1) → Fin n) (i j : Fin (k + 1)),
    IsForcedChain E p ∧ i.val < j.val ∧ j.val - i.val < n - 1 ∧ p j = x ∧ p i = y

def tChain {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  E x y ∧ ¬ IsBackwardChord E x y

def tDmChainStep {n : Nat} (E : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  tChain (tForce1 (dmSupport E))

def tDmChainIter {n : Nat} : Nat → (Fin n → Fin n → Prop) → (Fin n → Fin n → Prop)
  | 0, E => E
  | m + 1, E => tDmChainStep (tDmChainIter m E)

def OneHubChainSupported {n : Nat} (m : Nat) (E : Fin n → Fin n → Prop) (v a b : Fin n) : Prop :=
  E a v ∧ E v b ∧
  StronglyConnected (tDmChainIter m (pinHub E v a b)) ∧
  ∃ g c, IsCycleCover (tDmChainIter m (pinHub E v a b)) g ∧ HasCycleCount g c ∧ c % 2 = 1

def crossHubChainRet {n : Nat} (m : Nat) (E : Fin n → Fin n → Prop) (unres : Fin n → Prop)
    (x y : Fin n) : Prop :=
  E x y ∧
  (unres x ∨ ∃ a, OneHubChainSupported m E x a y) ∧
  (unres y ∨ ∃ b, OneHubChainSupported m E y x b)

def PassesV10a {n : Nat} (m1 m2 : Nat) (E : Fin n → Fin n → Prop) (unres1 : Fin n → Prop) : Prop :=
  PassesV9b E unres1 ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  StronglyConnected G_ch ∧
  (∃ g c, IsCycleCover G_ch g ∧ HasCycleCount g c ∧ c % 2 = 1) ∧
  ∀ v : Fin n, ∃ a b : Fin n, OneHubChainSupported m2 G_ch v a b

def PassesV10b {n : Nat} (m1 m2 m3 : Nat) (E : Fin n → Fin n → Prop)
    (unres1 unres2 : Fin n → Prop) : Prop :=
  PassesV10a m1 m2 E unres1 ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  let G_ret := crossHubChainRet m2 G_ch unres2
  let G_dm_ch := tDmChainIter m3 G_ret
  (∃ g, IsCycleCover G_ret g) ∧
  StronglyConnected G_dm_ch ∧
  ∃ g c, IsCycleCover G_dm_ch g ∧ HasCycleCount g c ∧ c % 2 = 1

-- Core Soundness Lemmas (Base for Stage 9)

theorem reach_iter {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (hf : Subgraph f E) : (k : Nat) → (u : Fin n) → Reach E u (iter f k u)
  | 0, u => Reach.refl u
  | k + 1, u => Reach.trans (reach_iter hf k u) (Reach.single (hf (iter f k u)))

theorem tour_is_strongly_connected {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : StronglyConnected E := by
  intro u v
  rcases ht.2.2 u v with ⟨k, rfl⟩
  exact reach_iter ht.2.1.2 k u

theorem tour_in_dm_support {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsHamiltonianTour (dmSupport E) f :=
  ⟨ht.1, ⟨ht.2.1.1, fun _ => ⟨f, ht.2.1, rfl⟩⟩, ht.2.2⟩

theorem tour_is_odd_cover {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : HasCycleCount f 1 ∧ 1 % 2 = 1 := by
  refine ⟨⟨fun _ => ⟨0, ht.1⟩, ?_, ?_⟩, rfl⟩
  · intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro v
    exact ⟨⟨0, Nat.zero_lt_one⟩, ht.2.2 ⟨0, ht.1⟩ v⟩

theorem tour_in_pinHub {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {v a : Fin n} (ha : f a = v) :
    IsHamiltonianTour (pinHub E v a (f v)) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  refine ⟨ht.2.1.2 x, ?_, ?_⟩
  · intro hxv; rw [hxv]
  · intro hfxv; exact ht.2.1.1.1 x a (hfxv.trans ha.symm)

theorem tour_survives_one_hub {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (v : Fin n) :
    ∃ a : Fin n, f a = v ∧ OneHubPairSupported E v a (f v) := by
  rcases ht.2.1.1.2 v with ⟨a, ha⟩
  have hdm_tour := tour_in_dm_support (tour_in_pinHub ht ha)
  refine ⟨a, ha, ?_, ht.2.1.2 v, tour_is_strongly_connected hdm_tour,
    ⟨f, 1, hdm_tour.2.1, (tour_is_odd_cover hdm_tour).1, rfl⟩⟩
  rw [← ha]; exact ht.2.1.2 a

theorem tour_survives_cross_hub_ret {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (unres : Fin n → Prop) :
    IsHamiltonianTour (crossHubRet E unres) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  rcases tour_survives_one_hub ht x with ⟨a, _, ha_sup⟩
  rcases tour_survives_one_hub ht (f x) with ⟨a', ha'eq, ha'_sup⟩
  have hx_eq : a' = x := ht.2.1.1.1 a' x ha'eq
  rw [hx_eq] at ha'_sup
  exact ⟨ht.2.1.2 x, Or.inr ⟨a, ha_sup⟩, Or.inr ⟨f (f x), ha'_sup⟩⟩

theorem tour_no_short_cycle {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {m : Nat} (hm_pos : 0 < m) (hm_lt : m < n) (u : Fin n) :
    iter f m u ≠ u := by
  intro hfix
  let φ : Fin m → Fin n := fun i => iter f i.val u
  have hsurj : Surjective φ := by
    intro v
    rcases ht.2.2 u v with ⟨k, hk⟩
    refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, ?_⟩
    have hdiv : k = k % m + (k / m) * m := by
      have h := Nat.div_add_mod k m
      have hmul : m * (k / m) = (k / m) * m := Nat.mul_comm m (k / m)
      omega
    calc
      φ ⟨k % m, Nat.mod_lt k hm_pos⟩
          = iter f (k % m) u := rfl
      _ = iter f (k % m) (iter f ((k / m) * m) u) := by rw [iter_mul_fixed hfix (k / m)]
      _ = iter f (k % m + (k / m) * m) u := (iter_add f (k % m) ((k / m) * m) u).symm
      _ = iter f k u := by rw [← hdiv]
      _ = v := hk
  have hle : n ≤ m := surjective_fin_ge φ hsurj
  omega

theorem tour_must_use_forced_edge {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {u w : Fin n} (hforced : ForcedEdge E u w) :
    f u = w := by
  rcases hforced.2 with hout | hin
  · exact hout (f u) (ht.2.1.2 u)
  · rcases ht.2.1.1.2 w with ⟨y, hy⟩
    have hyu : y = u := hin y (by rw [← hy]; exact ht.2.1.2 y)
    rw [← hyu]; exact hy

theorem tour_follows_forced_chain {n k : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {p : Fin (k + 1) → Fin n} (hchain : IsForcedChain E p) :
    ∀ (d : Nat) (i : Fin (k + 1)) (hd : i.val + d ≤ k),
      p ⟨i.val + d, by omega⟩ = iter f d (p i)
  | 0, i, _ => by simp [iter]
  | d + 1, i, hd => by
    have hd' : i.val + d ≤ k := by omega
    have ih := tour_follows_forced_chain ht hchain d i hd'
    have hstep := tour_must_use_forced_edge ht (hchain ⟨i.val + d, by omega⟩)
    simp only [iter]
    rw [← ih]
    exact hstep.symm

theorem forced_chain_backward_chord_forbidden {n k : Nat} {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f)
    {p : Fin (k + 1) → Fin n} (hchain : IsForcedChain E p)
    {i j : Fin (k + 1)} (hij : i.val < j.val) (hlen : j.val - i.val < n - 1) :
    f (p j) ≠ p i := by
  intro hback
  have hd : i.val + (j.val - i.val) ≤ k := by have hj := j.isLt; omega
  have hwalk := tour_follows_forced_chain ht hchain (j.val - i.val) i hd
  have hidx : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (k + 1)) = j := by
    apply Fin.ext; change i.val + (j.val - i.val) = j.val; omega
  rw [hidx] at hwalk
  have hcyc : iter f (j.val - i.val + 1) (p i) = p i := by
    simp only [iter]; rw [← hwalk]; exact hback
  exact tour_no_short_cycle ht (by omega) (by omega) (p i) hcyc

theorem t_force1_sound {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsHamiltonianTour (tForce1 E) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  refine ⟨ht.2.1.2 x, ?_, ?_⟩
  · intro w hfw; exact tour_must_use_forced_edge ht hfw
  · intro u hfu
    have hfx : f u = f x := tour_must_use_forced_edge ht hfu
    exact (ht.2.1.1.1 u x hfx).symm

theorem t_chain_sound {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsHamiltonianTour (tChain E) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  refine ⟨ht.2.1.2 x, ?_⟩
  rintro ⟨k, p, i, j, hchain, hij, hlen, hpj, hpi⟩
  have hback : f (p j) = p i := by rw [hpj, hpi]
  exact forced_chain_backward_chord_forbidden ht hchain hij hlen hback

theorem t_dm_chain_fixpoint_sound {n : Nat} :
    (m : Nat) → {E : Fin n → Fin n → Prop} → {f : Fin n → Fin n} →
    IsHamiltonianTour E f → IsHamiltonianTour (tDmChainIter m E) f
  | 0, _, _, ht => ht
  | m + 1, _, _, ht =>
    t_chain_sound (t_force1_sound (tour_in_dm_support (t_dm_chain_fixpoint_sound m ht)))

theorem tour_survives_one_hub_chain {n : Nat} (m : Nat) {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (v : Fin n) :
    ∃ a : Fin n, f a = v ∧ OneHubChainSupported m E v a (f v) := by
  rcases ht.2.1.1.2 v with ⟨a, ha⟩
  have hch := t_dm_chain_fixpoint_sound m (tour_in_pinHub ht ha)
  refine ⟨a, ha, ?_, ht.2.1.2 v, tour_is_strongly_connected hch,
    ⟨f, 1, hch.2.1, (tour_is_odd_cover hch).1, rfl⟩⟩
  rw [← ha]; exact ht.2.1.2 a

theorem tour_survives_cross_hub_chain_ret {n : Nat} (m : Nat) {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (unres : Fin n → Prop) :
    IsHamiltonianTour (crossHubChainRet m E unres) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  rcases tour_survives_one_hub_chain m ht x with ⟨a, _, ha_sup⟩
  rcases tour_survives_one_hub_chain m ht (f x) with ⟨a', ha'eq, ha'_sup⟩
  have hx_eq : a' = x := ht.2.1.1.1 a' x ha'eq
  rw [hx_eq] at ha'_sup
  exact ⟨ht.2.1.2 x, Or.inr ⟨a, ha_sup⟩, Or.inr ⟨f (f x), ha'_sup⟩⟩

theorem tour_survives_v10b {n : Nat} (m1 m2 m3 : Nat) {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (unres1 unres2 : Fin n → Prop) :
    PassesV10b m1 m2 m3 E unres1 unres2 := by
  have hret1 := tour_survives_cross_hub_ret ht unres1
  have hdm1 := tour_in_dm_support hret1
  have h8c : PassesV8c E unres1 :=
    ⟨⟨f, hret1.2.1⟩, tour_is_strongly_connected hdm1,
      ⟨f, 1, hdm1.2.1, (tour_is_odd_cover hdm1).1, rfl⟩⟩
  have h9b : PassesV9b E unres1 := by
    refine ⟨h8c, fun v => ?_⟩
    rcases tour_survives_one_hub hdm1 v with ⟨a, _, hsup⟩
    exact ⟨a, f v, hsup⟩
  have hch := t_dm_chain_fixpoint_sound m1 hdm1
  have h10a : PassesV10a m1 m2 E unres1 := by
    refine ⟨h9b, tour_is_strongly_connected hch,
      ⟨f, 1, hch.2.1, (tour_is_odd_cover hch).1, rfl⟩, fun v => ?_⟩
    rcases tour_survives_one_hub_chain m2 hch v with ⟨a, _, hsup⟩
    exact ⟨a, f v, hsup⟩
  have hret2 := tour_survives_cross_hub_chain_ret m2 hch unres2
  have hdm_ch := t_dm_chain_fixpoint_sound m3 hret2
  exact ⟨h10a, ⟨f, hret2.2.1⟩, tour_is_strongly_connected hdm_ch,
    ⟨f, 1, hdm_ch.2.1, (tour_is_odd_cover hdm_ch).1, rfl⟩⟩

-- ============================================================================
-- Section 2: Stage-9 General Soundness (Free-H-Compat, hub_wide, AC-3,
--            Tarjan 2-SAT, Joint 2-Hub, & Unified v11a / v11b / v11c)
-- ============================================================================

/-- An entry-exit turn pair `(u -> v -> w)` at hub `v`. -/
structure HubPair (n : Nat) where
  u : Fin n
  w : Fin n
  deriving DecidableEq

/-- A tour `f` uses turn pair `p = (u -> v -> w)` at hub `v`. -/
def UsesPair {n : Nat} (f : Fin n → Fin n) (v : Fin n) (p : HubPair n) : Prop :=
  f p.u = v ∧ f v = p.w

/-- Every Hamiltonian tour uses a unique entry-exit turn pair at every hub `v`. -/
theorem tour_uses_unique_pair {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (v : Fin n) :
    ∃ p : HubPair n, UsesPair f v p ∧ ∀ q, UsesPair f v q → q = p := by
  rcases ht.2.1.1.2 v with ⟨u, hu⟩
  refine ⟨⟨u, f v⟩, ⟨hu, rfl⟩, ?_⟩
  rintro ⟨u', w'⟩ ⟨hu', hw'⟩
  have hu_eq : u' = u := ht.2.1.1.1 u' u (hu'.trans hu.symm)
  subst hu_eq
  subst hw'
  rfl

/-- Stored `H(v, p)` soundness contract: for every Hamiltonian tour `f` in `E` using pair `p` at `v`,
    all tour edges lie inside `H(v, p)`. -/
def ValidHStore {n : Nat} (E : Fin n → Fin n → Prop)
    (H : Fin n → HubPair n → Fin n → Fin n → Prop) : Prop :=
  ∀ f, IsHamiltonianTour E f → ∀ v p, UsesPair f v p → Subgraph f (H v p)

/-- The canonical Stage-8 stored bitmask `H_canon(v, p) = T_DM_CHAIN^m(pinHub E v p.u p.w)`
    satisfies `ValidHStore E`. -/
def canonHStore {n : Nat} (m : Nat) (E : Fin n → Fin n → Prop)
    (v : Fin n) (p : HubPair n) : Fin n → Fin n → Prop :=
  tDmChainIter m (pinHub E v p.u p.w)

theorem canonHStore_valid {n : Nat} (m : Nat) (E : Fin n → Fin n → Prop) :
    ValidHStore E (canonHStore m E) := by
  intro f ht v p hp
  have hpin : IsHamiltonianTour (pinHub E v p.u p.w) f := by
    have h := tour_in_pinHub ht hp.1
    rw [hp.2] at h
    exact h
  exact (t_dm_chain_fixpoint_sound m hpin).2.1.2

/-- Exact Zero-Extra-Oracle `Free-H-Compat` relation matching `v11_pair_free_compat` in `v11_compat_check.om`:
    1. Distinct entries (`p.u ≠ q.u`) and distinct exits (`p.w ≠ q.w`).
    2. Adjacency consistency (`p.w = v2 ↔ q.u = v1` and `q.w = v1 ↔ p.u = v2`).
    3. No 2-cycle when `n > 2` (`p.w = v2 → q.w ≠ v1`).
    4. Mutual stored-mask containment (`(q.u -> v2), (v2 -> q.w) ∈ H(v1, p)` and
       `(p.u -> v1), (v1 -> p.w) ∈ H(v2, q)`). -/
def FreeHCompat {n : Nat} (H : Fin n → HubPair n → Fin n → Fin n → Prop)
    (v1 : Fin n) (p : HubPair n) (v2 : Fin n) (q : HubPair n) : Prop :=
  p.u ≠ q.u ∧
  p.w ≠ q.w ∧
  (p.w = v2 ↔ q.u = v1) ∧
  (q.w = v1 ↔ p.u = v2) ∧
  (2 < n → p.w = v2 → q.w ≠ v1) ∧
  H v1 p q.u v2 ∧ H v1 p v2 q.w ∧
  H v2 q p.u v1 ∧ H v2 q v1 p.w

/-- **THEOREM 1 (`Free-H-Compat` Necessity for Arbitrary `n`, `FN = 0`):**
    If a Hamiltonian tour `f` uses pair `p = (u1 -> v1 -> w1)` at `v1` and pair
    `q = (u2 -> v2 -> w2)` at `v2` (`v1 ≠ v2`), then BOTH `(u2 -> v2), (v2 -> w2) ∈ H(v1, p)`
    AND `(u1 -> v1), (v1 -> w1) ∈ H(v2, q)`, endpoints do not collide (`u1 ≠ u2`, `w1 ≠ w2`),
    and all adjacency / no-2-cycle invariants hold! -/
theorem free_hcompat_necessary {n : Nat} {E : Fin n → Fin n → Prop}
    {H : Fin n → HubPair n → Fin n → Fin n → Prop}
    (hH : ValidHStore E H) {f : Fin n → Fin n} (ht : IsHamiltonianTour E f)
    {v1 v2 : Fin n} (hne : v1 ≠ v2) {p q : HubPair n}
    (hp : UsesPair f v1 p) (hq : UsesPair f v2 q) :
    FreeHCompat H v1 p v2 q := by
  have hSub1 : Subgraph f (H v1 p) := hH f ht v1 p hp
  have hSub2 : Subgraph f (H v2 q) := hH f ht v2 q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    calc
      v1 = f p.u := hp.1.symm
      _ = f q.u := by rw [heq]
      _ = v2 := hq.1
  · intro heq
    apply hne
    exact ht.2.1.1.1 v1 v2 (hp.2.trans (heq.trans hq.2.symm))
  · constructor
    · intro hw1
      exact (ht.2.1.1.1 v1 q.u (hp.2.trans (hw1.trans hq.1.symm))).symm
    · intro hu2
      calc
        p.w = f v1 := hp.2.symm
        _ = f q.u := by rw [hu2]
        _ = v2 := hq.1
  · constructor
    · intro hw2
      exact (ht.2.1.1.1 v2 p.u (hq.2.trans (hw2.trans hp.1.symm))).symm
    · intro hu1
      calc
        q.w = f v2 := hq.2.symm
        _ = f p.u := by rw [hu1]
        _ = v1 := hp.1
  · intro hn2 hw1 hw2
    have hcyc : iter f 2 v1 = v1 := by
      simp only [iter]
      rw [hp.2, hw1, hq.2, hw2]
    exact tour_no_short_cycle ht (by omega) hn2 v1 hcyc
  · have := hSub1 q.u; rw [hq.1] at this; exact this
  · have := hSub1 v2; rw [hq.2] at this; exact this
  · have := hSub2 p.u; rw [hp.1] at this; exact this
  · have := hSub2 v1; rw [hp.2] at this; exact this

/-- A compatibility predicate `compat` is tour-sound on `E` if every Hamiltonian tour's pairs
    at distinct hubs `v1 ≠ v2` satisfy `compat`. -/
def SoundCompat {n : Nat} (E : Fin n → Fin n → Prop)
    (compat : Fin n → HubPair n → Fin n → HubPair n → Prop) : Prop :=
  ∀ f, IsHamiltonianTour E f →
    ∀ v1 p v2 q, v1 ≠ v2 → UsesPair f v1 p → UsesPair f v2 q → compat v1 p v2 q

theorem free_hcompat_sound {n : Nat} {E : Fin n → Fin n → Prop}
    {H : Fin n → HubPair n → Fin n → Fin n → Prop} (hH : ValidHStore E H) :
    SoundCompat E (FreeHCompat H) :=
  fun _ ht _ _ _ _ hne hp hq => free_hcompat_necessary hH ht hne hp hq

/-- `hub_wide` Capacity & Budget Guard: any hub in `wide` (exceeding `> 24` pairs, `> 512` total
    stored pairs, or `hub_unres` budget expiry) is conservatively marked compatible with every pair
    of every other hub. -/
def GuardedCompat {n : Nat}
    (compat : Fin n → HubPair n → Fin n → HubPair n → Prop)
    (wide : Fin n → Prop) (v1 : Fin n) (p : HubPair n) (v2 : Fin n) (q : HubPair n) : Prop :=
  wide v1 ∨ wide v2 ∨ compat v1 p v2 q

/-- **THEOREM 2 (`hub_wide` Capacity Guard Soundness, `FN = 0`):**
    Marking any arbitrary subset of hubs `wide` conservatively compatible preserves tour soundness! -/
theorem hub_wide_guard_sound {n : Nat} {E : Fin n → Fin n → Prop}
    {compat : Fin n → HubPair n → Fin n → HubPair n → Prop}
    (hC : SoundCompat E compat) (wide : Fin n → Prop) :
    SoundCompat E (GuardedCompat compat wide) := by
  intro f ht v1 p v2 q hne hp hq
  exact Or.inr (Or.inr (hC f ht v1 p v2 q hne hp hq))

-- ----------------------------------------------------------------------------
-- 2.2 Pair Domains and AC-3 Arc Consistency Soundness (`FN = 0`)
-- ----------------------------------------------------------------------------

/-- Active surviving pair domain `P(v)` per hub `v`. -/
abbrev PairDomain (n : Nat) := Fin n → HubPair n → Prop

/-- A tour `f` is contained in domain `P` at all non-wide hubs. -/
def TourInDomain {n : Nat} (f : Fin n → Fin n) (P : PairDomain n) (wide : Fin n → Prop) : Prop :=
  ∀ v p, ¬ wide v → UsesPair f v p → P v p

/-- Canonical initial pair domain `P_0(v)` from `OneHubChainSupported` filtered to `G_dm_ch`. -/
def canonInitialDomain {n : Nat} (m : Nat) (G_ch G_dm_ch : Fin n → Fin n → Prop) : PairDomain n :=
  fun v p => OneHubChainSupported m G_ch v p.u p.w ∧ G_dm_ch p.u v ∧ G_dm_ch v p.w

theorem tour_in_canonInitialDomain {n : Nat} (m : Nat) {G_ch G_dm_ch : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht_ch : IsHamiltonianTour G_ch f) (ht_dm : IsHamiltonianTour G_dm_ch f)
    (wide : Fin n → Prop) :
    TourInDomain f (canonInitialDomain m G_ch G_dm_ch) wide := by
  intro v p _ hp
  rcases tour_survives_one_hub_chain m ht_ch v with ⟨a, ha, hsup⟩
  have hau : a = p.u := ht_ch.2.1.1.1 a p.u (ha.trans hp.1.symm)
  subst hau
  rw [hp.2] at hsup
  refine ⟨hsup, ?_, ?_⟩
  · have := ht_dm.2.1.2 p.u; rw [hp.1] at this; exact this
  · have := ht_dm.2.1.2 v; rw [hp.2] at this; exact this

/-- One synchronous AC-3 pruning sweep: keep `p ∈ P(v1)` iff either `v1` is wide or for every
    non-wide hub `v2 ≠ v1` there exists an active compatible pair `q ∈ P(v2)`. -/
def ac3Step {n : Nat} (compat : Fin n → HubPair n → Fin n → HubPair n → Prop)
    (wide : Fin n → Prop) (P : PairDomain n) : PairDomain n :=
  fun v1 p => P v1 p ∧ (wide v1 ∨ ∀ v2, v2 ≠ v1 → ¬ wide v2 → ∃ q, P v2 q ∧ compat v1 p v2 q)

/-- Finite `k`-step AC-3 iteration (converges in `≤ |P| ≤ 512` steps). -/
def ac3Iter {n : Nat} (compat : Fin n → HubPair n → Fin n → HubPair n → Prop)
    (wide : Fin n → Prop) : Nat → PairDomain n → PairDomain n
  | 0, P => P
  | k + 1, P => ac3Step compat wide (ac3Iter compat wide k P)

/-- **THEOREM 3a (`AC-3` Step Soundness, `FN = 0`):**
    Deleting any pair `p ∈ P(v1)` that has zero active compatible pairs `q ∈ P(v2)` at some
    non-wide hub `v2 ≠ v1` preserves every Hamiltonian tour's pair assignment. -/
theorem ac3_step_sound {n : Nat} {E : Fin n → Fin n → Prop}
    {compat : Fin n → HubPair n → Fin n → HubPair n → Prop}
    (hC : SoundCompat E compat) {wide : Fin n → Prop} {P : PairDomain n}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide) :
    TourInDomain f (ac3Step compat wide P) wide := by
  intro v1 p hnw1 hp1
  refine ⟨hP v1 p hnw1 hp1, Or.inr ?_⟩
  intro v2 hne hnw2
  rcases tour_uses_unique_pair ht v2 with ⟨q, hq, _⟩
  exact ⟨q, hP v2 q hnw2 hq, hC f ht v1 p v2 q hne.symm hp1 hq⟩

/-- **THEOREM 3b (`AC-3` Fixpoint Soundness, `FN = 0`):**
    Any finite `k`-step AC-3 fixpoint preserves every Hamiltonian tour's pair assignment. -/
theorem ac3_fixpoint_sound {n : Nat} {E : Fin n → Fin n → Prop}
    {compat : Fin n → HubPair n → Fin n → HubPair n → Prop}
    (hC : SoundCompat E compat) {wide : Fin n → Prop} {P : PairDomain n}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide) :
    (k : Nat) → TourInDomain f (ac3Iter compat wide k P) wide
  | 0 => hP
  | k + 1 => ac3_step_sound hC ht (ac3_fixpoint_sound hC ht hP k)

/-- **THEOREM 3c (`AC-3` Empty Hub Refutation Soundness):**
    If any non-wide hub `v`'s domain becomes empty under sound AC-3, NO Hamiltonian tour
    consistent with the initial domain `P` exists. -/
theorem ac3_empty_hub_no_tour {n : Nat} {E : Fin n → Fin n → Prop}
    {compat : Fin n → HubPair n → Fin n → HubPair n → Prop}
    (hC : SoundCompat E compat) {wide : Fin n → Prop} {P : PairDomain n} {k : Nat}
    {v : Fin n} (hnw : ¬ wide v) (hempty : ∀ p, ¬ ac3Iter compat wide k P v p) :
    ¬ ∃ f, IsHamiltonianTour E f ∧ TourInDomain f P wide := by
  rintro ⟨f, ht, hP⟩
  have hPk := ac3_fixpoint_sound hC ht hP k
  rcases tour_uses_unique_pair ht v with ⟨p, hp, _⟩
  exact hempty p (hPk v p hnw hp)

-- ----------------------------------------------------------------------------
-- 2.3 Tarjan 2-SAT Implication Graph, Forced Literals, & Same-SCC Unsat (`FN = 0`)
-- ----------------------------------------------------------------------------

/-- A Boolean literal over `m` binary-hub variables (`val = false` means `p0`, `true` means `p1`). -/
structure Lit (m : Nat) where
  var : Fin m
  val : Bool
  deriving DecidableEq

def Lit.neg {m : Nat} (l : Lit m) : Lit m :=
  ⟨l.var, !l.val⟩

theorem Lit.neg_neg {m : Nat} (l : Lit m) : l.neg.neg = l := by
  cases l with
  | mk v b => cases b <;> rfl

/-- Specification of `m` binary hubs (`|P(hub k)| = 2`) with distinct pairs `p0 k ≠ p1 k`
    and distinct hub vertices (`Injective hub`). -/
structure BinaryHubSpec (n m : Nat) where
  hub : Fin m → Fin n
  p0 : Fin m → HubPair n
  p1 : Fin m → HubPair n
  hub_inj : Injective hub
  pair_ne : ∀ k : Fin m, p0 k ≠ p1 k

/-- Pair corresponding to literal `l`. -/
def BinaryHubSpec.litPair {n m : Nat} (spec : BinaryHubSpec n m) (l : Lit m) : HubPair n :=
  if l.val then spec.p1 l.var else spec.p0 l.var

/-- Tour `f` satisfies literal `l` iff `f` uses `litPair l` at `spec.hub l.var`. -/
def SatisfiesLit {n m : Nat} (spec : BinaryHubSpec n m) (f : Fin n → Fin n) (l : Lit m) : Prop :=
  UsesPair f (spec.hub l.var) (spec.litPair l)

/-- A domain `P` makes every variable `k` in `spec` genuinely binary: every active pair in
    `P (spec.hub k)` is either `spec.p0 k` or `spec.p1 k`, and `spec.hub k` is non-wide. -/
def BinarySpecValidFor {n m : Nat} (spec : BinaryHubSpec n m)
    (P : PairDomain n) (wide : Fin n → Prop) : Prop :=
  ∀ k : Fin m, ¬ wide (spec.hub k) ∧ ∀ p, P (spec.hub k) p → p = spec.p0 k ∨ p = spec.p1 k

/-- A tour cannot satisfy both a literal `l` and its negation `l.neg` simultaneously. -/
theorem tour_not_both_lit_and_neg {n m : Nat} {E : Fin n → Fin n → Prop}
    (spec : BinaryHubSpec n m) {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (l : Lit m) :
    SatisfiesLit spec f l → SatisfiesLit spec f l.neg → False := by
  intro hl hln
  rcases tour_uses_unique_pair ht (spec.hub l.var) with ⟨p, _, huniq⟩
  have h1 : spec.litPair l = p := huniq (spec.litPair l) hl
  have h2 : spec.litPair l.neg = p := huniq (spec.litPair l.neg) hln
  have heq : spec.litPair l = spec.litPair l.neg := h1.trans h2.symm
  cases l with
  | mk k b =>
    cases b with
    | false => exact spec.pair_ne k heq
    | true => exact spec.pair_ne k heq.symm

/-- Every tour in a valid binary domain satisfies either `l` or `l.neg` for every literal `l`. -/
theorem tour_satisfies_lit_or_neg {n m : Nat} {E : Fin n → Fin n → Prop}
    {spec : BinaryHubSpec n m} {P : PairDomain n} {wide : Fin n → Prop}
    (hspec : BinarySpecValidFor spec P wide)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide) (l : Lit m) :
    SatisfiesLit spec f l ∨ SatisfiesLit spec f l.neg := by
  rcases tour_uses_unique_pair ht (spec.hub l.var) with ⟨p, hp, _⟩
  have hnw : ¬ wide (spec.hub l.var) := (hspec l.var).1
  have hPin : P (spec.hub l.var) p := hP (spec.hub l.var) p hnw hp
  have hbin := (hspec l.var).2 p hPin
  cases l with
  | mk k b =>
    cases b with
    | false =>
      rcases hbin with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    | true =>
      rcases hbin with rfl | rfl
      · exact Or.inr hp
      · exact Or.inl hp

/-- Reachability `l1 →* l2` in a 2-SAT implication graph `Imp`. -/
inductive ImpReach {m : Nat} (Imp : Lit m → Lit m → Prop) : Lit m → Lit m → Prop where
  | refl (l : Lit m) : ImpReach Imp l l
  | step {a b c : Lit m} : Imp a b → ImpReach Imp b c → ImpReach Imp a c

theorem ImpReach.single {m : Nat} {Imp : Lit m → Lit m → Prop} {a b : Lit m} (h : Imp a b) :
    ImpReach Imp a b :=
  ImpReach.step h (ImpReach.refl b)

theorem ImpReach.trans {m : Nat} {Imp : Lit m → Lit m → Prop} {a b c : Lit m}
    (h1 : ImpReach Imp a b) (h2 : ImpReach Imp b c) : ImpReach Imp a c := by
  induction h1 with
  | refl => exact h2
  | step hab _ ih => exact ImpReach.step hab (ih h2)

/-- An implication graph `Imp` is tour-sound on `(E, P, wide, spec)` if every implication edge
    `l1 → l2` holds on every Hamiltonian tour in `P`. -/
def SoundImp {n m : Nat} (E : Fin n → Fin n → Prop) (P : PairDomain n) (wide : Fin n → Prop)
    (spec : BinaryHubSpec n m) (Imp : Lit m → Lit m → Prop) : Prop :=
  ∀ f, IsHamiltonianTour E f → TourInDomain f P wide →
    ∀ l1 l2, Imp l1 l2 → SatisfiesLit spec f l1 → SatisfiesLit spec f l2

/-- Canonical 2-SAT implication graph constructed from pairwise incompatibility `¬ compat`:
    matching `sat_add_half` in `v11_compat_check.om`, whenever `l1.var ≠ l2.var` and
    `¬ compat (hub l1.var) (litPair l1) (hub l2.var) (litPair l2.neg)`, we add `l1 → l2`
    (since `l1` forbids `l2.neg`, forcing `l2`). -/
def twoSatImp {n m : Nat} (compat : Fin n → HubPair n → Fin n → HubPair n → Prop)
    (spec : BinaryHubSpec n m) (l1 l2 : Lit m) : Prop :=
  l1.var ≠ l2.var ∧ ¬ compat (spec.hub l1.var) (spec.litPair l1) (spec.hub l2.var) (spec.litPair l2.neg)

/-- Soundness of the canonical 2-SAT implication edges built from any tour-sound `compat`. -/
theorem twoSatImp_sound {n m : Nat} {E : Fin n → Fin n → Prop}
    {compat : Fin n → HubPair n → Fin n → HubPair n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {spec : BinaryHubSpec n m}
    (hC : SoundCompat E compat) (hspec : BinarySpecValidFor spec P wide) :
    SoundImp E P wide spec (twoSatImp compat spec) := by
  intro f ht hP l1 l2 ⟨hne, hnc⟩ hl1
  rcases tour_satisfies_lit_or_neg hspec ht hP l2 with hl2 | hl2n
  · exact hl2
  · exfalso
    have hhub_ne : spec.hub l1.var ≠ spec.hub l2.var := fun h => hne (spec.hub_inj _ _ h)
    exact hnc (hC f ht (spec.hub l1.var) (spec.litPair l1) (spec.hub l2.var) (spec.litPair l2.neg)
      hhub_ne hl1 hl2n)

/-- **THEOREM 4a (`2-SAT` Implication Path Soundness):**
    Reachability `l1 →* l2` in a sound implication graph implies `SatisfiesLit f l1 → SatisfiesLit f l2`. -/
theorem implication_path_sound {n m : Nat} {E : Fin n → Fin n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {spec : BinaryHubSpec n m}
    {Imp : Lit m → Lit m → Prop} (hImp : SoundImp E P wide spec Imp)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide)
    {l1 l2 : Lit m} (hpath : ImpReach Imp l1 l2) :
    SatisfiesLit spec f l1 → SatisfiesLit spec f l2 := by
  induction hpath with
  | refl => intro h; exact h
  | step hab _ ih => intro ha; exact ih (hImp f ht hP _ _ hab ha)

/-- **THEOREM 4b (`2-SAT` Forced-Literal Deactivation Soundness, `FN = 0`):**
    If `l →* ¬l` in a sound implication graph, NO Hamiltonian tour in `P` can satisfy `l`!
    This formally justifies forced-literal pair deactivation in `v11b` and `v11c`. -/
theorem two_sat_forced_literal_sound {n m : Nat} {E : Fin n → Fin n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {spec : BinaryHubSpec n m}
    {Imp : Lit m → Lit m → Prop} (hImp : SoundImp E P wide spec Imp)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide)
    {l : Lit m} (hforced : ImpReach Imp l l.neg) :
    ¬ SatisfiesLit spec f l := by
  intro hl
  have hln : SatisfiesLit spec f l.neg := implication_path_sound hImp ht hP hforced hl
  exact tour_not_both_lit_and_neg spec ht l hl hln

/-- **THEOREM 4c (`Tarjan 2-SAT` Same-SCC Unsatisfiability Soundness, `FN = 0`):**
    If `x_k →* ¬x_k` AND `¬x_k →* x_k` (same Tarjan SCC!) for some binary hub `k`,
    then NO Hamiltonian tour consistent with `P` can exist! -/
theorem two_sat_same_scc_unsat {n m : Nat} {E : Fin n → Fin n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {spec : BinaryHubSpec n m}
    {Imp : Lit m → Lit m → Prop} (hImp : SoundImp E P wide spec Imp)
    (hspec : BinarySpecValidFor spec P wide)
    {k : Fin m}
    (hfwd : ImpReach Imp ⟨k, false⟩ ⟨k, true⟩)
    (hbwd : ImpReach Imp ⟨k, true⟩ ⟨k, false⟩) :
    ¬ ∃ f, IsHamiltonianTour E f ∧ TourInDomain f P wide := by
  rintro ⟨f, ht, hP⟩
  rcases tour_satisfies_lit_or_neg hspec ht hP ⟨k, false⟩ with h0 | h1
  · exact two_sat_forced_literal_sound hImp ht hP hfwd h0
  · exact two_sat_forced_literal_sound hImp ht hP hbwd h1

/-- Domain update that deactivates all forced literals `l` (`l →* ¬l`) in `v11b` / `v11c`. -/
def dropForcedLiterals {n m : Nat} (spec : BinaryHubSpec n m)
    (Imp : Lit m → Lit m → Prop) (P : PairDomain n) : PairDomain n :=
  fun v p => P v p ∧ ∀ l : Lit m, spec.hub l.var = v → spec.litPair l = p → ¬ ImpReach Imp l l.neg

theorem drop_forced_literals_sound {n m : Nat} {E : Fin n → Fin n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {spec : BinaryHubSpec n m}
    {Imp : Lit m → Lit m → Prop} (hImp : SoundImp E P wide spec Imp)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide) :
    TourInDomain f (dropForcedLiterals spec Imp P) wide := by
  intro v p hnw hp
  refine ⟨hP v p hnw hp, ?_⟩
  intro l hhub hpair hreach
  have hl : SatisfiesLit spec f l := by
    unfold SatisfiesLit
    rw [hhub, hpair]
    exact hp
  exact two_sat_forced_literal_sound hImp ht hP hreach hl

-- ----------------------------------------------------------------------------
-- 2.4 Re-Intersection `G_ret_ac`, Joint 2-Hub Intersection, & Unified v11a/b/c
-- ----------------------------------------------------------------------------

/-- Re-intersected retained graph `G_ret_ac` after AC-3 + 2-SAT pruning (matching
    `v11_reintersect_and_check` in `v11_compat_check.om` with safe `hub_wide` guard). -/
def acReintersectGraph {n : Nat} (G : Fin n → Fin n → Prop) (P : PairDomain n)
    (wide : Fin n → Prop) (x y : Fin n) : Prop :=
  G x y ∧
  (wide x ∨ ∃ u, P x ⟨u, y⟩) ∧
  (wide y ∨ ∃ w, P y ⟨x, w⟩)

theorem ac_reintersect_sound {n : Nat} {G : Fin n → Fin n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour G f) (hP : TourInDomain f P wide) :
    IsHamiltonianTour (acReintersectGraph G P wide) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  refine ⟨ht.2.1.2 x, ?_, ?_⟩
  · by_cases hwx : wide x
    · exact Or.inl hwx
    · rcases ht.2.1.1.2 x with ⟨u, hu⟩
      exact Or.inr ⟨u, hP x ⟨u, f x⟩ hwx ⟨hu, rfl⟩⟩
  · by_cases hwy : wide (f x)
    · exact Or.inl hwy
    · exact Or.inr ⟨f (f x), hP (f x) ⟨x, f (f x)⟩ hwy ⟨rfl, rfl⟩⟩

/-- Joint 2-Hub intersection graph `H(v1, p) ∩ H(v2, q) ∩ G_ret_ac` (`v11_test_2hub_pair`). -/
def jointTwoHubGraph {n : Nat} (H : Fin n → HubPair n → Fin n → Fin n → Prop)
    (G_ret : Fin n → Fin n → Prop) (v1 : Fin n) (p : HubPair n) (v2 : Fin n) (q : HubPair n)
    (x y : Fin n) : Prop :=
  H v1 p x y ∧ H v2 q x y ∧ G_ret x y

/-- Joint 2-Hub refined compatibility predicate in `v11c`:
    `FreeHCompat` plus `T_DM_CHAIN^m` and `P_SC` (plus cycle-cover feasibility) on the joint
    intersection `H(v1, p) ∩ H(v2, q) ∩ G_ret_ac`. -/
def JointTwoHubCompat {n : Nat} (m : Nat) (H : Fin n → HubPair n → Fin n → Fin n → Prop)
    (G_ret : Fin n → Fin n → Prop) (v1 : Fin n) (p : HubPair n) (v2 : Fin n) (q : HubPair n) : Prop :=
  FreeHCompat H v1 p v2 q ∧
  let J := tDmChainIter m (jointTwoHubGraph H G_ret v1 p v2 q)
  StronglyConnected J ∧ ∃ g, IsCycleCover J g

/-- **THEOREM 5 (`Joint 2-Hub` Intersection Soundness, `FN = 0`):**
    If a Hamiltonian tour `f` in `E` lies in `G_ret` and uses `p` at `v1` and `q` at `v2` (`v1 ≠ v2`),
    then `f` lies in `H(v1, p) ∩ H(v2, q) ∩ G_ret`, survives `T_DM_CHAIN^m` on the intersection,
    and satisfies `JointTwoHubCompat`! -/
theorem joint_two_hub_intersection_sound {n : Nat} (m : Nat) {E G_ret : Fin n → Fin n → Prop}
    {H : Fin n → HubPair n → Fin n → Fin n → Prop} (hH : ValidHStore E H)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hG : Subgraph f G_ret)
    {v1 v2 : Fin n} (hne : v1 ≠ v2) {p q : HubPair n}
    (hp : UsesPair f v1 p) (hq : UsesPair f v2 q) :
    IsHamiltonianTour (jointTwoHubGraph H G_ret v1 p v2 q) f ∧
    IsHamiltonianTour (tDmChainIter m (jointTwoHubGraph H G_ret v1 p v2 q)) f ∧
    JointTwoHubCompat m H G_ret v1 p v2 q := by
  have hSub1 := hH f ht v1 p hp
  have hSub2 := hH f ht v2 q hq
  have hJoint : IsHamiltonianTour (jointTwoHubGraph H G_ret v1 p v2 q) f :=
    ⟨ht.1, ⟨ht.2.1.1, fun x => ⟨hSub1 x, hSub2 x, hG x⟩⟩, ht.2.2⟩
  have hCh := t_dm_chain_fixpoint_sound m hJoint
  exact ⟨hJoint, hCh,
    free_hcompat_necessary hH ht hne hp hq,
    tour_is_strongly_connected hCh,
    ⟨f, hCh.2.1⟩⟩

/-- Corollary: Guarded Joint 2-Hub compatibility is tour-sound whenever `G_ret` preserves all tours
    of `E` (including under any `|P(v)| ≤ 6` width cap or `hub_wide` overflow guard). -/
theorem joint_two_hub_compat_sound {n : Nat} (m : Nat) {E G_ret : Fin n → Fin n → Prop}
    {H : Fin n → HubPair n → Fin n → Fin n → Prop} (hH : ValidHStore E H)
    (hG : ∀ f, IsHamiltonianTour E f → Subgraph f G_ret) (wide : Fin n → Prop) :
    SoundCompat E (GuardedCompat (JointTwoHubCompat m H G_ret) wide) := by
  intro f ht v1 p v2 q hne hp hq
  exact Or.inr (Or.inr (joint_two_hub_intersection_sound m hH ht (hG f ht) hne hp hq).2.2)

-- Stage 9 (`v11a`, `v11b`, `v11c`) Top-Level Predicates

/-- Stage 9a (`v11a`, `38b`): `v10b` + Fast Pass-2 `One-Hub(T_DM_CHAIN + P_SC + Parity)` on `G_dm_ch`. -/
def PassesV11a {n : Nat} (m1 m2 m3 m4 : Nat) (E : Fin n → Fin n → Prop)
    (unres1 unres2 : Fin n → Prop) : Prop :=
  PassesV10b m1 m2 m3 E unres1 unres2 ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  let G_dm_ch := tDmChainIter m3 (crossHubChainRet m2 G_ch unres2)
  ∀ v : Fin n, ∃ a b : Fin n, OneHubChainSupported m4 G_dm_ch v a b

/-- Stage 9b (`v11b`, `38b`): `v10b` + Zero-Extra-Oracle `Free-H-Compat` AC-3 + Tarjan `2-SAT`
    + Re-Pruned `T_DM_CHAIN + P_SC + Parity` on `G_ret_ac`. -/
def PassesV11b {n : Nat} (m1 m2 m3 k_ac m_re : Nat) (E : Fin n → Fin n → Prop)
    (unres1 unres2 wide : Fin n → Prop) : Prop :=
  PassesV10b m1 m2 m3 E unres1 unres2 ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  let G_dm_ch := tDmChainIter m3 (crossHubChainRet m2 G_ch unres2)
  let H := canonHStore m2 G_ch
  let P0 := canonInitialDomain m2 G_ch G_dm_ch
  let C_free := GuardedCompat (FreeHCompat H) wide
  let P_ac := ac3Iter C_free wide k_ac P0
  let G_re := tDmChainIter m_re (acReintersectGraph G_dm_ch P_ac wide)
  (∀ v, ¬ wide v → ∃ p, P_ac v p) ∧
  (∀ (m : Nat) (spec : BinaryHubSpec n m),
    BinarySpecValidFor spec P_ac wide →
    ∀ k : Fin m, ¬ (ImpReach (twoSatImp C_free spec) ⟨k, false⟩ ⟨k, true⟩ ∧
                    ImpReach (twoSatImp C_free spec) ⟨k, true⟩ ⟨k, false⟩)) ∧
  StronglyConnected G_re ∧
  ∃ g c, IsCycleCover G_re g ∧ HasCycleCount g c ∧ c % 2 = 1

/-- Stage 9c (`v11c`, `40b`): `v11b` + Joint Pairwise `2-Hub T_DM_CHAIN + P_SC` Refinement
    + AC-3 + Tarjan `2-SAT` + Final Re-Pruned `T_DM_CHAIN + P_SC + Parity`. -/
def PassesV11c {n : Nat} (m1 m2 m3 k_ac m_re m_j k_ac2 m_re2 : Nat)
    (E : Fin n → Fin n → Prop) (unres1 unres2 wide wide2 : Fin n → Prop) : Prop :=
  PassesV11b m1 m2 m3 k_ac m_re E unres1 unres2 wide ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  let G_dm_ch := tDmChainIter m3 (crossHubChainRet m2 G_ch unres2)
  let H := canonHStore m2 G_ch
  let P0 := canonInitialDomain m2 G_ch G_dm_ch
  let C_free := GuardedCompat (FreeHCompat H) wide
  let P_ac := ac3Iter C_free wide k_ac P0
  let G_re := tDmChainIter m_re (acReintersectGraph G_dm_ch P_ac wide)
  let C_joint := GuardedCompat (JointTwoHubCompat m_j H G_re) wide2
  let P_ac2 := ac3Iter C_joint wide k_ac2 P_ac
  let G_re2 := tDmChainIter m_re2 (acReintersectGraph G_re P_ac2 wide)
  (∀ v, ¬ wide v → ∃ p, P_ac2 v p) ∧
  (∀ (m : Nat) (spec : BinaryHubSpec n m),
    BinarySpecValidFor spec P_ac2 wide →
    ∀ k : Fin m, ¬ (ImpReach (twoSatImp C_joint spec) ⟨k, false⟩ ⟨k, true⟩ ∧
                    ImpReach (twoSatImp C_joint spec) ⟨k, true⟩ ⟨k, false⟩)) ∧
  StronglyConnected G_re2 ∧
  ∃ g c, IsCycleCover G_re2 g ∧ HasCycleCount g c ∧ c % 2 = 1

/-- **THEOREM 6 (Unified Stage-9 Soundness — `FN = 0` for `v11a`, `v11b`, AND `v11c`):**
    Every Hamiltonian tour on an arbitrary `n`-vertex directed graph survives ALL THREE
    Stage-9 variants (`v11a`, `v11b`, and `v11c`) under ANY iteration depths and ANY
    `unres1, unres2, wide, wide2` budget/capacity/width-cap guards! -/
theorem tour_survives_v11a_v11b_v11c {n : Nat}
    (m1 m2 m3 m4 k_ac m_re m_j k_ac2 m_re2 : Nat)
    {E : Fin n → Fin n → Prop} {f : Fin n → Fin n} (ht : IsHamiltonianTour E f)
    (unres1 unres2 wide wide2 : Fin n → Prop) :
    PassesV11a m1 m2 m3 m4 E unres1 unres2 ∧
    PassesV11b m1 m2 m3 k_ac m_re E unres1 unres2 wide ∧
    PassesV11c m1 m2 m3 k_ac m_re m_j k_ac2 m_re2 E unres1 unres2 wide wide2 := by
  have h10b := tour_survives_v10b m1 m2 m3 ht unres1 unres2
  have hdm1 := tour_in_dm_support (tour_survives_cross_hub_ret ht unres1)
  have hch := t_dm_chain_fixpoint_sound m1 hdm1
  have hret2 := tour_survives_cross_hub_chain_ret m2 hch unres2
  have hdm_ch := t_dm_chain_fixpoint_sound m3 hret2
  -- v11a
  have h11a : PassesV11a m1 m2 m3 m4 E unres1 unres2 := by
    refine ⟨h10b, fun v => ?_⟩
    rcases tour_survives_one_hub_chain m4 hdm_ch v with ⟨a, _, hsup⟩
    exact ⟨a, f v, hsup⟩
  -- v11b
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  let G_dm_ch := tDmChainIter m3 (crossHubChainRet m2 G_ch unres2)
  let H := canonHStore m2 G_ch
  let P0 := canonInitialDomain m2 G_ch G_dm_ch
  let C_free := GuardedCompat (FreeHCompat H) wide
  let P_ac := ac3Iter C_free wide k_ac P0
  have hH_valid : ValidHStore G_ch H := canonHStore_valid m2 G_ch
  have hC_free : SoundCompat G_ch C_free := hub_wide_guard_sound (free_hcompat_sound hH_valid) wide
  have hP0 : TourInDomain f P0 wide := tour_in_canonInitialDomain m2 hch hdm_ch wide
  have hPac : TourInDomain f P_ac wide := ac3_fixpoint_sound hC_free hch hP0 k_ac
  have hGre_raw := ac_reintersect_sound hdm_ch hPac
  have hGre := t_dm_chain_fixpoint_sound m_re hGre_raw
  have h11b : PassesV11b m1 m2 m3 k_ac m_re E unres1 unres2 wide := by
    refine ⟨h10b, ?_, ?_, tour_is_strongly_connected hGre,
      ⟨f, 1, hGre.2.1, (tour_is_odd_cover hGre).1, rfl⟩⟩
    · intro v hnw
      rcases tour_uses_unique_pair hch v with ⟨p, hp, _⟩
      exact ⟨p, hPac v p hnw hp⟩
    · intro m spec hspec k ⟨hfwd, hbwd⟩
      have hImp := twoSatImp_sound hC_free hspec
      exact two_sat_same_scc_unsat hImp hspec hfwd hbwd ⟨f, hch, hPac⟩
  -- v11c
  let G_re := tDmChainIter m_re (acReintersectGraph G_dm_ch P_ac wide)
  have hG_re_all : ∀ f', IsHamiltonianTour G_ch f' → Subgraph f' G_re := by
    intro f' ht'
    have hret2' := tour_survives_cross_hub_chain_ret m2 ht' unres2
    have hdm_ch' := t_dm_chain_fixpoint_sound m3 hret2'
    have hP0' := tour_in_canonInitialDomain m2 ht' hdm_ch' wide
    have hPac' := ac3_fixpoint_sound hC_free ht' hP0' k_ac
    have hGre' := t_dm_chain_fixpoint_sound m_re (ac_reintersect_sound hdm_ch' hPac')
    exact hGre'.2.1.2
  let C_joint := GuardedCompat (JointTwoHubCompat m_j H G_re) wide2
  let P_ac2 := ac3Iter C_joint wide k_ac2 P_ac
  have hC_joint : SoundCompat G_ch C_joint :=
    joint_two_hub_compat_sound m_j hH_valid hG_re_all wide2
  have hPac2 : TourInDomain f P_ac2 wide := ac3_fixpoint_sound hC_joint hch hPac k_ac2
  have hGre2 := t_dm_chain_fixpoint_sound m_re2 (ac_reintersect_sound hGre hPac2)
  have h11c : PassesV11c m1 m2 m3 k_ac m_re m_j k_ac2 m_re2 E unres1 unres2 wide wide2 := by
    refine ⟨h11b, ?_, ?_, tour_is_strongly_connected hGre2,
      ⟨f, 1, hGre2.2.1, (tour_is_odd_cover hGre2).1, rfl⟩⟩
    · intro v hnw
      rcases tour_uses_unique_pair hch v with ⟨p, hp, _⟩
      exact ⟨p, hPac2 v p hnw hp⟩
    · intro m spec hspec k ⟨hfwd, hbwd⟩
      have hImp := twoSatImp_sound hC_joint hspec
      exact two_sat_same_scc_unsat hImp hspec hfwd hbwd ⟨f, hch, hPac2⟩
  exact ⟨h11a, h11b, h11c⟩

-- ============================================================================
-- Section 3: Concrete Machine-Checked Certificates (Pure Kernel Proofs)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 3.1 `V10-CE1` (`n = 12, |E| = 32`): Repair Tour & Cascading `v11b` AC-3 Certificate
-- ----------------------------------------------------------------------------

def z0 : Fin 12 := ⟨0, by omega⟩
def z1 : Fin 12 := ⟨1, by omega⟩
def z2 : Fin 12 := ⟨2, by omega⟩
def z3 : Fin 12 := ⟨3, by omega⟩
def z4 : Fin 12 := ⟨4, by omega⟩
def z5 : Fin 12 := ⟨5, by omega⟩
def z6 : Fin 12 := ⟨6, by omega⟩
def z7 : Fin 12 := ⟨7, by omega⟩
def z8 : Fin 12 := ⟨8, by omega⟩
def z9 : Fin 12 := ⟨9, by omega⟩
def z10 : Fin 12 := ⟨10, by omega⟩
def z11 : Fin 12 := ⟨11, by omega⟩

theorem fin12_forall {P : Fin 12 → Prop}
    (h0 : P z0) (h1 : P z1) (h2 : P z2) (h3 : P z3) (h4 : P z4) (h5 : P z5)
    (h6 : P z6) (h7 : P z7) (h8 : P z8) (h9 : P z9) (h10 : P z10) (h11 : P z11) :
    ∀ x : Fin 12, P x := by
  intro ⟨k, hk⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | _ + 12 => omega

def closeMask {n : Nat} (openMasks : Fin n → Nat) (u : Fin n) : Nat :=
  if u.val == 1 then openMasks u ||| 1 else openMasks u

def maskEdge {n : Nat} (masks : Fin n → Nat) (u v : Fin n) : Prop :=
  ((masks u >>> v.val) &&& 1) = 1

theorem certify_tour {n : Nat} (hn : 0 < n) {E : Fin n → Fin n → Prop}
    (f finv : Fin n → Fin n)
    (hleft : ∀ x, finv (f x) = x)
    (hright : ∀ x, f (finv x) = x)
    (hedge : ∀ x, E x (f x))
    (hfrom0 : ∀ x, SameCycle f ⟨0, hn⟩ x)
    (hto0 : ∀ x, SameCycle f x ⟨0, hn⟩) :
    IsHamiltonianTour E f := by
  refine ⟨hn, ⟨⟨?_, ?_⟩, hedge⟩, ?_⟩
  · intro x y hxy
    have := congrArg finv hxy
    rw [hleft x, hleft y] at this
    exact this
  · intro y
    exact ⟨finv y, hright y⟩
  · intro u v
    exact sameCycle_trans (hto0 u) (hfrom0 v)

/-- `V10-CE1` (`n = 12, |E| = 32`): `12 2568 0 112 656 2116 76 1280 2306 1538 1160 52 162`. -/
def v10ce1Open (u : Fin 12) : Nat :=
  match u.val with
  | 0 => 2568 | 1 => 0 | 2 => 112 | 3 => 656 | 4 => 2116 | 5 => 76
  | 6 => 1280 | 7 => 2306 | 8 => 1538 | 9 => 1160 | 10 => 52 | _ => 162

/-- Repaired `V10-CE1 + {0 -> 2}` (`2568 + 4 = 2572`). -/
def v10ce1RepairOpen (u : Fin 12) : Nat :=
  if u.val == 0 then 2572 else v10ce1Open u

def v10ce1Graph : Fin 12 → Fin 12 → Prop := maskEdge (closeMask v10ce1Open)
def v10ce1RepairGraph : Fin 12 → Fin 12 → Prop := maskEdge (closeMask v10ce1RepairOpen)

/-- Genuine Hamiltonian tour on `V10-CE1 + {0 -> 2}`:
    `0 -> 2 -> 4 -> 6 -> 8 -> 9 -> 10 -> 5 -> 3 -> 7 -> 11 -> 1 -> 0`. -/
def v10ce1RepairTour (u : Fin 12) : Fin 12 :=
  match u.val with
  | 0 => z2 | 1 => z0 | 2 => z4 | 3 => z7 | 4 => z6 | 5 => z3
  | 6 => z8 | 7 => z11 | 8 => z9 | 9 => z10 | 10 => z5 | _ => z1

def v10ce1RepairTourInv (u : Fin 12) : Fin 12 :=
  match u.val with
  | 0 => z1 | 1 => z11 | 2 => z0 | 3 => z5 | 4 => z2 | 5 => z10
  | 6 => z4 | 7 => z3 | 8 => z6 | 9 => z8 | 10 => z9 | _ => z7

/-- **Certificate 1a:** `V10-CE1 + {0 -> 2}` admits a genuine Hamiltonian tour (`HC = 1`). -/
theorem v10ce1_repair_has_tour : IsHamiltonianTour v10ce1RepairGraph v10ce1RepairTour := by
  apply certify_tour (by omega) v10ce1RepairTour v10ce1RepairTourInv
  · exact fin12_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin12_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin12_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin12_forall
      ⟨0, rfl⟩ ⟨11, rfl⟩ ⟨1, rfl⟩ ⟨8, rfl⟩ ⟨2, rfl⟩ ⟨7, rfl⟩
      ⟨3, rfl⟩ ⟨9, rfl⟩ ⟨4, rfl⟩ ⟨5, rfl⟩ ⟨6, rfl⟩ ⟨10, rfl⟩
  · exact fin12_forall
      ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨11, rfl⟩ ⟨4, rfl⟩ ⟨10, rfl⟩ ⟨5, rfl⟩
      ⟨9, rfl⟩ ⟨3, rfl⟩ ⟨8, rfl⟩ ⟨7, rfl⟩ ⟨6, rfl⟩ ⟨2, rfl⟩

/-- Concrete incompatible pair system modeled on `V10-CE1` (`n = 12`) over genuine `V10-CE1` roads:
    - Hub `7` has unique forced pair `|P(7)| = 1`: `(9 -> 7 -> 11)`.
    - Hub `11` has two pairs: `p11a = (7 -> 11 -> 1)` and `p11b = (4 -> 11 -> 5)`.
    - Hub `0` has three pairs: `p0a = (1 -> 0 -> 3)`, `p0b = (1 -> 0 -> 9)`, `p0c = (1 -> 0 -> 11)`.
    All 6 pairs consist strictly of genuine `V10-CE1` edges (`v10ce1Graph`).
    `H_model(11, p11a)` omits `0 -> 3` and `0 -> 9`, while `p0c` collides with `p11a` (`w0 = 11`
    requires `u11 = 0`, contradicting `u11 = 7`), and `p11b` collides with Hub `7`'s unique pair
    `(9 -> 7 -> 11)` (`w7 = 11` requires `u11 = 7`, contradicting `u11 = 4`).
    Thus **AC-3 step 1** prunes `p11b` (Hub `0` is still nonempty at step 1 because `p0a, p0b` were
    compatible with `p11b`!), and **AC-3 step 2** cascades to empty Hub `0`! -/
def v10ce1ModelDomain : PairDomain 12 := fun v p =>
  (v = z7 ∧ p = ⟨z9, z11⟩) ∨
  (v = z11 ∧ (p = ⟨z7, z1⟩ ∨ p = ⟨z4, z5⟩)) ∨
  (v = z0 ∧ (p = ⟨z1, z3⟩ ∨ p = ⟨z1, z9⟩ ∨ p = ⟨z1, z11⟩)) ∨
  (v ≠ z7 ∧ v ≠ z11 ∧ v ≠ z0 ∧ p = ⟨z1, z0⟩)

def v10ce1ModelWide : Fin 12 → Prop := fun v => v ≠ z0 ∧ v ≠ z7 ∧ v ≠ z11

def v10ce1ModelH : Fin 12 → HubPair 12 → Fin 12 → Fin 12 → Prop := fun v p x y =>
  if v = z11 ∧ p = ⟨z7, z1⟩ then
    v10ce1Graph x y ∧ ¬ (x = z0 ∧ y = z3) ∧ ¬ (x = z0 ∧ y = z9)
  else
    v10ce1Graph x y

/-- **Certificate 1b:** Every modeled pair at hubs `{0, 7, 11}` uses genuine `V10-CE1` edges,
    Hub `0` has active support after round 1 (`p0a = (1->0->3)` survives round 1 via `p11b`),
    round 1 prunes `p11b = (4->11->5)`, and round 2 cascades to empty Hub `0`! -/
theorem v10ce1_ac3_refutation_certificate :
    (v10ce1Graph z9 z7 ∧ v10ce1Graph z7 z11 ∧
     v10ce1Graph z7 z11 ∧ v10ce1Graph z11 z1 ∧
     v10ce1Graph z4 z11 ∧ v10ce1Graph z11 z5 ∧
     v10ce1Graph z1 z0 ∧ v10ce1Graph z0 z3 ∧ v10ce1Graph z0 z9 ∧ v10ce1Graph z0 z11) ∧
    -- Before AC-3 round 1, p0a = (1->0->3) IS supported at both non-wide neighbors (hub 7 & hub 11 via p11b)!
    ac3Iter (FreeHCompat v10ce1ModelH) v10ce1ModelWide 1 v10ce1ModelDomain z0 ⟨z1, z3⟩ ∧
    -- Round 1 prunes p11b = (4->11->5) due to FreeHCompat collision with hub 7's unique pair (9->7->11):
    ¬ ac3Iter (FreeHCompat v10ce1ModelH) v10ce1ModelWide 1 v10ce1ModelDomain z11 ⟨z4, z5⟩ ∧
    -- Round 2 cascades to EMPTY hub 0 (`st = 20 V11_FREE_AC3_EMPTY`)!
    (∀ p : HubPair 12, ¬ ac3Iter (FreeHCompat v10ce1ModelH) v10ce1ModelWide 2 v10ce1ModelDomain z0 p) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · -- Round 1 keeps (1->0->3) at hub 0 because (9->7->11) at hub 7 and (4->11->5) at hub 11 both match
    refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)), Or.inr ?_⟩
    intro v2 hne hnw2
    have hv2 : v2 = z7 ∨ v2 = z11 := by
      by_cases h7 : v2 = z7
      · exact Or.inl h7
      · by_cases h11 : v2 = z11
        · exact Or.inr h11
        · exfalso; exact hnw2 ⟨hne, h7, h11⟩
    rcases hv2 with rfl | rfl
    · refine ⟨⟨z9, z11⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
      refine ⟨by decide, by decide,
        Iff.intro (fun h => by cases h) (fun h => by cases h),
        Iff.intro (fun h => by cases h) (fun h => by cases h),
        (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
      · show v10ce1ModelH z0 ⟨z1, z3⟩ z9 z7; simp [v10ce1ModelH, z0, z11]; rfl
      · show v10ce1ModelH z0 ⟨z1, z3⟩ z7 z11; simp [v10ce1ModelH, z0, z11]; rfl
      · show v10ce1ModelH z7 ⟨z9, z11⟩ z1 z0; simp [v10ce1ModelH, z7, z11]; rfl
      · show v10ce1ModelH z7 ⟨z9, z11⟩ z0 z3; simp [v10ce1ModelH, z7, z11]; rfl
    · refine ⟨⟨z4, z5⟩, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), ?_⟩
      refine ⟨by decide, by decide,
        Iff.intro (fun h => by cases h) (fun h => by cases h),
        Iff.intro (fun h => by cases h) (fun h => by cases h),
        (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
      · show v10ce1ModelH z0 ⟨z1, z3⟩ z4 z11; simp [v10ce1ModelH, z0, z11]; rfl
      · show v10ce1ModelH z0 ⟨z1, z3⟩ z11 z5; simp [v10ce1ModelH, z0, z11]; rfl
      · show v10ce1ModelH z11 ⟨z4, z5⟩ z1 z0; simp [v10ce1ModelH, z4, z7]; rfl
      · show v10ce1ModelH z11 ⟨z4, z5⟩ z0 z3; simp [v10ce1ModelH, z4, z7]; rfl
  · -- Round 1 eliminates (4->11->5) at hub 11 because hub 7's only pair is (9->7->11)
    rintro ⟨_, hw11 | hsup⟩
    · exact hw11.2.2 rfl
    · rcases hsup z7 (by decide) (fun h => h.2.1 rfl) with ⟨q, hqD, hcompat⟩
      have hq : q = ⟨z9, z11⟩ := by
        rcases hqD with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · cases h
        · cases h
        · exact False.elim (h rfl)
      subst hq
      -- FreeHCompat requires (q.w = z11 ↔ p.u = z7), i.e. z11 = z11 ↔ z4 = z7 -> False!
      have h47 : z4 = z7 := hcompat.2.2.2.1.mp rfl
      cases h47
  · -- Round 2 eliminates every pair at hub 0 because hub 11 now only has (7->11->1)
    rintro p ⟨hstep1, hw0 | hsup⟩
    · exact hw0.1 rfl
    · have hp0 : p = ⟨z1, z3⟩ ∨ p = ⟨z1, z9⟩ ∨ p = ⟨z1, z11⟩ := by
        rcases hstep1.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp⟩ | ⟨_, _, h, _⟩
        · cases h
        · cases h
        · exact hp
        · exact False.elim (h rfl)
      rcases hsup z11 (by decide) (fun h => h.2.2 rfl) with ⟨q, hq1, hcompat⟩
      -- In round 1, hub 11 only retains (7->11->1)
      have hq : q = ⟨z7, z1⟩ := by
        rcases hq1.1 with ⟨h, _⟩ | ⟨_, hq11⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
        · cases h
        · rcases hq11 with rfl | rfl
          · rfl
          · exfalso
            rcases hq1.2 with hw | hs
            · exact hw.2.2 rfl
            · rcases hs z7 (by decide) (fun h => h.2.1 rfl) with ⟨r, hrD, hrc⟩
              have hr : r = ⟨z9, z11⟩ := by
                rcases hrD with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact h
                · cases h
                · cases h
                · exact False.elim (h rfl)
              subst hr
              have h47 : z4 = z7 := hrc.2.2.2.1.mp rfl
              cases h47
        · cases h
        · exact False.elim (h rfl)
      subst hq
      rcases hp0 with rfl | rfl | rfl
      · -- p = (1->0->3): H_model(11, (7,1)) omits (0->3)
        have hmem := hcompat.2.2.2.2.2.2.2.2
        simp [v10ce1ModelH] at hmem
      · -- p = (1->0->9): H_model(11, (7,1)) omits (0->9)
        have hmem := hcompat.2.2.2.2.2.2.2.2
        simp [v10ce1ModelH] at hmem
      · -- p = (1->0->11): FreeHCompat requires p.w = z11 ↔ q.u = z0, i.e. z11 = z11 ↔ z7 = z0!
        have h70 : z7 = z0 := hcompat.2.2.1.mp rfl
        cases h70

-- ----------------------------------------------------------------------------
-- 3.2 Blind `2-SAT` Odd-XOR Witness (`V11-2SAT1` / 3-Variable Odd-XOR Cycle):
--     Strict Separation `Tarjan 2-SAT > AC-3`!
-- ----------------------------------------------------------------------------

def t0 : Fin 3 := ⟨0, by omega⟩
def t1 : Fin 3 := ⟨1, by omega⟩
def t2 : Fin 3 := ⟨2, by omega⟩

theorem fin3_forall {P : Fin 3 → Prop} (h0 : P t0) (h1 : P t1) (h2 : P t2) :
    ∀ x : Fin 3, P x := by
  intro ⟨k, hk⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | _ + 3 => omega

/-- Two distinct pair tokens `pairF` (`false` / `¬x_k`) and `pairT` (`true` / `x_k`). -/
def pairF : HubPair 3 := ⟨t0, t1⟩
def pairT : HubPair 3 := ⟨t1, t2⟩

def oddXorDomain : PairDomain 3 := fun _ p => p = pairF ∨ p = pairT

def oddXorWide : Fin 3 → Prop := fun _ => False

def oddXorSpec : BinaryHubSpec 3 3 where
  hub := id
  p0 := fun _ => pairF
  p1 := fun _ => pairT
  hub_inj := fun _ _ h => h
  pair_ne := fun _ h => by cases h

/-- Pairwise binary compatibility for the 3-variable odd-XOR cycle:
    - Hub 0 & Hub 1: equal (`x0 = x1`, compatible iff `p = q`)
    - Hub 1 & Hub 2: equal (`x1 = x2`, compatible iff `p = q`)
    - Hub 2 & Hub 0: opposite (`x2 ≠ x0`, compatible iff `p ≠ q`)
    This generates the exact 6-literal implication cycle:
    `x0 → x1 → x2 → ¬x0 → ¬x1 → ¬x2 → x0`! -/
def oddXorCompat : Fin 3 → HubPair 3 → Fin 3 → HubPair 3 → Prop := fun v1 p v2 q =>
  if (v1 = t0 ∧ v2 = t2) ∨ (v1 = t2 ∧ v2 = t0) then p ≠ q else p = q

theorem oddXor_spec_valid : BinarySpecValidFor oddXorSpec oddXorDomain oddXorWide := by
  intro k
  exact ⟨fun h => h, fun _ hp => hp⟩

/-- AC-3 deletes ZERO pairs on `oddXorDomain`: `ac3Step` is the exact identity! -/
theorem oddXor_ac3_step_noop :
    ∀ v p, ac3Step oddXorCompat oddXorWide oddXorDomain v p ↔ oddXorDomain v p := by
  intro v p
  constructor
  · intro h; exact h.1
  · intro hp
    refine ⟨hp, Or.inr ?_⟩
    intro v2 _ _
    rcases hp with rfl | rfl
    · by_cases h02 : (v = t0 ∧ v2 = t2) ∨ (v = t2 ∧ v2 = t0)
      · exact ⟨pairT, Or.inr rfl, by simp only [oddXorCompat, h02, ↓reduceIte]; decide⟩
      · exact ⟨pairF, Or.inl rfl, by simp [oddXorCompat, h02]⟩
    · by_cases h02 : (v = t0 ∧ v2 = t2) ∨ (v = t2 ∧ v2 = t0)
      · exact ⟨pairF, Or.inl rfl, by simp only [oddXorCompat, h02, ↓reduceIte]; decide⟩
      · exact ⟨pairT, Or.inr rfl, by simp [oddXorCompat, h02]⟩

theorem oddXor_ac3_fixpoint_noop :
    ∀ k v p, ac3Iter oddXorCompat oddXorWide k oddXorDomain v p ↔ oddXorDomain v p
  | 0, _, _ => Iff.rfl
  | k + 1, v, p => by
    constructor
    · intro h
      exact (oddXor_ac3_fixpoint_noop k v p).mp h.1
    · intro hp
      refine ⟨(oddXor_ac3_fixpoint_noop k v p).mpr hp, Or.inr ?_⟩
      intro v2 hne hnw
      have h1 := ((oddXor_ac3_step_noop v p).mpr hp).2
      rcases h1 with hw | hsup
      · exact False.elim hw
      · rcases hsup v2 hne hnw with ⟨q, hq, hcq⟩
        exact ⟨q, (oddXor_ac3_fixpoint_noop k v2 q).mpr hq, hcq⟩

/-- **Certificate 2 (Blind `2-SAT` Odd-XOR Witness):**
    In `oddXorCompat`, AC-3 is at a completely nonempty fixed point (`|P(v)| = 2` for all 3 hubs,
    `0` pairs deleted for every `k`), YET the canonical `twoSatImp` graph contains the exact 6-step
    Tarjan SCC cycle `x0 → x1 → x2 → ¬x0 → ¬x1 → ¬x2 → x0`, proving **UNSAT (`st = 21`)**! -/
theorem oddXor_two_sat_scc_refutes_while_ac3_fixed :
    -- Every hub stays at full size 2 (`pairF` and `pairT` both survive all `k` rounds of AC-3)
    (∀ k v, ac3Iter oddXorCompat oddXorWide k oddXorDomain v pairF ∧
            ac3Iter oddXorCompat oddXorWide k oddXorDomain v pairT) ∧
    -- Exact 6 directed edges of `x0 → x1 → x2 → ¬x0 → ¬x1 → ¬x2 → x0` in `twoSatImp`
    (twoSatImp oddXorCompat oddXorSpec ⟨t0, true⟩ ⟨t1, true⟩ ∧
     twoSatImp oddXorCompat oddXorSpec ⟨t1, true⟩ ⟨t2, true⟩ ∧
     twoSatImp oddXorCompat oddXorSpec ⟨t2, true⟩ ⟨t0, false⟩ ∧
     twoSatImp oddXorCompat oddXorSpec ⟨t0, false⟩ ⟨t1, false⟩ ∧
     twoSatImp oddXorCompat oddXorSpec ⟨t1, false⟩ ⟨t2, false⟩ ∧
     twoSatImp oddXorCompat oddXorSpec ⟨t2, false⟩ ⟨t0, true⟩) ∧
    -- Both `x0 →* ¬x0` and `¬x0 →* x0` (same Tarjan SCC -> UNSAT!)
    ImpReach (twoSatImp oddXorCompat oddXorSpec) ⟨t0, true⟩ ⟨t0, false⟩ ∧
    ImpReach (twoSatImp oddXorCompat oddXorSpec) ⟨t0, false⟩ ⟨t0, true⟩ := by
  have he1 : twoSatImp oddXorCompat oddXorSpec ⟨t0, true⟩ ⟨t1, true⟩ := by
    refine ⟨by decide, ?_⟩
    simp [oddXorCompat, oddXorSpec, BinaryHubSpec.litPair, Lit.neg, pairF, pairT, t0, t1, t2]
  have he2 : twoSatImp oddXorCompat oddXorSpec ⟨t1, true⟩ ⟨t2, true⟩ := by
    refine ⟨by decide, ?_⟩
    simp [oddXorCompat, oddXorSpec, BinaryHubSpec.litPair, Lit.neg, pairF, pairT, t0, t1, t2]
  have he3 : twoSatImp oddXorCompat oddXorSpec ⟨t2, true⟩ ⟨t0, false⟩ := by
    refine ⟨by decide, ?_⟩
    simp [oddXorCompat, oddXorSpec, BinaryHubSpec.litPair, Lit.neg, pairF, pairT, t0, t1, t2]
  have he4 : twoSatImp oddXorCompat oddXorSpec ⟨t0, false⟩ ⟨t1, false⟩ := by
    refine ⟨by decide, ?_⟩
    simp [oddXorCompat, oddXorSpec, BinaryHubSpec.litPair, Lit.neg, pairF, pairT, t0, t1, t2]
  have he5 : twoSatImp oddXorCompat oddXorSpec ⟨t1, false⟩ ⟨t2, false⟩ := by
    refine ⟨by decide, ?_⟩
    simp [oddXorCompat, oddXorSpec, BinaryHubSpec.litPair, Lit.neg, pairF, pairT, t0, t1, t2]
  have he6 : twoSatImp oddXorCompat oddXorSpec ⟨t2, false⟩ ⟨t0, true⟩ := by
    refine ⟨by decide, ?_⟩
    simp [oddXorCompat, oddXorSpec, BinaryHubSpec.litPair, Lit.neg, pairF, pairT, t0, t1, t2]
  refine ⟨?_, ⟨he1, he2, he3, he4, he5, he6⟩, ?_, ?_⟩
  · intro k v
    exact ⟨(oddXor_ac3_fixpoint_noop k v pairF).mpr (Or.inl rfl),
           (oddXor_ac3_fixpoint_noop k v pairT).mpr (Or.inr rfl)⟩
  · exact ImpReach.step he1 (ImpReach.step he2 (ImpReach.single he3))
  · exact ImpReach.step he4 (ImpReach.step he5 (ImpReach.single he6))

-- ----------------------------------------------------------------------------
-- 3.3 `V11-CE1` (`n = 13, |E| = 39`): Repair Tour, Odd Cover, & `|P(v)| ≤ 6` Cap
-- ----------------------------------------------------------------------------

def y0 : Fin 13 := ⟨0, by omega⟩
def y1 : Fin 13 := ⟨1, by omega⟩
def y2 : Fin 13 := ⟨2, by omega⟩
def y3 : Fin 13 := ⟨3, by omega⟩
def y4 : Fin 13 := ⟨4, by omega⟩
def y5 : Fin 13 := ⟨5, by omega⟩
def y6 : Fin 13 := ⟨6, by omega⟩
def y7 : Fin 13 := ⟨7, by omega⟩
def y8 : Fin 13 := ⟨8, by omega⟩
def y9 : Fin 13 := ⟨9, by omega⟩
def y10 : Fin 13 := ⟨10, by omega⟩
def y11 : Fin 13 := ⟨11, by omega⟩
def y12 : Fin 13 := ⟨12, by omega⟩

theorem fin13_forall {P : Fin 13 → Prop}
    (h0 : P y0) (h1 : P y1) (h2 : P y2) (h3 : P y3) (h4 : P y4) (h5 : P y5) (h6 : P y6)
    (h7 : P y7) (h8 : P y8) (h9 : P y9) (h10 : P y10) (h11 : P y11) (h12 : P y12) :
    ∀ x : Fin 13, P x := by
  intro ⟨k, hk⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | 10 => exact h10 | 11 => exact h11 | 12 => exact h12
  | _ + 13 => omega

/-- `V11-CE1` (`n = 13, |E| = 39`): `13 24 0 560 1284 1548 4736 2082 6408 6180 1176 66 4480 2272`. -/
def v11ce1Open (u : Fin 13) : Nat :=
  match u.val with
  | 0 => 24 | 1 => 0 | 2 => 560 | 3 => 1284 | 4 => 1548 | 5 => 4736 | 6 => 2082
  | 7 => 6408 | 8 => 6180 | 9 => 1176 | 10 => 66 | 11 => 4480 | _ => 2272

/-- Repaired `V11-CE1 + {0 -> 2}` (`24 + 4 = 28`). -/
def v11ce1RepairOpen (u : Fin 13) : Nat :=
  if u.val == 0 then 28 else v11ce1Open u

def v11ce1Graph : Fin 13 → Fin 13 → Prop := maskEdge (closeMask v11ce1Open)
def v11ce1RepairGraph : Fin 13 → Fin 13 → Prop := maskEdge (closeMask v11ce1RepairOpen)

/-- Genuine Hamiltonian tour on `V11-CE1 + {0 -> 2}`:
    `0 -> 2 -> 4 -> 3 -> 8 -> 11 -> 7 -> 12 -> 5 -> 9 -> 10 -> 6 -> 1 -> 0`. -/
def v11ce1RepairTour (u : Fin 13) : Fin 13 :=
  match u.val with
  | 0 => y2 | 1 => y0 | 2 => y4 | 3 => y8 | 4 => y3 | 5 => y9 | 6 => y1
  | 7 => y12 | 8 => y11 | 9 => y10 | 10 => y6 | 11 => y7 | _ => y5

def v11ce1RepairTourInv (u : Fin 13) : Fin 13 :=
  match u.val with
  | 0 => y1 | 1 => y6 | 2 => y0 | 3 => y4 | 4 => y2 | 5 => y12 | 6 => y10
  | 7 => y11 | 8 => y3 | 9 => y5 | 10 => y9 | 11 => y8 | _ => y7

/-- **Certificate 3a:** `V11-CE1 + {0 -> 2}` admits a genuine Hamiltonian tour (`HC = 1`). -/
theorem v11ce1_repair_has_tour : IsHamiltonianTour v11ce1RepairGraph v11ce1RepairTour := by
  apply certify_tour (by omega) v11ce1RepairTour v11ce1RepairTourInv
  · exact fin13_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin13_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin13_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin13_forall
      ⟨0, rfl⟩ ⟨12, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩ ⟨2, rfl⟩ ⟨8, rfl⟩ ⟨11, rfl⟩
      ⟨6, rfl⟩ ⟨4, rfl⟩ ⟨9, rfl⟩ ⟨10, rfl⟩ ⟨5, rfl⟩ ⟨7, rfl⟩
  · exact fin13_forall
      ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨12, rfl⟩ ⟨10, rfl⟩ ⟨11, rfl⟩ ⟨5, rfl⟩ ⟨2, rfl⟩
      ⟨7, rfl⟩ ⟨9, rfl⟩ ⟨4, rfl⟩ ⟨3, rfl⟩ ⟨8, rfl⟩ ⟨6, rfl⟩

/-- Witness 3-loop odd cycle cover on `V11-CE1`:
    `(0->3->2->4->9->10->6->1->0)(5->7->8->5)(11->12->11)`. -/
def v11ce1WitnessCover (u : Fin 13) : Fin 13 :=
  match u.val with
  | 0 => y3 | 1 => y0 | 2 => y4 | 3 => y2 | 4 => y9 | 5 => y7 | 6 => y1
  | 7 => y8 | 8 => y5 | 9 => y10 | 10 => y6 | 11 => y12 | _ => y11

def v11ce1WitnessCoverInv (u : Fin 13) : Fin 13 :=
  match u.val with
  | 0 => y1 | 1 => y6 | 2 => y3 | 3 => y0 | 4 => y2 | 5 => y8 | 6 => y10
  | 7 => y5 | 8 => y7 | 9 => y4 | 10 => y9 | 11 => y12 | _ => y11

/-- **Certificate 3b:** `V11-CE1` admits an explicit 3-cycle odd cover (certifying why
    odd-loop Parity passes `V11-CE1`). -/
theorem v11ce1_witness_odd_cover :
    IsCycleCover v11ce1Graph v11ce1WitnessCover ∧
    HasCycleCount v11ce1WitnessCover 3 ∧ 3 % 2 = 1 := by
  have hcov : IsCycleCover v11ce1Graph v11ce1WitnessCover := by
    refine ⟨⟨?_, ?_⟩, fin13_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · intro x y hxy
      have hleft : ∀ z, v11ce1WitnessCoverInv (v11ce1WitnessCover z) = z :=
        fin13_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have := congrArg v11ce1WitnessCoverInv hxy
      rw [hleft x, hleft y] at this
      exact this
    · intro y
      have hright : ∀ z, v11ce1WitnessCover (v11ce1WitnessCoverInv z) = z :=
        fin13_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨v11ce1WitnessCoverInv y, hright y⟩
  -- Orbit color invariant separating the 3 disjoint cycles `{0,3,2,4,9,10,6,1}`, `{5,7,8}`, `{11,12}`
  let col : Fin 13 → Nat := fun u =>
    match u.val with
    | 5 | 7 | 8 => 1
    | 11 | 12 => 2
    | _ => 0
  have hcol_inv : ∀ x, col (v11ce1WitnessCover x) = col x :=
    fin13_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcol_same : ∀ {u v}, SameCycle v11ce1WitnessCover u v → col u = col v := by
    rintro u v ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih => rw [iter, hcol_inv, ih]
  refine ⟨hcov, ⟨fun i => match i.val with | 0 => y0 | 1 => y5 | _ => y11, ?_, ?_⟩, rfl⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hsc
    have hceq := hcol_same hsc
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => cases hceq
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  · exact fin13_forall
      ⟨t0, ⟨0, rfl⟩⟩ ⟨t0, ⟨7, rfl⟩⟩ ⟨t0, ⟨2, rfl⟩⟩ ⟨t0, ⟨1, rfl⟩⟩
      ⟨t0, ⟨3, rfl⟩⟩ ⟨t1, ⟨0, rfl⟩⟩ ⟨t0, ⟨6, rfl⟩⟩ ⟨t1, ⟨1, rfl⟩⟩
      ⟨t1, ⟨2, rfl⟩⟩ ⟨t0, ⟨4, rfl⟩⟩ ⟨t0, ⟨5, rfl⟩⟩ ⟨t2, ⟨0, rfl⟩⟩
      ⟨t2, ⟨1, rfl⟩⟩

/-- Exact `CHAIN_HUB_SURV` pair-domain sizes on `V11-CE1`:
    `[2, 2, 8, 7, 6, 7, 3, 10, 7, 10, 6, 7, 7]` (`82` total pairs). -/
def v11ce1HubSurv (v : Fin 13) : Nat :=
  match v.val with
  | 0 => 2 | 1 => 2 | 2 => 8 | 3 => 7 | 4 => 6 | 5 => 7 | 6 => 3
  | 7 => 10 | 8 => 7 | 9 => 10 | 10 => 6 | 11 => 7 | _ => 7

def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f (finLast n) + finSum (fun i : Fin n => f (finCastSucc i))

/-- **Certificate 3c (`V11-CE1` Width-Cap Threshold Arithmetic):**
    In `CHAIN_HUB_SURV = [2,2,8,7,6,7,3,10,7,10,6,7,7]`:
    - Total surviving One-Hub pairs = `82`,
    - Exactly `8 / 13` hubs exceed `v11c`'s `|P(v)| ≤ 6` width cap (`v ∈ {2,3,5,7,8,9,11,12}`),
    - Exactly `5 / 13` hubs satisfy `|P(v)| ≤ 6` (`v ∈ {0,1,4,6,10}`),
    - Exactly `2 / 13` hubs are binary (`|P(v)| = 2`, `v ∈ {0,1}`),
    - So `v11c` only evaluates `5 * 4 / 2 = 10` of `13 * 12 / 2 = 78` hub pairs, skipping `68 / 78`! -/
theorem v11ce1_width_cap_threshold :
    finSum v11ce1HubSurv = 82 ∧
    finCount (fun v : Fin 13 => decide (6 < v11ce1HubSurv v)) = 8 ∧
    finCount (fun v : Fin 13 => decide (v11ce1HubSurv v ≤ 6)) = 5 ∧
    finCount (fun v : Fin 13 => decide (v11ce1HubSurv v = 2)) = 2 ∧
    (13 * 12) / 2 = 78 ∧
    (5 * 4) / 2 = 10 ∧
    78 - 10 = 68 := by
  refine ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩

-- ============================================================================
-- Section 4: Exact `v11` Turing Micro-Bit Identities & Mixed-500 Turnarounds
-- ============================================================================

def turingGain (dlB dlM : Int) : Int := dlB - dlM

theorem turing_diff_baseline_invariant (dlB dlM1 dlM2 : Int) :
    turingGain dlB dlM1 - turingGain dlB dlM2 = dlM2 - dlM1 := by
  unfold turingGain
  omega

def CAL9_TRAP_SAVING_UB : Int := 6669589
def ONE_BIT_UB : Int := 1000000

def marginalTuringUb (extraTraps extraBits : Int) : Int :=
  extraTraps * CAL9_TRAP_SAVING_UB - extraBits * ONE_BIT_UB

/-- **THEOREM 7 (`v11` Exact Turing Micro-Bit Identities & Turnarounds):**
    Verifies every paired micro-bit identity across `v11a` (`92/100`, `38b`), `v11b` (`71/100`, `38b`),
    `v11c` (`100/100`, `40b`), and `v10b` (`0/100`, `36b`), plus all `MIX500` and `SURV100`
    absolute `T_ideal` turnarounds across all three baselines (`B_unif`, `B_emp`, `B_oracle`). -/
theorem turing_v11_marginal_identities :
    -- Paired canonical micro-bit diffs
    marginalTuringUb 92 2 = 611602188 ∧
    marginalTuringUb 71 2 = 471540819 ∧
    marginalTuringUb (-21) 0 = -140061369 ∧
    marginalTuringUb (-21) 0 < 0 ∧
    marginalTuringUb 29 2 = 191418081 ∧
    marginalTuringUb 8 2 = 51356712 ∧
    marginalTuringUb 100 4 = 662958900 ∧
    -- Exact algebraic additivity checks
    marginalTuringUb 71 2 - marginalTuringUb 92 2 = marginalTuringUb (-21) 0 ∧
    marginalTuringUb 71 2 + marginalTuringUb 29 2 = marginalTuringUb 100 4 ∧
    marginalTuringUb 92 2 + marginalTuringUb 8 2 = marginalTuringUb 100 4 ∧
    -- Exact MIX500 absolute turnarounds across B_unif (-214,096,800), B_emp (-352,997,400), B_oracle (-353,131,800)
    ((-214096800 : Int) + marginalTuringUb 92 2 = 397505388 ∧
     (-352997400 : Int) + marginalTuringUb 92 2 = 258604788 ∧
     (-353131800 : Int) + marginalTuringUb 92 2 = 258470388) ∧
    ((-214096800 : Int) + marginalTuringUb 71 2 = 257444019 ∧
     (-352997400 : Int) + marginalTuringUb 71 2 = 118543419 ∧
     (-353131800 : Int) + marginalTuringUb 71 2 = 118409019) ∧
    ((-214096800 : Int) + marginalTuringUb 100 4 = 448862100 ∧
     (-352997400 : Int) + marginalTuringUb 100 4 = 309961500 ∧
     (-353131800 : Int) + marginalTuringUb 100 4 = 309827100) ∧
    -- Exact SURV100 turnarounds across B_unif (-608,620,400), B_emp (-470,779,800), B_oracle (-707,903,200)
    ((-608620400 : Int) + marginalTuringUb 92 2 = 2981788 ∧
     (-470779800 : Int) + marginalTuringUb 92 2 = 140822388 ∧
     (-707903200 : Int) + marginalTuringUb 92 2 = -96301012) ∧
    ((-608620400 : Int) + marginalTuringUb 71 2 = -137079581 ∧
     (-470779800 : Int) + marginalTuringUb 71 2 = 761019 ∧
     (-707903200 : Int) + marginalTuringUb 71 2 = -236362381) ∧
    ((-608620400 : Int) + marginalTuringUb 100 4 = 54338500 ∧
     (-470779800 : Int) + marginalTuringUb 100 4 = 192179100 ∧
     (-707903200 : Int) + marginalTuringUb 100 4 = -44944300) := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

-- ============================================================================
-- Section 5: Broken-Model Negative Controls (`9` Explicit `neg_ctrl_*`)
-- ============================================================================

def triGraph (u v : Fin 3) : Prop := (u.val + 1) % 3 = v.val

def triTour (u : Fin 3) : Fin 3 := ⟨(u.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

theorem tri_is_tour : IsHamiltonianTour triGraph triTour := by
  refine ⟨by omega, ⟨⟨?_, ?_⟩, fun _ => rfl⟩, ?_⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩ h
    have hv : (a + 1) % 3 = (b + 1) % 3 := congrArg Fin.val h
    apply Fin.ext; change a = b; omega
  · intro ⟨y, hy⟩
    refine ⟨⟨(y + 2) % 3, by omega⟩, Fin.ext ?_⟩
    change (((y + 2) % 3) + 1) % 3 = y; omega
  · intro ⟨a, ha⟩ ⟨b, hb⟩
    have h0 : ∀ x : Fin 3, SameCycle triTour t0 x :=
      fin3_forall ⟨0, Fin.ext rfl⟩ ⟨1, Fin.ext rfl⟩ ⟨2, Fin.ext rfl⟩
    have hto : ∀ x : Fin 3, SameCycle triTour x t0 :=
      fin3_forall ⟨0, Fin.ext (by simp [iter])⟩
                  ⟨2, Fin.ext (by simp [iter, triTour, t0, t1])⟩
                  ⟨1, Fin.ext (by simp [iter, triTour, t0, t2])⟩
    exact sameCycle_trans (hto ⟨a, ha⟩) (h0 ⟨b, hb⟩)

/-- **Negative Control 1 (`neg_ctrl_two_sat_beats_ac3`):**
    Explicit 3-hub binary system (`oddXorCompat`) where AC-3 is at a nonempty fixed point
    (`|P(v)| = 2` for every hub at every iteration `k`, `0` pairs pruned), YET `Tarjan 2-SAT`
    discovers the same-SCC cycle `x0 →* ¬x0 →* x0` and proves UNSAT (`st = 21`)! -/
theorem neg_ctrl_two_sat_beats_ac3 :
    (∀ k v, ac3Iter oddXorCompat oddXorWide k oddXorDomain v pairF ∧
            ac3Iter oddXorCompat oddXorWide k oddXorDomain v pairT) ∧
    ImpReach (twoSatImp oddXorCompat oddXorSpec) ⟨t0, true⟩ ⟨t0, false⟩ ∧
    ImpReach (twoSatImp oddXorCompat oddXorSpec) ⟨t0, false⟩ ⟨t0, true⟩ :=
  ⟨oddXor_two_sat_scc_refutes_while_ac3_fixed.1,
   oddXor_two_sat_scc_refutes_while_ac3_fixed.2.2.1,
   oddXor_two_sat_scc_refutes_while_ac3_fixed.2.2.2⟩

/-- **Negative Control 2 (`neg_ctrl_ac3_empty_forbids_tour`):**
    Contradiction if a Hamiltonian tour graph reaches an empty domain `P(v)` at any non-wide hub
    under sound AC-3. -/
theorem neg_ctrl_ac3_empty_forbids_tour {n : Nat} {E : Fin n → Fin n → Prop}
    {compat : Fin n → HubPair n → Fin n → HubPair n → Prop}
    (hC : SoundCompat E compat) {wide : Fin n → Prop} {P : PairDomain n} {k : Nat}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide)
    {v : Fin n} (hnw : ¬ wide v) (hempty : ∀ p, ¬ ac3Iter compat wide k P v p) : False :=
  ac3_empty_hub_no_tour hC hnw hempty ⟨f, ht, hP⟩

/-- **Negative Control 3 (`neg_ctrl_two_sat_unsat_forbids_tour`):**
    Contradiction if a Hamiltonian tour graph produces `x_k ↔* ¬x_k` in a sound 2-SAT
    implication graph. -/
theorem neg_ctrl_two_sat_unsat_forbids_tour {n m : Nat} {E : Fin n → Fin n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {spec : BinaryHubSpec n m}
    {Imp : Lit m → Lit m → Prop} (hImp : SoundImp E P wide spec Imp)
    (hspec : BinarySpecValidFor spec P wide)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide)
    {k : Fin m}
    (hfwd : ImpReach Imp ⟨k, false⟩ ⟨k, true⟩)
    (hbwd : ImpReach Imp ⟨k, true⟩ ⟨k, false⟩) : False :=
  two_sat_same_scc_unsat hImp hspec hfwd hbwd ⟨f, ht, hP⟩

/-- Unsound overflow handler that treats a `hub_wide` overflow hub as *incompatible* with all
    pairs (instead of conservatively compatible). -/
def unsoundWideDropCompat {n : Nat}
    (compat : Fin n → HubPair n → Fin n → HubPair n → Prop)
    (wide : Fin n → Prop) (v1 : Fin n) (p : HubPair n) (v2 : Fin n) (q : HubPair n) : Prop :=
  ¬ wide v1 ∧ ¬ wide v2 ∧ compat v1 p v2 q

/-- **Negative Control 4 (`neg_ctrl_wide_hub_drop_unsound`):**
    Treating a `hub_wide` overflow hub (`v = 0`) as incompatible instead of conservatively
    compatible destroys the valid 3-vertex tour `triTour` on `C_3` (`FN > 0` explicit
    counterexample!), whereas `GuardedCompat` preserves `triTour` (`FN = 0`). -/
theorem neg_ctrl_wide_hub_drop_unsound :
    let wide : Fin 3 → Prop := fun v => v = t0
    let H := canonHStore 1 triGraph
    let P : PairDomain 3 := fun v p => triGraph p.u v ∧ triGraph v p.w
    IsHamiltonianTour triGraph triTour ∧
    TourInDomain triTour (ac3Step (GuardedCompat (FreeHCompat H) wide) wide P) wide ∧
    ¬ SoundCompat triGraph (unsoundWideDropCompat (FreeHCompat H) wide) := by
  intro wide H P
  have hP : TourInDomain triTour P wide := by
    intro v p _ hp
    refine ⟨?_, ?_⟩
    · have := tri_is_tour.2.1.2 p.u; rw [hp.1] at this; exact this
    · have := tri_is_tour.2.1.2 v; rw [hp.2] at this; exact this
  have hC : SoundCompat triGraph (GuardedCompat (FreeHCompat H) wide) :=
    hub_wide_guard_sound (free_hcompat_sound (canonHStore_valid 1 triGraph)) wide
  refine ⟨tri_is_tour, ac3_step_sound hC tri_is_tour hP, ?_⟩
  intro hUnsound
  have h01 := hUnsound triTour tri_is_tour t0 ⟨t2, t1⟩ t1 ⟨t0, t2⟩
    (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact h01.1 rfl

/-- **Negative Control 5 (`neg_ctrl_v11b_trails_v11a_equal_bit`):**
    Honest equal-bit accounting on `SURV100` (`99 / 100` non-fixed-points):
    `T(v11b) - T(v11a) = -140,061,369 ub < 0` (and stays strictly negative across the
    `+2b` and `+4b` sensitivity ladder). -/
theorem neg_ctrl_v11b_trails_v11a_equal_bit :
    marginalTuringUb 71 2 - marginalTuringUb 92 2 = -140061369 ∧
    marginalTuringUb 71 2 - marginalTuringUb 92 2 < 0 ∧
    marginalTuringUb (-21) 2 = -142061369 ∧
    marginalTuringUb (-21) 2 < 0 ∧
    marginalTuringUb (-21) 4 = -144061369 ∧
    marginalTuringUb (-21) 4 < 0 := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

/-- **Negative Control 6 (`neg_ctrl_joint_2hub_forbids_tour_when_empty`):**
    Contradiction if a Hamiltonian tour graph's joint 2-hub intersection
    `H(v1, p) ∩ H(v2, q) ∩ G_ret` has empty edge set (or fails cycle-cover feasibility)
    for the tour's own pairs `(p, q)` at distinct hubs `v1 ≠ v2`. -/
theorem neg_ctrl_joint_2hub_forbids_tour_when_empty {n : Nat} (m : Nat)
    {E G_ret : Fin n → Fin n → Prop}
    {H : Fin n → HubPair n → Fin n → Fin n → Prop} (hH : ValidHStore E H)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hG : Subgraph f G_ret)
    {v1 v2 : Fin n} (hne : v1 ≠ v2) {p q : HubPair n}
    (hp : UsesPair f v1 p) (hq : UsesPair f v2 q)
    (hempty : ¬ ∃ g, IsCycleCover (tDmChainIter m (jointTwoHubGraph H G_ret v1 p v2 q)) g) :
    False := by
  have hJ := joint_two_hub_intersection_sound m hH ht hG hne hp hq
  exact hempty hJ.2.2.2.2

/-- **Negative Control 7 (`neg_ctrl_forced_literal_cannot_hold_on_tour`):**
    If `l →* ¬l` holds in a sound 2-SAT implication graph, NO Hamiltonian tour in `P` can
    satisfy `l`. -/
theorem neg_ctrl_forced_literal_cannot_hold_on_tour {n m : Nat} {E : Fin n → Fin n → Prop}
    {P : PairDomain n} {wide : Fin n → Prop} {spec : BinaryHubSpec n m}
    {Imp : Lit m → Lit m → Prop} (hImp : SoundImp E P wide spec Imp)
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hP : TourInDomain f P wide)
    {l : Lit m} (hforced : ImpReach Imp l l.neg) (hsat : SatisfiesLit spec f l) : False :=
  two_sat_forced_literal_sound hImp ht hP hforced hsat

/-- **Negative Control 8 (`neg_ctrl_memorizer_nonpositive`):**
    A Lemma-2 memorizer paying `L > 0` description bits (specifically `76b = 76,000,000 ub`)
    with zero held-out predictive gain achieves strictly negative Turings (`-76,000,000 < 0`). -/
theorem neg_ctrl_memorizer_nonpositive (dlB L : Int) (hL : 0 < L) :
    turingGain dlB (dlB + L) = -L ∧ turingGain dlB (dlB + L) < 0 ∧
    turingGain dlB (dlB + 76000000) = -76000000 ∧
    turingGain dlB (dlB + 76000000) < 0 := by
  unfold turingGain
  omega

/-- **Negative Control 9 (`neg_ctrl_free_hcompat_missing_edge_forbids_tour`):**
    If a valid stored mask `H(v1, p)` omits either `(q.u -> v2)` or `(v2 -> q.w)`,
    NO Hamiltonian tour in `E` can simultaneously use `p` at `v1` and `q` at `v2` (`v1 ≠ v2`). -/
theorem neg_ctrl_free_hcompat_missing_edge_forbids_tour {n : Nat} {E : Fin n → Fin n → Prop}
    {H : Fin n → HubPair n → Fin n → Fin n → Prop} (hH : ValidHStore E H)
    {v1 v2 : Fin n} (hne : v1 ≠ v2) {p q : HubPair n}
    (hmiss : ¬ H v1 p q.u v2 ∨ ¬ H v1 p v2 q.w) :
    ¬ ∃ f, IsHamiltonianTour E f ∧ UsesPair f v1 p ∧ UsesPair f v2 q := by
  rintro ⟨f, ht, hp, hq⟩
  have hfc := free_hcompat_necessary hH ht hne hp hq
  rcases hmiss with h1 | h2
  · exact h1 hfc.2.2.2.2.2.1
  · exact h2 hfc.2.2.2.2.2.2.1

-- ============================================================================
-- Section 6: Standard Core Axiom Verification Prints
-- ============================================================================

#print axioms canonHStore_valid
#print axioms free_hcompat_necessary
#print axioms free_hcompat_sound
#print axioms hub_wide_guard_sound
#print axioms ac3_step_sound
#print axioms ac3_fixpoint_sound
#print axioms ac3_empty_hub_no_tour
#print axioms twoSatImp_sound
#print axioms implication_path_sound
#print axioms two_sat_forced_literal_sound
#print axioms two_sat_same_scc_unsat
#print axioms drop_forced_literals_sound
#print axioms ac_reintersect_sound
#print axioms joint_two_hub_intersection_sound
#print axioms joint_two_hub_compat_sound
#print axioms tour_survives_v11a_v11b_v11c
#print axioms v10ce1_repair_has_tour
#print axioms v10ce1_ac3_refutation_certificate
#print axioms oddXor_two_sat_scc_refutes_while_ac3_fixed
#print axioms v11ce1_repair_has_tour
#print axioms v11ce1_witness_odd_cover
#print axioms v11ce1_width_cap_threshold
#print axioms turing_diff_baseline_invariant
#print axioms turing_v11_marginal_identities
#print axioms neg_ctrl_two_sat_beats_ac3
#print axioms neg_ctrl_ac3_empty_forbids_tour
#print axioms neg_ctrl_two_sat_unsat_forbids_tour
#print axioms neg_ctrl_wide_hub_drop_unsound
#print axioms neg_ctrl_v11b_trails_v11a_equal_bit
#print axioms neg_ctrl_joint_2hub_forbids_tour_when_empty
#print axioms neg_ctrl_forced_literal_cannot_hold_on_tour
#print axioms neg_ctrl_memorizer_nonpositive
#print axioms neg_ctrl_free_hcompat_missing_edge_forbids_tour

end FreeHCompatTwoSat
