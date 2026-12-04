/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/AntiSubtourChainFixedPointLaw.lean

  Formal Soundness of Stage 7 Second-Pass Pruning (v9a Depart-0, v9b Pass-2 One-Hub,
  v9c Full Pass-2 v8c) and Stage 8 Anti-Subtour Forced-Chain Elimination (T_CHAIN /
  T_DM_CHAIN, v10a, v10b, v10c) Breaking the Single-Hub Fixed-Point Wall,
  Machine-Checked Witness & Repair Certificates (V8-CE1, V9-SEP1, V9-CE2),
  Exact v9 & v10 Turing Micro-Bit Identities, and Broken-Model Negative Controls.

  Standalone zero-Mathlib Lean 4 proof (Lean 4.36.0).
  Zero unproven placeholders, zero unchecked VM evaluation, zero warnings, standard core axioms only.
-/

namespace AntiSubtourChainFixedPoint

-- ============================================================================
-- Section 1: Finite Counting, Pigeonhole, Bijections, and Tour Orbit Period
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

theorem sameCycle_invariant {n : Nat} {α : Type} {f : Fin n → Fin n} (inv : Fin n → α)
    (hinv : ∀ x, inv (f x) = inv x) {u v : Fin n} (h : SameCycle f u v) :
    inv u = inv v := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, hinv, ih]

def HasCycleCount {n : Nat} (f : Fin n → Fin n) (c : Nat) : Prop :=
  ∃ rep : Fin c → Fin n,
    (∀ i j : Fin c, SameCycle f (rep i) (rep j) → i = j) ∧
    (∀ v : Fin n, ∃ i : Fin c, SameCycle f (rep i) v)

-- ============================================================================
-- Section 2: Directed Graphs, Cycle Covers, Tours, v8c, v9 (a/b/c), & v10 (T_DM_CHAIN)
-- ============================================================================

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

theorem Reach.mono {n : Nat} {E₁ E₂ : Fin n → Fin n → Prop}
    (hsub : ∀ u v, E₁ u v → E₂ u v) {u v : Fin n} (h : Reach E₁ u v) : Reach E₂ u v := by
  induction h with
  | refl x => exact Reach.refl x
  | step huv _ ih => exact Reach.step (hsub _ _ huv) ih

def StronglyConnected {n : Nat} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, Reach E u v

def IsCycleCover {n : Nat} (E : Fin n → Fin n → Prop) (f : Fin n → Fin n) : Prop :=
  Bijective f ∧ ∀ v : Fin n, E v (f v)

def IsHamiltonianTour {n : Nat} (E : Fin n → Fin n → Prop) (f : Fin n → Fin n) : Prop :=
  0 < n ∧ IsCycleCover E f ∧ ∀ u v : Fin n, SameCycle f u v

/-- Dulmage-Mendelsohn cycle-cover support: edges belonging to at least one cycle cover. -/
def dmSupport {n : Nat} (E : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  ∃ g, IsCycleCover E g ∧ g u = v

theorem dmSupport_sub {n : Nat} {E : Fin n → Fin n → Prop} {u v : Fin n}
    (h : dmSupport E u v) : E u v := by
  rcases h with ⟨g, hg, rfl⟩
  exact hg.2 u

/-- Pin hub `v` to entry `a` and exit `b` (One-Hub restriction). -/
def pinHub {n : Nat} (E : Fin n → Fin n → Prop) (v a b : Fin n) (x y : Fin n) : Prop :=
  E x y ∧ (x = v → y = b) ∧ (y = v → x = a)

/-- Stage 4/6/7 One-Hub (`T_DM + P_SC + Parity`) support witness for `(a, v, b)`. -/
def OneHubPairSupported {n : Nat} (E : Fin n → Fin n → Prop) (v a b : Fin n) : Prop :=
  E a v ∧ E v b ∧
  StronglyConnected (dmSupport (pinHub E v a b)) ∧
  ∃ g c, IsCycleCover (dmSupport (pinHub E v a b)) g ∧ HasCycleCount g c ∧ c % 2 = 1

/-- Stage 5/6 Cross-Hub retained graph `E_ret` with safe partial-budget guard `unres`. -/
def crossHubRet {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop)
    (x y : Fin n) : Prop :=
  E x y ∧
  (unres x ∨ ∃ a, OneHubPairSupported E x a y) ∧
  (unres y ∨ ∃ b, OneHubPairSupported E y x b)

/-- Stage 6 `v8c`: Matching + `T_DM(E_ret)` + `P_SC(E_dm)` + odd-loop parity on `E_dm`. -/
def PassesV8c {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  (∃ g, IsCycleCover (crossHubRet E unres) g) ∧
  StronglyConnected (dmSupport (crossHubRet E unres)) ∧
  ∃ g c, IsCycleCover (dmSupport (crossHubRet E unres)) g ∧ HasCycleCount g c ∧ c % 2 = 1

-- Stage 7 (v9): Second-Pass Depart-0 (`v9a`), Pass-2 One-Hub (`v9b`), Full Pass-2 (`v9c`)

/-- `v9a` on `G_dm`: Entrance Town `0` has a departure `0 -> w` surviving `(1 -> 0, 0 -> w)`. -/
def PassesV9aOnDm {n : Nat} (h1 : 1 < n) (E_dm : Fin n → Fin n → Prop) : Prop :=
  ∃ w : Fin n, OneHubPairSupported E_dm ⟨0, by omega⟩ ⟨1, h1⟩ w

def PassesV9a {n : Nat} (h1 : 1 < n) (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  PassesV8c E unres ∧ PassesV9aOnDm h1 (dmSupport (crossHubRet E unres))

/-- `v9b` on `G_dm`: Every hub `v` has at least one surviving turn-pair `(a -> v -> b)`. -/
def PassesV9bOnDm {n : Nat} (E_dm : Fin n → Fin n → Prop) : Prop :=
  ∀ v : Fin n, ∃ a b : Fin n, OneHubPairSupported E_dm v a b

def PassesV9b {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  PassesV8c E unres ∧ PassesV9bOnDm (dmSupport (crossHubRet E unres))

/-- `v9c`: `v9b` plus a full second `v8c` pass on `G_dm` with safe budget mask `unres2`. -/
def PassesV9c {n : Nat} (E : Fin n → Fin n → Prop) (unres1 unres2 : Fin n → Prop) : Prop :=
  PassesV9b E unres1 ∧ PassesV8c (dmSupport (crossHubRet E unres1)) unres2

-- Stage 8 (v10): Forced Edges, Forced Chains, `T_FORCE1`, `T_CHAIN`, `T_DM_CHAIN`

/-- A road `u -> w` is forced in `E` if it is either the unique outgoing road of `u`
    or the unique incoming road of `w`. -/
def ForcedEdge {n : Nat} (E : Fin n → Fin n → Prop) (u w : Fin n) : Prop :=
  E u w ∧ ((∀ x : Fin n, E u x → x = w) ∨ (∀ y : Fin n, E y w → y = u))

/-- A forced chain of length `k` is a sequence `p_0 -> p_1 -> ... -> p_k` of forced roads. -/
def IsForcedChain {n k : Nat} (E : Fin n → Fin n → Prop) (p : Fin (k + 1) → Fin n) : Prop :=
  ∀ i : Fin k, ForcedEdge E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

/-- `T_FORCE1`: Every forced road `u -> w` excludes all competing roads out of `u` or into `w`. -/
def tForce1 {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  E x y ∧ (∀ w, ForcedEdge E x w → y = w) ∧ (∀ u, ForcedEdge E u y → x = u)

/-- A road `x -> y` is a forbidden backward chord of a forced chain in `E` if `x = p_j` and
    `y = p_i` for some forced chain `p` with `0 ≤ i < j ≤ k` and `j - i < n - 1`. -/
def IsBackwardChord {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ (k : Nat) (p : Fin (k + 1) → Fin n) (i j : Fin (k + 1)),
    IsForcedChain E p ∧ i.val < j.val ∧ j.val - i.val < n - 1 ∧ p j = x ∧ p i = y

/-- `T_CHAIN`: Delete all backward chords of forced chains (`j - i < n - 1`). -/
def tChain {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  E x y ∧ ¬ IsBackwardChord E x y

/-- One iteration of `T_DM_CHAIN`: `T_DM`, then `T_FORCE1`, then `T_CHAIN`. -/
def tDmChainStep {n : Nat} (E : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  tChain (tForce1 (dmSupport E))

/-- Finite `m`-step iteration of `T_DM_CHAIN` (converges in `≤ |E| ≤ n²` steps). -/
def tDmChainIter {n : Nat} : Nat → (Fin n → Fin n → Prop) → (Fin n → Fin n → Prop)
  | 0, E => E
  | m + 1, E => tDmChainStep (tDmChainIter m E)

/-- Every proper nonempty cut `S` has at least one crossing edge in `E`
    (necessary condition certified by the exact Subtour Elimination LP polytope). -/
def SatisfiesSubtourCuts {n : Nat} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ S : Fin n → Prop, (∃ a, S a) → (∃ b, ¬ S b) → ∃ u v, S u ∧ ¬ S v ∧ E u v

/-- Stage 8 `One-Hub(T_DM_CHAIN + P_SC + Parity)` support witness for `(a, v, b)`. -/
def OneHubChainSupported {n : Nat} (m : Nat) (E : Fin n → Fin n → Prop) (v a b : Fin n) : Prop :=
  E a v ∧ E v b ∧
  StronglyConnected (tDmChainIter m (pinHub E v a b)) ∧
  ∃ g c, IsCycleCover (tDmChainIter m (pinHub E v a b)) g ∧ HasCycleCount g c ∧ c % 2 = 1

/-- Stage 8c `One-Hub(T_DM_CHAIN + P_SC + Parity + Subtour LP)` support witness. -/
def OneHubChainLpSupported {n : Nat} (m : Nat) (E : Fin n → Fin n → Prop) (v a b : Fin n) : Prop :=
  OneHubChainSupported m E v a b ∧ SatisfiesSubtourCuts (tDmChainIter m (pinHub E v a b))

/-- Stage 8b `Cross-Hub(T_DM_CHAIN)` retained graph with safe partial-budget guard `unres`. -/
def crossHubChainRet {n : Nat} (m : Nat) (E : Fin n → Fin n → Prop) (unres : Fin n → Prop)
    (x y : Fin n) : Prop :=
  E x y ∧
  (unres x ∨ ∃ a, OneHubChainSupported m E x a y) ∧
  (unres y ∨ ∃ b, OneHubChainSupported m E y x b)

/-- Stage 8a `v10a`: `v9b` + `T_DM_CHAIN(G_dm) -> G_ch` + `One-Hub(T_DM_CHAIN + P_SC + Parity)`. -/
def PassesV10a {n : Nat} (m1 m2 : Nat) (E : Fin n → Fin n → Prop) (unres1 : Fin n → Prop) : Prop :=
  PassesV9b E unres1 ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  StronglyConnected G_ch ∧
  (∃ g c, IsCycleCover G_ch g ∧ HasCycleCount g c ∧ c % 2 = 1) ∧
  ∀ v : Fin n, ∃ a b : Fin n, OneHubChainSupported m2 G_ch v a b

/-- Stage 8b `v10b`: `v10a` + `Cross-Hub(T_DM_CHAIN)` + Matching + `T_DM_CHAIN + P_SC + Parity`. -/
def PassesV10b {n : Nat} (m1 m2 m3 : Nat) (E : Fin n → Fin n → Prop)
    (unres1 unres2 : Fin n → Prop) : Prop :=
  PassesV10a m1 m2 E unres1 ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  let G_ret := crossHubChainRet m2 G_ch unres2
  let G_dm_ch := tDmChainIter m3 G_ret
  (∃ g, IsCycleCover G_ret g) ∧
  StronglyConnected G_dm_ch ∧
  ∃ g c, IsCycleCover G_dm_ch g ∧ HasCycleCount g c ∧ c % 2 = 1

/-- Stage 8c `v10c`: `v10a` + Subtour cuts on `G_ch` + `One-Hub(T_DM_CHAIN + P_SC + Parity + LP)`. -/
def PassesV10c {n : Nat} (m1 m2 : Nat) (E : Fin n → Fin n → Prop) (unres1 : Fin n → Prop) : Prop :=
  PassesV10a m1 m2 E unres1 ∧
  let G_ch := tDmChainIter m1 (dmSupport (crossHubRet E unres1))
  SatisfiesSubtourCuts G_ch ∧
  ∀ v : Fin n, ∃ a b : Fin n, OneHubChainLpSupported m2 G_ch v a b

-- ============================================================================
-- Section 3: General Finite-Graph Soundness Theorems (v9 & v10, Arbitrary n)
-- ============================================================================

theorem reach_iter {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (hf : ∀ v, E v (f v)) : (k : Nat) → (u : Fin n) → Reach E u (iter f k u)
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
  · intro hxv
    rw [hxv]
  · intro hfxv
    exact ht.2.1.1.1 x a (hfxv.trans ha.symm)

theorem tour_survives_one_hub {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (v : Fin n) :
    ∃ a : Fin n, f a = v ∧ OneHubPairSupported E v a (f v) := by
  rcases ht.2.1.1.2 v with ⟨a, ha⟩
  have hdm_tour : IsHamiltonianTour (dmSupport (pinHub E v a (f v))) f :=
    tour_in_dm_support (tour_in_pinHub ht ha)
  refine ⟨a, ha, ?_, ht.2.1.2 v, tour_is_strongly_connected hdm_tour, ?_⟩
  · rw [← ha]
    exact ht.2.1.2 a
  · exact ⟨f, 1, hdm_tour.2.1, (tour_is_odd_cover hdm_tour).1, rfl⟩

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

theorem tour_survives_v8c {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (unres : Fin n → Prop) :
    PassesV8c E unres := by
  have hret := tour_survives_cross_hub_ret ht unres
  have hdm := tour_in_dm_support hret
  exact ⟨⟨f, hret.2.1⟩, tour_is_strongly_connected hdm,
    ⟨f, 1, hdm.2.1, (tour_is_odd_cover hdm).1, rfl⟩⟩

-- ----------------------------------------------------------------------------
-- 3.1 Stage 7 (v9) General Soundness & Strict Dominance Theorems
-- ----------------------------------------------------------------------------

/-- `v9a` (`Depart-0` on `G_dm`) Soundness (`FN = 0`): Every open-port Hamiltonian tour
    (`f 1 = 0`) witnesses a surviving outgoing departure `0 -> f 0` on `G_dm`. -/
theorem tour_depart0_sound {n : Nat} (h1 : 1 < n) {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (hclose : f ⟨1, h1⟩ = ⟨0, by omega⟩) :
    PassesV9aOnDm h1 (dmSupport E) := by
  have hdm : IsHamiltonianTour (dmSupport E) f := tour_in_dm_support ht
  have hpin : IsHamiltonianTour (dmSupport (pinHub (dmSupport E) ⟨0, by omega⟩ ⟨1, h1⟩ (f ⟨0, by omega⟩))) f :=
    tour_in_dm_support (tour_in_pinHub hdm hclose)
  refine ⟨f ⟨0, by omega⟩, ?_, hdm.2.1.2 ⟨0, by omega⟩, tour_is_strongly_connected hpin,
    ⟨f, 1, hpin.2.1, (tour_is_odd_cover hpin).1, rfl⟩⟩
  rw [← hclose]
  exact hdm.2.1.2 ⟨1, h1⟩

/-- `v9b` (Second-Pass `One-Hub` on `G_dm`) Soundness (`FN = 0`). -/
theorem tour_pass2_onehub_sound {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (unres : Fin n → Prop) :
    PassesV9b E unres := by
  refine ⟨tour_survives_v8c ht unres, ?_⟩
  have hdm : IsHamiltonianTour (dmSupport (crossHubRet E unres)) f :=
    tour_in_dm_support (tour_survives_cross_hub_ret ht unres)
  intro v
  rcases tour_survives_one_hub hdm v with ⟨a, _, hsup⟩
  exact ⟨a, f v, hsup⟩

/-- Strict Dominance `v9a ⊆ v9b` on any open-port graph (`in(0) = {1}`):
    every graph passing `v9b` also passes `v9a` (equivalently, `v9b` catches every graph `v9a` refutes). -/
theorem v9b_dominates_v9a {n : Nat} (h1 : 1 < n) {E : Fin n → Fin n → Prop}
    {unres : Fin n → Prop}
    (h_in0 : ∀ x : Fin n, E x ⟨0, by omega⟩ → x = ⟨1, h1⟩)
    (h9b : PassesV9b E unres) : PassesV9a h1 E unres := by
  refine ⟨h9b.1, ?_⟩
  rcases h9b.2 ⟨0, by omega⟩ with ⟨a, b, hsup⟩
  have haE : E a ⟨0, by omega⟩ := (dmSupport_sub hsup.1).1
  have ha1 : a = ⟨1, h1⟩ := h_in0 a haE
  subst ha1
  exact ⟨b, hsup⟩

/-- Strict Dominance `v9b ⊆ v9c`: `v9c` catches every graph refuted by `v9b`. -/
theorem v9c_dominates_v9b {n : Nat} {E : Fin n → Fin n → Prop}
    {unres1 unres2 : Fin n → Prop} (h9c : PassesV9c E unres1 unres2) : PassesV9b E unres1 :=
  h9c.1

/-- Unified Stage-7 Soundness (`FN = 0` for `v9a`, `v9b`, `v9c` under any budget masks). -/
theorem tour_survives_v9a_v9b_v9c {n : Nat} (h1 : 1 < n) {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (hclose : f ⟨1, h1⟩ = ⟨0, by omega⟩)
    (unres1 unres2 : Fin n → Prop) :
    PassesV9a h1 E unres1 ∧ PassesV9b E unres1 ∧ PassesV9c E unres1 unres2 := by
  have hret := tour_survives_cross_hub_ret ht unres1
  have hdm := tour_in_dm_support hret
  have h9b := tour_pass2_onehub_sound ht unres1
  have h9a : PassesV9a h1 E unres1 := ⟨h9b.1, tour_depart0_sound h1 hret hclose⟩
  have h9c : PassesV9c E unres1 unres2 := ⟨h9b, tour_survives_v8c hdm unres2⟩
  exact ⟨h9a, h9b, h9c⟩

-- ----------------------------------------------------------------------------
-- 3.2 Core Stage-8 Theorem: Single-Cycle Orbit Period & `T_CHAIN` / `T_DM_CHAIN` Soundness
-- ----------------------------------------------------------------------------

/-- Single-Cycle Orbit Period Theorem: No Hamiltonian tour on `n` vertices can close
    a cycle of length `1 ≤ m < n`. -/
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

/-- Every Hamiltonian tour must traverse every forced edge (unique out-road or unique in-road). -/
theorem tour_must_use_forced_edge {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {u w : Fin n} (hforced : ForcedEdge E u w) :
    f u = w := by
  rcases hforced.2 with hout | hin
  · exact hout (f u) (ht.2.1.2 u)
  · rcases ht.2.1.1.2 w with ⟨y, hy⟩
    have hyu : y = u := hin y (by rw [← hy]; exact ht.2.1.2 y)
    rw [← hyu]
    exact hy

/-- Induction along a forced chain: every Hamiltonian tour follows `p_0 -> p_1 -> ... -> p_k`
    step-for-step, so `p_j = iter f (j - i) (p_i)` for all `0 ≤ i ≤ j ≤ k`. -/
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

/-- Corollary in exact `(i, j)` index form: `p j = iter f (j - i) (p i)` for `i ≤ j ≤ k`. -/
theorem tour_follows_forced_chain_ij {n k : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {p : Fin (k + 1) → Fin n} (hchain : IsForcedChain E p)
    {i j : Fin (k + 1)} (hij : i.val ≤ j.val) :
    p j = iter f (j.val - i.val) (p i) := by
  have hd : i.val + (j.val - i.val) ≤ k := by
    have hj := j.isLt
    omega
  have h := tour_follows_forced_chain ht hchain (j.val - i.val) i hd
  have hidx : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (k + 1)) = j := by
    apply Fin.ext
    change i.val + (j.val - i.val) = j.val
    omega
  rw [hidx] at h
  exact h

/-- Pure Forced-Subcycle Exclusion: No Hamiltonian tour can exist if a forced chain
    closes a cycle of length `1 ≤ m < n`. -/
theorem forced_chain_no_proper_subcycle {n m : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {p : Fin (m + 1) → Fin n} (hchain : IsForcedChain E p)
    (hm_pos : 0 < m) (hm_lt : m < n)
    (hclosed : p ⟨m, by omega⟩ = p ⟨0, by omega⟩) : False := by
  have hwalk := tour_follows_forced_chain ht hchain m ⟨0, by omega⟩ (by show 0 + m ≤ m; omega)
  have hidx : (⟨0 + m, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (Nat.zero_add m)
  rw [hidx, hclosed] at hwalk
  exact tour_no_short_cycle ht hm_pos hm_lt (p ⟨0, by omega⟩) hwalk.symm

/-- **CORE STAGE-8 THEOREM (`T_CHAIN` Soundness for Arbitrary `n`):**
    Along ANY forced chain `p_0 -> p_1 -> ... -> p_k` in `E`, for ANY `0 ≤ i < j ≤ k`
    with `j - i < n - 1`, NO Hamiltonian tour `f` can use the backward chord `p_j -> p_i`! -/
theorem forced_chain_backward_chord_forbidden {n k : Nat} {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f)
    {p : Fin (k + 1) → Fin n} (hchain : IsForcedChain E p)
    {i j : Fin (k + 1)} (hij : i.val < j.val) (hlen : j.val - i.val < n - 1) :
    f (p j) ≠ p i := by
  intro hback
  have hwalk : p j = iter f (j.val - i.val) (p i) :=
    tour_follows_forced_chain_ij ht hchain (by omega)
  have hcyc : iter f (j.val - i.val + 1) (p i) = p i := by
    simp only [iter]
    rw [← hwalk]
    exact hback
  exact tour_no_short_cycle ht (by omega) (by omega) (p i) hcyc

/-- `T_FORCE1` Soundness: Deleting non-forced competing edges preserves every tour. -/
theorem t_force1_sound {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsHamiltonianTour (tForce1 E) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  refine ⟨ht.2.1.2 x, ?_, ?_⟩
  · intro w hfw
    exact tour_must_use_forced_edge ht hfw
  · intro u hfu
    have hfx : f u = f x := tour_must_use_forced_edge ht hfu
    exact (ht.2.1.1.1 u x hfx).symm

/-- `T_CHAIN` Soundness: Deleting all forced-chain backward chords (`j - i < n - 1`)
    preserves every Hamiltonian tour (`FN = 0`). -/
theorem t_chain_sound {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsHamiltonianTour (tChain E) f := by
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro x
  refine ⟨ht.2.1.2 x, ?_⟩
  rintro ⟨k, p, i, j, hchain, hij, hlen, hpj, hpi⟩
  have hback : f (p j) = p i := by rw [hpj, hpi]
  exact forced_chain_backward_chord_forbidden ht hchain hij hlen hback

/-- Single `T_DM_CHAIN` step soundness (`T_DM -> T_FORCE1 -> T_CHAIN` preserves every tour). -/
theorem t_dm_chain_step_sound {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsHamiltonianTour (tDmChainStep E) f :=
  t_chain_sound (t_force1_sound (tour_in_dm_support ht))

/-- `T_DM_CHAIN` Fixpoint Soundness: Any finite `m`-step iteration preserves every tour. -/
theorem t_dm_chain_fixpoint_sound {n : Nat} :
    (m : Nat) → {E : Fin n → Fin n → Prop} → {f : Fin n → Fin n} →
    IsHamiltonianTour E f → IsHamiltonianTour (tDmChainIter m E) f
  | 0, _, _, ht => ht
  | m + 1, _, _, ht => t_dm_chain_step_sound (t_dm_chain_fixpoint_sound m ht)

/-- Exact Subtour Cut Soundness: Every Hamiltonian tour crosses every proper nonempty cut `S`
    (so its 0/1 indicator vector is always feasible in the exact Subtour Elimination LP). -/
theorem tour_satisfies_subtour_cut {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : SatisfiesSubtourCuts E := by
  intro S ⟨a, hSa⟩ ⟨b, hnotSb⟩
  rcases ht.2.2 a b with ⟨k, hk⟩
  have hstep : ∀ (t : Nat) (x : Fin n), S x → ¬ S (iter f t x) →
      ∃ u v, S u ∧ ¬ S v ∧ E u v := by
    intro t
    induction t with
    | zero =>
      intro x hSx hnotSx
      exact False.elim (hnotSx hSx)
    | succ t ih =>
      intro x hSx hnotSsucc
      by_cases hmid : S (iter f t x)
      · exact ⟨iter f t x, f (iter f t x), hmid, hnotSsucc, ht.2.1.2 (iter f t x)⟩
      · exact ih x hSx hmid
  rw [← hk] at hnotSb
  exact hstep k a hSa hnotSb

/-- Stage 8 `One-Hub(T_DM_CHAIN + P_SC + Parity)` Soundness. -/
theorem tour_survives_one_hub_chain {n : Nat} (m : Nat) {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (v : Fin n) :
    ∃ a : Fin n, f a = v ∧ OneHubChainSupported m E v a (f v) := by
  rcases ht.2.1.1.2 v with ⟨a, ha⟩
  have hch : IsHamiltonianTour (tDmChainIter m (pinHub E v a (f v))) f :=
    t_dm_chain_fixpoint_sound m (tour_in_pinHub ht ha)
  refine ⟨a, ha, ?_, ht.2.1.2 v, tour_is_strongly_connected hch,
    ⟨f, 1, hch.2.1, (tour_is_odd_cover hch).1, rfl⟩⟩
  rw [← ha]
  exact ht.2.1.2 a

/-- Stage 8b `Cross-Hub(T_DM_CHAIN)` Soundness under arbitrary partial-budget mask `unres`. -/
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

/-- **Unified Stage-8 Soundness (`FN = 0` for `v10a`, `v10b`, and `v10c`):**
    Every Hamiltonian tour survives `v10a`, `v10b`, and `v10c` for any fixpoint depth
    `m1, m2, m3` and ANY partial-budget masks `unres1, unres2`! -/
theorem tour_survives_v10a_v10b_v10c {n : Nat} (m1 m2 m3 : Nat) {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) (unres1 unres2 : Fin n → Prop) :
    PassesV10a m1 m2 E unres1 ∧
    PassesV10b m1 m2 m3 E unres1 unres2 ∧
    PassesV10c m1 m2 E unres1 := by
  have h9b := tour_pass2_onehub_sound ht unres1
  have hdm : IsHamiltonianTour (dmSupport (crossHubRet E unres1)) f :=
    tour_in_dm_support (tour_survives_cross_hub_ret ht unres1)
  have hch : IsHamiltonianTour (tDmChainIter m1 (dmSupport (crossHubRet E unres1))) f :=
    t_dm_chain_fixpoint_sound m1 hdm
  have h10a : PassesV10a m1 m2 E unres1 := by
    refine ⟨h9b, tour_is_strongly_connected hch,
      ⟨f, 1, hch.2.1, (tour_is_odd_cover hch).1, rfl⟩, ?_⟩
    intro v
    rcases tour_survives_one_hub_chain m2 hch v with ⟨a, _, hsup⟩
    exact ⟨a, f v, hsup⟩
  have hret := tour_survives_cross_hub_chain_ret m2 hch unres2
  have hdm_ch := t_dm_chain_fixpoint_sound m3 hret
  have h10b : PassesV10b m1 m2 m3 E unres1 unres2 :=
    ⟨h10a, ⟨f, hret.2.1⟩, tour_is_strongly_connected hdm_ch,
      ⟨f, 1, hdm_ch.2.1, (tour_is_odd_cover hdm_ch).1, rfl⟩⟩
  have h10c : PassesV10c m1 m2 E unres1 := by
    refine ⟨h10a, tour_satisfies_subtour_cut hch, ?_⟩
    intro v
    rcases tour_survives_one_hub_chain m2 hch v with ⟨a, ha, hsup⟩
    have hpin_ch := t_dm_chain_fixpoint_sound m2 (tour_in_pinHub hch ha)
    exact ⟨a, f v, hsup, tour_satisfies_subtour_cut hpin_ch⟩
  exact ⟨h10a, h10b, h10c⟩

-- ============================================================================
-- Section 4: Concrete Machine-Checked Certificates (V8-CE1, V9-SEP1, V9-CE2)
-- ============================================================================

-- Helpers for `Fin 10` (V8-CE1, V9-SEP1)

def w0 : Fin 10 := ⟨0, by omega⟩
def w1 : Fin 10 := ⟨1, by omega⟩
def w2 : Fin 10 := ⟨2, by omega⟩
def w3 : Fin 10 := ⟨3, by omega⟩
def w4 : Fin 10 := ⟨4, by omega⟩
def w5 : Fin 10 := ⟨5, by omega⟩
def w6 : Fin 10 := ⟨6, by omega⟩
def w7 : Fin 10 := ⟨7, by omega⟩
def w8 : Fin 10 := ⟨8, by omega⟩
def w9 : Fin 10 := ⟨9, by omega⟩

theorem fin10_forall {P : Fin 10 → Prop}
    (h0 : P w0) (h1 : P w1) (h2 : P w2) (h3 : P w3) (h4 : P w4)
    (h5 : P w5) (h6 : P w6) (h7 : P w7) (h8 : P w8) (h9 : P w9) :
    ∀ x : Fin 10, P x := by
  intro ⟨k, hk⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | _ + 10 => omega

def closeMask10 (openMasks : Fin 10 → Nat) (u : Fin 10) : Nat :=
  if u.val == 1 then openMasks u ||| 1 else openMasks u

def maskEdge10 (masks : Fin 10 → Nat) (u v : Fin 10) : Prop :=
  ((masks u >>> v.val) &&& 1) = 1

theorem certify_tour10 {E : Fin 10 → Fin 10 → Prop} (f finv : Fin 10 → Fin 10)
    (hleft : ∀ x, finv (f x) = x)
    (hright : ∀ x, f (finv x) = x)
    (hedge : ∀ x, E x (f x))
    (hfrom0 : ∀ x, SameCycle f w0 x)
    (hto0 : ∀ x, SameCycle f x w0) :
    IsHamiltonianTour E f := by
  refine ⟨by omega, ⟨⟨?_, ?_⟩, hedge⟩, ?_⟩
  · intro x y hxy
    have := congrArg finv hxy
    rw [hleft x, hleft y] at this
    exact this
  · intro y
    exact ⟨finv y, hright y⟩
  · intro u v
    exact sameCycle_trans (hto0 u) (hfrom0 v)

-- ----------------------------------------------------------------------------
-- 4.1 V8-CE1 (`10 392 0 784 514 292 336 38 56 132 66`): `v9a` Depart-0 Refutes & Repair
-- ----------------------------------------------------------------------------

def v8ce1Open (u : Fin 10) : Nat :=
  match u.val with
  | 0 => 392 | 1 => 0 | 2 => 784 | 3 => 514 | 4 => 292
  | 5 => 336 | 6 => 38 | 7 => 56 | 8 => 132 | _ => 66

/-- `G_dm(V8-CE1)`: `136 0 272 512 36 272 2 40 132 64` (15 open roads, `deg_out(0) = 2`: `{3, 7}`). -/
def v8ce1DmOpen (u : Fin 10) : Nat :=
  match u.val with
  | 0 => 136 | 1 => 0 | 2 => 272 | 3 => 512 | 4 => 36
  | 5 => 272 | 6 => 2 | 7 => 40 | 8 => 132 | _ => 64

/-- Repaired `V8-CE1 + {0 -> 2}` (`392 + 4 = 396`). -/
def v8ce1RepairOpen (u : Fin 10) : Nat :=
  if u.val == 0 then 396 else v8ce1Open u

def v8ce1Graph : Fin 10 → Fin 10 → Prop := maskEdge10 (closeMask10 v8ce1Open)
def v8ce1DmGraph : Fin 10 → Fin 10 → Prop := maskEdge10 (closeMask10 v8ce1DmOpen)
def v8ce1RepairGraph : Fin 10 → Fin 10 → Prop := maskEdge10 (closeMask10 v8ce1RepairOpen)

theorem v8ce1_dm_sub_orig : ∀ u v, v8ce1DmGraph u v → v8ce1Graph u v := by
  refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | exact h | cases h)

def v8ce1Loop3 (u : Fin 10) : Prop :=
  u = w0 ∨ u = w1 ∨ u = w3 ∨ u = w6 ∨ u = w9

def v8ce1Loop7 (u : Fin 10) : Prop :=
  u = w0 ∨ u = w1 ∨ u = w3 ∨ u = w6 ∨ u = w7 ∨ u = w9

/-- Departure `0 -> 3` in `G_dm(V8-CE1)` forces the closed 5-cycle `0->3->9->6->1->0`
    missing Town `2`, so `pinHub G_dm 0 1 3` fails `OneHubPairSupported`. -/
theorem v8ce1_depart0_3_refuted :
    (∀ g, IsCycleCover (pinHub v8ce1DmGraph w0 w1 w3) g →
      g w0 = w3 ∧ g w3 = w9 ∧ g w9 = w6 ∧ g w6 = w1 ∧ g w1 = w0) ∧
    ¬ OneHubPairSupported v8ce1DmGraph w0 w1 w3 := by
  have hlock : ∀ g, IsCycleCover (pinHub v8ce1DmGraph w0 w1 w3) g →
      g w0 = w3 ∧ g w3 = w9 ∧ g w9 = w6 ∧ g w6 = w1 ∧ g w1 = w0 := by
    intro g hg
    have hg0 : g w0 = w3 := (hg.2 w0).2.1 rfl
    have hg3 : g w3 = w9 := by
      have h := (hg.2 w3).1; revert h; generalize g w3 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    have hg9 : g w9 = w6 := by
      have h := (hg.2 w9).1; revert h; generalize g w9 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    have hg6 : g w6 = w1 := by
      have h := (hg.2 w6).1; revert h; generalize g w6 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    have hg1 : g w1 = w0 := by
      have h := (hg.2 w1).1; revert h; generalize g w1 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    exact ⟨hg0, hg3, hg9, hg6, hg1⟩
  refine ⟨hlock, ?_⟩
  intro hsup
  have hclosed : ∀ u v, dmSupport (pinHub v8ce1DmGraph w0 w1 w3) u v →
      v8ce1Loop3 u → v8ce1Loop3 v := by
    rintro u v ⟨g, hg, rfl⟩ hu
    rcases hlock g hg with ⟨h0, h3, h9, h6, h1⟩
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h9)))
  have hpres : ∀ u v, Reach (dmSupport (pinHub v8ce1DmGraph w0 w1 w3)) u v →
      v8ce1Loop3 u → v8ce1Loop3 v := by
    intro u v hr
    induction hr with
    | refl _ => exact id
    | step huv _ ih => intro hu; exact ih (hclosed _ _ huv hu)
  rcases hpres w0 w2 (hsup.2.2.1 w0 w2) (Or.inl rfl) with c | c | c | c | c <;> cases c

/-- Departure `0 -> 7` in `G_dm(V8-CE1)` forces `7 -> 3` and the closed 6-cycle
    `0->7->3->9->6->1->0` missing Town `2`, so `pinHub G_dm 0 1 7` fails `OneHubPairSupported`. -/
theorem v8ce1_depart0_7_refuted :
    (∀ g, IsCycleCover (pinHub v8ce1DmGraph w0 w1 w7) g →
      g w0 = w7 ∧ g w7 = w3 ∧ g w3 = w9 ∧ g w9 = w6 ∧ g w6 = w1 ∧ g w1 = w0) ∧
    ¬ OneHubPairSupported v8ce1DmGraph w0 w1 w7 := by
  have hlock : ∀ g, IsCycleCover (pinHub v8ce1DmGraph w0 w1 w7) g →
      g w0 = w7 ∧ g w7 = w3 ∧ g w3 = w9 ∧ g w9 = w6 ∧ g w6 = w1 ∧ g w1 = w0 := by
    intro g hg
    have hg0 : g w0 = w7 := (hg.2 w0).2.1 rfl
    have hg7 : g w7 = w3 := by
      rcases hg.1.2 w3 with ⟨u, hu⟩
      have he := (hg.2 u).1; rw [hu] at he
      have hcases : u = w0 ∨ u = w7 := by
        clear hu; revert he; revert u
        refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
          first | exact Or.inl rfl | exact Or.inr rfl | cases h
      rcases hcases with rfl | rfl
      · exfalso; rw [hg0] at hu; cases hu
      · exact hu
    have hg3 : g w3 = w9 := by
      have h := (hg.2 w3).1; revert h; generalize g w3 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    have hg9 : g w9 = w6 := by
      have h := (hg.2 w9).1; revert h; generalize g w9 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    have hg6 : g w6 = w1 := by
      have h := (hg.2 w6).1; revert h; generalize g w6 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    have hg1 : g w1 = w0 := by
      have h := (hg.2 w1).1; revert h; generalize g w1 = y; revert y
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    exact ⟨hg0, hg7, hg3, hg9, hg6, hg1⟩
  refine ⟨hlock, ?_⟩
  intro hsup
  have hclosed : ∀ u v, dmSupport (pinHub v8ce1DmGraph w0 w1 w7) u v →
      v8ce1Loop7 u → v8ce1Loop7 v := by
    rintro u v ⟨g, hg, rfl⟩ hu
    rcases hlock g hg with ⟨h0, h7, h3, h9, h6, h1⟩
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h9)))
  have hpres : ∀ u v, Reach (dmSupport (pinHub v8ce1DmGraph w0 w1 w7)) u v →
      v8ce1Loop7 u → v8ce1Loop7 v := by
    intro u v hr
    induction hr with
    | refl _ => exact id
    | step huv _ ih => intro hu; exact ih (hclosed _ _ huv hu)
  rcases hpres w0 w2 (hsup.2.2.1 w0 w2) (Or.inl rfl) with c | c | c | c | c | c <;> cases c

/-- Both `G_dm(V8-CE1)` departures (`0 -> 3`, `0 -> 7`) fail, so `v9a` refutes `V8-CE1`
    and `G_dm(V8-CE1)` admits no Hamiltonian tour. -/
theorem v8ce1_dm_fails_v9a : ¬ PassesV9aOnDm (by omega : 1 < 10) v8ce1DmGraph := by
  rintro ⟨w, hsup⟩
  have hcases : ∀ y, v8ce1DmGraph w0 y → y = w3 ∨ y = w7 := by
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases h
  rcases hcases w hsup.2.1 with rfl | rfl
  · exact v8ce1_depart0_3_refuted.2 hsup
  · exact v8ce1_depart0_7_refuted.2 hsup

theorem v8ce1_dm_no_tour : ¬ ∃ f, IsHamiltonianTour v8ce1DmGraph f := by
  rintro ⟨f, hf⟩
  have hf1 : f w1 = w0 := by
    have h := hf.2.1.2 w1; revert h; generalize f w1 = y; revert y
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hsup := tour_depart0_sound (by omega : 1 < 10) hf hf1
  rcases hsup with ⟨w, hpair⟩
  have hcases : ∀ y, v8ce1DmGraph w0 y → y = w3 ∨ y = w7 := by
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases h
  have hw_dm : v8ce1DmGraph w0 w := dmSupport_sub hpair.2.1
  rcases hcases w hw_dm with rfl | rfl
  · have hpin_sub : ∀ u v, pinHub (dmSupport v8ce1DmGraph) w0 w1 w3 u v →
        pinHub v8ce1DmGraph w0 w1 w3 u v :=
      fun _ _ ⟨he, h1, h2⟩ => ⟨dmSupport_sub he, h1, h2⟩
    have hdm_sub : ∀ u v, dmSupport (pinHub (dmSupport v8ce1DmGraph) w0 w1 w3) u v →
        dmSupport (pinHub v8ce1DmGraph w0 w1 w3) u v :=
      fun _ _ ⟨g, hg, hgu⟩ => ⟨g, ⟨hg.1, fun x => hpin_sub x (g x) (hg.2 x)⟩, hgu⟩
    apply v8ce1_depart0_3_refuted.2
    refine ⟨rfl, rfl, fun u v => Reach.mono hdm_sub (hpair.2.2.1 u v), ?_⟩
    rcases hpair.2.2.2 with ⟨g, c, hcov, hcnt, hodd⟩
    exact ⟨g, c, ⟨hcov.1, fun x => hdm_sub x (g x) (hcov.2 x)⟩, hcnt, hodd⟩
  · have hpin_sub : ∀ u v, pinHub (dmSupport v8ce1DmGraph) w0 w1 w7 u v →
        pinHub v8ce1DmGraph w0 w1 w7 u v :=
      fun _ _ ⟨he, h1, h2⟩ => ⟨dmSupport_sub he, h1, h2⟩
    have hdm_sub : ∀ u v, dmSupport (pinHub (dmSupport v8ce1DmGraph) w0 w1 w7) u v →
        dmSupport (pinHub v8ce1DmGraph w0 w1 w7) u v :=
      fun _ _ ⟨g, hg, hgu⟩ => ⟨g, ⟨hg.1, fun x => hpin_sub x (g x) (hg.2 x)⟩, hgu⟩
    apply v8ce1_depart0_7_refuted.2
    refine ⟨rfl, rfl, fun u v => Reach.mono hdm_sub (hpair.2.2.1 u v), ?_⟩
    rcases hpair.2.2.2 with ⟨g, c, hcov, hcnt, hodd⟩
    exact ⟨g, c, ⟨hcov.1, fun x => hdm_sub x (g x) (hcov.2 x)⟩, hcnt, hodd⟩

/-- Genuine tour `(0->2->4->5->8->7->3->9->6->1->0)` on repaired `V8-CE1 + {0 -> 2}`. -/
def v8ce1RepairTour (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w2 | 1 => w0 | 2 => w4 | 3 => w9 | 4 => w5
  | 5 => w8 | 6 => w1 | 7 => w3 | 8 => w7 | _ => w6

def v8ce1RepairTourInv (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w1 | 1 => w6 | 2 => w0 | 3 => w7 | 4 => w2
  | 5 => w4 | 6 => w9 | 7 => w8 | 8 => w5 | _ => w3

theorem v8ce1_repair_has_tour : IsHamiltonianTour v8ce1RepairGraph v8ce1RepairTour := by
  apply certify_tour10 v8ce1RepairTour v8ce1RepairTourInv
  · exact fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin10_forall ⟨0, rfl⟩ ⟨9, rfl⟩ ⟨1, rfl⟩ ⟨6, rfl⟩ ⟨2, rfl⟩
      ⟨3, rfl⟩ ⟨8, rfl⟩ ⟨5, rfl⟩ ⟨4, rfl⟩ ⟨7, rfl⟩
  · exact fin10_forall ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨9, rfl⟩ ⟨4, rfl⟩ ⟨8, rfl⟩
      ⟨7, rfl⟩ ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨6, rfl⟩ ⟨3, rfl⟩

-- ----------------------------------------------------------------------------
-- 4.2 V9-SEP1 (`10 56 0 192 290 258 84 772 292 522 136`): `v9b \ v9a` Separator & Repair
-- ----------------------------------------------------------------------------

def v9sep1Open (u : Fin 10) : Nat :=
  match u.val with
  | 0 => 56 | 1 => 0 | 2 => 192 | 3 => 290 | 4 => 258
  | 5 => 84 | 6 => 772 | 7 => 292 | 8 => 522 | _ => 136

/-- `G_dm(V9-SEP1)`: `8 0 64 32 258 16 516 260 514 128` (13 open roads, `deg_out(0) = 1`: `{3}`). -/
def v9sep1DmOpen (u : Fin 10) : Nat :=
  match u.val with
  | 0 => 8 | 1 => 0 | 2 => 64 | 3 => 32 | 4 => 258
  | 5 => 16 | 6 => 516 | 7 => 260 | 8 => 514 | _ => 128

/-- Repaired `V9-SEP1 + {0 -> 2}` (`56 + 4 = 60`). -/
def v9sep1RepairOpen (u : Fin 10) : Nat :=
  if u.val == 0 then 60 else v9sep1Open u

def v9sep1Graph : Fin 10 → Fin 10 → Prop := maskEdge10 (closeMask10 v9sep1Open)
def v9sep1DmGraph : Fin 10 → Fin 10 → Prop := maskEdge10 (closeMask10 v9sep1DmOpen)
def v9sep1RepairGraph : Fin 10 → Fin 10 → Prop := maskEdge10 (closeMask10 v9sep1RepairOpen)

theorem v9sep1_dm_sub_orig : ∀ u v, v9sep1DmGraph u v → v9sep1Graph u v := by
  refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | exact h | cases h)

/-- Cover 1 of `G_dm(V9-SEP1)` (3-loop odd): `(0->3->5->4->1->0)(2->6->2)(7->8->9->7)`. -/
def v9sep1Cov1 (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w3 | 1 => w0 | 2 => w6 | 3 => w5 | 4 => w1
  | 5 => w4 | 6 => w2 | 7 => w8 | 8 => w9 | _ => w7

def v9sep1Cov1Inv (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w1 | 1 => w4 | 2 => w6 | 3 => w0 | 4 => w5
  | 5 => w3 | 6 => w2 | 7 => w9 | 8 => w7 | _ => w8

/-- Cover 2 of `G_dm(V9-SEP1)` (2-loop even): `(0->3->5->4->8->1->0)(2->6->9->7->2)`. -/
def v9sep1Cov2 (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w3 | 1 => w0 | 2 => w6 | 3 => w5 | 4 => w8
  | 5 => w4 | 6 => w9 | 7 => w2 | 8 => w1 | _ => w7

def v9sep1Cov2Inv (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w1 | 1 => w8 | 2 => w7 | 3 => w0 | 4 => w5
  | 5 => w3 | 6 => w2 | 7 => w9 | 8 => w4 | _ => w6

def v9sep1Cov1Orbit (u : Fin 10) : Fin 3 :=
  match u.val with
  | 0 | 1 | 3 | 4 | 5 => ⟨0, by omega⟩
  | 2 | 6 => ⟨1, by omega⟩
  | _ => ⟨2, by omega⟩

theorem v9sep1_dm_pin0_covers :
    IsCycleCover (pinHub v9sep1DmGraph w0 w1 w3) v9sep1Cov1 ∧
    IsCycleCover (pinHub v9sep1DmGraph w0 w1 w3) v9sep1Cov2 ∧
    HasCycleCount v9sep1Cov1 3 := by
  have hc1 : IsCycleCover (pinHub v9sep1DmGraph w0 w1 w3) v9sep1Cov1 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      have hinv : ∀ z, v9sep1Cov1Inv (v9sep1Cov1 z) = z :=
        fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have := congrArg v9sep1Cov1Inv hxy
      rw [hinv x, hinv y] at this
      exact this
    · intro y
      refine ⟨v9sep1Cov1Inv y, ?_⟩
      exact (fin10_forall (P := fun z => v9sep1Cov1 (v9sep1Cov1Inv z) = z)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) y
    · refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals refine ⟨rfl, ?_, ?_⟩ <;> intro h <;> first | rfl | cases h
  have hc2 : IsCycleCover (pinHub v9sep1DmGraph w0 w1 w3) v9sep1Cov2 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      have hinv : ∀ z, v9sep1Cov2Inv (v9sep1Cov2 z) = z :=
        fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have := congrArg v9sep1Cov2Inv hxy
      rw [hinv x, hinv y] at this
      exact this
    · intro y
      refine ⟨v9sep1Cov2Inv y, ?_⟩
      exact (fin10_forall (P := fun z => v9sep1Cov2 (v9sep1Cov2Inv z) = z)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) y
    · refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals refine ⟨rfl, ?_, ?_⟩ <;> intro h <;> first | rfl | cases h
  refine ⟨hc1, hc2, ⟨fun i => match i.val with | 0 => w0 | 1 => w2 | _ => w7, ?_, ?_⟩⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hsc
    have horb : ∀ z, v9sep1Cov1Orbit (v9sep1Cov1 z) = v9sep1Cov1Orbit z :=
      fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have heq := sameCycle_invariant v9sep1Cov1Orbit horb hsc
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => cases heq
    | _ + 3, _ | _, _ + 3 => omega
  · exact fin10_forall
      ⟨⟨0, by omega⟩, ⟨0, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨4, rfl⟩⟩
      ⟨⟨1, by omega⟩, ⟨0, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨1, rfl⟩⟩
      ⟨⟨0, by omega⟩, ⟨3, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨2, rfl⟩⟩
      ⟨⟨1, by omega⟩, ⟨1, rfl⟩⟩ ⟨⟨2, by omega⟩, ⟨0, rfl⟩⟩
      ⟨⟨2, by omega⟩, ⟨1, rfl⟩⟩ ⟨⟨2, by omega⟩, ⟨2, rfl⟩⟩

/-- On `G_dm(V9-SEP1)`, Town `0` retains a valid strongly connected odd-cover departure (`0 -> 3`),
    so `v9a` (`Depart-0`) SURVIVES (misses `V9-SEP1`)! -/
theorem v9sep1_dm_passes_v9a : PassesV9aOnDm (by omega : 1 < 10) v9sep1DmGraph := by
  rcases v9sep1_dm_pin0_covers with ⟨hc1, hc2, hcnt⟩
  let E0 := dmSupport (pinHub v9sep1DmGraph w0 w1 w3)
  have e03 : E0 w0 w3 := ⟨v9sep1Cov1, hc1, rfl⟩
  have e35 : E0 w3 w5 := ⟨v9sep1Cov1, hc1, rfl⟩
  have e54 : E0 w5 w4 := ⟨v9sep1Cov1, hc1, rfl⟩
  have e48 : E0 w4 w8 := ⟨v9sep1Cov2, hc2, rfl⟩
  have e89 : E0 w8 w9 := ⟨v9sep1Cov1, hc1, rfl⟩
  have e97 : E0 w9 w7 := ⟨v9sep1Cov1, hc1, rfl⟩
  have e72 : E0 w7 w2 := ⟨v9sep1Cov2, hc2, rfl⟩
  have e26 : E0 w2 w6 := ⟨v9sep1Cov1, hc1, rfl⟩
  have e69 : E0 w6 w9 := ⟨v9sep1Cov2, hc2, rfl⟩
  have e78 : E0 w7 w8 := ⟨v9sep1Cov1, hc1, rfl⟩
  have e81 : E0 w8 w1 := ⟨v9sep1Cov2, hc2, rfl⟩
  have e10 : E0 w1 w0 := ⟨v9sep1Cov1, hc1, rfl⟩
  have hsc : StronglyConnected E0 := by
    have hfrom0 : ∀ v, Reach E0 w0 v := by
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact Reach.refl w0
      · exact Reach.step e03 (Reach.step e35 (Reach.step e54 (Reach.step e48 (Reach.single e81))))
      · exact Reach.step e03 (Reach.step e35 (Reach.step e54 (Reach.step e48
          (Reach.step e89 (Reach.step e97 (Reach.single e72))))))
      · exact Reach.single e03
      · exact Reach.step e03 (Reach.step e35 (Reach.single e54))
      · exact Reach.step e03 (Reach.single e35)
      · exact Reach.step e03 (Reach.step e35 (Reach.step e54 (Reach.step e48
          (Reach.step e89 (Reach.step e97 (Reach.step e72 (Reach.single e26)))))))
      · exact Reach.step e03 (Reach.step e35 (Reach.step e54 (Reach.step e48
          (Reach.step e89 (Reach.single e97)))))
      · exact Reach.step e03 (Reach.step e35 (Reach.step e54 (Reach.single e48)))
      · exact Reach.step e03 (Reach.step e35 (Reach.step e54 (Reach.step e48 (Reach.single e89))))
    have hto0 : ∀ u, Reach E0 u w0 := by
      refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact Reach.refl w0
      · exact Reach.single e10
      · exact Reach.step e26 (Reach.step e69 (Reach.step e97 (Reach.step e78
          (Reach.step e81 (Reach.single e10)))))
      · exact Reach.step e35 (Reach.step e54 (Reach.step e48 (Reach.step e81 (Reach.single e10))))
      · exact Reach.step e48 (Reach.step e81 (Reach.single e10))
      · exact Reach.step e54 (Reach.step e48 (Reach.step e81 (Reach.single e10)))
      · exact Reach.step e69 (Reach.step e97 (Reach.step e78 (Reach.step e81 (Reach.single e10))))
      · exact Reach.step e78 (Reach.step e81 (Reach.single e10))
      · exact Reach.step e81 (Reach.single e10)
      · exact Reach.step e97 (Reach.step e78 (Reach.step e81 (Reach.single e10)))
    intro u v
    exact Reach.trans (hto0 u) (hfrom0 v)
  have hcov_dm : IsCycleCover E0 v9sep1Cov1 := ⟨hc1.1, fun u => ⟨v9sep1Cov1, hc1, rfl⟩⟩
  exact ⟨w3, rfl, rfl, hsc, ⟨v9sep1Cov1, 3, hcov_dm, hcnt, rfl⟩⟩

def v9sep1Loop4 (u : Fin 10) : Prop := u = w0 ∨ u = w1 ∨ u = w3 ∨ u = w4 ∨ u = w5
def v9sep1Loop8 (u : Fin 10) : Prop := u = w0 ∨ u = w1 ∨ u = w3 ∨ u = w4 ∨ u = w5 ∨ u = w8

/-- Meanwhile at Hub `1` of `G_dm(V9-SEP1)`, BOTH pairs `(4 -> 1 -> 0)` and `(8 -> 1 -> 0)`
    lock short closed cycles missing Town `2`, so `v9b` refutes `V9-SEP1` immediately! -/
theorem v9sep1_dm_hub1_fails :
    (¬ ∃ a b, OneHubPairSupported v9sep1DmGraph w1 a b) ∧
    ¬ PassesV9bOnDm v9sep1DmGraph ∧
    ¬ ∃ f, IsHamiltonianTour v9sep1DmGraph f := by
  have hno_hub1 : ¬ ∃ a b, OneHubPairSupported v9sep1DmGraph w1 a b := by
    rintro ⟨a, b, hsup⟩
    have hb0 : b = w0 :=
      (fin10_forall (P := fun y => v9sep1DmGraph w1 y → y = w0)
        (fun _ => rfl) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h) (fun h => by cases h)) b hsup.2.1
    subst hb0
    have ha_cases : a = w4 ∨ a = w8 :=
      (fin10_forall (P := fun x => v9sep1DmGraph x w1 → x = w4 ∨ x = w8)
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun _ => Or.inl rfl) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun _ => Or.inr rfl) (fun h => by cases h)) a hsup.1
    rcases ha_cases with rfl | rfl
    · -- Pair (4 -> 1 -> 0) locks {0, 1, 3, 4, 5}
      have hclosed : ∀ u v, dmSupport (pinHub v9sep1DmGraph w1 w4 w0) u v →
          v9sep1Loop4 u → v9sep1Loop4 v := by
        rintro u v ⟨g, hg, rfl⟩ hu
        have hg1 : g w1 = w0 := (hg.2 w1).2.1 rfl
        have hg0 : g w0 = w3 := by
          have h := (hg.2 w0).1; revert h; generalize g w0 = y; revert y
          refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
        have hg3 : g w3 = w5 := by
          have h := (hg.2 w3).1; revert h; generalize g w3 = y; revert y
          refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
        have hg5 : g w5 = w4 := by
          have h := (hg.2 w5).1; revert h; generalize g w5 = y; revert y
          refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
        have hg4 : g w4 = w1 := by
          rcases hg.1.2 w1 with ⟨x, hx⟩
          have hx4 : x = w4 := (hg.2 x).2.2 hx
          rw [← hx4]; exact hx
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hg0))
        · exact Or.inl hg1
        · exact Or.inr (Or.inr (Or.inr (Or.inr hg3)))
        · exact Or.inr (Or.inl hg4)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hg5)))
      have hpres : ∀ u v, Reach (dmSupport (pinHub v9sep1DmGraph w1 w4 w0)) u v →
          v9sep1Loop4 u → v9sep1Loop4 v := by
        intro u v hr; induction hr with
        | refl _ => exact id
        | step huv _ ih => intro hu; exact ih (hclosed _ _ huv hu)
      rcases hpres w0 w2 (hsup.2.2.1 w0 w2) (Or.inl rfl) with c | c | c | c | c <;> cases c
    · -- Pair (8 -> 1 -> 0) locks {0, 1, 3, 4, 5, 8}
      have hclosed : ∀ u v, dmSupport (pinHub v9sep1DmGraph w1 w8 w0) u v →
          v9sep1Loop8 u → v9sep1Loop8 v := by
        rintro u v ⟨g, hg, rfl⟩ hu
        have hg1 : g w1 = w0 := (hg.2 w1).2.1 rfl
        have hg0 : g w0 = w3 := by
          have h := (hg.2 w0).1; revert h; generalize g w0 = y; revert y
          refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
        have hg3 : g w3 = w5 := by
          have h := (hg.2 w3).1; revert h; generalize g w3 = y; revert y
          refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
        have hg5 : g w5 = w4 := by
          have h := (hg.2 w5).1; revert h; generalize g w5 = y; revert y
          refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
        have hg8 : g w8 = w1 := by
          rcases hg.1.2 w1 with ⟨x, hx⟩
          have hx8 : x = w8 := (hg.2 x).2.2 hx
          rw [← hx8]; exact hx
        have hg4 : g w4 = w8 := by
          have h := (hg.2 w4).1
          have hcases : g w4 = w1 ∨ g w4 = w8 := by
            revert h; generalize g w4 = y; revert y
            refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
              first | exact Or.inl rfl | exact Or.inr rfl | cases h
          rcases hcases with h1 | h8
          · exfalso; have := (hg.2 w4).2.2 h1; cases this
          · exact h8
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hg0))
        · exact Or.inl hg1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg3))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hg4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hg5)))
        · exact Or.inr (Or.inl hg8)
      have hpres : ∀ u v, Reach (dmSupport (pinHub v9sep1DmGraph w1 w8 w0)) u v →
          v9sep1Loop8 u → v9sep1Loop8 v := by
        intro u v hr; induction hr with
        | refl _ => exact id
        | step huv _ ih => intro hu; exact ih (hclosed _ _ huv hu)
      rcases hpres w0 w2 (hsup.2.2.1 w0 w2) (Or.inl rfl) with c | c | c | c | c | c <;> cases c
  refine ⟨hno_hub1, fun h9b => hno_hub1 (h9b w1), ?_⟩
  rintro ⟨f, hf⟩
  rcases tour_survives_one_hub hf w1 with ⟨a, _, hsup⟩
  exact hno_hub1 ⟨a, f w1, hsup⟩

/-- Genuine tour `(0->2->6->9->7->5->4->8->3->1->0)` on repaired `V9-SEP1 + {0 -> 2}`. -/
def v9sep1RepairTour (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w2 | 1 => w0 | 2 => w6 | 3 => w1 | 4 => w8
  | 5 => w4 | 6 => w9 | 7 => w5 | 8 => w3 | _ => w7

def v9sep1RepairTourInv (u : Fin 10) : Fin 10 :=
  match u.val with
  | 0 => w1 | 1 => w3 | 2 => w0 | 3 => w8 | 4 => w5
  | 5 => w7 | 6 => w2 | 7 => w9 | 8 => w4 | _ => w6

theorem v9sep1_repair_has_tour : IsHamiltonianTour v9sep1RepairGraph v9sep1RepairTour := by
  apply certify_tour10 v9sep1RepairTour v9sep1RepairTourInv
  · exact fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin10_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin10_forall ⟨0, rfl⟩ ⟨9, rfl⟩ ⟨1, rfl⟩ ⟨8, rfl⟩ ⟨6, rfl⟩
      ⟨5, rfl⟩ ⟨2, rfl⟩ ⟨4, rfl⟩ ⟨7, rfl⟩ ⟨3, rfl⟩
  · exact fin10_forall ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨9, rfl⟩ ⟨2, rfl⟩ ⟨4, rfl⟩
      ⟨5, rfl⟩ ⟨8, rfl⟩ ⟨6, rfl⟩ ⟨3, rfl⟩ ⟨7, rfl⟩

-- ----------------------------------------------------------------------------
-- 4.3 V9-CE2 (`12 772 0 2080 144 72 1026 18 768 40 1152 2112 260`):
--     Ultra-Sparse True `v8c` Fixed Point Broken by `T_CHAIN` + Unique Repair Tour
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
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | _ + 12 => omega

def closeMask12 (openMasks : Fin 12 → Nat) (u : Fin 12) : Nat :=
  if u.val == 1 then openMasks u ||| 1 else openMasks u

def maskEdge12 (masks : Fin 12 → Nat) (u v : Fin 12) : Prop :=
  ((masks u >>> v.val) &&& 1) = 1

theorem certify_tour12 {E : Fin 12 → Fin 12 → Prop} (f finv : Fin 12 → Fin 12)
    (hleft : ∀ x, finv (f x) = x)
    (hright : ∀ x, f (finv x) = x)
    (hedge : ∀ x, E x (f x))
    (hfrom0 : ∀ x, SameCycle f z0 x)
    (hto0 : ∀ x, SameCycle f x z0) :
    IsHamiltonianTour E f := by
  refine ⟨by omega, ⟨⟨?_, ?_⟩, hedge⟩, ?_⟩
  · intro x y hxy
    have := congrArg finv hxy
    rw [hleft x, hleft y] at this
    exact this
  · intro y
    exact ⟨finv y, hright y⟩
  · intro u v
    exact sameCycle_trans (hto0 u) (hfrom0 v)

def v9ce2Open (u : Fin 12) : Nat :=
  match u.val with
  | 0 => 772 | 1 => 0 | 2 => 2080 | 3 => 144 | 4 => 72 | 5 => 1026
  | 6 => 18 | 7 => 768 | 8 => 40 | 9 => 1152 | 10 => 2112 | _ => 260

/-- Repaired `V9-CE2 + {2 -> 3}` (`2080 + 8 = 2088`). -/
def v9ce2RepairOpen (u : Fin 12) : Nat :=
  if u.val == 2 then 2088 else v9ce2Open u

def v9ce2Graph : Fin 12 → Fin 12 → Prop := maskEdge12 (closeMask12 v9ce2Open)
def v9ce2RepairGraph : Fin 12 → Fin 12 → Prop := maskEdge12 (closeMask12 v9ce2RepairOpen)

/-- Helper: Any Hamiltonian tour `f` on `V9-CE2` cannot take a 2-cycle at Hub `4`,
    so it MUST traverse either `3 -> 4 -> 6` or `6 -> 4 -> 3`. -/
theorem v9ce2_hub4_cases {f : Fin 12 → Fin 12} (ht : IsHamiltonianTour v9ce2Graph f) :
    (f z3 = z4 ∧ f z4 = z6) ∨ (f z6 = z4 ∧ f z4 = z3) := by
  have hf4 : f z4 = z3 ∨ f z4 = z6 := by
    have h := ht.2.1.2 z4; revert h; generalize f z4 = y; revert y
    refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases h
  rcases ht.2.1.1.2 z4 with ⟨a, ha⟩
  have ha_cases : a = z3 ∨ a = z6 := by
    have h := ht.2.1.2 a; rw [ha] at h; clear ha; revert h; revert a
    refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases h
  rcases ha_cases with rfl | rfl <;> rcases hf4 with h43 | h46
  · exfalso
    have h2 : iter f 2 z3 = z3 := by simp [iter, ha, h43]
    exact tour_no_short_cycle ht (by omega) (by omega) z3 h2
  · exact Or.inl ⟨ha, h46⟩
  · exact Or.inr ⟨ha, h43⟩
  · exfalso
    have h2 : iter f 2 z6 = z6 := by simp [iter, ha, h46]
    exact tour_no_short_cycle ht (by omega) (by omega) z6 h2

/-- Branch 1 of `V9-CE2` Hub `4` (`3 -> 4 -> 6`): forces the 3-step chain `2 -> 5 -> 10 -> 11`,
    applies `forced_chain_backward_chord_forbidden` to eliminate `11 -> 2`, and forces the
    premature 2-cycle `7 -> 9 -> 7`! -/
theorem v9ce2_hub4_pair346_forced_chain_refutes {f : Fin 12 → Fin 12}
    (ht : IsHamiltonianTour v9ce2Graph f) (h34 : f z3 = z4) (h46 : f z4 = z6) : False := by
  -- After pinning `3 -> 4 -> 6`, `tForce1` forces `6->1, 5->10, 10->11, 8->3, 2->5`
  have hf6 : f z6 = z1 := by
    have h := ht.2.1.2 z6
    have hc : f z6 = z1 ∨ f z6 = z4 := by
      revert h; generalize f z6 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h1 | h4
    · exact h1
    · exfalso; have := ht.2.1.1.1 z6 z3 (h4.trans h34.symm); cases this
  have hf5 : f z5 = z10 := by
    have h := ht.2.1.2 z5
    have hc : f z5 = z1 ∨ f z5 = z10 := by
      revert h; generalize f z5 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h1 | h10
    · exfalso; have := ht.2.1.1.1 z5 z6 (h1.trans hf6.symm); cases this
    · exact h10
  have hf10 : f z10 = z11 := by
    have h := ht.2.1.2 z10
    have hc : f z10 = z6 ∨ f z10 = z11 := by
      revert h; generalize f z10 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h6 | h11
    · exfalso; have := ht.2.1.1.1 z10 z4 (h6.trans h46.symm); cases this
    · exact h11
  have hf8 : f z8 = z3 := by
    rcases ht.2.1.1.2 z3 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z4 ∨ u = z8 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exfalso; rw [h46] at hu; cases hu
    · exact hu
  have hf2 : f z2 = z5 := by
    rcases ht.2.1.1.2 z5 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z2 ∨ u = z8 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exact hu
    · exfalso; rw [hf8] at hu; cases hu
  -- Explicit forced chain `p = (2 -> 5 -> 10 -> 11)` on the restricted graph `E_sub`
  let E_sub : Fin 12 → Fin 12 → Prop := fun x y =>
    v9ce2Graph x y ∧ (x = z2 → y = z5) ∧ (x = z5 → y = z10) ∧ (x = z10 → y = z11)
  have ht_sub : IsHamiltonianTour E_sub f :=
    ⟨ht.1, ⟨ht.2.1.1, fun x => ⟨ht.2.1.2 x, fun h => h ▸ hf2, fun h => h ▸ hf5, fun h => h ▸ hf10⟩⟩,
      ht.2.2⟩
  let p : Fin 4 → Fin 12 := fun i =>
    match i.val with | 0 => z2 | 1 => z5 | 2 => z10 | _ => z11
  have hchain : IsForcedChain E_sub p := by
    intro ⟨i, hi⟩
    match i with
    | 0 =>
      dsimp [p, E_sub, ForcedEdge]
      exact ⟨⟨rfl, (fun _ => rfl), (fun h => by cases h), (fun h => by cases h)⟩,
        Or.inl (fun _ hx => hx.2.1 rfl)⟩
    | 1 =>
      dsimp [p, E_sub, ForcedEdge]
      exact ⟨⟨rfl, (fun h => by cases h), (fun _ => rfl), (fun h => by cases h)⟩,
        Or.inl (fun _ hx => hx.2.2.1 rfl)⟩
    | 2 =>
      dsimp [p, E_sub, ForcedEdge]
      exact ⟨⟨rfl, (fun h => by cases h), (fun h => by cases h), (fun _ => rfl)⟩,
        Or.inl (fun _ hx => hx.2.2.2 rfl)⟩
    | _ + 3 => omega
  -- Apply general `T_CHAIN` backward-chord theorem to eliminate `11 -> 2`!
  have hno_11_2 : f z11 ≠ z2 := by
    have hforb := forced_chain_backward_chord_forbidden ht_sub hchain
      (i := ⟨0, by omega⟩) (j := ⟨3, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    simpa [p] using hforb
  have hf11 : f z11 = z8 := by
    have h := ht.2.1.2 z11
    have hc : f z11 = z2 ∨ f z11 = z8 := by
      revert h; generalize f z11 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h2 | h8
    · exact False.elim (hno_11_2 h2)
    · exact h8
  have hf0 : f z0 = z2 := by
    rcases ht.2.1.1.2 z2 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z0 ∨ u = z11 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exact hu
    · exact False.elim (hno_11_2 hu)
  have hf7 : f z7 = z9 := by
    rcases ht.2.1.1.2 z9 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z0 ∨ u = z7 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exfalso; rw [hf0] at hu; cases hu
    · exact hu
  have hf9 : f z9 = z7 := by
    rcases ht.2.1.1.2 z7 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z3 ∨ u = z9 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exfalso; rw [h34] at hu; cases hu
    · exact hu
  -- Premature 2-cycle `7 -> 9 -> 7` contradicts `IsHamiltonianTour`!
  have hcyc : iter f 2 z7 = z7 := by simp [iter, hf7, hf9]
  exact tour_no_short_cycle ht (by omega) (by omega) z7 hcyc

/-- Branch 2 of `V9-CE2` Hub `4` (`6 -> 4 -> 3`): forces the chain `2 -> 11`,
    applies `forced_chain_backward_chord_forbidden` to eliminate `11 -> 2`, and forces the
    premature 6-cycle `0 -> 2 -> 11 -> 8 -> 5 -> 1 -> 0`! -/
theorem v9ce2_hub4_pair643_forced_chain_refutes {f : Fin 12 → Fin 12}
    (ht : IsHamiltonianTour v9ce2Graph f) (h64 : f z6 = z4) (h43 : f z4 = z3) : False := by
  have hf1 : f z1 = z0 := by
    have h := ht.2.1.2 z1; revert h; generalize f z1 = y; revert y
    refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hf5 : f z5 = z1 := by
    rcases ht.2.1.1.2 z1 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z5 ∨ u = z6 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exact hu
    · exfalso; rw [h64] at hu; cases hu
  have hf8 : f z8 = z5 := by
    have h := ht.2.1.2 z8
    have hc : f z8 = z3 ∨ f z8 = z5 := by
      revert h; generalize f z8 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h3 | h5
    · exfalso; have := ht.2.1.1.1 z8 z4 (h3.trans h43.symm); cases this
    · exact h5
  have hf2 : f z2 = z11 := by
    have h := ht.2.1.2 z2
    have hc : f z2 = z5 ∨ f z2 = z11 := by
      revert h; generalize f z2 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h5 | h11
    · exfalso; have := ht.2.1.1.1 z2 z8 (h5.trans hf8.symm); cases this
    · exact h11
  -- Explicit forced chain `p = (2 -> 11)` on restricted graph `E_sub`
  let E_sub : Fin 12 → Fin 12 → Prop := fun x y => v9ce2Graph x y ∧ (x = z2 → y = z11)
  have ht_sub : IsHamiltonianTour E_sub f :=
    ⟨ht.1, ⟨ht.2.1.1, fun x => ⟨ht.2.1.2 x, fun h => h ▸ hf2⟩⟩, ht.2.2⟩
  let p : Fin 2 → Fin 12 := fun i => if i.val == 0 then z2 else z11
  have hchain : IsForcedChain E_sub p := by
    intro ⟨i, hi⟩
    match i with
    | 0 =>
      dsimp [p, E_sub, ForcedEdge]
      exact ⟨⟨rfl, (fun _ => rfl)⟩, Or.inl (fun _ hx => hx.2 rfl)⟩
    | _ + 1 => omega
  -- Apply general `T_CHAIN` backward-chord theorem to eliminate `11 -> 2`!
  have hno_11_2 : f z11 ≠ z2 := by
    have hforb := forced_chain_backward_chord_forbidden ht_sub hchain
      (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    simpa [p] using hforb
  have hf11 : f z11 = z8 := by
    have h := ht.2.1.2 z11
    have hc : f z11 = z2 ∨ f z11 = z8 := by
      revert h; generalize f z11 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h2 | h8
    · exact False.elim (hno_11_2 h2)
    · exact h8
  have hf0 : f z0 = z2 := by
    rcases ht.2.1.1.2 z2 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z0 ∨ u = z11 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exact hu
    · exact False.elim (hno_11_2 hu)
  -- Premature 6-cycle `0 -> 2 -> 11 -> 8 -> 5 -> 1 -> 0` contradicts `IsHamiltonianTour`!
  have hcyc : iter f 6 z0 = z0 := by
    simp [iter, hf0, hf2, hf11, hf8, hf5, hf1]
  exact tour_no_short_cycle ht (by omega) (by omega) z0 hcyc

/-- Complete Kernel Proof: Ultra-sparse true `v8c` fixed point `V9-CE2` (`n = 12, |E| = 23`)
    has NO Hamiltonian tour! -/
theorem v9ce2_no_tour : ¬ ∃ f, IsHamiltonianTour v9ce2Graph f := by
  rintro ⟨f, ht⟩
  rcases v9ce2_hub4_cases ht with ⟨h34, h46⟩ | ⟨h64, h43⟩
  · exact v9ce2_hub4_pair346_forced_chain_refutes ht h34 h46
  · exact v9ce2_hub4_pair643_forced_chain_refutes ht h64 h43

/-- Genuine unique tour `(0->9->7->8->5->10->11->2->3->4->6->1->0)` on `V9-CE2 + {2 -> 3}`. -/
def v9ce2RepairTour (u : Fin 12) : Fin 12 :=
  match u.val with
  | 0 => z9 | 1 => z0 | 2 => z3 | 3 => z4 | 4 => z6 | 5 => z10
  | 6 => z1 | 7 => z8 | 8 => z5 | 9 => z7 | 10 => z11 | _ => z2

def v9ce2RepairTourInv (u : Fin 12) : Fin 12 :=
  match u.val with
  | 0 => z1 | 1 => z6 | 2 => z11 | 3 => z2 | 4 => z3 | 5 => z8
  | 6 => z4 | 7 => z9 | 8 => z7 | 9 => z0 | 10 => z5 | _ => z10

theorem v9ce2_repair_has_tour : IsHamiltonianTour v9ce2RepairGraph v9ce2RepairTour := by
  apply certify_tour12 v9ce2RepairTour v9ce2RepairTourInv
  · exact fin12_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin12_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin12_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact fin12_forall ⟨0, rfl⟩ ⟨11, rfl⟩ ⟨7, rfl⟩ ⟨8, rfl⟩ ⟨9, rfl⟩ ⟨4, rfl⟩
      ⟨10, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ ⟨1, rfl⟩ ⟨5, rfl⟩ ⟨6, rfl⟩
  · exact fin12_forall ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨5, rfl⟩ ⟨4, rfl⟩ ⟨3, rfl⟩ ⟨8, rfl⟩
      ⟨2, rfl⟩ ⟨10, rfl⟩ ⟨9, rfl⟩ ⟨11, rfl⟩ ⟨7, rfl⟩ ⟨6, rfl⟩

/-- Uniqueness Certificate: `v9ce2RepairTour` is the UNIQUE Hamiltonian tour of `V9-CE2 + {2 -> 3}`! -/
theorem v9ce2_repair_tour_unique {f : Fin 12 → Fin 12}
    (ht : IsHamiltonianTour v9ce2RepairGraph f) : f = v9ce2RepairTour := by
  have hf2 : f z2 = z3 := by
    apply Classical.byContradiction
    intro hne
    apply v9ce2_no_tour
    refine ⟨f, ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
    intro x
    have hx := ht.2.1.2 x
    by_cases hx2 : x = z2
    · subst hx2
      have hc : f z2 = z3 ∨ f z2 = z5 ∨ f z2 = z11 := by
        revert hx; generalize f z2 = y; revert y
        refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | cases h
      rcases hc with h3 | h5 | h11
      · exact False.elim (hne h3)
      · rw [h5]; rfl
      · rw [h11]; rfl
    · have hv : x.val ≠ 2 := fun h => hx2 (Fin.ext h)
      have hbeq : (x.val == 2) = false := by
        cases h : (x.val == 2)
        · rfl
        · exact False.elim (hv (beq_iff_eq.mp h))
      simpa [v9ce2RepairGraph, v9ce2Graph, maskEdge12, closeMask12, v9ce2RepairOpen, hbeq] using hx
  have hf8 : f z8 = z5 := by
    rcases ht.2.1.1.2 z5 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z2 ∨ u = z8 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exfalso; rw [hf2] at hu; cases hu
    · exact hu
  have hf10 : f z10 = z11 := by
    rcases ht.2.1.1.2 z11 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z2 ∨ u = z10 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exfalso; rw [hf2] at hu; cases hu
    · exact hu
  have hf4 : f z4 = z6 := by
    have h := ht.2.1.2 z4
    have hc : f z4 = z3 ∨ f z4 = z6 := by
      revert h; generalize f z4 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h3 | h6
    · exfalso; have := ht.2.1.1.1 z4 z2 (h3.trans hf2.symm); cases this
    · exact h6
  have hf3 : f z3 = z4 := by
    rcases ht.2.1.1.2 z4 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z3 ∨ u = z6 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exact hu
    · exfalso
      have h2 : iter f 2 z4 = z4 := by simp [iter, hf4, hu]
      exact tour_no_short_cycle ht (by omega) (by omega) z4 h2
  have hf9 : f z9 = z7 := by
    rcases ht.2.1.1.2 z7 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z3 ∨ u = z9 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exfalso; rw [hf3] at hu; cases hu
    · exact hu
  have hf7 : f z7 = z8 := by
    have h := ht.2.1.2 z7
    have hc : f z7 = z8 ∨ f z7 = z9 := by
      revert h; generalize f z7 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h8 | h9
    · exact h8
    · exfalso
      have h2 : iter f 2 z7 = z7 := by simp [iter, h9, hf9]
      exact tour_no_short_cycle ht (by omega) (by omega) z7 h2
  have hf5 : f z5 = z10 := by
    rcases ht.2.1.1.2 z10 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z5 ∨ u = z9 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exact hu
    · exfalso; rw [hf9] at hu; cases hu
  have hf6 : f z6 = z1 := by
    rcases ht.2.1.1.2 z1 with ⟨u, hu⟩
    have h := ht.2.1.2 u; rw [hu] at h
    have hc : u = z5 ∨ u = z6 := by
      clear hu; revert h; revert u
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with rfl | rfl
    · exfalso; rw [hf5] at hu; cases hu
    · exact hu
  have hf1 : f z1 = z0 := by
    have h := ht.2.1.2 z1; revert h; generalize f z1 = y; revert y
    refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hf11 : f z11 = z2 := by
    have h := ht.2.1.2 z11
    have hc : f z11 = z2 ∨ f z11 = z8 := by
      revert h; generalize f z11 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hc with h2 | h8
    · exact h2
    · exfalso; have := ht.2.1.1.1 z11 z7 (h8.trans hf7.symm); cases this
  have hf0 : f z0 = z9 := by
    have h := ht.2.1.2 z0
    have hc : f z0 = z2 ∨ f z0 = z8 ∨ f z0 = z9 := by
      revert h; generalize f z0 = y; revert y
      refine fin12_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | cases h
    rcases hc with h2 | h8 | h9
    · exfalso; have := ht.2.1.1.1 z0 z11 (h2.trans hf11.symm); cases this
    · exfalso; have := ht.2.1.1.1 z0 z7 (h8.trans hf7.symm); cases this
    · exact h9
  funext x
  exact (fin12_forall (P := fun u => f u = v9ce2RepairTour u)
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11) x

-- ============================================================================
-- Section 5: Exact `v9` & `v10` Turing Micro-Bit Identities & Turnarounds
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

/-- Exact integer micro-bit identities for all Stage-7 `v9` (`v9a`, `v9b`, `v9c`) paired diffs. -/
theorem turing_v9_marginal_identities :
    marginalTuringUb 21 2 = 138061369 ∧
    marginalTuringUb 82 2 = 544906298 ∧
    marginalTuringUb 61 0 = 406844929 ∧
    marginalTuringUb 8 2 = 51356712 ∧
    marginalTuringUb 90 4 = 596263010 ∧
    marginalTuringUb 21 2 + marginalTuringUb 61 0 = marginalTuringUb 82 2 ∧
    marginalTuringUb 82 2 + marginalTuringUb 8 2 = marginalTuringUb 90 4 := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

/-- Exact integer micro-bit identities for all Stage-8 `v10` (`v10a`, `v10b`, `v10c`) paired diffs,
    including the strict domination `T(v10c) - T(v10b) = -60,026,301 < 0`. -/
theorem turing_v10_marginal_identities :
    marginalTuringUb 90 2 = 598263010 ∧
    marginalTuringUb 90 0 = 600263010 ∧
    marginalTuringUb 100 4 = 662958900 ∧
    marginalTuringUb 10 2 = 64695890 ∧
    marginalTuringUb 91 4 = 602932599 ∧
    marginalTuringUb 1 2 = 4669589 ∧
    marginalTuringUb (-9) 0 = -60026301 ∧
    marginalTuringUb (-9) 0 < 0 ∧
    marginalTuringUb 90 2 + marginalTuringUb 10 2 = marginalTuringUb 100 4 ∧
    marginalTuringUb 91 4 - marginalTuringUb 100 4 = marginalTuringUb (-9) 0 := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

/-- Exact Mixed `N = 500` absolute `T_ideal` turnarounds across all three baselines
    (`B_unif`, `B_emp`, `B_oracle`) for both Round `v9` and Round `v10`. -/
theorem turing_v9_v10_mixed500_turnarounds :
    -- Round v9: v8c & v9a remain negative on all 3 baselines; v9b & v9c flip decisively positive!
    ((-208096800 : Int) + marginalTuringUb 21 2 = -70035431 ∧
     (-346997400 : Int) + marginalTuringUb 21 2 = -208936031 ∧
     (-347132600 : Int) + marginalTuringUb 21 2 = -209071231) ∧
    ((-208096800 : Int) + marginalTuringUb 82 2 = 336809498 ∧
     (-346997400 : Int) + marginalTuringUb 82 2 = 197908898 ∧
     (-347132600 : Int) + marginalTuringUb 82 2 = 197773698) ∧
    ((-208096800 : Int) + marginalTuringUb 90 4 = 388166210 ∧
     (-346997400 : Int) + marginalTuringUb 90 4 = 249265610 ∧
     (-347132600 : Int) + marginalTuringUb 90 4 = 249130410) ∧
    -- Round v10: v9b starts negative; v10a & v10b flip decisively positive; v10c < v10b!
    ((-210096800 : Int) + marginalTuringUb 90 2 = 388166210 ∧
     (-348997400 : Int) + marginalTuringUb 90 2 = 249265610 ∧
     (-349131800 : Int) + marginalTuringUb 90 2 = 249131210) ∧
    ((-210096800 : Int) + marginalTuringUb 100 4 = 452862100 ∧
     (-348997400 : Int) + marginalTuringUb 100 4 = 313961500 ∧
     (-349131800 : Int) + marginalTuringUb 100 4 = 313827100) ∧
    ((-210096800 : Int) + marginalTuringUb 91 4 = 392835799 ∧
     (-348997400 : Int) + marginalTuringUb 91 4 = 253935199 ∧
     (-349131800 : Int) + marginalTuringUb 91 4 = 253800799) := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

-- ============================================================================
-- Section 6: Broken-Model Negative Controls (`8` Explicit `neg_ctrl_*`)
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
    have h0 : ∀ x : Fin 3, SameCycle triTour ⟨0, by omega⟩ x := by
      intro ⟨x, hx⟩
      match x with
      | 0 => exact ⟨0, Fin.ext rfl⟩
      | 1 => exact ⟨1, Fin.ext rfl⟩
      | 2 => exact ⟨2, Fin.ext rfl⟩
      | _ + 3 => omega
    have hto : ∀ x : Fin 3, SameCycle triTour x ⟨0, by omega⟩ := by
      intro ⟨x, hx⟩
      match x with
      | 0 => exact ⟨0, Fin.ext (by simp [iter])⟩
      | 1 => exact ⟨2, Fin.ext (by simp [iter, triTour])⟩
      | 2 => exact ⟨1, Fin.ext (by simp [iter, triTour])⟩
      | _ + 3 => omega
    exact sameCycle_trans (hto ⟨a, ha⟩) (h0 ⟨b, hb⟩)

/-- Unsound variant of `T_CHAIN` that omits the strict `< n - 1` guard (allowing `j - i ≤ n - 1`). -/
def IsBackwardChordNoGuard {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ (k : Nat) (p : Fin (k + 1) → Fin n) (i j : Fin (k + 1)),
    IsForcedChain E p ∧ i.val < j.val ∧ j.val - i.val ≤ n - 1 ∧ p j = x ∧ p i = y

def unsoundTChainNoGuard {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  E x y ∧ ¬ IsBackwardChordNoGuard E x y

/-- Negative Control 1: Omitting the strict `j - i < n - 1` guard in `T_CHAIN` deletes the
    closing edge `2 -> 0` of the full-length forced chain `0 -> 1 -> 2` on `C_3`,
    destroying a valid Hamiltonian tour (`FN > 0`)! -/
theorem neg_ctrl_chain_delete_full_cycle_unsound :
    IsHamiltonianTour triGraph triTour ∧
    IsHamiltonianTour (tChain triGraph) triTour ∧
    ¬ ∃ f, IsHamiltonianTour (unsoundTChainNoGuard triGraph) f := by
  refine ⟨tri_is_tour, t_chain_sound tri_is_tour, ?_⟩
  rintro ⟨f, hf⟩
  have h2 := hf.2.1.2 ⟨2, by omega⟩
  have h0 : f ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext
    have he := h2.1
    change (2 + 1) % 3 = (f ⟨2, by omega⟩).val at he
    change (f ⟨2, by omega⟩).val = 0
    omega
  apply h2.2
  rw [h0]
  let p : Fin 3 → Fin 3 := fun i => i
  refine ⟨2, p, ⟨0, by omega⟩, ⟨2, by omega⟩, ?_, by dsimp; omega, by dsimp; omega, rfl, rfl⟩
  intro ⟨i, hi⟩
  match i with
  | 0 =>
    refine ⟨rfl, Or.inl (fun ⟨x, hx⟩ h => Fin.ext (by change (0 + 1) % 3 = x at h; change x = 1; omega))⟩
  | 1 =>
    refine ⟨rfl, Or.inl (fun ⟨x, hx⟩ h => Fin.ext (by change (1 + 1) % 3 = x at h; change x = 2; omega))⟩
  | _ + 2 => omega

/-- 4-vertex directed cycle `0->1->2->3->0` plus unforced shortcut `1->3`. -/
def quadChordGraph (u v : Fin 4) : Prop :=
  (u.val + 1) % 4 = v.val ∨ (u.val = 1 ∧ v.val = 3)

def quadTour (u : Fin 4) : Fin 4 := ⟨(u.val + 1) % 4, Nat.mod_lt _ (by omega)⟩

/-- Unsound variant of `T_CHAIN` that deletes backward chords of *unforced* directed paths. -/
def IsUnforcedPath {n k : Nat} (E : Fin n → Fin n → Prop) (p : Fin (k + 1) → Fin n) : Prop :=
  ∀ i : Fin k, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

def unsoundTChainUnforced {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  E x y ∧ ¬ ∃ (k : Nat) (p : Fin (k + 1) → Fin n) (i j : Fin (k + 1)),
    IsUnforcedPath E p ∧ i.val < j.val ∧ j.val - i.val < n - 1 ∧ p j = x ∧ p i = y

/-- Negative Control 2: Deleting the backward chord `3 -> 0` (`j - i = 2 < 3`) of the *unforced*
    path `0 -> 1 -> 3` in `C_4 ∪ {1 -> 3}` destroys the valid Hamiltonian tour `0->1->2->3->0`! -/
theorem neg_ctrl_unforced_chain_delete_unsound :
    IsHamiltonianTour quadChordGraph quadTour ∧
    IsHamiltonianTour (tChain quadChordGraph) quadTour ∧
    ¬ ∃ f, IsHamiltonianTour (unsoundTChainUnforced quadChordGraph) f := by
  have ht : IsHamiltonianTour quadChordGraph quadTour := by
    refine ⟨by omega, ⟨⟨?_, ?_⟩, fun _ => Or.inl rfl⟩, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h
      have hv : (a + 1) % 4 = (b + 1) % 4 := congrArg Fin.val h
      apply Fin.ext; change a = b; omega
    · intro ⟨y, hy⟩
      refine ⟨⟨(y + 3) % 4, by omega⟩, Fin.ext ?_⟩
      change (((y + 3) % 4) + 1) % 4 = y; omega
    · intro ⟨a, ha⟩ ⟨b, hb⟩
      have h0 : ∀ x : Fin 4, SameCycle quadTour ⟨0, by omega⟩ x := by
        intro ⟨x, hx⟩
        match x with
        | 0 => exact ⟨0, Fin.ext rfl⟩
        | 1 => exact ⟨1, Fin.ext rfl⟩
        | 2 => exact ⟨2, Fin.ext rfl⟩
        | 3 => exact ⟨3, Fin.ext rfl⟩
        | _ + 4 => omega
      have hto : ∀ x : Fin 4, SameCycle quadTour x ⟨0, by omega⟩ := by
        intro ⟨x, hx⟩
        match x with
        | 0 => exact ⟨0, Fin.ext (by simp [iter])⟩
        | 1 => exact ⟨3, Fin.ext (by simp [iter, quadTour]; omega)⟩
        | 2 => exact ⟨2, Fin.ext (by simp [iter, quadTour]; omega)⟩
        | 3 => exact ⟨1, Fin.ext (by simp [iter, quadTour]; omega)⟩
        | _ + 4 => omega
      exact sameCycle_trans (hto ⟨a, ha⟩) (h0 ⟨b, hb⟩)
  refine ⟨ht, t_chain_sound ht, ?_⟩
  rintro ⟨f, hf⟩
  have h3 := hf.2.1.2 ⟨3, by omega⟩
  have h30 : f ⟨3, by omega⟩ = ⟨0, by omega⟩ := by
    rcases h3.1 with hcyc | hch
    · apply Fin.ext; change (3 + 1) % 4 = (f ⟨3, by omega⟩).val at hcyc
      change (f ⟨3, by omega⟩).val = 0; omega
    · cases hch.1
  apply h3.2
  rw [h30]
  let p : Fin 3 → Fin 4 := fun i =>
    match i.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | _ => ⟨3, by omega⟩
  refine ⟨2, p, ⟨0, by omega⟩, ⟨2, by omega⟩, ?_, by dsimp; omega, by dsimp; omega, rfl, rfl⟩
  intro ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr ⟨rfl, rfl⟩
  | _ + 2 => omega

/-- Negative Control 3: No Hamiltonian tour graph can contain a forced cycle of length `1 ≤ m < n`. -/
theorem neg_ctrl_tour_forbids_forced_subcycle {n m : Nat} {E : Fin n → Fin n → Prop}
    {f : Fin n → Fin n} (ht : IsHamiltonianTour E f) {p : Fin (m + 1) → Fin n}
    (hchain : IsForcedChain E p) (hm_pos : 0 < m) (hm_lt : m < n)
    (hclosed : p ⟨m, by omega⟩ = p ⟨0, by omega⟩) : False :=
  forced_chain_no_proper_subcycle ht hchain hm_pos hm_lt hclosed

/-- Negative Control 4: `v9a` (`Depart-0` alone) misses `V9-SEP1`, because Town `0` retains
    a strongly connected odd-cover departure on `G_dm(V9-SEP1)` even though Hub `1` fails
    and no Hamiltonian tour exists! -/
theorem neg_ctrl_v9a_misses_v9sep1 :
    PassesV9aOnDm (by omega : 1 < 10) v9sep1DmGraph ∧
    ¬ PassesV9bOnDm v9sep1DmGraph ∧
    ¬ ∃ f, IsHamiltonianTour v9sep1DmGraph f :=
  ⟨v9sep1_dm_passes_v9a, v9sep1_dm_hub1_fails.2.1, v9sep1_dm_hub1_fails.2.2⟩

/-- Negative Control 5: Honest `v10c` falsification — equal-bit `v10c` (`36b`) loses to `v10b`
    (`36b`) by `-60,026,301 ub < 0` (and loses to `v10a` at `+8b` sensitivity by `-1,330,411 ub < 0`). -/
theorem neg_ctrl_v10c_dominated_by_v10b :
    marginalTuringUb 91 4 - marginalTuringUb 100 4 = -60026301 ∧
    marginalTuringUb 91 4 - marginalTuringUb 100 4 < 0 ∧
    marginalTuringUb 1 8 = -1330411 ∧
    marginalTuringUb 1 8 < 0 := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

/-- Unsound `v10b` cross-hub retention that drops unresolved hubs' edges on budget expiry. -/
def unsoundCrossHubChainRet {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop)
    (x y : Fin n) : Prop :=
  E x y ∧ ¬ unres x ∧ ¬ unres y

/-- Negative Control 6: Dropping unresolved-hub incident roads on `v10b` budget expiry
    rejects a valid 3-vertex tour (`FN > 0`), whereas safe `crossHubChainRet` preserves it. -/
theorem neg_ctrl_budget_drop_v10b_unsound :
    let unres : Fin 3 → Prop := fun u => u.val = 0
    IsHamiltonianTour triGraph triTour ∧
    IsHamiltonianTour (crossHubChainRet 2 triGraph unres) triTour ∧
    ¬ ∃ g, IsCycleCover (unsoundCrossHubChainRet triGraph unres) g := by
  intro unres
  refine ⟨tri_is_tour, tour_survives_cross_hub_chain_ret 2 tri_is_tour unres, ?_⟩
  rintro ⟨g, hg⟩
  exact (hg.2 ⟨0, by omega⟩).2.1 rfl

/-- Negative Control 7: A Lemma-2 memorizer paying `L > 0` description bits with zero held-out
    predictive gain achieves strictly negative Turings (`-76,000,000 ub < 0`). -/
theorem neg_ctrl_memorizer_nonpositive (dlB L : Int) (hL : 0 < L) :
    turingGain dlB (dlB + L) = -L ∧ turingGain dlB (dlB + L) < 0 ∧
    turingGain dlB (dlB + 76000000) = -76000000 ∧
    turingGain dlB (dlB + 76000000) < 0 := by
  unfold turingGain
  omega

/-- Negative Control 8: A Hamiltonian tour graph cannot admit an empty directed cut `S`
    (certifying exact Subtour Elimination LP cut soundness). -/
theorem neg_ctrl_subtour_cut_on_tour {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (S : Fin n → Prop)
    (ha : ∃ a, S a) (hb : ∃ b, ¬ S b)
    (hempty : ∀ u v, S u → E u v → S v) : False := by
  rcases tour_satisfies_subtour_cut ht S ha hb with ⟨u, v, hSu, hnotSv, huv⟩
  exact hnotSv (hempty u v hSu huv)

-- ============================================================================
-- Section 7: Standard Core Axiom Verification Prints
-- ============================================================================

#print axioms tour_depart0_sound
#print axioms tour_pass2_onehub_sound
#print axioms v9b_dominates_v9a
#print axioms v9c_dominates_v9b
#print axioms tour_survives_v9a_v9b_v9c
#print axioms tour_no_short_cycle
#print axioms tour_must_use_forced_edge
#print axioms tour_follows_forced_chain
#print axioms tour_follows_forced_chain_ij
#print axioms forced_chain_no_proper_subcycle
#print axioms forced_chain_backward_chord_forbidden
#print axioms t_force1_sound
#print axioms t_chain_sound
#print axioms t_dm_chain_step_sound
#print axioms t_dm_chain_fixpoint_sound
#print axioms tour_satisfies_subtour_cut
#print axioms tour_survives_v10a_v10b_v10c
#print axioms v8ce1_depart0_3_refuted
#print axioms v8ce1_depart0_7_refuted
#print axioms v8ce1_dm_fails_v9a
#print axioms v8ce1_dm_no_tour
#print axioms v8ce1_repair_has_tour
#print axioms v9sep1_dm_passes_v9a
#print axioms v9sep1_dm_hub1_fails
#print axioms v9sep1_repair_has_tour
#print axioms v9ce2_hub4_pair346_forced_chain_refutes
#print axioms v9ce2_hub4_pair643_forced_chain_refutes
#print axioms v9ce2_no_tour
#print axioms v9ce2_repair_has_tour
#print axioms v9ce2_repair_tour_unique
#print axioms turing_diff_baseline_invariant
#print axioms turing_v9_marginal_identities
#print axioms turing_v10_marginal_identities
#print axioms turing_v9_v10_mixed500_turnarounds
#print axioms neg_ctrl_chain_delete_full_cycle_unsound
#print axioms neg_ctrl_unforced_chain_delete_unsound
#print axioms neg_ctrl_tour_forbids_forced_subcycle
#print axioms neg_ctrl_v9a_misses_v9sep1
#print axioms neg_ctrl_v10c_dominated_by_v10b
#print axioms neg_ctrl_budget_drop_v10b_unsound
#print axioms neg_ctrl_memorizer_nonpositive
#print axioms neg_ctrl_subtour_cut_on_tour

end AntiSubtourChainFixedPoint
