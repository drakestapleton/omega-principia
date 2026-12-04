/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/DirectedTourTuringLadderLaw.lean

  Formal Soundness of the v1--v8 Directed Road-Network Tour Certificate Ladder,
  Landmark Counterexample & Repair Certificates (V6-CE1, V7-CE1, V7-CE2),
  Exact Turing Micro-Bit & Baseline-Invariance Laws, and Broken-Model Negative Controls.

  Standalone zero-Mathlib Lean 4 proof (Lean 4.36.0).
  Zero unproven placeholders, zero unchecked VM evaluation, zero warnings, standard core axioms only.
-/

namespace DirectedTourTuringLadder

-- ============================================================================
-- Section 1: Finite Counting, Pigeonhole, Bijections, and Iteration Orbits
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

theorem bijective_fin_eq {a b : Nat} (f : Fin a → Fin b) (hf : Bijective f) : a = b := by
  have hle1 : a ≤ b := injective_fin_le f hf.1
  let g : Fin b → Fin a := fun y => Classical.choose (hf.2 y)
  have hg_inv : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hf.2 y)
  have hginj : Injective g := by
    intro y₁ y₂ heq
    have h1 := hg_inv y₁
    have h2 := hg_inv y₂
    rw [heq] at h1
    rw [← h1, h2]
  have hle2 : b ≤ a := injective_fin_le g hginj
  omega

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

theorem iter_comm {α : Type} (f : α → α) : (k : Nat) → (x : α) →
    iter f k (f x) = f (iter f k x)
  | 0, _ => rfl
  | k + 1, x => by
    simp only [iter]
    rw [iter_comm f k x]

theorem iter_injective {α : Type} {f : α → α} (hinj : Injective f) :
    (k : Nat) → Injective (iter f k)
  | 0, _, _, h => h
  | k + 1, x, y, h => iter_injective hinj k x y (hinj _ _ h)

theorem iter_mul_fixed {α : Type} {f : α → α} {p : Nat} {u : α}
    (hp : iter f p u = u) : (m : Nat) → iter f (m * p) u = u
  | 0 => by simp [iter]
  | m + 1 => by
    have hmul : (m + 1) * p = m * p + p := Nat.succ_mul m p
    rw [hmul, iter_add, hp, iter_mul_fixed hp m]

theorem iter_periodic {n : Nat} {f : Fin n → Fin n} (hinj : Injective f) (u : Fin n) :
    ∃ p, 0 < p ∧ iter f p u = u := by
  let g : Fin (n + 1) → Fin n := fun i => iter f i.val u
  have hnotinj : ¬ Injective g := by
    intro hg
    have hle := injective_fin_le g hg
    omega
  have hex : ∃ i j : Fin (n + 1), g i = g j ∧ i ≠ j := by
    apply Classical.byContradiction
    intro hne
    apply hnotinj
    intro i j hij
    apply Classical.byContradiction
    intro hneq
    exact hne ⟨i, j, hij, hneq⟩
  rcases hex with ⟨i, j, hij, hneq⟩
  have hvalne : i.val ≠ j.val := fun hv => hneq (Fin.ext hv)
  by_cases hlt : i.val < j.val
  · refine ⟨j.val - i.val, by omega, ?_⟩
    have heq : j.val = i.val + (j.val - i.val) := by omega
    have hiter : iter f i.val (iter f (j.val - i.val) u) = iter f i.val u := by
      rw [← iter_add, ← heq]
      exact hij.symm
    exact iter_injective hinj i.val _ _ hiter
  · have hlt' : j.val < i.val := by omega
    refine ⟨i.val - j.val, by omega, ?_⟩
    have heq : i.val = j.val + (i.val - j.val) := by omega
    have hiter : iter f j.val (iter f (i.val - j.val) u) = iter f j.val u := by
      rw [← iter_add, ← heq]
      exact hij
    exact iter_injective hinj j.val _ _ hiter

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

theorem sameCycle_symm {n : Nat} {f : Fin n → Fin n} (hinj : Injective f) {u v : Fin n}
    (h : SameCycle f u v) : SameCycle f v u := by
  rcases h with ⟨k, hk⟩
  rcases iter_periodic hinj u with ⟨p, hppos, hp⟩
  let m := k + 1
  have hkm : k ≤ m * p := by
    have hp1 : 1 ≤ p := hppos
    have h1 : m * 1 ≤ m * p := Nat.mul_le_mul_left m hp1
    omega
  refine ⟨m * p - k, ?_⟩
  rw [← hk, ← iter_add]
  have hadd : m * p - k + k = m * p := by omega
  rw [hadd]
  exact iter_mul_fixed hp m

theorem sameCycle_invariant {n : Nat} {α : Type} {f : Fin n → Fin n} (inv : Fin n → α)
    (hinv : ∀ x, inv (f x) = inv x) {u v : Fin n} (h : SameCycle f u v) :
    inv u = inv v := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, hinv, ih]

-- Cycle Count via Cycle Representatives

def HasCycleCount {n : Nat} (f : Fin n → Fin n) (c : Nat) : Prop :=
  ∃ rep : Fin c → Fin n,
    (∀ i j : Fin c, SameCycle f (rep i) (rep j) → i = j) ∧
    (∀ v : Fin n, ∃ i : Fin c, SameCycle f (rep i) v)

theorem cycle_count_unique {n : Nat} {f : Fin n → Fin n} (hinj : Injective f)
    {c₁ c₂ : Nat} (h₁ : HasCycleCount f c₁) (h₂ : HasCycleCount f c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨rep₁, hdisj₁, hcov₁⟩
  rcases h₂ with ⟨rep₂, hdisj₂, hcov₂⟩
  let φ : Fin c₁ → Fin c₂ := fun i => Classical.choose (hcov₂ (rep₁ i))
  have hφ : ∀ i, SameCycle f (rep₂ (φ i)) (rep₁ i) :=
    fun i => Classical.choose_spec (hcov₂ (rep₁ i))
  have hφ_inj : Injective φ := by
    intro i₁ i₂ heq
    have h1 : SameCycle f (rep₂ (φ i₁)) (rep₁ i₁) := hφ i₁
    have h2 : SameCycle f (rep₂ (φ i₁)) (rep₁ i₂) := by rw [heq]; exact hφ i₂
    exact hdisj₁ i₁ i₂ (sameCycle_trans (sameCycle_symm hinj h1) h2)
  have hφ_surj : Surjective φ := by
    intro j
    rcases hcov₁ (rep₂ j) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h1 : SameCycle f (rep₂ (φ i)) (rep₁ i) := hφ i
    have h2 : SameCycle f (rep₁ i) (rep₂ j) := hi
    exact hdisj₂ (φ i) j (sameCycle_trans h1 h2)
  exact bijective_fin_eq φ ⟨hφ_inj, hφ_surj⟩

-- ============================================================================
-- Section 2: Directed Graphs, Cycle Covers, Hamiltonian Tours, and the v1--v8 Ladder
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

/-- Pin hub `v` to entry `a` and exit `b` (v6 One-Hub restriction). -/
def pinHub {n : Nat} (E : Fin n → Fin n → Prop) (v a b : Fin n) (x y : Fin n) : Prop :=
  E x y ∧ (x = v → y = b) ∧ (y = v → x = a)

/-- One-Hub (T_DM + P_SC + Parity) support witness for entry-exit pair `(a, v, b)`. -/
def OneHubPairSupported {n : Nat} (E : Fin n → Fin n → Prop) (v a b : Fin n) : Prop :=
  E a v ∧ E v b ∧
  StronglyConnected (dmSupport (pinHub E v a b)) ∧
  ∃ g c, IsCycleCover (dmSupport (pinHub E v a b)) g ∧ HasCycleCount g c ∧ c % 2 = 1

/-- Cross-Hub retained graph `E_ret` with safe partial-budget guard `unres`. -/
def crossHubRet {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop)
    (x y : Fin n) : Prop :=
  E x y ∧
  (unres x ∨ ∃ a, OneHubPairSupported E x a y) ∧
  (unres y ∨ ∃ b, OneHubPairSupported E y x b)

/-- Stage 6 v8a: Perfect matching + strong connectivity on `E_ret`. -/
def PassesV8a {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  (∃ g, IsCycleCover (crossHubRet E unres) g) ∧ StronglyConnected (crossHubRet E unres)

/-- Stage 6 v8b: Perfect matching + `T_DM(E_ret)` + strong connectivity on `E_dm`. -/
def PassesV8b {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  (∃ g, IsCycleCover (crossHubRet E unres) g) ∧
  StronglyConnected (dmSupport (crossHubRet E unres))

/-- Stage 6 v8c: `v8b` + odd-loop cycle-cover parity on `E_dm`. -/
def PassesV8c {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop) : Prop :=
  PassesV8b E unres ∧
  ∃ g c, IsCycleCover (dmSupport (crossHubRet E unres)) g ∧ HasCycleCount g c ∧ c % 2 = 1

-- ============================================================================
-- Section 3: General Finite-Graph Soundness Theorems (FN = 0 for ALL n)
-- ============================================================================

/-- Stage 1/2 Soundness: Every Hamiltonian tour is a cycle cover. -/
theorem tour_is_cycle_cover {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsCycleCover E f :=
  ht.2.1

theorem reach_iter {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (hf : ∀ v, E v (f v)) : (k : Nat) → (u : Fin n) → Reach E u (iter f k u)
  | 0, u => Reach.refl u
  | k + 1, u =>
    Reach.trans (reach_iter hf k u) (Reach.single (hf (iter f k u)))

/-- Stage 1 Soundness: Every Hamiltonian tour makes `E` strongly connected. -/
theorem tour_is_strongly_connected {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : StronglyConnected E := by
  intro u v
  rcases ht.2.2 u v with ⟨k, rfl⟩
  exact reach_iter ht.2.1.2 k u

/-- Stage 1/6 DM Soundness: Every tour edge belongs to the DM cycle-cover support `E_dm`. -/
theorem tour_survives_dm_support {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : ∀ u : Fin n, dmSupport E u (f u) :=
  fun _ => ⟨f, ht.2.1, rfl⟩

theorem tour_in_dm_support {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) : IsHamiltonianTour (dmSupport E) f :=
  ⟨ht.1, ⟨ht.2.1.1, tour_survives_dm_support ht⟩, ht.2.2⟩

/-- Stage 3 (v5) & Stage 6 (v8c) Parity Soundness: Every tour has cycle count 1 (odd). -/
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

/-- Stage 4 (v6) One-Hub Soundness: At every hub `v`, the tour's entry-exit pair
    `(f⁻¹ v, v, f v)` is witnessed by a strongly connected, odd-parity cover on `E_dm(pinHub)`. -/
theorem tour_survives_one_hub {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (v : Fin n) :
    ∃ a : Fin n, f a = v ∧ OneHubPairSupported E v a (f v) := by
  rcases ht.2.1.1.2 v with ⟨a, ha⟩
  have hpin_tour : IsHamiltonianTour (pinHub E v a (f v)) f := by
    refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
    intro x
    refine ⟨ht.2.1.2 x, ?_, ?_⟩
    · intro hxv
      rw [hxv]
    · intro hfxv
      exact ht.2.1.1.1 x a (hfxv.trans ha.symm)
  have hdm_tour : IsHamiltonianTour (dmSupport (pinHub E v a (f v))) f :=
    tour_in_dm_support hpin_tour
  refine ⟨a, ha, ?_, ht.2.1.2 v, tour_is_strongly_connected hdm_tour, ?_⟩
  · rw [← ha]
    exact ht.2.1.2 a
  · exact ⟨f, 1, hdm_tour.2.1, (tour_is_odd_cover hdm_tour).1, rfl⟩

/-- Stage 5 (v7) Cross-Hub Soundness with Safe Partial-Budget Guard:
    Even when an arbitrary subset `unres` of hubs hits `OP_BUDGET`, every tour edge
    survives the cross-hub intersection `crossHubRet E unres`. -/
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

/-- Hall / Pigeonhole Soundness for Cycle Covers: No cycle-coverable graph admits
    a subset `S` with `|S| > |N^+(S)|`. -/
theorem cycle_cover_forbids_hall {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (hc : IsCycleCover E f) (S T : Fin n → Bool)
    (hN : ∀ u v, S u = true → E u v → T v = true) :
    ¬ (finCount S > finCount T) := by
  have hle : finCount S ≤ finCount T :=
    injective_count_le f S T
      (fun u₁ u₂ _ _ heq => hc.1.1 u₁ u₂ heq)
      (fun u hu => hN u (f u) hu (hc.2 u))
  omega

/-- Stage 5 (v7) Hall Soundness: No Hamiltonian tour graph (nor its cross-hub `E_ret`)
    can admit a Hall obstruction `|S| > |N^+(S)|`. -/
theorem tour_forbids_hall_obstruction {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (S T : Fin n → Bool)
    (hN : ∀ u v, S u = true → E u v → T v = true) :
    ¬ (finCount S > finCount T) :=
  cycle_cover_forbids_hall (tour_is_cycle_cover ht) S T hN

theorem tour_forbids_cross_hub_hall {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (unres : Fin n → Prop) (S T : Fin n → Bool)
    (hN : ∀ u v, S u = true → crossHubRet E unres u v → T v = true) :
    ¬ (finCount S > finCount T) :=
  tour_forbids_hall_obstruction (tour_survives_cross_hub_ret ht unres) S T hN

/-- Strict Refinement Hierarchy across `v8c -> v8b -> v8a`. -/
theorem v8c_implies_v8b {n : Nat} {E : Fin n → Fin n → Prop} {unres : Fin n → Prop}
    (h : PassesV8c E unres) : PassesV8b E unres :=
  h.1

theorem v8b_implies_v8a {n : Nat} {E : Fin n → Fin n → Prop} {unres : Fin n → Prop}
    (h : PassesV8b E unres) : PassesV8a E unres :=
  ⟨h.1, fun u v => Reach.mono (fun _ _ hed => dmSupport_sub hed) (h.2 u v)⟩

/-- Stage 6 Unified Soundness (`FN = 0` for all three frozen variants `v8a`, `v8b`, `v8c`):
    Every Hamiltonian tour survives `v8a`, `v8b`, and `v8c` under any partial-budget mask. -/
theorem tour_survives_v8a_v8b_v8c {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (unres : Fin n → Prop) :
    PassesV8a E unres ∧ PassesV8b E unres ∧ PassesV8c E unres := by
  have hret : IsHamiltonianTour (crossHubRet E unres) f :=
    tour_survives_cross_hub_ret ht unres
  have hdm : IsHamiltonianTour (dmSupport (crossHubRet E unres)) f :=
    tour_in_dm_support hret
  have hv8c : PassesV8c E unres :=
    ⟨⟨⟨f, hret.2.1⟩, tour_is_strongly_connected hdm⟩,
      ⟨f, 1, hdm.2.1, (tour_is_odd_cover hdm).1, rfl⟩⟩
  exact ⟨v8b_implies_v8a (v8c_implies_v8b hv8c), v8c_implies_v8b hv8c, hv8c⟩

-- ============================================================================
-- Section 4: Concrete Machine-Checked Certificates (V6-CE1, V7-CE1, V7-CE2)
-- ============================================================================

def v0 : Fin 9 := ⟨0, by omega⟩
def v1 : Fin 9 := ⟨1, by omega⟩
def v2 : Fin 9 := ⟨2, by omega⟩
def v3 : Fin 9 := ⟨3, by omega⟩
def v4 : Fin 9 := ⟨4, by omega⟩
def v5 : Fin 9 := ⟨5, by omega⟩
def v6 : Fin 9 := ⟨6, by omega⟩
def v7 : Fin 9 := ⟨7, by omega⟩
def v8 : Fin 9 := ⟨8, by omega⟩

theorem fin9_forall {P : Fin 9 → Prop}
    (h0 : P v0) (h1 : P v1) (h2 : P v2) (h3 : P v3) (h4 : P v4)
    (h5 : P v5) (h6 : P v6) (h7 : P v7) (h8 : P v8) : ∀ x : Fin 9, P x := by
  intro ⟨k, hk⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | _ + 9 => omega

/-- Close an open-port adjacency mask (adding the closing road `1 -> 0`). -/
def closeMask9 (openMasks : Fin 9 → Nat) (u : Fin 9) : Nat :=
  if u.val == 1 then openMasks u ||| 1 else openMasks u

def maskEdge9 (masks : Fin 9 → Nat) (u v : Fin 9) : Prop :=
  ((masks u >>> v.val) &&& 1) = 1

/-- Helper to certify a Hamiltonian tour on `Fin 9` from explicit inverse + orbit to/from `v0`. -/
theorem certify_tour9 {E : Fin 9 → Fin 9 → Prop} (f finv : Fin 9 → Fin 9)
    (hleft : ∀ x, finv (f x) = x)
    (hright : ∀ x, f (finv x) = x)
    (hedge : ∀ x, E x (f x))
    (hfrom0 : ∀ x, SameCycle f v0 x)
    (hto0 : ∀ x, SameCycle f x v0) :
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
-- 4.1 V6-CE1 (`9 192 0 352 70 44 276 266 26 176`), Disjoint Hall Sets, & Repair
-- ----------------------------------------------------------------------------

def v6ce1Open (u : Fin 9) : Nat :=
  match u.val with
  | 0 => 192 | 1 => 0 | 2 => 352 | 3 => 70 | 4 => 44
  | 5 => 276 | 6 => 266 | 7 => 26 | _ => 176

/-- `G_ret(V6-CE1)` after pruning 9 unsupported roads
    (`0->6, 0->7, 3->1, 3->6, 4->3, 6->1, 6->8, 7->1, 7->4`). -/
def v6ce1RetOpen (u : Fin 9) : Nat :=
  match u.val with
  | 0 => 0 | 1 => 0 | 2 => 352 | 3 => 4 | 4 => 36
  | 5 => 276 | 6 => 8 | 7 => 8 | _ => 176

/-- Repaired `V6-CE1 + {0 -> 2}` (`192 + 4 = 196`). -/
def v6ce1RepairOpen (u : Fin 9) : Nat :=
  if u.val == 0 then 196 else v6ce1Open u

def v6ce1Graph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v6ce1Open)
def v6ce1RetGraph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v6ce1RetOpen)
def v6ce1RepairGraph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v6ce1RepairOpen)

theorem v6ce1_ret_sub_orig : ∀ u v, v6ce1RetGraph u v → v6ce1Graph u v := by
  refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | exact h | cases h)

def v6ce1HallS1 (u : Fin 9) : Bool := u.val == 0
def v6ce1HallT1 (_ : Fin 9) : Bool := false

def v6ce1HallS2 (u : Fin 9) : Bool := u.val == 6 || u.val == 7
def v6ce1HallT2 (u : Fin 9) : Bool := u.val == 3

theorem v6ce1_hall_witness1 :
    (∀ u v, v6ce1HallS1 u = true → v6ce1RetGraph u v → v6ce1HallT1 v = true) ∧
    finCount v6ce1HallS1 = 1 ∧ finCount v6ce1HallT1 = 0 ∧
    finCount v6ce1HallS1 > finCount v6ce1HallT1 := by
  refine ⟨?_, rfl, rfl, by decide⟩
  refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _ he <;> cases he
  all_goals (intro v hs; cases hs)

theorem v6ce1_hall_witness2 :
    (∀ u v, v6ce1HallS2 u = true → v6ce1RetGraph u v → v6ce1HallT2 v = true) ∧
    finCount v6ce1HallS2 = 2 ∧ finCount v6ce1HallT2 = 1 ∧
    finCount v6ce1HallS2 > finCount v6ce1HallT2 := by
  refine ⟨?_, rfl, rfl, by decide⟩
  refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ hs; cases hs
  · intro _ hs; cases hs
  · intro _ hs; cases hs
  · intro _ hs; cases hs
  · intro _ hs; cases hs
  · intro _ hs; cases hs
  · refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _ he <;> first | rfl | cases he
  · refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro _ he <;> first | rfl | cases he
  · intro _ hs; cases hs

theorem v6ce1_hall_witnesses_disjoint :
    ∀ u : Fin 9, ¬ (v6ce1HallS1 u = true ∧ v6ce1HallS2 u = true) := by
  refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro ⟨h1, h2⟩ <;>
    first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

theorem v6ce1_ret_no_cycle_cover : ¬ ∃ f, IsCycleCover v6ce1RetGraph f := by
  rintro ⟨f, hf⟩
  exact cycle_cover_forbids_hall hf v6ce1HallS2 v6ce1HallT2
    v6ce1_hall_witness2.1 v6ce1_hall_witness2.2.2.2

/-- Genuine tour `(0->2->5->4->3->6->8->7->1->0)` on repaired `V6-CE1 + {0 -> 2}`. -/
def v6ce1RepairTour (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v2 | 1 => v0 | 2 => v5 | 3 => v6 | 4 => v3
  | 5 => v4 | 6 => v8 | 7 => v1 | _ => v7

def v6ce1RepairTourInv (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v1 | 1 => v7 | 2 => v0 | 3 => v4 | 4 => v5
  | 5 => v2 | 6 => v3 | 7 => v8 | _ => v6

theorem v6ce1_repair_has_tour : IsHamiltonianTour v6ce1RepairGraph v6ce1RepairTour := by
  apply certify_tour9 v6ce1RepairTour v6ce1RepairTourInv
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall ⟨0, rfl⟩ ⟨8, rfl⟩ ⟨1, rfl⟩ ⟨4, rfl⟩ ⟨3, rfl⟩
      ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨7, rfl⟩ ⟨6, rfl⟩
  · refine fin9_forall ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨8, rfl⟩ ⟨5, rfl⟩ ⟨6, rfl⟩
      ⟨7, rfl⟩ ⟨4, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩

-- ----------------------------------------------------------------------------
-- 4.2 V7-CE1 (`9 208 0 304 148 10 262 162 328 100`), `G_ret` SC, `G_dm` Split, & Repair
-- ----------------------------------------------------------------------------

def v7ce1Open (u : Fin 9) : Nat :=
  match u.val with
  | 0 => 208 | 1 => 0 | 2 => 304 | 3 => 148 | 4 => 10
  | 5 => 262 | 6 => 162 | 7 => 328 | _ => 100

/-- `G_ret(V7-CE1)`: `128 0 304 4 8 262 34 320 100` (closing `1->0`). -/
def v7ce1RetOpen (u : Fin 9) : Nat :=
  match u.val with
  | 0 => 128 | 1 => 0 | 2 => 304 | 3 => 4 | 4 => 8
  | 5 => 262 | 6 => 34 | 7 => 320 | _ => 100

/-- Repaired `V7-CE1 + {0 -> 2}` (`208 + 4 = 212`). -/
def v7ce1RepairOpen (u : Fin 9) : Nat :=
  if u.val == 0 then 212 else v7ce1Open u

def v7ce1Graph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v7ce1Open)
def v7ce1RetGraph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v7ce1RetOpen)
def v7ce1RepairGraph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v7ce1RepairOpen)

theorem v7ce1_ret_sub_orig : ∀ u v, v7ce1RetGraph u v → v7ce1Graph u v := by
  refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | exact h | cases h)

/-- Closed walk `0->7->6->5->8->2->4->3->2->5->1->0` witnesses `StronglyConnected G_ret(V7-CE1)`. -/
theorem v7ce1_ret_strongly_connected : StronglyConnected v7ce1RetGraph := by
  have e07 : v7ce1RetGraph v0 v7 := rfl
  have e76 : v7ce1RetGraph v7 v6 := rfl
  have e65 : v7ce1RetGraph v6 v5 := rfl
  have e58 : v7ce1RetGraph v5 v8 := rfl
  have e82 : v7ce1RetGraph v8 v2 := rfl
  have e24 : v7ce1RetGraph v2 v4 := rfl
  have e43 : v7ce1RetGraph v4 v3 := rfl
  have e32 : v7ce1RetGraph v3 v2 := rfl
  have e25 : v7ce1RetGraph v2 v5 := rfl
  have e51 : v7ce1RetGraph v5 v1 := rfl
  have e10 : v7ce1RetGraph v1 v0 := rfl
  have hfrom0 : ∀ v, Reach v7ce1RetGraph v0 v := by
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Reach.refl v0
    · exact Reach.step e07 (Reach.step e76 (Reach.step e65 (Reach.single e51)))
    · exact Reach.step e07 (Reach.step e76 (Reach.step e65 (Reach.step e58 (Reach.single e82))))
    · exact Reach.step e07 (Reach.step e76 (Reach.step e65 (Reach.step e58
        (Reach.step e82 (Reach.step e24 (Reach.single e43))))))
    · exact Reach.step e07 (Reach.step e76 (Reach.step e65 (Reach.step e58
        (Reach.step e82 (Reach.single e24)))))
    · exact Reach.step e07 (Reach.step e76 (Reach.single e65))
    · exact Reach.step e07 (Reach.single e76)
    · exact Reach.single e07
    · exact Reach.step e07 (Reach.step e76 (Reach.step e65 (Reach.single e58)))
  have hto0 : ∀ u, Reach v7ce1RetGraph u v0 := by
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Reach.refl v0
    · exact Reach.single e10
    · exact Reach.step e25 (Reach.step e51 (Reach.single e10))
    · exact Reach.step e32 (Reach.step e25 (Reach.step e51 (Reach.single e10)))
    · exact Reach.step e43 (Reach.step e32 (Reach.step e25 (Reach.step e51 (Reach.single e10))))
    · exact Reach.step e51 (Reach.single e10)
    · exact Reach.step e65 (Reach.step e51 (Reach.single e10))
    · exact Reach.step e76 (Reach.step e65 (Reach.step e51 (Reach.single e10)))
    · exact Reach.step e82 (Reach.step e25 (Reach.step e51 (Reach.single e10)))
  intro u v
  exact Reach.trans (hto0 u) (hfrom0 v)

/-- Retained Cover 1 of `V7-CE1` (2-loop even): `(0->7->8->6->5->1->0)(2->4->3->2)`. -/
def v7ce1Cover1 (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v7 | 1 => v0 | 2 => v4 | 3 => v2 | 4 => v3
  | 5 => v1 | 6 => v5 | 7 => v8 | _ => v6

def v7ce1Cover1Inv (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v1 | 1 => v5 | 2 => v3 | 3 => v4 | 4 => v2
  | 5 => v6 | 6 => v8 | 7 => v0 | _ => v7

theorem v7ce1_ret_has_cover1 : IsCycleCover v7ce1RetGraph v7ce1Cover1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have hinv : ∀ z, v7ce1Cover1Inv (v7ce1Cover1 z) = z :=
      fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have := congrArg v7ce1Cover1Inv hxy
    rw [hinv x, hinv y] at this
    exact this
  · intro y
    refine ⟨v7ce1Cover1Inv y, ?_⟩
    have hinv : ∀ z, v7ce1Cover1 (v7ce1Cover1Inv z) = z :=
      fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact hinv y
  · exact fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Retained Cover 2 of `V7-CE1` (3-loop odd): `(0->7->6->1->0)(2->4->3->2)(5->8->5)`. -/
def v7ce1Cover2 (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v7 | 1 => v0 | 2 => v4 | 3 => v2 | 4 => v3
  | 5 => v8 | 6 => v1 | 7 => v6 | _ => v5

def v7ce1Cover2Inv (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v1 | 1 => v6 | 2 => v3 | 3 => v4 | 4 => v2
  | 5 => v8 | 6 => v7 | 7 => v0 | _ => v5

def v7ce1Cover2Orbit (u : Fin 9) : Fin 3 :=
  match u.val with
  | 0 | 1 | 6 | 7 => ⟨0, by omega⟩
  | 2 | 3 | 4 => ⟨1, by omega⟩
  | _ => ⟨2, by omega⟩

theorem v7ce1_ret_has_cover2_odd :
    IsCycleCover v7ce1RetGraph v7ce1Cover2 ∧ HasCycleCount v7ce1Cover2 3 ∧ 3 % 2 = 1 := by
  have hcov : IsCycleCover v7ce1RetGraph v7ce1Cover2 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      have hinv : ∀ z, v7ce1Cover2Inv (v7ce1Cover2 z) = z :=
        fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have := congrArg v7ce1Cover2Inv hxy
      rw [hinv x, hinv y] at this
      exact this
    · intro y
      refine ⟨v7ce1Cover2Inv y, ?_⟩
      have hinv : ∀ z, v7ce1Cover2 (v7ce1Cover2Inv z) = z :=
        fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact hinv y
    · exact fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨hcov, ⟨fun i => match i.val with | 0 => v0 | 1 => v2 | _ => v5, ?_, ?_⟩, rfl⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hsc
    have horb : ∀ z, v7ce1Cover2Orbit (v7ce1Cover2 z) = v7ce1Cover2Orbit z :=
      fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have heq := sameCycle_invariant v7ce1Cover2Orbit horb hsc
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => cases heq
    | _ + 3, _ | _, _ + 3 => omega
  · refine fin9_forall
      ⟨⟨0, by omega⟩, ⟨0, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨3, rfl⟩⟩
      ⟨⟨1, by omega⟩, ⟨0, rfl⟩⟩ ⟨⟨1, by omega⟩, ⟨2, rfl⟩⟩
      ⟨⟨1, by omega⟩, ⟨1, rfl⟩⟩ ⟨⟨2, by omega⟩, ⟨0, rfl⟩⟩
      ⟨⟨0, by omega⟩, ⟨2, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨1, rfl⟩⟩
      ⟨⟨2, by omega⟩, ⟨1, rfl⟩⟩

def v7ce1Island (u : Fin 9) : Prop := u = v2 ∨ u = v3 ∨ u = v4

/-- In EVERY cycle cover `g` of `G_ret(V7-CE1)`, `{2, 3, 4}` locks into `(2->4->3->2)`. -/
theorem v7ce1_ret_cover_locks_island {g : Fin 9 → Fin 9} (hg : IsCycleCover v7ce1RetGraph g) :
    g v2 = v4 ∧ g v4 = v3 ∧ g v3 = v2 := by
  have hg3 : g v3 = v2 := by
    have h := hg.2 v3
    revert h
    generalize g v3 = y
    revert y
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hg4 : g v4 = v3 := by
    have h := hg.2 v4
    revert h
    generalize g v4 = y
    revert y
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hg2 : g v2 = v4 := by
    rcases hg.1.2 v4 with ⟨w, hw⟩
    have h := hg.2 w
    rw [hw] at h
    have hw2 : w = v2 := by
      clear hw
      revert h
      revert w
      refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    rw [← hw2]
    exact hw
  exact ⟨hg2, hg4, hg3⟩

/-- `G_dm(V7-CE1)` isolates the closed invariant subset `{2, 3, 4}` from `{0, 1, 5, 6, 7, 8}`,
    and prunes all 4 phantom bridge roads `2->5, 2->8, 5->2, 8->2` (`dm_pruned = 4`). -/
theorem v7ce1_dm_closed_subset :
    (∀ u v, dmSupport v7ce1RetGraph u v → (v7ce1Island u ↔ v7ce1Island v)) ∧
    (v7ce1RetGraph v2 v5 ∧ ¬ dmSupport v7ce1RetGraph v2 v5) ∧
    (v7ce1RetGraph v2 v8 ∧ ¬ dmSupport v7ce1RetGraph v2 v8) ∧
    (v7ce1RetGraph v5 v2 ∧ ¬ dmSupport v7ce1RetGraph v5 v2) ∧
    (v7ce1RetGraph v8 v2 ∧ ¬ dmSupport v7ce1RetGraph v8 v2) := by
  have hiff : ∀ u v, dmSupport v7ce1RetGraph u v → (v7ce1Island u ↔ v7ce1Island v) := by
    rintro u v ⟨g, hg, rfl⟩
    rcases v7ce1_ret_cover_locks_island hg with ⟨hg2, hg4, hg3⟩
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inr hg2)
      · exact Or.inl hg3
      · exact Or.inr (Or.inl hg4)
    · rintro (h | h | h)
      · exact Or.inr (Or.inl (hg.1.1 u v3 (h.trans hg3.symm)))
      · exact Or.inr (Or.inr (hg.1.1 u v4 (h.trans hg4.symm)))
      · exact Or.inl (hg.1.1 u v2 (h.trans hg2.symm))
  refine ⟨hiff, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro h; rcases (hiff v2 v5 h).mp (Or.inl rfl) with c | c | c <;> cases c
  · intro h; rcases (hiff v2 v8 h).mp (Or.inl rfl) with c | c | c <;> cases c
  · intro h; rcases (hiff v5 v2 h).mpr (Or.inl rfl) with c | c | c <;> cases c
  · intro h; rcases (hiff v8 v2 h).mpr (Or.inl rfl) with c | c | c <;> cases c

theorem v7ce1_dm_not_strongly_connected : ¬ StronglyConnected (dmSupport v7ce1RetGraph) := by
  intro hsc
  have hreach : Reach (dmSupport v7ce1RetGraph) v2 v0 := hsc v2 v0
  have hpres : ∀ u w, Reach (dmSupport v7ce1RetGraph) u w → v7ce1Island u → v7ce1Island w := by
    intro u w hr
    induction hr with
    | refl _ => exact id
    | step huv _ ih => intro hu; exact ih ((v7ce1_dm_closed_subset.1 _ _ huv).mp hu)
  rcases hpres v2 v0 hreach (Or.inl rfl) with c | c | c <;> cases c

theorem v7ce1_ret_no_tour : ¬ ∃ f, IsHamiltonianTour v7ce1RetGraph f := by
  rintro ⟨f, hf⟩
  exact v7ce1_dm_not_strongly_connected (tour_is_strongly_connected (tour_in_dm_support hf))

/-- Genuine tour `(0->2->4->3->7->8->6->5->1->0)` on repaired `V7-CE1 + {0 -> 2}`. -/
def v7ce1RepairTour (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v2 | 1 => v0 | 2 => v4 | 3 => v7 | 4 => v3
  | 5 => v1 | 6 => v5 | 7 => v8 | _ => v6

def v7ce1RepairTourInv (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v1 | 1 => v5 | 2 => v0 | 3 => v4 | 4 => v2
  | 5 => v6 | 6 => v8 | 7 => v3 | _ => v7

theorem v7ce1_repair_has_tour : IsHamiltonianTour v7ce1RepairGraph v7ce1RepairTour := by
  apply certify_tour9 v7ce1RepairTour v7ce1RepairTourInv
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall ⟨0, rfl⟩ ⟨8, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩ ⟨2, rfl⟩
      ⟨7, rfl⟩ ⟨6, rfl⟩ ⟨4, rfl⟩ ⟨5, rfl⟩
  · refine fin9_forall ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨8, rfl⟩ ⟨6, rfl⟩ ⟨7, rfl⟩
      ⟨2, rfl⟩ ⟨3, rfl⟩ ⟨5, rfl⟩ ⟨4, rfl⟩

-- ----------------------------------------------------------------------------
-- 4.3 V7-CE2 (`9 392 0 48 278 424 192 12 82 154`), `G_ret` SC, `G_dm` Split, & Repair
-- ----------------------------------------------------------------------------

def v7ce2Open (u : Fin 9) : Nat :=
  match u.val with
  | 0 => 392 | 1 => 0 | 2 => 48 | 3 => 278 | 4 => 424
  | 5 => 192 | 6 => 12 | 7 => 82 | _ => 154

/-- `G_ret(V7-CE2)` after pruning 9 unsupported roads
    (`0->7, 3->2, 3->4, 4->3, 4->7, 4->8, 5->7, 7->4, 8->4`): `264 0 48 258 32 64 12 66 138`. -/
def v7ce2RetOpen (u : Fin 9) : Nat :=
  match u.val with
  | 0 => 264 | 1 => 0 | 2 => 48 | 3 => 258 | 4 => 32
  | 5 => 64 | 6 => 12 | 7 => 66 | _ => 138

/-- Repaired `V7-CE2 + {0 -> 2}` (`392 + 4 = 396`). -/
def v7ce2RepairOpen (u : Fin 9) : Nat :=
  if u.val == 0 then 396 else v7ce2Open u

def v7ce2Graph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v7ce2Open)
def v7ce2RetGraph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v7ce2RetOpen)
def v7ce2RepairGraph : Fin 9 → Fin 9 → Prop := maskEdge9 (closeMask9 v7ce2RepairOpen)

theorem v7ce2_ret_sub_orig : ∀ u v, v7ce2RetGraph u v → v7ce2Graph u v := by
  refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | exact h | cases h)

/-- Closed walk `0->3->8->7->6->2->4->5->6->3->1->0` witnesses `StronglyConnected G_ret(V7-CE2)`. -/
theorem v7ce2_ret_strongly_connected : StronglyConnected v7ce2RetGraph := by
  have e03 : v7ce2RetGraph v0 v3 := rfl
  have e38 : v7ce2RetGraph v3 v8 := rfl
  have e87 : v7ce2RetGraph v8 v7 := rfl
  have e76 : v7ce2RetGraph v7 v6 := rfl
  have e62 : v7ce2RetGraph v6 v2 := rfl
  have e24 : v7ce2RetGraph v2 v4 := rfl
  have e45 : v7ce2RetGraph v4 v5 := rfl
  have e56 : v7ce2RetGraph v5 v6 := rfl
  have e63 : v7ce2RetGraph v6 v3 := rfl
  have e31 : v7ce2RetGraph v3 v1 := rfl
  have e10 : v7ce2RetGraph v1 v0 := rfl
  have hfrom0 : ∀ v, Reach v7ce2RetGraph v0 v := by
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Reach.refl v0
    · exact Reach.step e03 (Reach.single e31)
    · exact Reach.step e03 (Reach.step e38 (Reach.step e87 (Reach.step e76 (Reach.single e62))))
    · exact Reach.single e03
    · exact Reach.step e03 (Reach.step e38 (Reach.step e87 (Reach.step e76
        (Reach.step e62 (Reach.single e24)))))
    · exact Reach.step e03 (Reach.step e38 (Reach.step e87 (Reach.step e76
        (Reach.step e62 (Reach.step e24 (Reach.single e45))))))
    · exact Reach.step e03 (Reach.step e38 (Reach.step e87 (Reach.single e76)))
    · exact Reach.step e03 (Reach.step e38 (Reach.single e87))
    · exact Reach.step e03 (Reach.single e38)
  have hto0 : ∀ u, Reach v7ce2RetGraph u v0 := by
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Reach.refl v0
    · exact Reach.single e10
    · exact Reach.step e24 (Reach.step e45 (Reach.step e56 (Reach.step e63
        (Reach.step e31 (Reach.single e10)))))
    · exact Reach.step e31 (Reach.single e10)
    · exact Reach.step e45 (Reach.step e56 (Reach.step e63 (Reach.step e31 (Reach.single e10))))
    · exact Reach.step e56 (Reach.step e63 (Reach.step e31 (Reach.single e10)))
    · exact Reach.step e63 (Reach.step e31 (Reach.single e10))
    · exact Reach.step e76 (Reach.step e63 (Reach.step e31 (Reach.single e10)))
    · exact Reach.step e87 (Reach.step e76 (Reach.step e63 (Reach.step e31 (Reach.single e10))))
  intro u v
  exact Reach.trans (hto0 u) (hfrom0 v)

/-- Unique retained 2-loop cover of `V7-CE2`: `(0->3->8->7->1->0)(2->4->5->6->2)`. -/
def v7ce2UniqueCover (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v3 | 1 => v0 | 2 => v4 | 3 => v8 | 4 => v5
  | 5 => v6 | 6 => v2 | 7 => v1 | _ => v7

def v7ce2UniqueCoverInv (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v1 | 1 => v7 | 2 => v6 | 3 => v0 | 4 => v2
  | 5 => v4 | 6 => v5 | 7 => v8 | _ => v3

theorem v7ce2_ret_has_unique_cover : IsCycleCover v7ce2RetGraph v7ce2UniqueCover := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have hinv : ∀ z, v7ce2UniqueCoverInv (v7ce2UniqueCover z) = z :=
      fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have := congrArg v7ce2UniqueCoverInv hxy
    rw [hinv x, hinv y] at this
    exact this
  · intro y
    refine ⟨v7ce2UniqueCoverInv y, ?_⟩
    have hinv : ∀ z, v7ce2UniqueCover (v7ce2UniqueCoverInv z) = z :=
      fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact hinv y
  · exact fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl

def v7ce2Island (u : Fin 9) : Prop := u = v2 ∨ u = v4 ∨ u = v5 ∨ u = v6

theorem v7ce2_ret_cover_locks_island {g : Fin 9 → Fin 9} (hg : IsCycleCover v7ce2RetGraph g) :
    g v2 = v4 ∧ g v4 = v5 ∧ g v5 = v6 ∧ g v6 = v2 := by
  have hg2 : g v2 = v4 := by
    rcases hg.1.2 v4 with ⟨w, hw⟩
    have h := hg.2 w; rw [hw] at h
    have hw2 : w = v2 := by
      clear hw; revert h; revert w
      refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    rw [← hw2]; exact hw
  have hg4 : g v4 = v5 := by
    have h := hg.2 v4; revert h; generalize g v4 = y; revert y
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hg5 : g v5 = v6 := by
    have h := hg.2 v5; revert h; generalize g v5 = y; revert y
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hg6 : g v6 = v2 := by
    rcases hg.1.2 v2 with ⟨w, hw⟩
    have h := hg.2 w; rw [hw] at h
    have hw6 : w = v6 := by
      clear hw; revert h; revert w
      refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    rw [← hw6]; exact hw
  exact ⟨hg2, hg4, hg5, hg6⟩

/-- `G_dm(V7-CE2)` isolates `{2, 4, 5, 6}` from `{0, 1, 3, 7, 8}` (`dm_sc = 0`, caught by `v8b`). -/
theorem v7ce2_dm_closed_subset :
    ∀ u v, dmSupport v7ce2RetGraph u v → (v7ce2Island u ↔ v7ce2Island v) := by
  rintro u v ⟨g, hg, rfl⟩
  rcases v7ce2_ret_cover_locks_island hg with ⟨hg2, hg4, hg5, hg6⟩
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl hg2)
    · exact Or.inr (Or.inr (Or.inl hg4))
    · exact Or.inr (Or.inr (Or.inr hg5))
    · exact Or.inl hg6
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (hg.1.1 u v6 (h.trans hg6.symm))))
    · exact Or.inl (hg.1.1 u v2 (h.trans hg2.symm))
    · exact Or.inr (Or.inl (hg.1.1 u v4 (h.trans hg4.symm)))
    · exact Or.inr (Or.inr (Or.inl (hg.1.1 u v5 (h.trans hg5.symm))))

def v7ce2UniqueCoverOrbit (u : Fin 9) : Fin 2 :=
  match u.val with
  | 0 | 1 | 3 | 7 | 8 => ⟨0, by omega⟩
  | _ => ⟨1, by omega⟩

theorem v7ce2_unique_cover_has_2_cycles : HasCycleCount v7ce2UniqueCover 2 := by
  refine ⟨fun i => if i.val == 0 then v0 else v2, ?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hsc
    have horb : ∀ z, v7ce2UniqueCoverOrbit (v7ce2UniqueCover z) = v7ce2UniqueCoverOrbit z :=
      fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have heq := sameCycle_invariant v7ce2UniqueCoverOrbit horb hsc
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => cases heq
    | _ + 2, _ | _, _ + 2 => omega
  · refine fin9_forall
      ⟨⟨0, by omega⟩, ⟨0, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨4, rfl⟩⟩
      ⟨⟨1, by omega⟩, ⟨0, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨1, rfl⟩⟩
      ⟨⟨1, by omega⟩, ⟨1, rfl⟩⟩ ⟨⟨1, by omega⟩, ⟨2, rfl⟩⟩
      ⟨⟨1, by omega⟩, ⟨3, rfl⟩⟩ ⟨⟨0, by omega⟩, ⟨3, rfl⟩⟩
      ⟨⟨0, by omega⟩, ⟨2, rfl⟩⟩

/-- Every cycle cover of `G_ret(V7-CE2)` equals the unique 2-loop even cover
    `(0->3->8->7->1->0)(2->4->5->6->2)` (so `G_ret(V7-CE2)` has only even-parity covers). -/
theorem v7ce2_ret_unique_cover_even {g : Fin 9 → Fin 9} (hg : IsCycleCover v7ce2RetGraph g) :
    g = v7ce2UniqueCover ∧ ∀ c, HasCycleCount g c → c % 2 = 0 := by
  rcases v7ce2_ret_cover_locks_island hg with ⟨hg2, hg4, hg5, hg6⟩
  have hg1 : g v1 = v0 := by
    have h := hg.2 v1; revert h; generalize g v1 = y; revert y
    refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
  have hg8 : g v8 = v7 := by
    rcases hg.1.2 v7 with ⟨w, hw⟩
    have h := hg.2 w; rw [hw] at h
    have hw8 : w = v8 := by
      clear hw; revert h; revert w
      refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;> first | rfl | cases h
    rw [← hw8]; exact hw
  have hg7 : g v7 = v1 := by
    have h := hg.2 v7
    have hcases : g v7 = v1 ∨ g v7 = v6 := by
      revert h; generalize g v7 = y; revert y
      refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hcases with h1 | h6
    · exact h1
    · exfalso
      have := hg.1.1 v7 v5 (h6.trans hg5.symm)
      cases this
  have hg3 : g v3 = v8 := by
    have h := hg.2 v3
    have hcases : g v3 = v1 ∨ g v3 = v8 := by
      revert h; generalize g v3 = y; revert y
      refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hcases with h1 | h8
    · exfalso
      have := hg.1.1 v3 v7 (h1.trans hg7.symm)
      cases this
    · exact h8
  have hg0 : g v0 = v3 := by
    have h := hg.2 v0
    have hcases : g v0 = v3 ∨ g v0 = v8 := by
      revert h; generalize g v0 = y; revert y
      refine fin9_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h <;>
        first | exact Or.inl rfl | exact Or.inr rfl | cases h
    rcases hcases with h3 | h8
    · exact h3
    · exfalso
      have := hg.1.1 v0 v3 (h8.trans hg3.symm)
      cases this
  have hfun : g = v7ce2UniqueCover := by
    funext x
    have hpt : ∀ z, g z = v7ce2UniqueCover z :=
      fin9_forall hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8
    exact hpt x
  refine ⟨hfun, ?_⟩
  intro c hc
  subst hfun
  have hc2 : c = 2 := cycle_count_unique hg.1.1 hc v7ce2_unique_cover_has_2_cycles
  subst hc2
  rfl

theorem v7ce2_dm_not_strongly_connected : ¬ StronglyConnected (dmSupport v7ce2RetGraph) := by
  intro hsc
  have hreach : Reach (dmSupport v7ce2RetGraph) v2 v0 := hsc v2 v0
  have hpres : ∀ u w, Reach (dmSupport v7ce2RetGraph) u w → v7ce2Island u → v7ce2Island w := by
    intro u w hr
    induction hr with
    | refl _ => exact id
    | step huv _ ih => intro hu; exact ih ((v7ce2_dm_closed_subset _ _ huv).mp hu)
  rcases hpres v2 v0 hreach (Or.inl rfl) with c | c | c | c <;> cases c

theorem v7ce2_ret_no_tour : ¬ ∃ f, IsHamiltonianTour v7ce2RetGraph f := by
  rintro ⟨f, hf⟩
  exact v7ce2_dm_not_strongly_connected (tour_is_strongly_connected (tour_in_dm_support hf))

/-- Genuine tour `(0->2->4->5->6->3->8->7->1->0)` on repaired `V7-CE2 + {0 -> 2}`. -/
def v7ce2RepairTour (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v2 | 1 => v0 | 2 => v4 | 3 => v8 | 4 => v5
  | 5 => v6 | 6 => v3 | 7 => v1 | _ => v7

def v7ce2RepairTourInv (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => v1 | 1 => v7 | 2 => v0 | 3 => v6 | 4 => v2
  | 5 => v4 | 6 => v5 | 7 => v8 | _ => v3

theorem v7ce2_repair_has_tour : IsHamiltonianTour v7ce2RepairGraph v7ce2RepairTour := by
  apply certify_tour9 v7ce2RepairTour v7ce2RepairTourInv
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine fin9_forall ⟨0, rfl⟩ ⟨8, rfl⟩ ⟨1, rfl⟩ ⟨5, rfl⟩ ⟨2, rfl⟩
      ⟨3, rfl⟩ ⟨4, rfl⟩ ⟨7, rfl⟩ ⟨6, rfl⟩
  · refine fin9_forall ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨8, rfl⟩ ⟨4, rfl⟩ ⟨7, rfl⟩
      ⟨6, rfl⟩ ⟨5, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩

-- ============================================================================
-- Section 5: Exact Turing Micro-Bit Laws & Baseline-Invariance Cancellation
-- ============================================================================

def turingGain (dlB dlM : Int) : Int := dlB - dlM

/-- Exact Baseline-Invariance Cancellation: Marginal Turings between `M1` and `M2`
    are strictly independent of the baseline `B` (`B_unif`, `B_emp`, `B_oracle`). -/
theorem turing_diff_baseline_invariant (dlB dlM1 dlM2 : Int) :
    turingGain dlB dlM1 - turingGain dlB dlM2 = dlM2 - dlM1 := by
  unfold turingGain
  omega

/-- Frozen `Cal_9 (52, 0, 0, 12)` Q16 KT raw predictive gain per `FP -> TN` catch (micro-bits). -/
def CAL9_TRAP_SAVING_UB : Int := 6669589
def ONE_BIT_UB : Int := 1000000

def marginalTuringUb (extraTraps extraBits : Int) : Int :=
  extraTraps * CAL9_TRAP_SAVING_UB - extraBits * ONE_BIT_UB

/-- Exact integer micro-bit verification of all `v7` and `v8a/v8b/v8c` marginal Turing gains. -/
theorem turing_v8_marginal_identities :
    marginalTuringUb 5 2 = 31347945 ∧
    marginalTuringUb 53 4 = 349488217 ∧
    marginalTuringUb 48 2 = 318140272 ∧
    marginalTuringUb 9 2 = 58026301 ∧
    marginalTuringUb 62 6 = 407514518 ∧
    marginalTuringUb 73 2 = 484879997 ∧
    marginalTuringUb 5 2 + marginalTuringUb 48 2 = marginalTuringUb 53 4 ∧
    marginalTuringUb 53 4 + marginalTuringUb 9 2 = marginalTuringUb 62 6 := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

/-- Mixed `N = 500` (`400` tours + `100` `v7` survivors) exact absolute turnaround
    from negative `v7` to positive `v8c` across all three baselines (`B_unif`, `B_emp`, `B_oracle`). -/
theorem turing_v8c_mixed500_turnaround :
    (-202096800 : Int) + marginalTuringUb 62 6 = 205417718 ∧
    (-340997400 : Int) + marginalTuringUb 62 6 = 66517118 ∧
    (-341132600 : Int) + marginalTuringUb 62 6 = 66381918 := by
  unfold marginalTuringUb CAL9_TRAP_SAVING_UB ONE_BIT_UB
  omega

-- ============================================================================
-- Section 6: Broken-Model Negative Controls (`>= 6` Explicit `neg_ctrl_*`)
-- ============================================================================

/-- Negative Control 1: A tour graph cannot admit any Hall obstruction `|S| > |N^+(S)|`. -/
theorem neg_ctrl_hall_on_tour {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (S T : Fin n → Bool)
    (hN : ∀ u v, S u = true → E u v → T v = true)
    (hhall : finCount S > finCount T) : False :=
  tour_forbids_hall_obstruction ht S T hN hhall

/-- Negative Control 2: A tour graph's DM support cannot have a proper nonempty closed cut. -/
theorem neg_ctrl_dm_split_on_tour {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (C : Fin n → Prop)
    (ha : ∃ a, C a) (hb : ∃ b, ¬ C b)
    (hclosed : ∀ u v, dmSupport E u v → C u → C v) : False := by
  rcases ha with ⟨a, hCa⟩
  rcases hb with ⟨b, hnotCb⟩
  have hsc : StronglyConnected (dmSupport E) := tour_is_strongly_connected (tour_in_dm_support ht)
  have hpres : ∀ u w, Reach (dmSupport E) u w → C u → C w := by
    intro u w hr
    induction hr with
    | refl _ => exact id
    | step huv _ ih => intro hu; exact ih (hclosed _ _ huv hu)
  exact hnotCb (hpres a b (hsc a b) hCa)

/-- Negative Control 3: No graph whose cycle covers all have even loop count can have a tour. -/
theorem neg_ctrl_even_parity_on_tour {n : Nat} {E : Fin n → Fin n → Prop} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f)
    (heven : ∀ g c, IsCycleCover E g → HasCycleCount g c → c % 2 = 0) : False := by
  have hodd : HasCycleCount f 1 := (tour_is_odd_cover ht).1
  have h0 : 1 % 2 = 0 := heven f 1 ht.2.1 hodd
  omega

/-- Unsound variant of `crossHubRet` that drops unresolved hubs' edges on budget expiry. -/
def unsoundCrossHubRet {n : Nat} (E : Fin n → Fin n → Prop) (unres : Fin n → Prop)
    (x y : Fin n) : Prop :=
  E x y ∧ ¬ unres x ∧ ¬ unres y

def triGraph (u v : Fin 3) : Prop :=
  (u.val + 1) % 3 = v.val

def triTour (u : Fin 3) : Fin 3 :=
  ⟨(u.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

/-- Negative Control 4: Dropping an unresolved hub's incident roads on budget expiry
    (violating `v7`'s safe partial-budget guard) rejects a valid 3-vertex tour (`FN > 0`). -/
theorem neg_ctrl_unsound_budget_drop :
    let unres : Fin 3 → Prop := fun u => u.val = 0
    IsHamiltonianTour triGraph triTour ∧
    IsHamiltonianTour (crossHubRet triGraph unres) triTour ∧
    ¬ ∃ g, IsCycleCover (unsoundCrossHubRet triGraph unres) g := by
  intro unres
  have ht : IsHamiltonianTour triGraph triTour := by
    refine ⟨by omega, ⟨⟨?_, ?_⟩, fun _ => rfl⟩, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h
      have hv : (a + 1) % 3 = (b + 1) % 3 := congrArg Fin.val h
      apply Fin.ext
      change a = b
      omega
    · intro ⟨y, hy⟩
      refine ⟨⟨(y + 2) % 3, by omega⟩, Fin.ext ?_⟩
      change (((y + 2) % 3) + 1) % 3 = y
      omega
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
  refine ⟨ht, tour_survives_cross_hub_ret ht unres, ?_⟩
  rintro ⟨g, hg⟩
  have h0 := hg.2 ⟨0, by omega⟩
  exact h0.2.1 rfl

/-- Negative Control 5: `v8a` (matching + strong connectivity on `G_ret` alone) CANNOT reject
    `V7-CE1`, because `G_ret(V7-CE1)` is strongly connected with a valid cycle cover, even
    though `G_ret(V7-CE1)` has no tour and `v8b` rejects it via `DM_DISCONNECTED`. -/
theorem neg_ctrl_v8a_misses_v7ce1 :
    (∃ g, IsCycleCover v7ce1RetGraph g) ∧
    StronglyConnected v7ce1RetGraph ∧
    ¬ StronglyConnected (dmSupport v7ce1RetGraph) ∧
    ¬ ∃ f, IsHamiltonianTour v7ce1RetGraph f :=
  ⟨⟨v7ce1Cover1, v7ce1_ret_has_cover1⟩,
    v7ce1_ret_strongly_connected,
    v7ce1_dm_not_strongly_connected,
    v7ce1_ret_no_tour⟩

/-- Negative Control 6: `v8a` ALSO fails to reject `V7-CE2`, whose `G_ret` is strongly
    connected with a valid cycle cover, while `v8b` immediately refutes it via `DM_DISCONNECTED`. -/
theorem neg_ctrl_v8a_misses_v7ce2 :
    (∃ g, IsCycleCover v7ce2RetGraph g) ∧
    StronglyConnected v7ce2RetGraph ∧
    ¬ StronglyConnected (dmSupport v7ce2RetGraph) ∧
    ¬ ∃ f, IsHamiltonianTour v7ce2RetGraph f :=
  ⟨⟨v7ce2UniqueCover, v7ce2_ret_has_unique_cover⟩,
    v7ce2_ret_strongly_connected,
    v7ce2_dm_not_strongly_connected,
    v7ce2_ret_no_tour⟩

/-- Negative Control 7: A Lemma-2 memorizer paying `L > 0` description bits with zero
    held-out predictive gain (`dlM = dlB + L`) achieves strictly negative Turings (`-L < 0`),
    instantiated at the audited `Cal_9` memorizer `-76,000,000 ub < 0`. -/
theorem neg_ctrl_memorizer_nonpositive (dlB L : Int) (hL : 0 < L) :
    turingGain dlB (dlB + L) = -L ∧ turingGain dlB (dlB + L) < 0 ∧
    turingGain dlB (dlB + 76000000) = -76000000 ∧
    turingGain dlB (dlB + 76000000) < 0 := by
  unfold turingGain
  omega

-- ============================================================================
-- Section 7: Standard Core Axiom Verification Prints
-- ============================================================================

#print axioms tour_is_cycle_cover
#print axioms tour_is_strongly_connected
#print axioms tour_survives_dm_support
#print axioms tour_is_odd_cover
#print axioms tour_survives_one_hub
#print axioms tour_survives_cross_hub_ret
#print axioms tour_forbids_hall_obstruction
#print axioms tour_survives_v8a_v8b_v8c
#print axioms v6ce1_hall_witness1
#print axioms v6ce1_hall_witness2
#print axioms v6ce1_repair_has_tour
#print axioms v7ce1_ret_strongly_connected
#print axioms v7ce1_ret_has_cover2_odd
#print axioms v7ce1_dm_closed_subset
#print axioms v7ce1_dm_not_strongly_connected
#print axioms v7ce1_repair_has_tour
#print axioms v7ce2_ret_strongly_connected
#print axioms v7ce2_ret_unique_cover_even
#print axioms v7ce2_dm_closed_subset
#print axioms v7ce2_dm_not_strongly_connected
#print axioms v7ce2_repair_has_tour
#print axioms turing_diff_baseline_invariant
#print axioms turing_v8_marginal_identities
#print axioms turing_v8c_mixed500_turnaround
#print axioms neg_ctrl_hall_on_tour
#print axioms neg_ctrl_dm_split_on_tour
#print axioms neg_ctrl_even_parity_on_tour
#print axioms neg_ctrl_unsound_budget_drop
#print axioms neg_ctrl_v8a_misses_v7ce1
#print axioms neg_ctrl_v8a_misses_v7ce2
#print axioms neg_ctrl_memorizer_nonpositive

end DirectedTourTuringLadder
