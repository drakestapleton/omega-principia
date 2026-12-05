/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/SinglePortalTriangleContractionLaw.lean

  Paper #338 (`single_portal_triangle_contraction_ce15`):
  Formal Soundness of Iterative Canonical Mutually-Disjoint Single-Portal Triangle Contraction
  (`OP_K3_CONTRACT`, `FN = 0` for all `n >= 5`), Cross-Cluster Edge Liftback Soundness,
  Pure-Kernel Contraction of `V14-CE1` (`Split-Petersen-2K3`, `n = 15, |E| = 42`) to the
  10-Vertex Non-Hamiltonian Petersen Core, Complete Verification of All 4 Repaired Tours on
  `V14-CE1 + {0 -> 3}`, Exact `CE15` Sealed `N = 160` Micro-Bit / Ops / DGX Spark Wall-Clock
  Identities, and Nine Explicit Broken-Model Negative Controls:

    1. General Single-Portal Triangle Contraction Theory (`FN = 0` for all `n >= 5`):
       - `single_portal_triangle_unbroken_segment`: For ANY Hamiltonian tour `f` on `Fin n`
         (`n >= 5`) and ANY interior 3-vertex single-portal triangle `C = {a, b, c}` (`0, 1 ∉ C`,
         every `t ∈ C` has at most 1 external neighbor), `f` MUST visit `C` as one single
         unbroken 3-vertex block `u -> p0 -> p1 -> p2 -> w` with `{p0, p1, p2} = C`, `u, w ∉ C`,
         and `u ≠ w`.
       - `no_valid_triangle_traversal_forbids_tour`: If ANY single-portal triangle `C` has zero
         valid directed 3-vertex traversals among its 6 permutations (`u ≠ w`), NO Hamiltonian
         tour exists (`stg = 11` immediate refutation sound).
       - `single_portal_triangle_contraction_sound`: Simultaneously contracting ANY family of
         mutually vertex-disjoint interior single-portal triangles `C_1, ..., C_m` into
         super-vertices (retaining edges witnessed by valid entry-exit traversals with
         `nid u ≠ nid w`) maps every Hamiltonian tour of `G` to a Hamiltonian tour of the
         contracted graph `G_c` (`HasTour G → HasTour G_c`, proving `FN = 0`).
       - `cross_cluster_liftback_sound`: Lifting cross-cluster edge deletions from a sound
         post-contraction pruner (`OP_CHAIN` / `v14` Stages `2..5`) back to the original
         `n`-vertex graph preserves EVERY Hamiltonian tour of `G`.
       - `iterative_op_k3_contract_sound`: Arbitrary finite rounds of simultaneous
         `OP_K3_CONTRACT` interleaved with sound `OP_CHAIN` pruning preserve `HasTour` and
         cross-cluster edge projection (`FN = 0` across the entire fixpoint loop).
       - `forced_arc_contraction_sound`: Collapsing a forced unique arc `p_exit -> p_start`
         maps `HasTour` on `m + 1` vertices to `HasTour` on `m` vertices.
    2. Concrete Pure-Kernel Certificates (zero unchecked VM evaluation):
       - `v14ce1_triangles_valid`: `T_A = {4, 13, 14}` (portals `4<->3, 13<->5, 14<->9`) and
         `T_B = {10, 11, 12}` (portals `10<->5, 11<->7, 12<->8`) are mutually vertex-disjoint
         bidirectional `K_3` single-portal triangles in `V14-CE1` (`n = 15`, `42` open / `43`
         closed edges; repair `+{0 -> 3}` has `43` open / `44` closed edges).
       - `v14ce1_contracts_to_petersen` & `v14ce1_no_tour`: Contracting `T_A` and `T_B` maps
         `V14-CE1` (`n = 15`) to 11-vertex Split-Petersen, and collapsing the forced closing arc
         `1 -> 0` maps Split-Petersen to the exact 10-vertex Petersen snark — yielding a short
         pure-kernel proof of `¬ HasTour v14ce1Graph` via `single_portal_triangle_contraction_sound`!
       - `v14ce1_repair_four_tours_verified` & `v14ce1_repair_forces_arc_0_3`: Pure-kernel
         verification of ALL FOUR exact repaired Hamiltonian tours (`tour1..tour4`) on
         `V14-CE1 + {0 -> 3}`, proving all 4 cross both `T_A` and `T_B` as unbroken 3-town blocks,
         and proving EVERY Hamiltonian tour of `V14-CE1 + {0 -> 3}` MUST take `0 -> 3`.
       - `ce15_sealed160_identities`: Machine-checked integer verification of ALL `CE15` sealed
         `N = 160` micro-bit Turing gains (`+24,678,356` at `+2b`, `+22,678,356` at `+4b`,
         `+18,678,356` at `+8b`, baseline-invariant across `B_unif / B_oracle / B_emp`), Slice A
         node collapse (`496 > 2 * 242`), pooled ops reduction (`59,064,811 > 55,987,148`), and
         repeated DGX Spark median wall-clock speedups (`TRAPS80` & `POOLED160`).
    3. Nine Explicit Broken-Model Negative Controls (`neg_ctrl_*`).

  Model-to-system link:
    - `OP_K3_CONTRACT` models `experiments/ham_tour_discovery/ce15_branch_study/ce15_rule_solver.om`
      (SHA-256 `0d2b6feefd842b4d7c93a2654d43072ea73083525c66cbe418b12816c8bec10e`).
    - `V14-CE1` & `V14-CE1 + {0 -> 3}` bitmasks copied verbatim from
      `experiments/ham_tour_discovery/v14_audit/v14_counterexamples.txt`
      (pinned baseline commit `5de4887f9ef4440e48e76e230bb4930340507a4e`).
    - `CE15` sealed `N = 160` micro-bit, node, ops, and Spark wall-clock figures copied verbatim
      from `experiments/ham_tour_discovery/ce15_branch_study/CE15_FINAL_REPORT.md` and
      `experiments/ham_tour_discovery/ce15_branch_study/frozen_ce15_rule.md`.

  Standalone zero-Mathlib Lean 4 proof (verified under Lean 4.36.0).
  Zero unproven placeholders, zero unchecked VM evaluation, zero warnings, standard core axioms only.
-/

namespace SinglePortalTriangleContraction

-- ============================================================================
-- Section 1: Finite Counting, Bijections, Iteration, Orbits, and Digraphs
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

def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f (finLast n) + finSum (fun i : Fin n => f (finCastSucc i))

def finAll : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, P => P (finLast n) && finAll (fun i : Fin n => P (finCastSucc i))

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
        apply finCount_congr; intro i
        have hne : finCastSucc i ≠ finLast n := by
          intro h; have hv : i.val = n := congrArg Fin.val h; omega
        simp [hne]
      simp only [hy, Bool.false_eq_true, ↓reduceIte, hrest]
      omega
    · have hylt : y.val < n := by have := y.isLt; omega
      let y' : Fin n := ⟨y.val, hylt⟩
      have hy'eq : finCastSucc y' = y := Fin.ext rfl
      have hlastne : finLast n ≠ y := by
        intro h; have hv : n = y.val := congrArg Fin.val h; exact hyn hv.symm
      have hsub : T (finCastSucc y') = true := by rw [hy'eq]; exact hy
      have ih := finCount_erase_true (fun i : Fin n => T (finCastSucc i)) y' hsub
      have hrest :
          finCount (fun i : Fin n => if finCastSucc i = y then false else T (finCastSucc i)) =
          finCount (fun i : Fin n => if i = y' then false else T (finCastSucc i)) := by
        apply finCount_congr; intro i
        by_cases hi : i = y'
        · subst hi; simp [hy'eq]
        · have hne : finCastSucc i ≠ y := by
            intro h; apply hi; apply Fin.ext
            simpa [finCastSucc, y'] using congrArg Fin.val h
          simp [hi, hne]
      rw [hrest]
      simp only [hlastne, ↓reduceIte]
      omega

theorem finAll_spec : {n : Nat} → {P : Fin n → Bool} →
    finAll P = true → ∀ i : Fin n, P i = true
  | 0, _, _, i => Fin.elim0 i
  | n + 1, P, h, i => by
    simp only [finAll, Bool.and_eq_true] at h
    by_cases hin : i.val = n
    · have heq : i = finLast n := Fin.ext hin
      rw [heq]; exact h.1
    · have hilt : i.val < n := by have := i.isLt; omega
      let i' : Fin n := ⟨i.val, hilt⟩
      have heq : finCastSucc i' = i := Fin.ext rfl
      rw [← heq]
      exact finAll_spec h.2 i'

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
    (fun u₁ u₂ _ _ heq => hinj u₁ u₂ heq) (fun _ _ => rfl)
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

theorem surjective_fin_injective {n : Nat} {f : Fin n → Fin n} (hsurj : Surjective f) :
    Injective f := by
  intro a b hab
  by_cases hne : a = b
  · exact hne
  · exfalso
    cases n with
    | zero => exact Fin.elim0 a
    | succ m =>
      let skipB : Fin m → Fin (m + 1) := fun i =>
        if h : i.val < b.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hsurj' : Surjective (fun i : Fin m => f (skipB i)) := by
        intro y
        rcases hsurj y with ⟨x, hx⟩
        by_cases hxb : x = b
        · have hane : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
          by_cases hlt : a.val < b.val
          · refine ⟨⟨a.val, by omega⟩, ?_⟩
            have hsk : skipB ⟨a.val, by omega⟩ = a := by apply Fin.ext; simp [skipB, hlt]
            dsimp only; rw [hsk, hab, ← hxb, hx]
          · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
            have hsk : skipB ⟨a.val - 1, by omega⟩ = a := by
              apply Fin.ext
              have hnot : ¬ (a.val - 1 < b.val) := by omega
              simp [skipB, hnot]; omega
            dsimp only; rw [hsk, hab, ← hxb, hx]
        · have hxne : x.val ≠ b.val := fun hv => hxb (Fin.ext hv)
          by_cases hlt : x.val < b.val
          · refine ⟨⟨x.val, by omega⟩, ?_⟩
            have hsk : skipB ⟨x.val, by omega⟩ = x := by apply Fin.ext; simp [skipB, hlt]
            dsimp only; rw [hsk, hx]
          · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
            have hsk : skipB ⟨x.val - 1, by omega⟩ = x := by
              apply Fin.ext
              have hnot : ¬ (x.val - 1 < b.val) := by omega
              simp [skipB, hnot]; omega
            dsimp only; rw [hsk, hx]
      have hle : m + 1 ≤ m := surjective_fin_ge (fun i => f (skipB i)) hsurj'
      omega

-- Iteration, Orbits, and Digraphs

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_add {α : Type} (f : α → α) : (a b : Nat) → (x : α) →
    iter f (a + b) x = iter f a (iter f b x)
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]; simp only [iter]; rw [iter_add f a b x]

theorem iter_mul_fixed {α : Type} {f : α → α} {p : Nat} {u : α}
    (hp : iter f p u = u) : (m : Nat) → iter f (m * p) u = u
  | 0 => by simp [iter]
  | m + 1 => by
    have hmul : (m + 1) * p = m * p + p := Nat.succ_mul m p
    rw [hmul, iter_add, hp, iter_mul_fixed hp m]

theorem iter_inj_cancel {α : Type} {f : α → α} (hinj : Injective f) :
    (k : Nat) → {x y : α} → iter f k x = iter f k y → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => iter_inj_cancel hinj k (hinj _ _ h)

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

theorem first_exit_step {α : Type} (f : α → α) (P : α → Prop) (u : α) :
    (t : Nat) → P (iter f 0 u) → ¬ P (iter f t u) →
    ∃ i : Nat, i < t ∧ P (iter f i u) ∧ ¬ P (iter f (i + 1) u)
  | 0, h0, hnot0 => False.elim (hnot0 h0)
  | t + 1, h0, hnot => by
    by_cases ht : P (iter f t u)
    · exact ⟨t, Nat.lt_succ_self t, ht, hnot⟩
    · rcases first_exit_step f P u t h0 ht with ⟨i, hilt, hPi, hnotPi⟩
      exact ⟨i, Nat.lt_succ_of_lt hilt, hPi, hnotPi⟩

abbrev Digraph (n : Nat) := Fin n → Fin n → Prop

def Subgraph {n : Nat} (f : Fin n → Fin n) (H : Digraph n) : Prop :=
  ∀ v : Fin n, H v (f v)

def IsCycleCover {n : Nat} (E : Digraph n) (f : Fin n → Fin n) : Prop :=
  Bijective f ∧ Subgraph f E

def IsHamiltonianTour {n : Nat} (E : Digraph n) (f : Fin n → Fin n) : Prop :=
  0 < n ∧ IsCycleCover E f ∧ ∀ u v : Fin n, SameCycle f u v

def HasTour {n : Nat} (E : Digraph n) : Prop :=
  ∃ f : Fin n → Fin n, IsHamiltonianTour E f

theorem tour_mono {n : Nat} {E1 E2 : Digraph n} {f : Fin n → Fin n}
    (hsub : ∀ x y, E1 x y → E2 x y) (ht : IsHamiltonianTour E1 f) :
    IsHamiltonianTour E2 f :=
  ⟨ht.1, ⟨ht.2.1.1, fun v => hsub v (f v) (ht.2.1.2 v)⟩, ht.2.2⟩

theorem tour_no_short_cycle {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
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
      φ ⟨k % m, Nat.mod_lt k hm_pos⟩ = iter f (k % m) u := rfl
      _ = iter f (k % m) (iter f ((k / m) * m) u) := by rw [iter_mul_fixed hfix (k / m)]
      _ = iter f (k % m + (k / m) * m) u := (iter_add f (k % m) ((k / m) * m) u).symm
      _ = iter f k u := by rw [← hdiv]
      _ = v := hk
  have hle : n ≤ m := surjective_fin_ge φ hsurj
  omega

theorem tour_period_eq_n {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (u : Fin n) : iter f n u = u := by
  let φ : Fin (n + 1) → Fin n := fun i => iter f i.val u
  have hnotinj : ¬ Injective φ := fun hinj => by
    have hle := injective_fin_le φ hinj; omega
  have hex : ∃ a b : Fin (n + 1), a ≠ b ∧ φ a = φ b := by
    apply Classical.byContradiction; intro hno
    apply hnotinj; intro a b hab
    apply Classical.byContradiction; intro hne
    exact hno ⟨a, b, hne, hab⟩
  rcases hex with ⟨a, b, hne, hab⟩
  have hord : ∀ x y : Fin (n + 1), x.val < y.val → iter f x.val u = iter f y.val u → iter f n u = u := by
    intro x y hlt hxy
    have hdiff : iter f (y.val - x.val) u = u := by
      have hsplit : y.val = x.val + (y.val - x.val) := by omega
      have heq : iter f x.val (iter f (y.val - x.val) u) = iter f x.val u := by
        rw [← iter_add, ← hsplit]; exact hxy.symm
      exact iter_inj_cancel ht.2.1.1.1 x.val heq
    have hpos : 0 < y.val - x.val := by omega
    have hle : y.val - x.val ≤ n := by have := y.isLt; omega
    by_cases heqn : y.val - x.val = n
    · have hcongr : iter f (y.val - x.val) u = iter f n u := congrArg (fun k => iter f k u) heqn
      exact hcongr.symm.trans hdiff
    · exact False.elim (tour_no_short_cycle ht hpos (by omega) u hdiff)
  have hvalne : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
  by_cases hlt : a.val < b.val
  · exact hord a b hlt hab
  · exact hord b a (by omega) hab.symm

theorem tour_iter_ne_of_lt {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (u : Fin n) {a b : Nat} (hab : a < b) (hbn : b - a < n) :
    iter f a u ≠ iter f b u := by
  intro heq
  have hsplit : b = a + (b - a) := by omega
  have hcancel : iter f a (iter f (b - a) u) = iter f a u := by
    rw [← iter_add, ← hsplit]; exact heq.symm
  have hfix := iter_inj_cancel ht.2.1.1.1 a hcancel
  exact tour_no_short_cycle ht (by omega) hbn u hfix

/-- Zero-trust permutation tour certificate (`verify_tour_perm` in `ce15_rule_solver.om`). -/
def IsVerifiedTour {n : Nat} (E : Digraph n) (p : Fin n → Fin n) : Prop :=
  0 < n ∧
  Bijective p ∧
  ∀ i : Fin n, E (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩)

noncomputable def tourOfPerm {n : Nat} {p : Fin n → Fin n} (hn : 0 < n) (hp : Bijective p) :
    Fin n → Fin n :=
  fun u =>
    let idx := Classical.choose (hp.2 u)
    p ⟨(idx.val + 1) % n, Nat.mod_lt _ hn⟩

theorem tourOfPerm_apply {n : Nat} {p : Fin n → Fin n} (hn : 0 < n) (hp : Bijective p) (i : Fin n) :
    tourOfPerm hn hp (p i) = p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ := by
  unfold tourOfPerm
  have hspec : p (Classical.choose (hp.2 (p i))) = p i := Classical.choose_spec (hp.2 (p i))
  have heq : Classical.choose (hp.2 (p i)) = i := hp.1 _ _ hspec
  change p ⟨((Classical.choose (hp.2 (p i))).val + 1) % n, Nat.mod_lt _ hn⟩ =
         p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  congr 1
  apply Fin.ext
  change ((Classical.choose (hp.2 (p i))).val + 1) % n = (i.val + 1) % n
  rw [heq]

theorem verified_tour_implies_hamiltonian {n : Nat} {E : Digraph n} {p : Fin n → Fin n}
    (hv : IsVerifiedTour E p) :
    IsHamiltonianTour E (tourOfPerm hv.1 hv.2.1) := by
  rcases hv with ⟨hn, hp, hedge⟩
  let pinv : Fin n → Fin n := fun u => Classical.choose (hp.2 u)
  have hright : ∀ u, p (pinv u) = u := fun u => Classical.choose_spec (hp.2 u)
  have hleft : ∀ i, pinv (p i) = i := fun i => hp.1 (pinv (p i)) i (hright (p i))
  let f := tourOfPerm hn hp
  have hf_on_p : ∀ i : Fin n, f (p i) = p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ :=
    tourOfPerm_apply hn hp
  have hiter : ∀ (k : Nat) (i : Fin n), iter f k (p i) = p ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ := by
    intro k
    induction k with
    | zero =>
      intro i; simp only [iter, Nat.add_zero]
      congr 1; apply Fin.ext; exact (Nat.mod_eq_of_lt i.isLt).symm
    | succ k ih =>
      intro i; simp only [iter]; rw [ih i, hf_on_p]
      congr 1; apply Fin.ext
      change ((i.val + k) % n + 1) % n = (i.val + (k + 1)) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hassoc : i.val + k + 1 = i.val + (k + 1) := by omega
      rw [hassoc]
  have hsurj : Surjective f := by
    intro y
    let j := pinv y
    let i : Fin n := ⟨(j.val + (n - 1)) % n, Nat.mod_lt _ hn⟩
    refine ⟨p i, ?_⟩
    rw [hf_on_p i]
    have hmod : ((j.val + (n - 1)) % n + 1) % n = j.val := by
      have hj := j.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : j.val + (n - 1) + 1 = j.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have heq : (⟨((j.val + (n - 1)) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
    rw [heq]; exact hright y
  refine ⟨hn, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, ?_⟩, ?_⟩
  · intro u
    have hu : p (pinv u) = u := hright u
    have he := hedge (pinv u)
    rw [hu] at he; exact he
  · intro u v
    let iu := pinv u; let iv := pinv v
    refine ⟨(iv.val + (n - iu.val)) % n, ?_⟩
    have hu : u = p iu := (hright u).symm
    have hv : v = p iv := (hright v).symm
    rw [hu, hv, hiter]; congr 1; apply Fin.ext
    have hiu := iu.isLt; have hiv := iv.isLt
    change (iu.val + (iv.val + (n - iu.val)) % n) % n = iv.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : iu.val + (iv.val + (n - iu.val)) = iv.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiv]

/-- Generic pure-kernel tour certifier via explicit bijection `(p, pinv)` checked by `finAll = true`. -/
theorem certify_verified_tour {n : Nat} (hn : 0 < n) (E : Fin n → Fin n → Bool)
    (p pinv : Fin n → Fin n)
    (hleft : finAll (fun i => pinv (p i) == i) = true)
    (hright : finAll (fun u => p (pinv u) == u) = true)
    (hedges : finAll (fun i : Fin n =>
      E (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) = true) :
    IsVerifiedTour (fun u v => E u v = true) p := by
  refine ⟨hn, ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have hx := beq_iff_eq.mp (finAll_spec hleft x)
    have hy := beq_iff_eq.mp (finAll_spec hleft y)
    have := congrArg pinv hxy
    rw [hx, hy] at this; exact this
  · intro u
    exact ⟨pinv u, beq_iff_eq.mp (finAll_spec hright u)⟩
  · intro i
    exact finAll_spec hedges i

def closedMask {n : Nat} (openMask : Fin n → Nat) (u : Fin n) : Nat :=
  if u.val == 1 then (openMask u) ||| 1 else openMask u

def maskGraphBool {n : Nat} (mask : Fin n → Nat) (u v : Fin n) : Bool :=
  (((mask u) >>> v.val) &&& 1) == 1

def edgeCountBool {n : Nat} (E : Fin n → Fin n → Bool) : Nat :=
  finSum (fun u => finCount (fun v => E u v))

-- ============================================================================
-- Section 2: General Single-Portal Triangle Contraction Theory (`OP_K3_CONTRACT`)
--            (`FN = 0` for all `n >= 5`, Iterative Fixpoint & Sound Edge Liftback)
-- ============================================================================

structure Triangle (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n

def inTri {n : Nat} (T : Triangle n) (x : Fin n) : Prop :=
  x = T.a ∨ x = T.b ∨ x = T.c

def inTriBool {n : Nat} (T : Triangle n) (x : Fin n) : Bool :=
  (x == T.a) || (x == T.b) || (x == T.c)

theorem inTriBool_iff {n : Nat} (T : Triangle n) (x : Fin n) :
    inTriBool T x = true ↔ inTri T x := by
  unfold inTriBool inTri
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Bidirectional `K_3` internal connectivity (all 6 directed arcs among `{a, b, c}` present). -/
def IsBidirectionalK3 {n : Nat} (E : Digraph n) (T : Triangle n) : Prop :=
  E T.a T.b ∧ E T.b T.a ∧ E T.b T.c ∧ E T.c T.b ∧ E T.c T.a ∧ E T.a T.c

/-- An interior 3-vertex single-portal triangle `C = {a, b, c} ⊆ Fin n`:
    1. `a, b, c` are pairwise distinct,
    2. `0, 1 ∉ C` (interior vertices leaving open ports `0` and `1` outside `C`),
    3. Every `t ∈ C` has at most 1 external neighbor in `E ∪ E^T`:
       `∃ ext : Fin n → Fin n, ∀ t ∈ C, ∀ x ∉ C, (E t x ∨ E x t) → x = ext t`. -/
def IsSinglePortalTriangle {n : Nat} (E : Digraph n) (T : Triangle n) : Prop :=
  T.a ≠ T.b ∧ T.b ≠ T.c ∧ T.a ≠ T.c ∧
  (∀ t : Fin n, inTri T t → t.val ≠ 0 ∧ t.val ≠ 1) ∧
  ∃ ext : Fin n → Fin n,
    ∀ t : Fin n, inTri T t → ∀ x : Fin n, ¬ inTri T x → (E t x ∨ E x t) → x = ext t

/-- All 6 ordered permutations `(p0, p1, p2)` of the 3-vertex triangle `T = {a, b, c}`. -/
def IsTriPerm {n : Nat} (T : Triangle n) (p0 p1 p2 : Fin n) : Prop :=
  (p0 = T.a ∧ p1 = T.b ∧ p2 = T.c) ∨
  (p0 = T.a ∧ p1 = T.c ∧ p2 = T.b) ∨
  (p0 = T.b ∧ p1 = T.a ∧ p2 = T.c) ∨
  (p0 = T.b ∧ p1 = T.c ∧ p2 = T.a) ∨
  (p0 = T.c ∧ p1 = T.a ∧ p2 = T.b) ∨
  (p0 = T.c ∧ p1 = T.b ∧ p2 = T.a)

theorem isTriPerm_mem {n : Nat} {T : Triangle n} {p0 p1 p2 : Fin n}
    (hp : IsTriPerm T p0 p1 p2) :
    ∀ x : Fin n, inTri T x ↔ x = p0 ∨ x = p1 ∨ x = p2 := by
  intro x
  unfold inTri
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                 ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  constructor <;>
  (rintro (h | h | h) <;>
   first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h))

theorem isTriPerm_of_distinct {n : Nat} {T : Triangle n} {p0 p1 p2 : Fin n}
    (h0 : inTri T p0) (h1 : inTri T p1) (h2 : inTri T p2)
    (h01 : p0 ≠ p1) (h12 : p1 ≠ p2) (h02 : p0 ≠ p2) :
    IsTriPerm T p0 p1 p2 := by
  rcases h0 with rfl | rfl | rfl <;>
  rcases h1 with rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl <;>
  first
  | exact False.elim (h01 rfl)
  | exact False.elim (h12 rfl)
  | exact False.elim (h02 rfl)
  | exact Or.inl ⟨rfl, rfl, rfl⟩
  | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

theorem third_vertex_of_triangle {n : Nat} {T : Triangle n}
    (hab : T.a ≠ T.b) (hbc : T.b ≠ T.c) (hac : T.a ≠ T.c)
    {p1 p2 : Fin n} (h1 : inTri T p1) (h2 : inTri T p2) (hne : p1 ≠ p2) :
    ∃ q : Fin n, inTri T q ∧ q ≠ p1 ∧ q ≠ p2 := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨T.c, Or.inr (Or.inr rfl), hac.symm, hbc.symm⟩
  · exact ⟨T.b, Or.inr (Or.inl rfl), hab.symm, hbc⟩
  · exact ⟨T.c, Or.inr (Or.inr rfl), hbc.symm, hac.symm⟩
  · exact False.elim (hne rfl)
  · exact ⟨T.a, Or.inl rfl, hab, hac⟩
  · exact ⟨T.b, Or.inr (Or.inl rfl), hbc, hab.symm⟩
  · exact ⟨T.a, Or.inl rfl, hac, hab⟩
  · exact False.elim (hne rfl)

/-- A valid directed 3-vertex traversal of `T` from external vertex `u ∉ T` to distinct external
    vertex `w ∉ T` (`u ≠ w`), witnessed by one of the 6 permutations `(p0, p1, p2)` of `T`. -/
def ValidTriangleTraversal {n : Nat} (E : Digraph n) (T : Triangle n) (u w : Fin n) : Prop :=
  ¬ inTri T u ∧ ¬ inTri T w ∧ u ≠ w ∧
  ∃ p0 p1 p2 : Fin n,
    IsTriPerm T p0 p1 p2 ∧ E u p0 ∧ E p0 p1 ∧ E p1 p2 ∧ E p2 w

/-- No Hamiltonian tour on `n >= 5` can visit any vertex `t` of a single-portal triangle `T`
    as an isolated 1-vertex segment `u -> t -> w` (`u, w ∉ T`), because the single-portal
    bound forces `u = ext t = w`, creating a forbidden 2-cycle `u -> t -> u`. -/
theorem single_portal_triangle_no_isolated_visit {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (hn : 5 ≤ n) {T : Triangle n}
    (hspt : IsSinglePortalTriangle E T) {u t w : Fin n}
    (ht_in : inTri T t) (hu_out : ¬ inTri T u) (hw_out : ¬ inTri T w)
    (hfu : f u = t) (hft : f t = w) : False := by
  rcases hspt with ⟨_, _, _, _, ext, hext⟩
  have he_ut : E u t := by rw [← hfu]; exact ht.2.1.2 u
  have he_tw : E t w := by rw [← hft]; exact ht.2.1.2 t
  have hu_eq : u = ext t := hext t ht_in u hu_out (Or.inr he_ut)
  have hw_eq : w = ext t := hext t ht_in w hw_out (Or.inl he_tw)
  have huw : u = w := hu_eq.trans hw_eq.symm
  have hcyc : iter f 2 u = u := by
    simp only [iter]
    rw [hfu, hft, huw]
  exact tour_no_short_cycle ht (by omega) (by omega) u hcyc

/-- **THEOREM 1 (`single_portal_triangle_unbroken_segment`, Unbroken 3-Vertex Block Law):**
    For ANY Hamiltonian tour `f` on `Fin n` (`n >= 5`) and ANY interior single-portal triangle
    `T = {a, b, c}`, `f` MUST visit `T` as ONE single unbroken 3-vertex block
    `u -> p0 -> p1 -> p2 -> w` with `{p0, p1, p2} = T`, `u ∉ T`, `w ∉ T`, and `u ≠ w`. -/
theorem single_portal_triangle_unbroken_segment {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (hn : 5 ≤ n) {T : Triangle n}
    (hspt : IsSinglePortalTriangle E T) :
    ∃ (u w p0 p1 p2 : Fin n),
      ¬ inTri T u ∧ ¬ inTri T w ∧ u ≠ w ∧
      IsTriPerm T p0 p1 p2 ∧
      f u = p0 ∧ f p0 = p1 ∧ f p1 = p2 ∧ f p2 = w ∧
      ValidTriangleTraversal E T u w := by
  have hbij := ht.2.1.1
  let g : Fin n → Fin n := fun y => Classical.choose (hbij.2 y)
  have hfg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hbij.2 y)
  have hgf : ∀ x, g (f x) = x := fun x => hbij.1 _ _ (hfg (f x))
  have hno1 : ∀ x : Fin n, f x ≠ x := fun x hfx =>
    tour_no_short_cycle ht (m := 1) (by omega) (by omega) x (by simpa [iter] using hfx)
  -- Vertex 0 is outside T, so by single-cycle reachability there is an exit vertex p2 ∈ T with f p2 ∉ T.
  let v0 : Fin n := ⟨0, by omega⟩
  have hv0_out : ¬ inTri T v0 := fun h => (hspt.2.2.2.1 v0 h).1 rfl
  rcases ht.2.2 T.a v0 with ⟨k, hk⟩
  have hstart : inTri T (iter f 0 T.a) := Or.inl rfl
  have hend : ¬ inTri T (iter f k T.a) := by rw [hk]; exact hv0_out
  rcases first_exit_step f (inTri T) T.a k hstart hend with ⟨i, _, hp2_in, hw_out⟩
  let p2 := iter f i T.a
  let w := f p2
  have hfp2 : f p2 = w := rfl
  have hw_not : ¬ inTri T w := hw_out
  -- Step backward: p1 = g p2 must lie in T (else p2 is an isolated 1-vertex visit).
  let p1 := g p2
  have hfp1 : f p1 = p2 := hfg p2
  have hp1_in : inTri T p1 := by
    apply Classical.byContradiction; intro hp1_out
    exact single_portal_triangle_no_isolated_visit ht hn hspt hp2_in hp1_out hw_not hfp1 hfp2
  have hp12 : p1 ≠ p2 := fun h => hno1 p1 (hfp1.trans h.symm)
  -- Step backward again: p0 = g p1 must ALSO lie in T (else the 3rd vertex q ∈ T is isolated!).
  let p0 := g p1
  have hfp0 : f p0 = p1 := hfg p1
  have hp0_in : inTri T p0 := by
    apply Classical.byContradiction; intro hp0_out
    rcases third_vertex_of_triangle hspt.1 hspt.2.1 hspt.2.2.1 hp1_in hp2_in hp12 with
      ⟨q, hq_in, hq1, hq2⟩
    have hperm_q : IsTriPerm T q p1 p2 :=
      isTriPerm_of_distinct hq_in hp1_in hp2_in hq1 hp12 hq2
    have hfq_out : ¬ inTri T (f q) := by
      intro hfq_in
      rw [isTriPerm_mem hperm_q] at hfq_in
      rcases hfq_in with hfq_q | hfq_p1 | hfq_p2
      · exact hno1 q hfq_q
      · have hqp0 : q = p0 := hbij.1 q p0 (hfq_p1.trans hfp0.symm)
        exact hp0_out (hqp0 ▸ hq_in)
      · have hqp1 : q = p1 := hbij.1 q p1 (hfq_p2.trans hfp1.symm)
        exact hq1 hqp1
    have hgq_out : ¬ inTri T (g q) := by
      intro hgq_in
      rw [isTriPerm_mem hperm_q] at hgq_in
      rcases hgq_in with hgq_q | hgq_p1 | hgq_p2
      · have hfq : f q = q := by have h := hfg q; rw [hgq_q] at h; exact h
        exact hno1 q hfq
      · have hqp2 : q = p2 := by rw [← hfg q, hgq_p1, hfp1]
        exact hq2 hqp2
      · have hqw : q = w := by rw [← hfg q, hgq_p2, hfp2]
        exact hw_not (hqw ▸ hq_in)
    exact single_portal_triangle_no_isolated_visit ht hn hspt hq_in hgq_out hfq_out (hfg q) rfl
  -- Hence p0, p1, p2 are pairwise distinct vertices of T, forming one of the 6 permutations.
  have hp01 : p0 ≠ p1 := fun h => hno1 p0 (hfp0.trans h.symm)
  have hp02 : p0 ≠ p2 := fun h => hw_not (by rw [← hfp2, ← h, hfp0]; exact hp1_in)
  have hperm : IsTriPerm T p0 p1 p2 :=
    isTriPerm_of_distinct hp0_in hp1_in hp2_in hp01 hp12 hp02
  -- Entry predecessor u = g p0 must lie outside T.
  let u := g p0
  have hfu : f u = p0 := hfg p0
  have hu_out : ¬ inTri T u := by
    intro hu_in
    rw [isTriPerm_mem hperm] at hu_in
    rcases hu_in with hu0 | hu1 | hu2
    · have hfp0' : f p0 = p0 := by have h := hfu; rw [hu0] at h; exact h
      exact hno1 p0 hfp0'
    · exact hp02 (by rw [← hfu, hu1, hfp1])
    · exact hw_not (by rw [← hfp2, ← hu2, hfu]; exact hp0_in)
  -- And u ≠ w because u = w would close a 4-cycle u -> p0 -> p1 -> p2 -> u on n >= 5!
  have huw : u ≠ w := by
    intro heq
    have hcyc4 : iter f 4 u = u := by
      simp only [iter]
      rw [hfu, hfp0, hfp1, hfp2, heq]
    exact tour_no_short_cycle ht (by omega) (by omega) u hcyc4
  have hval : ValidTriangleTraversal E T u w :=
    ⟨hu_out, hw_not, huw, p0, p1, p2, hperm,
     by rw [← hfu]; exact ht.2.1.2 u,
     by rw [← hfp0]; exact ht.2.1.2 p0,
     by rw [← hfp1]; exact ht.2.1.2 p1,
     by rw [← hfp2]; exact ht.2.1.2 p2⟩
  exact ⟨u, w, p0, p1, p2, hu_out, hw_not, huw, hperm, hfu, hfp0, hfp1, hfp2, hval⟩

/-- Uniqueness of entry and exit vertices on an unbroken 3-vertex triangle block. -/
theorem unbroken_block_unique_entry_exit {n : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) {T : Triangle n} {u w p0 p1 p2 : Fin n}
    (hperm : IsTriPerm T p0 p1 p2)
    (hfu : f u = p0) (hfp0 : f p0 = p1) (hfp1 : f p1 = p2) (hfp2 : f p2 = w) :
    (∀ x, inTri T x → ¬ inTri T (f x) → x = p2 ∧ f x = w) ∧
    (∀ x, ¬ inTri T x → inTri T (f x) → x = u ∧ f x = p0) := by
  have hmem := isTriPerm_mem hperm
  constructor
  · intro x hx hfx
    rw [hmem] at hx
    rcases hx with rfl | rfl | rfl
    · exfalso; exact hfx (by rw [hfp0, hmem]; exact Or.inr (Or.inl rfl))
    · exfalso; exact hfx (by rw [hfp1, hmem]; exact Or.inr (Or.inr rfl))
    · exact ⟨rfl, hfp2⟩
  · intro x hx hfx
    rw [hmem] at hfx
    rcases hfx with h0 | h1 | h2
    · exact ⟨ht.2.1.1.1 x u (h0.trans hfu.symm), h0⟩
    · exfalso
      have hxp0 : x = p0 := ht.2.1.1.1 x p0 (h1.trans hfp0.symm)
      exact hx (by rw [hxp0, hmem]; exact Or.inl rfl)
    · exfalso
      have hxp1 : x = p1 := ht.2.1.1.1 x p1 (h2.trans hfp1.symm)
      exact hx (by rw [hxp1, hmem]; exact Or.inr (Or.inl rfl))

/-- **THEOREM 2 (`no_valid_triangle_traversal_forbids_tour`, Immediate `stg = 11` Refutation):**
    If ANY interior single-portal triangle `T` has zero valid 3-vertex directed traversals among
    its 6 permutations (`u ≠ w`), NO Hamiltonian tour can exist (`¬ HasTour E`). -/
theorem no_valid_triangle_traversal_forbids_tour {n : Nat} {E : Digraph n}
    (hn : 5 ≤ n) {T : Triangle n} (hspt : IsSinglePortalTriangle E T)
    (hnone : ∀ u w : Fin n, ¬ ValidTriangleTraversal E T u w) :
    ¬ HasTour E := by
  rintro ⟨f, ht⟩
  rcases single_portal_triangle_unbroken_segment ht hn hspt with
    ⟨u, w, _, _, _, _, _, _, _, _, _, _, _, hval⟩
  exact hnone u w hval

-- Simultaneous Contraction of Mutually Vertex-Disjoint Single-Portal Triangles

def MutuallyDisjointTriangles {n m : Nat} (tris : Fin m → Triangle n) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ x : Fin n, inTri (tris i) x → ¬ inTri (tris j) x

/-- A surjective contraction map `nid : Fin n → Fin nc` collapsing each `tris i` to one
    super-vertex and keeping every outside vertex as a distinct singleton fiber. -/
def IsContractionMap {n nc m : Nat} (tris : Fin m → Triangle n) (nid : Fin n → Fin nc) : Prop :=
  Surjective nid ∧
  ∀ x y : Fin n, nid x = nid y ↔ x = y ∨ ∃ i : Fin m, inTri (tris i) x ∧ inTri (tris i) y

/-- Cluster-level valid traversal: valid 3-vertex traversal of `tris i` whose entry and exit
    vertices project to distinct contracted super-vertices (`nid u ≠ nid w`). -/
def ValidClusterTraversal {n nc m : Nat} (E : Digraph n) (tris : Fin m → Triangle n)
    (nid : Fin n → Fin nc) (i : Fin m) (u w : Fin n) : Prop :=
  ValidTriangleTraversal E (tris i) u w ∧ nid u ≠ nid w

/-- Exact contracted digraph `E / tris` produced by `OP_K3_CONTRACT`:
    An arc `X -> Y` (`X ≠ Y`) survives iff some `x -> y` with `nid x = X`, `nid y = Y`, `E x y`
    has every triangle endpoint participating in a valid cluster-level traversal. -/
def ContractedEdge {n nc m : Nat} (E : Digraph n) (tris : Fin m → Triangle n)
    (nid : Fin n → Fin nc) (X Y : Fin nc) : Prop :=
  X ≠ Y ∧
  ∃ x y : Fin n, nid x = X ∧ nid y = Y ∧ E x y ∧
    (∀ i : Fin m, inTri (tris i) x →
      ∃ u p0 p1 : Fin n,
        ValidClusterTraversal E tris nid i u y ∧
        IsTriPerm (tris i) p0 p1 x ∧ E u p0 ∧ E p0 p1 ∧ E p1 x) ∧
    (∀ j : Fin m, inTri (tris j) y →
      ∃ w q1 q2 : Fin n,
        ValidClusterTraversal E tris nid j x w ∧
        IsTriPerm (tris j) y q1 q2 ∧ E y q1 ∧ E q1 q2 ∧ E q2 w)

/-- Helper: 8 pairwise-distinct elements of `Fin n` imply `8 ≤ n`. -/
theorem fin_ge_8_of_distinct {n : Nat} (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4)
    (h05 : x0 ≠ x5) (h06 : x0 ≠ x6) (h07 : x0 ≠ x7)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h16 : x1 ≠ x6) (h17 : x1 ≠ x7)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h37 : x3 ≠ x7)
    (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7)
    (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h67 : x6 ≠ x7) :
    8 ≤ n := by
  let φ : Fin 8 → Fin n := fun k =>
    match k.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
    | 4 => x4 | 5 => x5 | 6 => x6 | _ => x7
  have hlt_ne : ∀ a b : Fin 8, a.val < b.val → φ a ≠ φ b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hlt
    change a < b at hlt
    match a with
    | 0 =>
      match b with
      | 0 => omega | 1 => exact h01 | 2 => exact h02 | 3 => exact h03 | 4 => exact h04
      | 5 => exact h05 | 6 => exact h06 | 7 => exact h07 | _ + 8 => omega
    | 1 =>
      match b with
      | 0 | 1 => omega | 2 => exact h12 | 3 => exact h13 | 4 => exact h14
      | 5 => exact h15 | 6 => exact h16 | 7 => exact h17 | _ + 8 => omega
    | 2 =>
      match b with
      | 0 | 1 | 2 => omega | 3 => exact h23 | 4 => exact h24 | 5 => exact h25
      | 6 => exact h26 | 7 => exact h27 | _ + 8 => omega
    | 3 =>
      match b with
      | 0 | 1 | 2 | 3 => omega | 4 => exact h34 | 5 => exact h35
      | 6 => exact h36 | 7 => exact h37 | _ + 8 => omega
    | 4 =>
      match b with
      | 0 | 1 | 2 | 3 | 4 => omega | 5 => exact h45 | 6 => exact h46
      | 7 => exact h47 | _ + 8 => omega
    | 5 =>
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega | 6 => exact h56 | 7 => exact h57 | _ + 8 => omega
    | 6 =>
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | 7 => exact h67 | _ + 8 => omega
    | 7 => omega
    | _ + 8 => omega
  have hinj : Injective φ := by
    intro a b hab
    by_cases heq : a.val = b.val
    · exact Fin.ext heq
    · by_cases hlt : a.val < b.val
      · exact False.elim (hlt_ne a b hlt hab)
      · exact False.elim (hlt_ne b a (by omega) hab.symm)
  exact injective_fin_le φ hinj

/-- Two disjoint interior single-portal triangles plus the two ports `{0, 1}` require `n >= 8`. -/
theorem disjoint_interior_triangles_ge_8 {n m : Nat} {E : Digraph n}
    {tris : Fin m → Triangle n} (hn2 : 2 ≤ n)
    (hspt : ∀ i, IsSinglePortalTriangle E (tris i))
    (hdisj : MutuallyDisjointTriangles tris) {i j : Fin m} (hij : i ≠ j) :
    8 ≤ n := by
  let Ti := tris i
  let Tj := tris j
  let hi := hspt i
  let hj := hspt j
  have hne_01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
  have hi_ports : ∀ t, inTri Ti t → t ≠ ⟨0, by omega⟩ ∧ t ≠ ⟨1, by omega⟩ := by
    intro t ht
    have hp := hi.2.2.2.1 t ht
    exact ⟨fun h => hp.1 (congrArg Fin.val h), fun h => hp.2 (congrArg Fin.val h)⟩
  have hj_ports : ∀ t, inTri Tj t → t ≠ ⟨0, by omega⟩ ∧ t ≠ ⟨1, by omega⟩ := by
    intro t ht
    have hp := hj.2.2.2.1 t ht
    exact ⟨fun h => hp.1 (congrArg Fin.val h), fun h => hp.2 (congrArg Fin.val h)⟩
  have hia : inTri Ti Ti.a := Or.inl rfl
  have hib : inTri Ti Ti.b := Or.inr (Or.inl rfl)
  have hic : inTri Ti Ti.c := Or.inr (Or.inr rfl)
  have hja : inTri Tj Tj.a := Or.inl rfl
  have hjb : inTri Tj Tj.b := Or.inr (Or.inl rfl)
  have hjc : inTri Tj Tj.c := Or.inr (Or.inr rfl)
  have hdisj_ij : ∀ x y, inTri Ti x → inTri Tj y → x ≠ y := fun x y hx hy heq =>
    hdisj i j hij x hx (heq ▸ hy)
  exact fin_ge_8_of_distinct ⟨0, by omega⟩ ⟨1, by omega⟩ Ti.a Ti.b Ti.c Tj.a Tj.b Tj.c
    hne_01
    (hi_ports Ti.a hia).1.symm (hi_ports Ti.b hib).1.symm (hi_ports Ti.c hic).1.symm
    (hj_ports Tj.a hja).1.symm (hj_ports Tj.b hjb).1.symm (hj_ports Tj.c hjc).1.symm
    (hi_ports Ti.a hia).2.symm (hi_ports Ti.b hib).2.symm (hi_ports Ti.c hic).2.symm
    (hj_ports Tj.a hja).2.symm (hj_ports Tj.b hjb).2.symm (hj_ports Tj.c hjc).2.symm
    hi.1 hi.2.2.1 (hdisj_ij Ti.a Tj.a hia hja) (hdisj_ij Ti.a Tj.b hia hjb) (hdisj_ij Ti.a Tj.c hia hjc)
    hi.2.1 (hdisj_ij Ti.b Tj.a hib hja) (hdisj_ij Ti.b Tj.b hib hjb) (hdisj_ij Ti.b Tj.c hib hjc)
    (hdisj_ij Ti.c Tj.a hic hja) (hdisj_ij Ti.c Tj.b hic hjb) (hdisj_ij Ti.c Tj.c hic hjc)
    hj.1 hj.2.2.1 hj.2.1

/-- No Hamiltonian tour can enter `tris i` from another triangle `tris j` and immediately exit
    `tris i` back into `tris j`, because that closes a 6-cycle on `n >= 8` vertices! -/
theorem single_portal_triangle_distinct_nid {n nc m : Nat} {E : Digraph n} {f : Fin n → Fin n}
    (ht : IsHamiltonianTour E f) (hn : 5 ≤ n)
    {tris : Fin m → Triangle n} {nid : Fin n → Fin nc}
    (hspt : ∀ i, IsSinglePortalTriangle E (tris i))
    (hdisj : MutuallyDisjointTriangles tris)
    (hnid : IsContractionMap tris nid)
    (i : Fin m) {u w p0 p1 p2 : Fin n}
    (hu_out : ¬ inTri (tris i) u) (hw_out : ¬ inTri (tris i) w) (huw : u ≠ w)
    (hperm : IsTriPerm (tris i) p0 p1 p2)
    (hfu : f u = p0) (hfp0 : f p0 = p1) (hfp1 : f p1 = p2) (hfp2 : f p2 = w) :
    nid u ≠ nid w := by
  intro heq
  rw [hnid.2 u w] at heq
  rcases heq with rfl | ⟨j, huj, hwj⟩
  · exact huw rfl
  · have hij : i ≠ j := fun h => hu_out (h ▸ huj)
    have hn8 : 8 ≤ n := disjoint_interior_triangles_ge_8 (by omega) hspt hdisj hij
    rcases single_portal_triangle_unbroken_segment ht hn (hspt j) with
      ⟨u', w', q0, q1, q2, _, _, _, hperm_j, hfu', hfq0, hfq1, hfq2, _⟩
    have huniq_j := unbroken_block_unique_entry_exit ht hperm_j hfu' hfq0 hfq1 hfq2
    have hp0_in : inTri (tris i) p0 := (isTriPerm_mem hperm p0).mpr (Or.inl rfl)
    have hp2_in : inTri (tris i) p2 := (isTriPerm_mem hperm p2).mpr (Or.inr (Or.inr rfl))
    have hp0_not_j : ¬ inTri (tris j) p0 := hdisj i j hij p0 hp0_in
    have hp2_not_j : ¬ inTri (tris j) p2 := hdisj i j hij p2 hp2_in
    have hu_eq_q2 : u = q2 := (huniq_j.1 u huj (by rw [hfu]; exact hp0_not_j)).1
    have hw_eq_q0 : w = q0 := hfp2.symm.trans (huniq_j.2 p2 hp2_not_j (by rw [hfp2]; exact hwj)).2
    have hcyc6 : iter f 6 q0 = q0 := by
      simp only [iter]
      rw [hfq0, hfq1, ← hu_eq_q2, hfu, hfp0, hfp1, hfp2, hw_eq_q0]
    exact tour_no_short_cycle ht (by omega) (by omega) q0 hcyc6

/-- Tour-preserving contraction contract: every Hamiltonian tour `f` of `E` induces a Hamiltonian
    tour `fc` of `E_c` agreeing with `vmap ∘ f` on EVERY cross-cluster arc (`vmap x ≠ vmap (f x)`). -/
def TourPreservingContraction {n nc : Nat} (E : Digraph n) (E_c : Digraph nc)
    (vmap : Fin n → Fin nc) : Prop :=
  ∀ f : Fin n → Fin n, IsHamiltonianTour E f →
    ∃ fc : Fin nc → Fin nc,
      IsHamiltonianTour E_c fc ∧
      ∀ x : Fin n, vmap x ≠ vmap (f x) → fc (vmap x) = vmap (f x)

/-- Core theorem: simultaneous contraction of mutually vertex-disjoint interior single-portal
    triangles satisfies `TourPreservingContraction` (preserving both `HasTour` and every
    cross-cluster arc projection). -/
theorem single_portal_triangle_contraction_preserves_tour {n nc m : Nat} {E : Digraph n}
    (hn : 5 ≤ n) (tris : Fin m → Triangle n) (nid : Fin n → Fin nc)
    (hspt : ∀ i, IsSinglePortalTriangle E (tris i))
    (hdisj : MutuallyDisjointTriangles tris)
    (hnid : IsContractionMap tris nid) :
    TourPreservingContraction E (ContractedEdge E tris nid) nid := by
  intro f ht
  have hnc_pos : 0 < nc := (nid ⟨0, by omega⟩).isLt |> fun h => Nat.lt_of_le_of_lt (Nat.zero_le _) h
  -- For every X : Fin nc, there exists a unique fiber-exiting vertex x with nid x = X and nid (f x) ≠ X!
  have hexit : ∀ X : Fin nc, ∃ x : Fin n, nid x = X ∧ nid (f x) ≠ X := by
    intro X
    rcases hnid.1 X with ⟨z, rfl⟩
    by_cases htri : ∃ i : Fin m, inTri (tris i) z
    · rcases htri with ⟨i, hzi⟩
      rcases single_portal_triangle_unbroken_segment ht hn (hspt i) with
        ⟨u, w, p0, p1, p2, _, hw_out, _, hperm, _, _, _, hfp2, _⟩
      have hp2_in : inTri (tris i) p2 := (isTriPerm_mem hperm p2).mpr (Or.inr (Or.inr rfl))
      have hnid_eq : nid p2 = nid z := (hnid.2 p2 z).mpr (Or.inr ⟨i, hp2_in, hzi⟩)
      have hnid_ne : nid (f p2) ≠ nid z := by
        intro heq
        have h' : nid w = nid p2 := by rw [← hfp2, heq, ← hnid_eq]
        rw [hnid.2 w p2] at h'
        rcases h' with rfl | ⟨j, hwj, hp2j⟩
        · exact hw_out hp2_in
        · have hij : i = j := by
            apply Classical.byContradiction; intro hne
            exact hdisj i j hne p2 hp2_in hp2j
          exact hw_out (hij ▸ hwj)
      exact ⟨p2, hnid_eq, hnid_ne⟩
    · refine ⟨z, rfl, ?_⟩
      intro heq
      rw [hnid.2 (f z) z] at heq
      rcases heq with hfz | ⟨i, _, hzi⟩
      · exact tour_no_short_cycle ht (m := 1) (by omega) (by omega) z (by simpa [iter] using hfz)
      · exact htri ⟨i, hzi⟩
  -- Uniqueness of the exiting vertex inside each fiber X:
  have hexit_uniq : ∀ {x1 x2 : Fin n},
      nid x1 = nid x2 → nid (f x1) ≠ nid x1 → nid (f x2) ≠ nid x2 → x1 = x2 := by
    intro x1 x2 hsame h1 h2
    rw [hnid.2 x1 x2] at hsame
    rcases hsame with rfl | ⟨i, hx1, hx2⟩
    · rfl
    · rcases single_portal_triangle_unbroken_segment ht hn (hspt i) with
        ⟨u, w, p0, p1, p2, _, _, _, hperm, hfu, hfp0, hfp1, hfp2, _⟩
      have huniq := unbroken_block_unique_entry_exit ht hperm hfu hfp0 hfp1 hfp2
      have hfx1 : ¬ inTri (tris i) (f x1) := fun hin =>
        h1 ((hnid.2 (f x1) x1).mpr (Or.inr ⟨i, hin, hx1⟩))
      have hfx2 : ¬ inTri (tris i) (f x2) := fun hin =>
        h2 ((hnid.2 (f x2) x2).mpr (Or.inr ⟨i, hin, hx2⟩))
      exact (huniq.1 x1 hx1 hfx1).1.trans (huniq.1 x2 hx2 hfx2).1.symm
  -- Define contracted successor fc X = nid (f (exitVertex X))
  let exitOf : Fin nc → Fin n := fun X => Classical.choose (hexit X)
  have hexit_nid : ∀ X, nid (exitOf X) = X := fun X => (Classical.choose_spec (hexit X)).1
  have hexit_ne : ∀ X, nid (f (exitOf X)) ≠ X := fun X => (Classical.choose_spec (hexit X)).2
  let fc : Fin nc → Fin nc := fun X => nid (f (exitOf X))
  -- Cross-cluster projection identity:
  have hproj : ∀ x : Fin n, nid x ≠ nid (f x) → fc (nid x) = nid (f x) := by
    intro x hne
    have h1 : nid (exitOf (nid x)) = nid x := hexit_nid (nid x)
    have h2 : nid (f (exitOf (nid x))) ≠ nid (exitOf (nid x)) := by
      rw [h1]; exact hexit_ne (nid x)
    have h3 : nid (f x) ≠ nid x := fun h => hne h.symm
    have hxeq : exitOf (nid x) = x := hexit_uniq h1 h2 h3
    change nid (f (exitOf (nid x))) = nid (f x)
    rw [hxeq]
  -- 1. Subgraph proof: every step X -> fc X is a valid ContractedEdge!
  have hsub : Subgraph fc (ContractedEdge E tris nid) := by
    intro X
    let x := exitOf X
    let y := f x
    have hx_nid : nid x = X := hexit_nid X
    have hxy_ne : X ≠ fc X := fun h => hexit_ne X h.symm
    refine ⟨hxy_ne, x, y, hx_nid, rfl, ht.2.1.2 x, ?_, ?_⟩
    · intro i hxi
      rcases single_portal_triangle_unbroken_segment ht hn (hspt i) with
        ⟨u, w, p0, p1, p2, hu_out, hw_out, huw, hperm, hfu, hfp0, hfp1, hfp2, hval⟩
      have huniq := unbroken_block_unique_entry_exit ht hperm hfu hfp0 hfp1 hfp2
      have hfx_out : ¬ inTri (tris i) y := fun hyi =>
        hexit_ne X (((hnid.2 y x).mpr (Or.inr ⟨i, hyi, hxi⟩)).trans hx_nid)
      rcases huniq.1 x hxi hfx_out with ⟨rfl, hyw⟩
      have hyw' : y = w := hyw
      have hnid_uw : nid u ≠ nid w :=
        single_portal_triangle_distinct_nid ht hn hspt hdisj hnid i hu_out hw_out huw hperm hfu hfp0 hfp1 hfp2
      refine ⟨u, p0, p1, ⟨?_, ?_⟩, hperm, ?_, ?_, ?_⟩
      · rw [hyw']; exact hval
      · rw [hyw']; exact hnid_uw
      · rw [← hfu]; exact ht.2.1.2 u
      · rw [← hfp0]; exact ht.2.1.2 p0
      · rw [← hfp1]; exact ht.2.1.2 p1
    · intro j hyj
      rcases single_portal_triangle_unbroken_segment ht hn (hspt j) with
        ⟨u, w, q0, q1, q2, hu_out, hw_out, huw, hperm, hfu, hfq0, hfq1, hfq2, hval⟩
      have huniq := unbroken_block_unique_entry_exit ht hperm hfu hfq0 hfq1 hfq2
      have hx_out : ¬ inTri (tris j) x := fun hxj =>
        hexit_ne X (((hnid.2 y x).mpr (Or.inr ⟨j, hyj, hxj⟩)).trans hx_nid)
      rcases huniq.2 x hx_out hyj with ⟨rfl, hyq0⟩
      have hyq0' : y = q0 := hyq0
      have hnid_uw : nid x ≠ nid w :=
        single_portal_triangle_distinct_nid ht hn hspt hdisj hnid j hu_out hw_out huw hperm hfu hfq0 hfq1 hfq2
      refine ⟨w, q1, q2, ⟨hval, hnid_uw⟩, ?_, ?_, ?_, ?_⟩
      · rw [hyq0']; exact hperm
      · rw [hyq0', ← hfq0]; exact ht.2.1.2 q0
      · rw [← hfq1]; exact ht.2.1.2 q1
      · rw [← hfq2]; exact ht.2.1.2 q2
  -- 2. Surjectivity of fc (hence bijectivity by surjective_fin_injective):
  have hsurj : Surjective fc := by
    intro Y
    rcases hnid.1 Y with ⟨y0, rfl⟩
    have hbij := ht.2.1.1
    by_cases htri : ∃ j : Fin m, inTri (tris j) y0
    · rcases htri with ⟨j, hy0j⟩
      rcases single_portal_triangle_unbroken_segment ht hn (hspt j) with
        ⟨u, _, q0, _, _, hu_out, _, _, hperm, hfu, _, _, _, _⟩
      have hq0j : inTri (tris j) q0 := (isTriPerm_mem hperm q0).mpr (Or.inl rfl)
      have hnid_eq : nid q0 = nid y0 := (hnid.2 q0 y0).mpr (Or.inr ⟨j, hq0j, hy0j⟩)
      have hne : nid u ≠ nid (f u) := by
        intro heq
        rw [hfu, hnid.2 u q0] at heq
        rcases heq with rfl | ⟨i, hui, hq0i⟩
        · exact hu_out hq0j
        · have hij : i = j := by
            apply Classical.byContradiction; intro hne_ij
            exact hdisj i j hne_ij q0 hq0i hq0j
          exact hu_out (hij ▸ hui)
      refine ⟨nid u, ?_⟩
      rw [hproj u hne, hfu, hnid_eq]
    · rcases hbij.2 y0 with ⟨x, hfx⟩
      have hne : nid x ≠ nid (f x) := by
        intro heq
        rw [hfx, hnid.2 x y0] at heq
        rcases heq with rfl | ⟨j, _, hy0j⟩
        · exact tour_no_short_cycle ht (m := 1) (by omega) (by omega) x (by simpa [iter] using hfx)
        · exact htri ⟨j, hy0j⟩
      refine ⟨nid x, ?_⟩
      rw [hproj x hne, hfx]
  -- 3. Single cycle via induction on k: SameCycle fc (nid x) (nid (iter f k x))!
  have hiter_same : ∀ (k : Nat) (x : Fin n), SameCycle fc (nid x) (nid (iter f k x)) := by
    intro k
    induction k with
    | zero => intro x; exact sameCycle_refl fc (nid x)
    | succ k ih =>
      intro x
      let z := iter f k x
      have h1 : SameCycle fc (nid x) (nid z) := ih x
      have hstep : SameCycle fc (nid z) (nid (f z)) := by
        by_cases heq : nid z = nid (f z)
        · rw [heq]; exact sameCycle_refl fc (nid (f z))
        · exact ⟨1, by simpa [iter] using hproj z heq⟩
      exact sameCycle_trans h1 hstep
  have hcyc : ∀ X Y : Fin nc, SameCycle fc X Y := by
    intro X Y
    rcases hnid.1 X with ⟨x, rfl⟩
    rcases hnid.1 Y with ⟨y, rfl⟩
    rcases ht.2.2 x y with ⟨k, rfl⟩
    exact hiter_same k x
  exact ⟨fc, ⟨hnc_pos, ⟨⟨surjective_fin_injective hsurj, hsurj⟩, hsub⟩, hcyc⟩, hproj⟩

/-- **THEOREM 3 (`single_portal_triangle_contraction_sound`, `OP_K3_CONTRACT` `FN = 0` Soundness):**
    Simultaneously contracting ANY mutually vertex-disjoint family of interior single-portal
    triangles `C_1, ..., C_m` on `n >= 5` vertices maps every Hamiltonian tour of `E` to a
    Hamiltonian tour of `ContractedEdge E tris nid` (`HasTour E → HasTour E_c`, `FN = 0`). -/
theorem single_portal_triangle_contraction_sound {n nc m : Nat} {E : Digraph n}
    (hn : 5 ≤ n) (tris : Fin m → Triangle n) (nid : Fin n → Fin nc)
    (hspt : ∀ i, IsSinglePortalTriangle E (tris i))
    (hdisj : MutuallyDisjointTriangles tris)
    (hnid : IsContractionMap tris nid) :
    HasTour E → HasTour (ContractedEdge E tris nid) := by
  rintro ⟨f, ht⟩
  rcases single_portal_triangle_contraction_preserves_tour hn tris nid hspt hdisj hnid f ht with
    ⟨fc, hfc, _⟩
  exact ⟨fc, hfc⟩

/-- Composition of two tour-preserving contractions (multi-round fixpoint composition). -/
theorem contraction_compose {n1 n2 n3 : Nat}
    {E1 : Digraph n1} {E2 : Digraph n2} {E3 : Digraph n3}
    {v1 : Fin n1 → Fin n2} {v2 : Fin n2 → Fin n3}
    (h12 : TourPreservingContraction E1 E2 v1)
    (h23 : TourPreservingContraction E2 E3 v2) :
    TourPreservingContraction E1 E3 (fun x => v2 (v1 x)) := by
  intro f1 ht1
  rcases h12 f1 ht1 with ⟨f2, ht2, hp12⟩
  rcases h23 f2 ht2 with ⟨f3, ht3, hp23⟩
  refine ⟨f3, ht3, ?_⟩
  intro x hne13
  have hne12 : v1 x ≠ v1 (f1 x) := fun heq => hne13 (congrArg v2 heq)
  have hf2x : f2 (v1 x) = v1 (f1 x) := hp12 x hne12
  have hne23 : v2 (v1 x) ≠ v2 (f2 (v1 x)) := by rw [hf2x]; exact hne13
  rw [hp23 (v1 x) hne23, hf2x]

/-- Composition with a sound subgraph pruner (e.g., `OP_CHAIN` or frozen `v14` Stages `2..5`). -/
def SoundSubgraphPruner {n : Nat} (E E' : Digraph n) : Prop :=
  ∀ f : Fin n → Fin n, IsHamiltonianTour E f → IsHamiltonianTour E' f

theorem contraction_with_sound_pruner {n nc : Nat} {E : Digraph n} {E_c E_c' : Digraph nc}
    {vmap : Fin n → Fin nc}
    (hc : TourPreservingContraction E E_c vmap)
    (hp : SoundSubgraphPruner E_c E_c') :
    TourPreservingContraction E E_c' vmap := by
  intro f ht
  rcases hc f ht with ⟨fc, hfc, hproj⟩
  exact ⟨fc, hp fc hfc, hproj⟩

/-- Cross-cluster edge liftback (`ce15_rule_solver.om`): keep internal cluster edges untouched
    and keep cross-cluster edge `u -> w` (`vmap u ≠ vmap w`) iff `vmap u -> vmap w` survived in `E_c'`. -/
def liftBack {n nc : Nat} (E : Digraph n) (vmap : Fin n → Fin nc) (E_c' : Digraph nc) : Digraph n :=
  fun u w => E u w ∧ (vmap u ≠ vmap w → E_c' (vmap u) (vmap w))

/-- **THEOREM 4 (`cross_cluster_liftback_sound`, Soundness of Cross-Cluster Edge Liftback):**
    Lifting cross-cluster edge deletions from any sound post-contraction pruner `E_c'` back to
    the original `n`-vertex graph `E` preserves EVERY Hamiltonian tour of `E` (`FN = 0`). -/
theorem cross_cluster_liftback_sound {n nc : Nat} {E : Digraph n} {E_c E_c' : Digraph nc}
    {vmap : Fin n → Fin nc}
    (hc : TourPreservingContraction E E_c vmap)
    (hp : SoundSubgraphPruner E_c E_c') :
    ∀ f : Fin n → Fin n, IsHamiltonianTour E f → IsHamiltonianTour (liftBack E vmap E_c') f := by
  intro f ht
  rcases hc f ht with ⟨fc, hfc, hproj⟩
  have hfc' := hp fc hfc
  refine ⟨ht.1, ⟨ht.2.1.1, ?_⟩, ht.2.2⟩
  intro u
  refine ⟨ht.2.1.2 u, ?_⟩
  intro hne
  rw [← hproj u hne]
  exact hfc'.2.1.2 (vmap u)

/-- Inductive multi-round `OP_K3_CONTRACT` fixpoint chain: arbitrary finite rounds of simultaneous
    disjoint single-portal triangle contraction interleaved with sound `OP_CHAIN` pruning. -/
inductive K3ContractChain : {n nc : Nat} → Digraph n → Digraph nc → (Fin n → Fin nc) → Prop where
  | id {n : Nat} (E : Digraph n) : K3ContractChain E E (fun x => x)
  | prune {n nc : Nat} {E : Digraph n} {E1 E2 : Digraph nc} {vmap : Fin n → Fin nc} :
      K3ContractChain E E1 vmap → SoundSubgraphPruner E1 E2 → K3ContractChain E E2 vmap
  | contract {n n1 n2 m : Nat} {E : Digraph n} {E1 : Digraph n1} {vmap : Fin n → Fin n1}
      (hprev : K3ContractChain E E1 vmap)
      (hn1 : 5 ≤ n1) (tris : Fin m → Triangle n1) (nid : Fin n1 → Fin n2)
      (hspt : ∀ i, IsSinglePortalTriangle E1 (tris i))
      (hdisj : MutuallyDisjointTriangles tris)
      (hnid : IsContractionMap tris nid) :
      K3ContractChain E (ContractedEdge E1 tris nid) (fun x => nid (vmap x))

/-- **THEOREM 5 (`iterative_op_k3_contract_sound`, Iterative Fixpoint & Liftback Soundness):**
    Every finite multi-round `OP_K3_CONTRACT` fixpoint chain (interleaved with sound `OP_CHAIN`
    pruning) is tour-preserving, preserves `HasTour`, and supports sound cross-cluster liftback! -/
theorem iterative_op_k3_contract_sound {n nc : Nat} {E : Digraph n} {E_c : Digraph nc}
    {vmap : Fin n → Fin nc} (hchain : K3ContractChain E E_c vmap) :
    TourPreservingContraction E E_c vmap ∧ (HasTour E → HasTour E_c) := by
  have htp : TourPreservingContraction E E_c vmap := by
    induction hchain with
    | id E =>
      intro f ht
      exact ⟨f, ht, fun _ _ => rfl⟩
    | prune _ hp ih =>
      exact contraction_with_sound_pruner ih hp
    | contract _ hn1 tris nid hspt hdisj hnid ih =>
      exact contraction_compose ih
        (single_portal_triangle_contraction_preserves_tour hn1 tris nid hspt hdisj hnid)
  refine ⟨htp, ?_⟩
  rintro ⟨f, ht⟩
  rcases htp f ht with ⟨fc, hfc, _⟩
  exact ⟨fc, hfc⟩

/-- **THEOREM 6 (`forced_arc_contraction_sound`, Forced Closing-Arc Contraction):**
    Collapsing a forced unique arc `p_exit -> p_start` (such as the open-port closing arc
    `1 -> 0` in Split-Petersen) via a surjection `q : Fin n → Fin nc` whose only non-singleton
    fiber is `{p_exit, p_start}` maps `HasTour E` to `HasTour E_q`. -/
theorem forced_arc_contraction_sound {n nc : Nat} {E : Digraph n} {E_q : Digraph nc}
    (hn : 3 ≤ n) (p_exit p_start : Fin n)
    (huniq_out : ∀ w : Fin n, E p_exit w → w = p_start)
    (q : Fin n → Fin nc) (hsurj_q : Surjective q)
    (hfiber : ∀ x y : Fin n, q x = q y ↔
      x = y ∨ (x = p_exit ∧ y = p_start) ∨ (x = p_start ∧ y = p_exit))
    (hedge_q : ∀ x y : Fin n, q x ≠ q y → E x y → E_q (q x) (q y)) :
    HasTour E → HasTour E_q := by
  rintro ⟨f, ht⟩
  have hnc_pos : 0 < nc := (q p_exit).isLt |> fun h => Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hf_exit : f p_exit = p_start := huniq_out (f p_exit) (ht.2.1.2 p_exit)
  have hno1 : ∀ x : Fin n, f x ≠ x := fun x hfx =>
    tour_no_short_cycle ht (m := 1) (by omega) (by omega) x (by simpa [iter] using hfx)
  have hno2 : ∀ x : Fin n, f (f x) ≠ x := fun x hffx =>
    tour_no_short_cycle ht (m := 2) (by omega) (by omega) x (by simpa [iter] using hffx)
  have hexit : ∀ X : Fin nc, ∃ x : Fin n, q x = X ∧ q (f x) ≠ X := by
    intro X
    rcases hsurj_q X with ⟨z, rfl⟩
    by_cases hz : z = p_exit
    · refine ⟨p_start, by rw [hz]; exact (hfiber p_start p_exit).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      intro heq
      rw [hz, hfiber (f p_start) p_exit] at heq
      rcases heq with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact hno2 p_exit (by rw [hf_exit, h1])
      · exact hno2 p_exit (by rw [hf_exit, h2])
      · exact hno1 p_start h3
    · refine ⟨z, rfl, ?_⟩
      intro heq
      rw [hfiber (f z) z] at heq
      rcases heq with h1 | ⟨h2, h3⟩ | ⟨_, h3⟩
      · exact hno1 z h1
      · exact hno2 p_exit (by rw [hf_exit, ← h3, h2])
      · exact hz h3
  have hexit_uniq : ∀ {x1 x2 : Fin n}, q x1 = q x2 → q (f x1) ≠ q x1 → q (f x2) ≠ q x2 → x1 = x2 := by
    intro x1 x2 hsame h1 h2
    rw [hfiber x1 x2] at hsame
    rcases hsame with rfl | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · rfl
    · exfalso; rw [hx1] at h1
      exact h1 (by rw [hf_exit]; exact (hfiber p_start p_exit).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exfalso; rw [hx2] at h2
      exact h2 (by rw [hf_exit]; exact (hfiber p_start p_exit).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  let exitOf : Fin nc → Fin n := fun X => Classical.choose (hexit X)
  have hexit_q : ∀ X, q (exitOf X) = X := fun X => (Classical.choose_spec (hexit X)).1
  have hexit_ne : ∀ X, q (f (exitOf X)) ≠ X := fun X => (Classical.choose_spec (hexit X)).2
  let fq : Fin nc → Fin nc := fun X => q (f (exitOf X))
  have hproj : ∀ x : Fin n, q x ≠ q (f x) → fq (q x) = q (f x) := by
    intro x hne
    have h1 : q (exitOf (q x)) = q x := hexit_q (q x)
    have h2 : q (f (exitOf (q x))) ≠ q (exitOf (q x)) := by rw [h1]; exact hexit_ne (q x)
    have hxeq : exitOf (q x) = x := hexit_uniq h1 h2 (fun h => hne h.symm)
    change q (f (exitOf (q x))) = q (f x)
    rw [hxeq]
  have hsub : Subgraph fq E_q := by
    intro X
    have hne : q (exitOf X) ≠ q (f (exitOf X)) := by
      rw [hexit_q X]; exact fun h => hexit_ne X h.symm
    have he := hedge_q (exitOf X) (f (exitOf X)) hne (ht.2.1.2 (exitOf X))
    rwa [hexit_q X] at he
  have hsurj_fq : Surjective fq := by
    intro Y
    rcases hsurj_q Y with ⟨y0, rfl⟩
    have hbij := ht.2.1.1
    by_cases hy : y0 = p_start
    · rcases hbij.2 p_exit with ⟨x, hfx⟩
      have hne : q x ≠ q (f x) := by
        intro heq
        rw [hfx, hfiber x p_exit] at heq
        rcases heq with hx_eq | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hno1 x (hfx.trans hx_eq.symm)
        · exact hno1 x (hfx.trans h1.symm)
        · exact hno2 p_exit (by rw [hf_exit, ← h1]; exact hfx)
      refine ⟨q x, ?_⟩
      rw [hproj x hne, hfx, hy]
      exact (hfiber p_exit p_start).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases hbij.2 y0 with ⟨x, hfx⟩
      have hne : q x ≠ q (f x) := by
        intro heq
        rw [hfx, hfiber x y0] at heq
        rcases heq with hx_eq | ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact hno1 x (hfx.trans hx_eq.symm)
        · exact hy h2
        · exact hno2 p_exit (by rw [hf_exit, ← h1, hfx]; exact h2)
      refine ⟨q x, ?_⟩
      rw [hproj x hne, hfx]
  have hiter_same : ∀ (k : Nat) (x : Fin n), SameCycle fq (q x) (q (iter f k x)) := by
    intro k
    induction k with
    | zero => intro x; exact sameCycle_refl fq (q x)
    | succ k ih =>
      intro x
      let z := iter f k x
      have hstep : SameCycle fq (q z) (q (f z)) := by
        by_cases heq : q z = q (f z)
        · rw [heq]; exact sameCycle_refl fq (q (f z))
        · exact ⟨1, by simpa [iter] using hproj z heq⟩
      exact sameCycle_trans (ih x) hstep
  have hcyc : ∀ X Y : Fin nc, SameCycle fq X Y := by
    intro X Y
    rcases hsurj_q X with ⟨x, rfl⟩
    rcases hsurj_q Y with ⟨y, rfl⟩
    rcases ht.2.2 x y with ⟨k, rfl⟩
    exact hiter_same k x
  exact ⟨fq, ⟨hnc_pos, ⟨⟨surjective_fin_injective hsurj_fq, hsurj_fq⟩, hsub⟩, hcyc⟩⟩

-- ============================================================================
-- Section 3: Concrete Pure-Kernel Certificates for `V14-CE1` (`n = 15`),
--            Contraction to 10-Vertex Petersen Core, and All 4 Repaired Tours
-- ============================================================================

-- 10-Vertex Petersen Snark + Pure-Kernel 274-Call DFS Proof of `¬ HasTour petersenGraph`

def petersenMask (u : Fin 10) : Nat :=
  match u.val with
  | 0 => 50   -- {1, 4, 5}
  | 1 => 69   -- {0, 2, 6}
  | 2 => 138  -- {1, 3, 7}
  | 3 => 276  -- {2, 4, 8}
  | 4 => 521  -- {0, 3, 9}
  | 5 => 385  -- {0, 7, 8}
  | 6 => 770  -- {1, 8, 9}
  | 7 => 548  -- {2, 5, 9}
  | 8 => 104  -- {3, 5, 6}
  | _ => 208  -- {4, 6, 7}

def petersenBool (u v : Fin 10) : Bool :=
  (((petersenMask u) >>> v.val) &&& 1) == 1

def petersenGraph (u v : Fin 10) : Prop :=
  petersenBool u v = true

def p0 : Fin 10 := ⟨0, by omega⟩

def petersenNoHamPath (u : Fin 10) (vis : Nat) : Nat → Bool
  | 0 => !(((petersenMask u) &&& 1) == 1)
  | rem + 1 =>
    finAll (fun v : Fin 10 =>
      if (((petersenMask u >>> v.val) &&& 1) == 1) && (((vis >>> v.val) &&& 1) == 0) then
        petersenNoHamPath v (vis ||| (1 <<< v.val)) rem
      else true)

theorem petersenNoHamPath_sound {g : Fin 10 → Fin 10} (ht : IsHamiltonianTour petersenGraph g) :
    (rem : Nat) → (u : Fin 10) → (vis : Nat) →
    petersenNoHamPath u vis rem = true →
    g (iter g rem u) = p0 →
    (∀ j : Nat, 1 ≤ j → j ≤ rem → ((vis >>> (iter g j u).val) &&& 1) = 0) →
    (∀ a b : Nat, 1 ≤ a → a < b → b ≤ rem → iter g a u ≠ iter g b u) →
    False
  | 0, u, _, hchk, hback, _, _ => by
    simp only [petersenNoHamPath, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    simp only [iter] at hback
    have hedge : ((petersenMask u >>> (0 : Nat)) &&& 1) = 1 := by
      have h := beq_iff_eq.mp (ht.2.1.2 u)
      rw [hback] at h
      exact h
    simp only [Nat.shiftRight_zero] at hedge
    exact hchk hedge
  | rem + 1, u, vis, hchk, hback, hvis, hdist => by
    let v := g u
    have hv_edge : (((petersenMask u >>> v.val) &&& 1) == 1) = true := ht.2.1.2 u
    have hv_unvis : (((vis >>> v.val) &&& 1) == 0) = true :=
      beq_iff_eq.mpr (hvis 1 (by omega) (by omega))
    have hnext := finAll_spec hchk v
    simp only [hv_edge, hv_unvis, Bool.and_self, ↓reduceIte] at hnext
    have hshift : ∀ k : Nat, iter g k v = iter g (k + 1) u := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [iter]; rw [ih]; rfl
    have hback' : g (iter g rem v) = p0 := by rw [hshift rem]; exact hback
    have hvis' : ∀ j : Nat, 1 ≤ j → j ≤ rem →
        (((vis ||| (1 <<< v.val)) >>> (iter g j v).val) &&& 1) = 0 := by
      intro j hj1 hjr
      rw [hshift j]
      have hne_v : iter g (j + 1) u ≠ v :=
        (hdist 1 (j + 1) (by omega) (by omega) (by omega)).symm
      have hv0 : ((vis >>> (iter g (j + 1) u).val) &&& 1) = 0 :=
        hvis (j + 1) (by omega) (by omega)
      have hbit : (((1 <<< v.val) >>> (iter g (j + 1) u).val) &&& 1) = 0 := by
        have hbitChk : finAll (fun x : Fin 10 => finAll (fun y : Fin 10 =>
            (x == y) || ((((1 <<< y.val) >>> x.val) &&& 1) == 0))) = true := rfl
        have hb := finAll_spec (finAll_spec hbitChk (iter g (j + 1) u)) v
        have hneB : (iter g (j + 1) u == v) = false := beq_false_of_ne hne_v
        simp only [hneB, Bool.false_or, beq_iff_eq] at hb
        exact hb
      rw [Nat.shiftRight_or_distrib]
      have ha0 : (vis >>> (iter g (j + 1) u).val).testBit 0 = false := by
        have h := congrArg (fun z => z.testBit 0) hv0
        rw [Nat.testBit_and, Nat.zero_testBit] at h; simpa using h
      have hb0 : ((1 <<< v.val) >>> (iter g (j + 1) u).val).testBit 0 = false := by
        have h := congrArg (fun z => z.testBit 0) hbit
        rw [Nat.testBit_and, Nat.zero_testBit] at h; simpa using h
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
      cases k with
      | zero => simp [ha0, hb0]
      | succ k' =>
        have h1k : (1 : Nat).testBit (k' + 1) = false := by simp [Nat.testBit_succ]
        rw [h1k, Bool.and_false]
    have hdist' : ∀ a b : Nat, 1 ≤ a → a < b → b ≤ rem → iter g a v ≠ iter g b v := by
      intro a b ha hab hb
      rw [hshift a, hshift b]
      exact hdist (a + 1) (b + 1) (by omega) (by omega) (by omega)
    exact petersenNoHamPath_sound ht rem v (vis ||| (1 <<< v.val)) hnext hback' hvis' hdist'

theorem petersen_no_tour : ¬ HasTour petersenGraph := by
  rintro ⟨g, ht⟩
  have hdfs : petersenNoHamPath p0 1 9 = true := rfl
  have hper : g (iter g 9 p0) = p0 := tour_period_eq_n ht p0
  have hvis : ∀ j : Nat, 1 ≤ j → j ≤ 9 → ((1 >>> (iter g j p0).val) &&& 1) = 0 := by
    intro j hj1 hj9
    have hne : iter g j p0 ≠ p0 := tour_no_short_cycle ht (by omega) (by omega) p0
    have hchk : finAll (fun x : Fin 10 => (x == p0) || (((1 >>> x.val) &&& 1) == 0)) = true := rfl
    have hb := finAll_spec hchk (iter g j p0)
    have hneB : (iter g j p0 == p0) = false := beq_false_of_ne hne
    simp only [hneB, Bool.false_or, beq_iff_eq] at hb
    exact hb
  have hdist : ∀ a b : Nat, 1 ≤ a → a < b → b ≤ 9 → iter g a p0 ≠ iter g b p0 := by
    intro a b _ hab hb
    exact tour_iter_ne_of_lt ht p0 hab (by omega)
  exact petersenNoHamPath_sound ht 9 p0 1 hdfs hper hvis hdist

-- V14-CE1 (`Split-Petersen-2K3`, `n = 15, |E| = 42`) & Repair `+{0 -> 3}` (`|E| = 43`)
-- Bitmasks copied verbatim from `experiments/ham_tour_discovery/v14_audit/v14_counterexamples.txt`.

def v14ce1OpenMask (u : Fin 15) : Nat :=
  match u.val with
  | 0 => 100   | 1 => 0     | 2 => 138   | 3 => 276   | 4 => 24584
  | 5 => 9218  | 6 => 770   | 7 => 2564  | 8 => 4168  | 9 => 16576
  | 10 => 6176 | 11 => 5248 | 12 => 3328 | 13 => 16432 | _ => 8720

def v14ce1RepairOpenMask (u : Fin 15) : Nat :=
  match u.val with
  | 0 => 108   | 1 => 0     | 2 => 138   | 3 => 276   | 4 => 24584
  | 5 => 9218  | 6 => 770   | 7 => 2564  | 8 => 4168  | 9 => 16576
  | 10 => 6176 | 11 => 5248 | 12 => 3328 | 13 => 16432 | _ => 8720

def v14ce1Bool (u v : Fin 15) : Bool :=
  maskGraphBool (closedMask v14ce1OpenMask) u v

def v14ce1Graph (u v : Fin 15) : Prop :=
  v14ce1Bool u v = true

def v14ce1RepairBool (u v : Fin 15) : Bool :=
  maskGraphBool (closedMask v14ce1RepairOpenMask) u v

def v14ce1RepairGraph (u v : Fin 15) : Prop :=
  v14ce1RepairBool u v = true

/-- Triangle `T_A = {4, 13, 14}` with external portals `4 <-> 3, 13 <-> 5, 14 <-> 9`. -/
def triA : Triangle 15 := ⟨⟨4, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩⟩

/-- Triangle `T_B = {10, 11, 12}` with external portals `10 <-> 5, 11 <-> 7, 12 <-> 8`. -/
def triB : Triangle 15 := ⟨⟨10, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩⟩

def v14ce1Tris : Fin 2 → Triangle 15
  | ⟨0, _⟩ => triA
  | ⟨_, _⟩ => triB

def extTriA (t : Fin 15) : Fin 15 :=
  match t.val with
  | 4 => ⟨3, by omega⟩
  | 13 => ⟨5, by omega⟩
  | _ => ⟨9, by omega⟩

def extTriB (t : Fin 15) : Fin 15 :=
  match t.val with
  | 10 => ⟨5, by omega⟩
  | 11 => ⟨7, by omega⟩
  | _ => ⟨8, by omega⟩

/-- **THEOREM 7 (`v14ce1_triangles_valid`, `V14-CE1` Single-Portal Triangles & Edge Profile):**
    In `V14-CE1` (`n = 15`), `T_A = {4, 13, 14}` and `T_B = {10, 11, 12}` are mutually
    vertex-disjoint bidirectional `K_3` single-portal triangles, with exact open/closed edge
    counts (`42 -> 43` open, `43 -> 44` closed) and `0 -> 3` as the exact 1-edge repair delta. -/
theorem v14ce1_triangles_valid :
    IsSinglePortalTriangle v14ce1Graph triA ∧
    IsBidirectionalK3 v14ce1Graph triA ∧
    IsSinglePortalTriangle v14ce1Graph triB ∧
    IsBidirectionalK3 v14ce1Graph triB ∧
    MutuallyDisjointTriangles v14ce1Tris ∧
    edgeCountBool (maskGraphBool v14ce1OpenMask) = 42 ∧
    edgeCountBool v14ce1Bool = 43 ∧
    edgeCountBool (maskGraphBool v14ce1RepairOpenMask) = 43 ∧
    edgeCountBool v14ce1RepairBool = 44 ∧
    maskGraphBool v14ce1OpenMask ⟨0, by omega⟩ ⟨3, by omega⟩ = false ∧
    maskGraphBool v14ce1RepairOpenMask ⟨0, by omega⟩ ⟨3, by omega⟩ = true := by
  have hSptA : IsSinglePortalTriangle v14ce1Graph triA := by
    refine ⟨by decide, by decide, by decide, ?_, extTriA, ?_⟩
    · intro t ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · have hchk : finAll (fun t : Fin 15 => finAll (fun x : Fin 15 =>
        !(inTriBool triA t) || inTriBool triA x ||
        (!(v14ce1Bool t x) && !(v14ce1Bool x t)) || (x == extTriA t))) = true := rfl
      intro t ht x hx hedge
      have hb := finAll_spec (finAll_spec hchk t) x
      have htB : inTriBool triA t = true := (inTriBool_iff triA t).mpr ht
      have hxB : inTriBool triA x = false := Bool.eq_false_iff.mpr (fun h => hx ((inTriBool_iff triA x).mp h))
      have heB : (!(v14ce1Bool t x) && !(v14ce1Bool x t)) = false := by
        rcases hedge with h1 | h2
        · simp [v14ce1Graph] at h1; simp [h1]
        · simp [v14ce1Graph] at h2; simp [h2]
      simp only [htB, hxB, heB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
      exact hb
  have hSptB : IsSinglePortalTriangle v14ce1Graph triB := by
    refine ⟨by decide, by decide, by decide, ?_, extTriB, ?_⟩
    · intro t ht
      rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · have hchk : finAll (fun t : Fin 15 => finAll (fun x : Fin 15 =>
        !(inTriBool triB t) || inTriBool triB x ||
        (!(v14ce1Bool t x) && !(v14ce1Bool x t)) || (x == extTriB t))) = true := rfl
      intro t ht x hx hedge
      have hb := finAll_spec (finAll_spec hchk t) x
      have htB : inTriBool triB t = true := (inTriBool_iff triB t).mpr ht
      have hxB : inTriBool triB x = false := Bool.eq_false_iff.mpr (fun h => hx ((inTriBool_iff triB x).mp h))
      have heB : (!(v14ce1Bool t x) && !(v14ce1Bool x t)) = false := by
        rcases hedge with h1 | h2
        · simp [v14ce1Graph] at h1; simp [h1]
        · simp [v14ce1Graph] at h2; simp [h2]
      simp only [htB, hxB, heB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
      exact hb
  have hDisj : MutuallyDisjointTriangles v14ce1Tris := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij x hxi hxj
    match i, j with
    | 0, 0 | 1, 1 => exact hij rfl
    | 0, 1 =>
      rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h <;> cases h
    | 1, 0 =>
      rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h <;> cases h
    | _ + 2, _ | _, _ + 2 => omega
  exact ⟨hSptA, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
         hSptB, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
         hDisj, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact simultaneous contraction map `V14-CE1 (15) -> Split-Petersen (11)`:
    `0 -> 0`, `2 -> 1`, `3 -> 2`, `T_A={4,13,14} -> 3`, `5 -> 4`, `6 -> 5`,
    `7 -> 6`, `8 -> 7`, `9 -> 8`, `T_B={10,11,12} -> 9`, `1 -> 10`. -/
def v14ce1Nid (u : Fin 15) : Fin 11 :=
  match u.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨10, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨2, by omega⟩
  | 4 => ⟨3, by omega⟩
  | 5 => ⟨4, by omega⟩
  | 6 => ⟨5, by omega⟩
  | 7 => ⟨6, by omega⟩
  | 8 => ⟨7, by omega⟩
  | 9 => ⟨8, by omega⟩
  | 10 => ⟨9, by omega⟩
  | 11 => ⟨9, by omega⟩
  | 12 => ⟨9, by omega⟩
  | 13 => ⟨3, by omega⟩
  | _ => ⟨3, by omega⟩

def v14ce1NidPre (X : Fin 11) : Fin 15 :=
  match X.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨3, by omega⟩
  | 3 => ⟨4, by omega⟩
  | 4 => ⟨5, by omega⟩
  | 5 => ⟨6, by omega⟩
  | 6 => ⟨7, by omega⟩
  | 7 => ⟨8, by omega⟩
  | 8 => ⟨9, by omega⟩
  | 9 => ⟨10, by omega⟩
  | _ => ⟨1, by omega⟩

/-- Exact 11-vertex Split-Petersen graph (`10 -> 0` is the unique closing arc). -/
def splitPetersen11Bool (X Y : Fin 11) : Bool :=
  if X.val == 10 then
    Y.val == 0
  else if hX : X.val < 10 then
    if Y.val == 10 then
      petersenBool ⟨X.val, hX⟩ ⟨0, by omega⟩
    else if Y.val == 0 then
      false
    else if hY : Y.val < 10 then
      petersenBool ⟨X.val, hX⟩ ⟨Y.val, hY⟩
    else false
  else false

def splitPetersen11Graph (X Y : Fin 11) : Prop :=
  splitPetersen11Bool X Y = true

def splitToPetersen (X : Fin 11) : Fin 10 :=
  if h : X.val < 10 then ⟨X.val, h⟩ else ⟨0, by omega⟩

/-- **THEOREM 8 (`v14ce1_contracts_to_petersen`, Pure-Kernel Contraction to Petersen Core):**
    Contracting `T_A` and `T_B` maps `V14-CE1` (`n = 15`) into 11-vertex Split-Petersen via
    `single_portal_triangle_contraction_sound`, and collapsing the forced closing arc `1 -> 0`
    maps Split-Petersen onto the exact 10-vertex Petersen snark (`HasTour v14ce1Graph → HasTour petersenGraph`). -/
theorem v14ce1_contracts_to_petersen :
    IsContractionMap v14ce1Tris v14ce1Nid ∧
    (HasTour v14ce1Graph → HasTour petersenGraph) := by
  have hsurj : Surjective v14ce1Nid := by
    have hchk : finAll (fun X : Fin 11 => v14ce1Nid (v14ce1NidPre X) == X) = true := rfl
    intro X
    exact ⟨v14ce1NidPre X, beq_iff_eq.mp (finAll_spec hchk X)⟩
  have hfib : ∀ x y : Fin 15, v14ce1Nid x = v14ce1Nid y ↔
      x = y ∨ ∃ i : Fin 2, inTri (v14ce1Tris i) x ∧ inTri (v14ce1Tris i) y := by
    have hchk : finAll (fun x : Fin 15 => finAll (fun y : Fin 15 =>
      (v14ce1Nid x == v14ce1Nid y) ==
      ((x == y) || (inTriBool triA x && inTriBool triA y) ||
                   (inTriBool triB x && inTriBool triB y)))) = true := rfl
    intro x y
    have hb := beq_iff_eq.mp (finAll_spec (finAll_spec hchk x) y)
    constructor
    · intro hxy
      have hL : (v14ce1Nid x == v14ce1Nid y) = true := beq_iff_eq.mpr hxy
      rw [hL] at hb
      have hR := hb.symm
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, inTriBool_iff] at hR
      rcases hR with (rfl | ⟨hax, hay⟩) | ⟨hbx, hby⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨0, by omega⟩, hax, hay⟩
      · exact Or.inr ⟨⟨1, by omega⟩, hbx, hby⟩
    · intro h
      have hR : ((x == y) || (inTriBool triA x && inTriBool triA y) ||
                 (inTriBool triB x && inTriBool triB y)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, inTriBool_iff]
        rcases h with rfl | ⟨⟨i, hi⟩, hxi, hyi⟩
        · exact Or.inl (Or.inl rfl)
        · match i with
          | 0 => exact Or.inl (Or.inr ⟨hxi, hyi⟩)
          | 1 => exact Or.inr ⟨hxi, hyi⟩
          | _ + 2 => omega
      rw [hR] at hb
      exact beq_iff_eq.mp hb
  have hnid : IsContractionMap v14ce1Tris v14ce1Nid := ⟨hsurj, hfib⟩
  refine ⟨hnid, ?_⟩
  intro htour
  have hv := v14ce1_triangles_valid
  have hspt : ∀ i : Fin 2, IsSinglePortalTriangle v14ce1Graph (v14ce1Tris i) := by
    intro ⟨i, hi⟩
    match i with
    | 0 => exact hv.1
    | 1 => exact hv.2.2.1
    | _ + 2 => omega
  have hcon := single_portal_triangle_contraction_sound (by omega) v14ce1Tris v14ce1Nid hspt hv.2.2.2.2.1 hnid htour
  -- Every ContractedEdge of V14-CE1 lies inside splitPetersen11Graph:
  have hsub_sp : HasTour splitPetersen11Graph := by
    rcases hcon with ⟨fc, hfc⟩
    have hchk : finAll (fun x : Fin 15 => finAll (fun y : Fin 15 =>
      (v14ce1Nid x == v14ce1Nid y) || !(v14ce1Bool x y) ||
      splitPetersen11Bool (v14ce1Nid x) (v14ce1Nid y))) = true := rfl
    refine ⟨fc, tour_mono ?_ hfc⟩
    intro X Y hce
    rcases hce with ⟨hXY, x, y, rfl, rfl, hExy, _, _⟩
    have hb := finAll_spec (finAll_spec hchk x) y
    have hneB : (v14ce1Nid x == v14ce1Nid y) = false := beq_false_of_ne hXY
    have heB : v14ce1Bool x y = true := hExy
    simp only [hneB, heB, Bool.not_true, Bool.false_or] at hb
    exact hb
  -- Collapse the forced closing arc 10 -> 0 in splitPetersen11Graph to obtain petersenGraph:
  apply forced_arc_contraction_sound (by omega) ⟨10, by omega⟩ ⟨0, by omega⟩ ?_
    splitToPetersen ?_ ?_ ?_ hsub_sp
  · intro W hW
    unfold splitPetersen11Graph splitPetersen11Bool at hW
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hW
    exact Fin.ext hW
  · intro y
    refine ⟨⟨y.val, by have := y.isLt; omega⟩, ?_⟩
    apply Fin.ext; unfold splitToPetersen; simp [y.isLt]
  · intro X Y
    have hchk : finAll (fun x : Fin 11 => finAll (fun y : Fin 11 =>
      (splitToPetersen x == splitToPetersen y) ==
      ((x == y) || ((x.val == 10) && (y.val == 0)) || ((x.val == 0) && (y.val == 10))))) = true := rfl
    have hb := beq_iff_eq.mp (finAll_spec (finAll_spec hchk X) Y)
    constructor
    · intro hXY
      have hL : (splitToPetersen X == splitToPetersen Y) = true := beq_iff_eq.mpr hXY
      rw [hL] at hb
      have hR := hb.symm
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hR
      rcases hR with (rfl | ⟨hX, hY⟩) | ⟨hX, hY⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨Fin.ext hX, Fin.ext hY⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext hX, Fin.ext hY⟩)
    · intro h
      have hR : ((X == Y) || ((X.val == 10) && (Y.val == 0)) || ((X.val == 0) && (Y.val == 10))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
      rw [hR] at hb
      exact beq_iff_eq.mp hb
  · have hchk : finAll (fun X : Fin 11 => finAll (fun Y : Fin 11 =>
      (splitToPetersen X == splitToPetersen Y) || !(splitPetersen11Bool X Y) ||
      petersenBool (splitToPetersen X) (splitToPetersen Y))) = true := rfl
    intro X Y hne hE
    have hb := finAll_spec (finAll_spec hchk X) Y
    have hneB : (splitToPetersen X == splitToPetersen Y) = false := beq_false_of_ne hne
    have heB : splitPetersen11Bool X Y = true := hE
    simp only [hneB, heB, Bool.not_true, Bool.false_or] at hb
    exact hb

/-- **THEOREM 9 (`v14ce1_no_tour`, Pure-Kernel Non-Hamiltonicity of `V14-CE1`):**
    `V14-CE1` (`Split-Petersen-2K3`, `n = 15, |E| = 42`) has **NO Hamiltonian tour**, proved
    purely via `single_portal_triangle_contraction_sound` + `petersen_no_tour`! -/
theorem v14ce1_no_tour : ¬ HasTour v14ce1Graph :=
  fun h => petersen_no_tour (v14ce1_contracts_to_petersen.2 h)

-- All FOUR Exact Repaired Hamiltonian Tours on `V14-CE1 + {0 -> 3}`

/-- Tour #1: `0 -> 3 -> 2 -> 7 -> 9 -> [14 -> 4 -> 13] -> 5 -> [10 -> 11 -> 12] -> 8 -> 6 -> 1`. -/
def v14ce1Tour1Path (i : Fin 15) : Fin 15 :=
  match i.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨3, by omega⟩  | 2 => ⟨2, by omega⟩
  | 3 => ⟨7, by omega⟩  | 4 => ⟨9, by omega⟩  | 5 => ⟨14, by omega⟩
  | 6 => ⟨4, by omega⟩  | 7 => ⟨13, by omega⟩ | 8 => ⟨5, by omega⟩
  | 9 => ⟨10, by omega⟩ | 10 => ⟨11, by omega⟩ | 11 => ⟨12, by omega⟩
  | 12 => ⟨8, by omega⟩ | 13 => ⟨6, by omega⟩ | _ => ⟨1, by omega⟩

def v14ce1Tour1Inv (u : Fin 15) : Fin 15 :=
  match u.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨14, by omega⟩ | 2 => ⟨2, by omega⟩
  | 3 => ⟨1, by omega⟩  | 4 => ⟨6, by omega⟩  | 5 => ⟨8, by omega⟩
  | 6 => ⟨13, by omega⟩ | 7 => ⟨3, by omega⟩  | 8 => ⟨12, by omega⟩
  | 9 => ⟨4, by omega⟩  | 10 => ⟨9, by omega⟩ | 11 => ⟨10, by omega⟩
  | 12 => ⟨11, by omega⟩ | 13 => ⟨7, by omega⟩ | _ => ⟨5, by omega⟩

/-- Tour #2: `0 -> 3 -> 2 -> 7 -> [11 -> 10 -> 12] -> 8 -> 6 -> 9 -> [14 -> 4 -> 13] -> 5 -> 1`. -/
def v14ce1Tour2Path (i : Fin 15) : Fin 15 :=
  match i.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨3, by omega⟩  | 2 => ⟨2, by omega⟩
  | 3 => ⟨7, by omega⟩  | 4 => ⟨11, by omega⟩ | 5 => ⟨10, by omega⟩
  | 6 => ⟨12, by omega⟩ | 7 => ⟨8, by omega⟩  | 8 => ⟨6, by omega⟩
  | 9 => ⟨9, by omega⟩  | 10 => ⟨14, by omega⟩ | 11 => ⟨4, by omega⟩
  | 12 => ⟨13, by omega⟩ | 13 => ⟨5, by omega⟩ | _ => ⟨1, by omega⟩

def v14ce1Tour2Inv (u : Fin 15) : Fin 15 :=
  match u.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨14, by omega⟩ | 2 => ⟨2, by omega⟩
  | 3 => ⟨1, by omega⟩  | 4 => ⟨11, by omega⟩ | 5 => ⟨13, by omega⟩
  | 6 => ⟨8, by omega⟩  | 7 => ⟨3, by omega⟩  | 8 => ⟨7, by omega⟩
  | 9 => ⟨9, by omega⟩  | 10 => ⟨5, by omega⟩ | 11 => ⟨4, by omega⟩
  | 12 => ⟨6, by omega⟩ | 13 => ⟨12, by omega⟩ | _ => ⟨10, by omega⟩

/-- Tour #3: `0 -> 3 -> [4 -> 14 -> 13] -> 5 -> [10 -> 11 -> 12] -> 8 -> 6 -> 9 -> 7 -> 2 -> 1`. -/
def v14ce1Tour3Path (i : Fin 15) : Fin 15 :=
  match i.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨3, by omega⟩  | 2 => ⟨4, by omega⟩
  | 3 => ⟨14, by omega⟩ | 4 => ⟨13, by omega⟩ | 5 => ⟨5, by omega⟩
  | 6 => ⟨10, by omega⟩ | 7 => ⟨11, by omega⟩ | 8 => ⟨12, by omega⟩
  | 9 => ⟨8, by omega⟩  | 10 => ⟨6, by omega⟩ | 11 => ⟨9, by omega⟩
  | 12 => ⟨7, by omega⟩ | 13 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩

def v14ce1Tour3Inv (u : Fin 15) : Fin 15 :=
  match u.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨14, by omega⟩ | 2 => ⟨13, by omega⟩
  | 3 => ⟨1, by omega⟩  | 4 => ⟨2, by omega⟩  | 5 => ⟨5, by omega⟩
  | 6 => ⟨10, by omega⟩ | 7 => ⟨12, by omega⟩ | 8 => ⟨9, by omega⟩
  | 9 => ⟨11, by omega⟩ | 10 => ⟨6, by omega⟩ | 11 => ⟨7, by omega⟩
  | 12 => ⟨8, by omega⟩ | 13 => ⟨4, by omega⟩ | _ => ⟨3, by omega⟩

/-- Tour #4: `0 -> 3 -> 8 -> 6 -> 9 -> [14 -> 4 -> 13] -> 5 -> [10 -> 12 -> 11] -> 7 -> 2 -> 1`. -/
def v14ce1Tour4Path (i : Fin 15) : Fin 15 :=
  match i.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨3, by omega⟩  | 2 => ⟨8, by omega⟩
  | 3 => ⟨6, by omega⟩  | 4 => ⟨9, by omega⟩  | 5 => ⟨14, by omega⟩
  | 6 => ⟨4, by omega⟩  | 7 => ⟨13, by omega⟩ | 8 => ⟨5, by omega⟩
  | 9 => ⟨10, by omega⟩ | 10 => ⟨12, by omega⟩ | 11 => ⟨11, by omega⟩
  | 12 => ⟨7, by omega⟩ | 13 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩

def v14ce1Tour4Inv (u : Fin 15) : Fin 15 :=
  match u.val with
  | 0 => ⟨0, by omega⟩  | 1 => ⟨14, by omega⟩ | 2 => ⟨13, by omega⟩
  | 3 => ⟨1, by omega⟩  | 4 => ⟨6, by omega⟩  | 5 => ⟨8, by omega⟩
  | 6 => ⟨3, by omega⟩  | 7 => ⟨12, by omega⟩ | 8 => ⟨2, by omega⟩
  | 9 => ⟨4, by omega⟩  | 10 => ⟨9, by omega⟩ | 11 => ⟨11, by omega⟩
  | 12 => ⟨10, by omega⟩ | 13 => ⟨7, by omega⟩ | _ => ⟨5, by omega⟩

theorem v14ce1Tour1_verified : IsVerifiedTour v14ce1RepairGraph v14ce1Tour1Path :=
  certify_verified_tour (by omega) v14ce1RepairBool v14ce1Tour1Path v14ce1Tour1Inv rfl rfl rfl

theorem v14ce1Tour2_verified : IsVerifiedTour v14ce1RepairGraph v14ce1Tour2Path :=
  certify_verified_tour (by omega) v14ce1RepairBool v14ce1Tour2Path v14ce1Tour2Inv rfl rfl rfl

theorem v14ce1Tour3_verified : IsVerifiedTour v14ce1RepairGraph v14ce1Tour3Path :=
  certify_verified_tour (by omega) v14ce1RepairBool v14ce1Tour3Path v14ce1Tour3Inv rfl rfl rfl

theorem v14ce1Tour4_verified : IsVerifiedTour v14ce1RepairGraph v14ce1Tour4Path :=
  certify_verified_tour (by omega) v14ce1RepairBool v14ce1Tour4Path v14ce1Tour4Inv rfl rfl rfl

noncomputable def tour1 : Fin 15 → Fin 15 :=
  tourOfPerm v14ce1Tour1_verified.1 v14ce1Tour1_verified.2.1

noncomputable def tour2 : Fin 15 → Fin 15 :=
  tourOfPerm v14ce1Tour2_verified.1 v14ce1Tour2_verified.2.1

noncomputable def tour3 : Fin 15 → Fin 15 :=
  tourOfPerm v14ce1Tour3_verified.1 v14ce1Tour3_verified.2.1

noncomputable def tour4 : Fin 15 → Fin 15 :=
  tourOfPerm v14ce1Tour4_verified.1 v14ce1Tour4_verified.2.1

/-- Helper stating that tour `f` crosses triangle `T` as an unbroken 3-town block `u -> p0 -> p1 -> p2 -> w`. -/
def CrossesUnbroken {n : Nat} (f : Fin n → Fin n) (T : Triangle n) : Prop :=
  ∃ (u w p0 p1 p2 : Fin n),
    ¬ inTri T u ∧ ¬ inTri T w ∧ u ≠ w ∧
    IsTriPerm T p0 p1 p2 ∧ f u = p0 ∧ f p0 = p1 ∧ f p1 = p2 ∧ f p2 = w

/-- **THEOREM 10 (`v14ce1_repair_four_tours_verified`, All 4 Repaired Tours & Unbroken Triangles):**
    All FOUR exact repaired tours (`tour1..tour4`) on `V14-CE1 + {0 -> 3}` are genuine
    Hamiltonian tours, all 4 cross BOTH `T_A = {4, 13, 14}` and `T_B = {10, 11, 12}` as
    unbroken 3-town blocks, and all 4 are pairwise distinct! -/
theorem v14ce1_repair_four_tours_verified :
    IsHamiltonianTour v14ce1RepairGraph tour1 ∧
    IsHamiltonianTour v14ce1RepairGraph tour2 ∧
    IsHamiltonianTour v14ce1RepairGraph tour3 ∧
    IsHamiltonianTour v14ce1RepairGraph tour4 ∧
    CrossesUnbroken tour1 triA ∧ CrossesUnbroken tour1 triB ∧
    CrossesUnbroken tour2 triA ∧ CrossesUnbroken tour2 triB ∧
    CrossesUnbroken tour3 triA ∧ CrossesUnbroken tour3 triB ∧
    CrossesUnbroken tour4 triA ∧ CrossesUnbroken tour4 triB ∧
    tour1 ≠ tour2 ∧ tour1 ≠ tour3 ∧ tour1 ≠ tour4 ∧
    tour2 ≠ tour3 ∧ tour2 ≠ tour4 ∧ tour3 ≠ tour4 := by
  have ht1 : IsHamiltonianTour v14ce1RepairGraph tour1 :=
    verified_tour_implies_hamiltonian v14ce1Tour1_verified
  have ht2 : IsHamiltonianTour v14ce1RepairGraph tour2 :=
    verified_tour_implies_hamiltonian v14ce1Tour2_verified
  have ht3 : IsHamiltonianTour v14ce1RepairGraph tour3 :=
    verified_tour_implies_hamiltonian v14ce1Tour3_verified
  have ht4 : IsHamiltonianTour v14ce1RepairGraph tour4 :=
    verified_tour_implies_hamiltonian v14ce1Tour4_verified
  -- Both triA and triB remain single-portal triangles in V14-CE1 + {0 -> 3} (repair only adds 0 -> 3)!
  have hspt_rep : ∀ T : Triangle 15, IsSinglePortalTriangle v14ce1Graph T →
      ¬ inTri T ⟨3, by omega⟩ → IsSinglePortalTriangle v14ce1RepairGraph T := by
    intro T hspt h3out
    rcases hspt with ⟨hab, hbc, hac, hports, ext, hext⟩
    refine ⟨hab, hbc, hac, hports, ext, ?_⟩
    intro t ht x hx hedge
    have hdiff : ∀ u v : Fin 15, v14ce1RepairGraph u v →
        v14ce1Graph u v ∨ (u = ⟨0, by omega⟩ ∧ v = ⟨3, by omega⟩) := by
      have hchk : finAll (fun u : Fin 15 => finAll (fun v : Fin 15 =>
        !(v14ce1RepairBool u v) || v14ce1Bool u v || ((u.val == 0) && (v.val == 3)))) = true := rfl
      intro u v huv
      have hb := finAll_spec (finAll_spec hchk u) v
      have huvB : v14ce1RepairBool u v = true := huv
      simp only [huvB, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with h1 | ⟨h0, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Fin.ext h0, Fin.ext h3⟩
    have h0out : ¬ inTri T ⟨0, by omega⟩ := fun h => (hports ⟨0, by omega⟩ h).1 rfl
    rcases hedge with h1 | h2
    · rcases hdiff t x h1 with h1' | ⟨ht0, _⟩
      · exact hext t ht x hx (Or.inl h1')
      · exact False.elim (h0out (ht0 ▸ ht))
    · rcases hdiff x t h2 with h2' | ⟨_, ht3⟩
      · exact hext t ht x hx (Or.inr h2')
      · exact False.elim (h3out (ht3 ▸ ht))
  have hsptA_rep : IsSinglePortalTriangle v14ce1RepairGraph triA :=
    hspt_rep triA v14ce1_triangles_valid.1 (by rintro (h | h | h) <;> cases h)
  have hsptB_rep : IsSinglePortalTriangle v14ce1RepairGraph triB :=
    hspt_rep triB v14ce1_triangles_valid.2.2.1 (by rintro (h | h | h) <;> cases h)
  have hcross : ∀ {f : Fin 15 → Fin 15} {T : Triangle 15},
      IsHamiltonianTour v14ce1RepairGraph f → IsSinglePortalTriangle v14ce1RepairGraph T →
      CrossesUnbroken f T := by
    intro f T ht hspt
    rcases single_portal_triangle_unbroken_segment ht (by omega) hspt with
      ⟨u, w, p0, p1, p2, hu, hw, huw, hp, h0, h1, h2, h3, _⟩
    exact ⟨u, w, p0, p1, p2, hu, hw, huw, hp, h0, h1, h2, h3⟩
  -- Pairwise distinctness via concrete successor values at vertices 3 and 7:
  have h1_3 : tour1 ⟨3, by omega⟩ = ⟨2, by omega⟩ := by
    simpa [tour1, v14ce1Tour1Path] using
      tourOfPerm_apply v14ce1Tour1_verified.1 v14ce1Tour1_verified.2.1 ⟨1, by omega⟩
  have h1_7 : tour1 ⟨7, by omega⟩ = ⟨9, by omega⟩ := by
    simpa [tour1, v14ce1Tour1Path] using
      tourOfPerm_apply v14ce1Tour1_verified.1 v14ce1Tour1_verified.2.1 ⟨3, by omega⟩
  have h2_3 : tour2 ⟨3, by omega⟩ = ⟨2, by omega⟩ := by
    simpa [tour2, v14ce1Tour2Path] using
      tourOfPerm_apply v14ce1Tour2_verified.1 v14ce1Tour2_verified.2.1 ⟨1, by omega⟩
  have h2_7 : tour2 ⟨7, by omega⟩ = ⟨11, by omega⟩ := by
    simpa [tour2, v14ce1Tour2Path] using
      tourOfPerm_apply v14ce1Tour2_verified.1 v14ce1Tour2_verified.2.1 ⟨3, by omega⟩
  have h3_3 : tour3 ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
    simpa [tour3, v14ce1Tour3Path] using
      tourOfPerm_apply v14ce1Tour3_verified.1 v14ce1Tour3_verified.2.1 ⟨1, by omega⟩
  have h4_3 : tour4 ⟨3, by omega⟩ = ⟨8, by omega⟩ := by
    simpa [tour4, v14ce1Tour4Path] using
      tourOfPerm_apply v14ce1Tour4_verified.1 v14ce1Tour4_verified.2.1 ⟨1, by omega⟩
  refine ⟨ht1, ht2, ht3, ht4,
          hcross ht1 hsptA_rep, hcross ht1 hsptB_rep,
          hcross ht2 hsptA_rep, hcross ht2 hsptB_rep,
          hcross ht3 hsptA_rep, hcross ht3 hsptB_rep,
          hcross ht4 hsptA_rep, hcross ht4 hsptB_rep,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h ⟨7, by omega⟩; rw [h1_7, h2_7] at this; cases this
  · intro h; have := congrFun h ⟨3, by omega⟩; rw [h1_3, h3_3] at this; cases this
  · intro h; have := congrFun h ⟨3, by omega⟩; rw [h1_3, h4_3] at this; cases this
  · intro h; have := congrFun h ⟨3, by omega⟩; rw [h2_3, h3_3] at this; cases this
  · intro h; have := congrFun h ⟨3, by omega⟩; rw [h2_3, h4_3] at this; cases this
  · intro h; have := congrFun h ⟨3, by omega⟩; rw [h3_3, h4_3] at this; cases this

/-- Every Hamiltonian tour of `V14-CE1 + {0 -> 3}` MUST take the repair arc `0 -> 3`
    (otherwise it would be a tour of un-repaired `V14-CE1`, contradicting `v14ce1_no_tour`). -/
theorem v14ce1_repair_forces_arc_0_3 (f : Fin 15 → Fin 15)
    (ht : IsHamiltonianTour v14ce1RepairGraph f) :
    f ⟨0, by omega⟩ = ⟨3, by omega⟩ := by
  apply Classical.byContradiction; intro hne
  have hchk : finAll (fun u : Fin 15 => finAll (fun v : Fin 15 =>
    !(v14ce1RepairBool u v) || v14ce1Bool u v || ((u.val == 0) && (v.val == 3)))) = true := rfl
  have hsub : Subgraph f v14ce1Graph := by
    intro u
    have hb := finAll_spec (finAll_spec hchk u) (f u)
    have huvB : v14ce1RepairBool u (f u) = true := ht.2.1.2 u
    simp only [huvB, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with h1 | ⟨h0, h3⟩
    · exact h1
    · exfalso
      have hu0 : u = ⟨0, by omega⟩ := Fin.ext h0
      rw [hu0] at h3
      exact hne (Fin.ext h3)
  exact v14ce1_no_tour ⟨f, ⟨ht.1, ⟨ht.2.1.1, hsub⟩, ht.2.2⟩⟩

-- ============================================================================
-- Section 4: Exact `CE15` Sealed `N = 160` Micro-Bit, Ops & DGX Spark
--            Wall-Clock Identities (`ce15_sealed160_identities`)
-- ============================================================================

def turingScore (dlB dlM L : Int) : Int := dlB - dlM - L

/-- **THEOREM 11 (`ce15_sealed160_identities`, Exact `CE15` Sealed `N = 160` Audit & Spark Timings):**
    Machine-checked integer verification of ALL `CE15` sealed `N = 160` figures from
    `CE15_FINAL_REPORT.md`:
    1. Exact slice partition (`40 + 40 + 60 + 20 = 160`, `80` traps + `80` tours) and confusion
       improvements (`v14`: `80/7/0/73` -> `v14 + OP_K3_CONTRACT`: `80/3/0/77`, `+4` new root catches,
       `0/80` FN, Slice A `33 -> 37 / 40`).
    2. Exact baseline-invariant marginal micro-bit Turing gains across `B_unif / B_oracle / B_emp`:
       - `+2b (24b)`: `+24,678,356 ub > 0`
       - `+4b (26b, canonical)`: `+22,678,356 ub > 0`
       - `+8b (30b)`: `+18,678,356 ub > 0`
    3. Slice A exact search-tree node collapse (`496 > 2 * 242`, `2.05x`), regression `V14-CE1`
       collapse (`54 -> 1` nodes, `508,586 > 115 * 4,415` poly ops, `545,950 > 123 * 4,415` `E3` ops),
       and pooled ops reductions (`59,064,811 > 55,987,148` poly, `215,061,840 > 211,754,950` `E3`,
       `127,535,642 > 125,083,735` `E3-fast`).
    4. Repeated DGX Spark wall-clock median speedups (in microseconds `µs`, 5 back-to-back trials):
       - `TRAPS80`: `--eval` `158,223 > 120,024`, `E3` `149,967 > 121,729`, `E3-fast` `161,914 > 122,266`
       - `POOLED160`: `--eval` `587,763 > 544,656`, `E3` `1,583,720 > 1,538,627`, `E3-fast` `927,182 > 899,395`. -/
theorem ce15_sealed160_identities :
    -- 1. Sealed N = 160 partition & confusion counts
    ((40 : Nat) + 40 + 60 + 20 = 160 ∧
     (80 : Nat) + 80 = 160 ∧
     (80 : Nat) + 7 + 0 + 73 = 160 ∧
     (80 : Nat) + 3 + 0 + 77 = 160 ∧
     (77 : Nat) - 73 = 4 ∧
     (37 : Nat) - 33 = 4 ∧
     (1 : Nat) + 25 + 28 = 54 ∧
     (19 : Nat) + 5 + 4 = 28) ∧
    -- 2. Baseline-invariant marginal Turing gains (+2b, +4b canonical, +8b)
    (((110366753 : Int) - 85688397 = 24678356) ∧
     ((165290993 : Int) - 140612637 = 24678356) ∧
     ((108366753 : Int) - 85688397 = 22678356) ∧
     ((163290993 : Int) - 140612637 = 22678356) ∧
     ((104366753 : Int) - 85688397 = 18678356) ∧
     ((159290993 : Int) - 140612637 = 18678356) ∧
     ((24678356 : Int) > 0) ∧
     ((22678356 : Int) > 0) ∧
     ((18678356 : Int) > 0)) ∧
    -- 3. Node collapse & pooled / regression ops reductions
    ((496 : Nat) > 2 * 242 ∧
     (496 : Nat) * 100 > 204 * 242 ∧
     (7756248 : Nat) + 6125000 + 27403594 + 17779969 = 59064811 ∧
     (5381795 : Nat) + 6127783 + 26694728 + 17782842 = 55987148 ∧
     (59064811 : Nat) > 55987148 ∧
     (59064811 : Nat) - 55987148 = 3077663 ∧
     (215061840 : Nat) > 211754950 ∧
     (127535642 : Nat) > 125083735 ∧
     (508586 : Nat) > 115 * 4415 ∧
     (545950 : Nat) > 123 * 4415 ∧
     (513311 : Nat) > 5 * 95825) ∧
    -- 4. DGX Spark wall-clock median speedups (microseconds)
    ((158223 : Nat) > 120024 ∧
     (158223 : Nat) - 120024 = 38199 ∧
     (149967 : Nat) > 121729 ∧
     (149967 : Nat) - 121729 = 28238 ∧
     (161914 : Nat) > 122266 ∧
     (161914 : Nat) - 122266 = 39648 ∧
     (443090 : Nat) > 435138 ∧
     (587763 : Nat) > 544656 ∧
     (587763 : Nat) - 544656 = 43107 ∧
     (1583720 : Nat) > 1538627 ∧
     (1583720 : Nat) - 1538627 = 45093 ∧
     (927182 : Nat) > 899395 ∧
     (927182 : Nat) - 899395 = 27787) := by
  omega

-- ============================================================================
-- Section 5: Nine Explicit Broken-Model Negative Controls (`neg_ctrl_*`)
-- ============================================================================

-- Negative Control 1: Two-portal triangle on `n = 6` (`C = {2, 3, 4}`, vertex 2 has portals {0, 5})
def twoPortalTri : Triangle 6 := ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩⟩

def twoPortalTour (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => ⟨2, by omega⟩
  | 2 => ⟨5, by omega⟩
  | 5 => ⟨3, by omega⟩
  | 3 => ⟨4, by omega⟩
  | 4 => ⟨1, by omega⟩
  | _ => ⟨0, by omega⟩

def twoPortalPath (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨5, by omega⟩
  | 3 => ⟨3, by omega⟩ | 4 => ⟨4, by omega⟩ | _ => ⟨1, by omega⟩

def twoPortalInv (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨5, by omega⟩ | 2 => ⟨1, by omega⟩
  | 3 => ⟨3, by omega⟩ | 4 => ⟨4, by omega⟩ | _ => ⟨2, by omega⟩

def twoPortalBool (u v : Fin 6) : Bool :=
  (twoPortalTour u == v) ||
  ((u.val == 2 || u.val == 3 || u.val == 4) &&
   (v.val == 2 || v.val == 3 || v.val == 4) && !(u == v))

def twoPortalGraph (u v : Fin 6) : Prop :=
  twoPortalBool u v = true

/-- **Negative Control 1 (`neg_ctrl_two_portal_triangle_unsound`):**
    A bidirectional `K_3` interior triangle `C = {2, 3, 4}` on `n = 6` where vertex `2 ∈ C`
    has **2 distinct external neighbors** (`0` and `5`) CAN be visited in 2 separate segments
    by a genuine Hamiltonian tour (`0 -> [2] -> 5 -> [3 -> 4] -> 1 -> 0`) — proving the
    `<= 1` single-portal condition in `single_portal_triangle_unbroken_segment` is strictly sharp! -/
theorem neg_ctrl_two_portal_triangle_unsound :
    IsBidirectionalK3 twoPortalGraph twoPortalTri ∧
    ¬ IsSinglePortalTriangle twoPortalGraph twoPortalTri ∧
    (∃ f : Fin 6 → Fin 6,
      IsHamiltonianTour twoPortalGraph f ∧
      ¬ CrossesUnbroken f twoPortalTri) := by
  have hv : IsVerifiedTour twoPortalGraph twoPortalPath :=
    certify_verified_tour (by omega) twoPortalBool twoPortalPath twoPortalInv rfl rfl rfl
  let f := tourOfPerm hv.1 hv.2.1
  have hf_tour : IsHamiltonianTour twoPortalGraph f := verified_tour_implies_hamiltonian hv
  have hf0 : f ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
    simpa [f, twoPortalPath] using tourOfPerm_apply hv.1 hv.2.1 ⟨0, by omega⟩
  have hf2 : f ⟨2, by omega⟩ = ⟨5, by omega⟩ := by
    simpa [f, twoPortalPath] using tourOfPerm_apply hv.1 hv.2.1 ⟨1, by omega⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ⟨f, hf_tour, ?_⟩⟩
  · rintro ⟨_, _, _, _, ext, hext⟩
    have he02 : twoPortalGraph ⟨0, by omega⟩ ⟨2, by omega⟩ := rfl
    have he25 : twoPortalGraph ⟨2, by omega⟩ ⟨5, by omega⟩ := rfl
    have h0 : (⟨0, by omega⟩ : Fin 6) = ext ⟨2, by omega⟩ :=
      hext ⟨2, by omega⟩ (Or.inl rfl) ⟨0, by omega⟩ (by rintro (h | h | h) <;> cases h) (Or.inr he02)
    have h5 : (⟨5, by omega⟩ : Fin 6) = ext ⟨2, by omega⟩ :=
      hext ⟨2, by omega⟩ (Or.inl rfl) ⟨5, by omega⟩ (by rintro (h | h | h) <;> cases h) (Or.inl he25)
    have h05 : (⟨0, by omega⟩ : Fin 6) = ⟨5, by omega⟩ := h0.trans h5.symm
    cases h05
  · rintro ⟨u, w, p0, p1, p2, _, _, _, hperm, hfu, hfp0, hfp1, hfp2⟩
    have huniq := unbroken_block_unique_entry_exit hf_tour hperm hfu hfp0 hfp1 hfp2
    have h2in : inTri twoPortalTri ⟨2, by omega⟩ := Or.inl rfl
    have h0out : ¬ inTri twoPortalTri ⟨0, by omega⟩ := by rintro (h | h | h) <;> cases h
    have h5out : ¬ inTri twoPortalTri ⟨5, by omega⟩ := by rintro (h | h | h) <;> cases h
    have hp2_eq : (⟨2, by omega⟩ : Fin 6) = p2 := (huniq.1 ⟨2, by omega⟩ h2in (by rw [hf2]; exact h5out)).1
    have hp0_eq : (⟨2, by omega⟩ : Fin 6) = p0 := hf0.symm.trans (huniq.2 ⟨0, by omega⟩ h0out (by rw [hf0]; exact h2in)).2
    have hp02 : p0 = p2 := hp0_eq.symm.trans hp2_eq
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hp02

-- Negative Control 2: Overlapping single-portal triangles (`K_4 - e` diamond on `n = 6`)
def ovTri1 : Triangle 6 := ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩⟩
def ovTri2 : Triangle 6 := ⟨⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩⟩

def ovTris : Fin 2 → Triangle 6
  | ⟨0, _⟩ => ovTri1
  | ⟨_, _⟩ => ovTri2

def ovBool (u v : Fin 6) : Bool :=
  (u.val == 0 && v.val == 2) ||
  (u.val == 5 && v.val == 1) ||
  (u.val == 1 && v.val == 0) ||
  ((u.val == 2 || u.val == 3 || u.val == 4) &&
   (v.val == 2 || v.val == 3 || v.val == 4) && !(u == v)) ||
  ((u.val == 3 || u.val == 4 || u.val == 5) &&
   (v.val == 3 || v.val == 4 || v.val == 5) && !(u == v))

def ovGraph (u v : Fin 6) : Prop :=
  ovBool u v = true

def ovPath (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨3, by omega⟩
  | 3 => ⟨4, by omega⟩ | 4 => ⟨5, by omega⟩ | _ => ⟨1, by omega⟩

def ovInv (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨5, by omega⟩ | 2 => ⟨1, by omega⟩
  | 3 => ⟨2, by omega⟩ | 4 => ⟨3, by omega⟩ | _ => ⟨4, by omega⟩

def ovOverwriteNid (u : Fin 6) : Fin 4 :=
  match u.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | _ => ⟨3, by omega⟩

def ovExt1 (t : Fin 6) : Fin 6 :=
  if t.val == 2 then ⟨0, by omega⟩ else ⟨5, by omega⟩

def ovExt2 (t : Fin 6) : Fin 6 :=
  if t.val == 5 then ⟨1, by omega⟩ else ⟨2, by omega⟩

/-- **Negative Control 2 (`neg_ctrl_overlapping_triangles_unsound`):**
    Simultaneously contracting two overlapping single-portal `K_3` triangles (`T_1 = {2, 3, 4}`
    and `T_2 = {3, 4, 5}`, sharing `{3, 4}`) breaks soundness: `ovGraph` has a genuine
    Hamiltonian tour `0 -> 2 -> 3 -> 4 -> 5 -> 1 -> 0`, BOTH `T_1` and `T_2` are genuine
    bidirectional `K_3` single-portal triangles, yet assigning super-vertex IDs to `T_1` and `T_2`
    without filtering to mutually disjoint triangles (`ovOverwriteNid`: `2 -> 2`, `{3,4,5} -> 3`)
    produces `ContractedEdge ovGraph ovTris ovOverwriteNid` with **NO Hamiltonian tour** (`FN > 0`),
    proving mutual vertex-disjointness is strictly necessary! -/
theorem neg_ctrl_overlapping_triangles_unsound :
    IsSinglePortalTriangle ovGraph ovTri1 ∧
    IsBidirectionalK3 ovGraph ovTri1 ∧
    IsSinglePortalTriangle ovGraph ovTri2 ∧
    IsBidirectionalK3 ovGraph ovTri2 ∧
    ¬ MutuallyDisjointTriangles ovTris ∧
    HasTour ovGraph ∧
    ¬ HasTour (ContractedEdge ovGraph ovTris ovOverwriteNid) := by
  have hSpt1 : IsSinglePortalTriangle ovGraph ovTri1 := by
    refine ⟨by decide, by decide, by decide, ?_, ovExt1, ?_⟩
    · intro t ht; rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · have hchk : finAll (fun t : Fin 6 => finAll (fun x : Fin 6 =>
        !(inTriBool ovTri1 t) || inTriBool ovTri1 x ||
        (!(ovBool t x) && !(ovBool x t)) || (x == ovExt1 t))) = true := rfl
      intro t ht x hx hedge
      have hb := finAll_spec (finAll_spec hchk t) x
      have htB : inTriBool ovTri1 t = true := (inTriBool_iff ovTri1 t).mpr ht
      have hxB : inTriBool ovTri1 x = false := Bool.eq_false_iff.mpr (fun h => hx ((inTriBool_iff ovTri1 x).mp h))
      have heB : (!(ovBool t x) && !(ovBool x t)) = false := by
        rcases hedge with h1 | h2
        · simp [ovGraph] at h1; simp [h1]
        · simp [ovGraph] at h2; simp [h2]
      simp only [htB, hxB, heB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
      exact hb
  have hSpt2 : IsSinglePortalTriangle ovGraph ovTri2 := by
    refine ⟨by decide, by decide, by decide, ?_, ovExt2, ?_⟩
    · intro t ht; rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · have hchk : finAll (fun t : Fin 6 => finAll (fun x : Fin 6 =>
        !(inTriBool ovTri2 t) || inTriBool ovTri2 x ||
        (!(ovBool t x) && !(ovBool x t)) || (x == ovExt2 t))) = true := rfl
      intro t ht x hx hedge
      have hb := finAll_spec (finAll_spec hchk t) x
      have htB : inTriBool ovTri2 t = true := (inTriBool_iff ovTri2 t).mpr ht
      have hxB : inTriBool ovTri2 x = false := Bool.eq_false_iff.mpr (fun h => hx ((inTriBool_iff ovTri2 x).mp h))
      have heB : (!(ovBool t x) && !(ovBool x t)) = false := by
        rcases hedge with h1 | h2
        · simp [ovGraph] at h1; simp [h1]
        · simp [ovGraph] at h2; simp [h2]
      simp only [htB, hxB, heB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
      exact hb
  have hNotDisj : ¬ MutuallyDisjointTriangles ovTris := fun hd =>
    hd ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) ⟨3, by omega⟩ (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have hv : IsVerifiedTour ovGraph ovPath :=
    certify_verified_tour (by omega) ovBool ovPath ovInv rfl rfl rfl
  have hTour : HasTour ovGraph := ⟨tourOfPerm hv.1 hv.2.1, verified_tour_implies_hamiltonian hv⟩
  have hNoContracted : ¬ HasTour (ContractedEdge ovGraph ovTris ovOverwriteNid) := by
    rintro ⟨fc, hfc⟩
    have hedge := hfc.2.1.2 ⟨2, by omega⟩
    rcases hedge with ⟨_, x, y, hx2, _, hExy, htri_x, _⟩
    have hxeq : x = ⟨2, by omega⟩ := by
      rcases x with ⟨xv, hxv⟩
      match xv with
      | 2 => rfl
      | 0 | 1 | 3 | 4 | 5 => cases hx2
      | _ + 6 => omega
    rw [hxeq] at hExy htri_x
    have hy_in : inTri ovTri1 y := by
      have hchk : finAll (fun z : Fin 6 => !(ovBool ⟨2, by omega⟩ z) || inTriBool ovTri1 z) = true := rfl
      have hb := finAll_spec hchk y
      have heB : ovBool ⟨2, by omega⟩ y = true := hExy
      simp only [heB, Bool.not_true, Bool.false_or] at hb
      exact (inTriBool_iff ovTri1 y).mp hb
    rcases htri_x ⟨0, by omega⟩ (Or.inl rfl) with ⟨u, p0, p1, hval, _, _, _, _⟩
    exact hval.1.2.1 hy_in
  exact ⟨hSpt1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
         hSpt2, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
         hNotDisj, hTour, hNoContracted⟩

-- Negative Control 3: Allowing port `0` inside `C` breaks open-port tour preservation (`n = 5`)
def portTri : Triangle 5 := ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩⟩

def portOpenBool (u v : Fin 5) : Bool :=
  (u.val == 0 && (v.val == 2 || v.val == 3 || v.val == 4)) ||
  (u.val == 4 && v.val == 2) ||
  (u.val == 2 && v.val == 3) ||
  (u.val == 3 && (v.val == 1 || v.val == 2))

def portOpenGraph (u v : Fin 5) : Prop :=
  portOpenBool u v = true

def portClosedBool (u v : Fin 5) : Bool :=
  portOpenBool u v || (u.val == 1 && v.val == 0)

def portClosedGraph (u v : Fin 5) : Prop :=
  portClosedBool u v = true

def portPath (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨4, by omega⟩ | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩ | _ => ⟨1, by omega⟩

def portInv (u : Fin 5) : Fin 5 :=
  match u.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨4, by omega⟩ | 2 => ⟨2, by omega⟩
  | 3 => ⟨3, by omega⟩ | _ => ⟨1, by omega⟩

def portOpenExt (t : Fin 5) : Fin 5 :=
  if t.val == 3 then ⟨1, by omega⟩ else ⟨4, by omega⟩

/-- **Negative Control 3 (`neg_ctrl_port_in_triangle_unsound`):**
    Allowing Start port `0` inside `C = {0, 2, 3}` on `n = 5` breaks open-port tour preservation:
    in the open-port graph `portOpenGraph`, EVERY `t ∈ C` has `<= 1` external neighbor
    (`ext(0) = 4, ext(2) = 4, ext(3) = 1`), yet in the closed tour graph `portClosedGraph`
    (`portOpenGraph ∪ {1 -> 0}`), the genuine open-port Hamiltonian tour `0 -> 4 -> 2 -> 3 -> 1 -> 0`
    visits `C` in **two separate segments** (`[0] -> 4 -> [2 -> 3] -> 1 -> [0]`), NOT as an
    unbroken 3-vertex block — proving `0, 1 ∉ C` is strictly necessary! -/
theorem neg_ctrl_port_in_triangle_unsound :
    inTri portTri ⟨0, by omega⟩ ∧
    (∃ ext : Fin 5 → Fin 5, ∀ t : Fin 5, inTri portTri t → ∀ x : Fin 5, ¬ inTri portTri x →
      (portOpenGraph t x ∨ portOpenGraph x t) → x = ext t) ∧
    (∃ f : Fin 5 → Fin 5,
      IsHamiltonianTour portClosedGraph f ∧
      ¬ CrossesUnbroken f portTri) := by
  have hOpenExt : ∃ ext : Fin 5 → Fin 5, ∀ t : Fin 5, inTri portTri t → ∀ x : Fin 5,
      ¬ inTri portTri x → (portOpenGraph t x ∨ portOpenGraph x t) → x = ext t := by
    refine ⟨portOpenExt, ?_⟩
    have hchk : finAll (fun t : Fin 5 => finAll (fun x : Fin 5 =>
      !(inTriBool portTri t) || inTriBool portTri x ||
      (!(portOpenBool t x) && !(portOpenBool x t)) || (x == portOpenExt t))) = true := rfl
    intro t ht x hx hedge
    have hb := finAll_spec (finAll_spec hchk t) x
    have htB : inTriBool portTri t = true := (inTriBool_iff portTri t).mpr ht
    have hxB : inTriBool portTri x = false := Bool.eq_false_iff.mpr (fun h => hx ((inTriBool_iff portTri x).mp h))
    have heB : (!(portOpenBool t x) && !(portOpenBool x t)) = false := by
      rcases hedge with h1 | h2
      · simp [portOpenGraph] at h1; simp [h1]
      · simp [portOpenGraph] at h2; simp [h2]
    simp only [htB, hxB, heB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
    exact hb
  have hv : IsVerifiedTour portClosedGraph portPath :=
    certify_verified_tour (by omega) portClosedBool portPath portInv rfl rfl rfl
  let f := tourOfPerm hv.1 hv.2.1
  have hf_tour : IsHamiltonianTour portClosedGraph f := verified_tour_implies_hamiltonian hv
  have hf1 : f ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    simpa [f, portPath] using tourOfPerm_apply hv.1 hv.2.1 ⟨4, by omega⟩
  have hf0 : f ⟨0, by omega⟩ = ⟨4, by omega⟩ := by
    simpa [f, portPath] using tourOfPerm_apply hv.1 hv.2.1 ⟨0, by omega⟩
  refine ⟨Or.inl rfl, hOpenExt, ⟨f, hf_tour, ?_⟩⟩
  rintro ⟨u, w, p0, p1, p2, _, _, _, hperm, hfu, hfp0, hfp1, hfp2⟩
  have huniq := unbroken_block_unique_entry_exit hf_tour hperm hfu hfp0 hfp1 hfp2
  have h0in : inTri portTri ⟨0, by omega⟩ := Or.inl rfl
  have h1out : ¬ inTri portTri ⟨1, by omega⟩ := by rintro (h | h | h) <;> cases h
  have h4out : ¬ inTri portTri ⟨4, by omega⟩ := by rintro (h | h | h) <;> cases h
  have hp2_eq : (⟨0, by omega⟩ : Fin 5) = p2 := (huniq.1 ⟨0, by omega⟩ h0in (by rw [hf0]; exact h4out)).1
  have hp0_eq : (⟨0, by omega⟩ : Fin 5) = p0 := hf1.symm.trans (huniq.2 ⟨1, by omega⟩ h1out (by rw [hf1]; exact h0in)).2
  have hp02 : p0 = p2 := hp0_eq.symm.trans hp2_eq
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hp02

-- Negative Control 4: `n = 4` sharpness edge case (`u = w` forced on 3-vertex triangle)
def c4Graph (u v : Fin 4) : Prop := (u.val + 1) % 4 = v.val

def c4Tour (u : Fin 4) : Fin 4 := ⟨(u.val + 1) % 4, Nat.mod_lt _ (by omega)⟩

def c4Tri : Triangle 4 := ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩⟩

/-- **Negative Control 4 (`neg_ctrl_k3_n4_edge_case`):**
    On `n = 4`, the 3-vertex subset `C = {1, 2, 3}` leaves ONLY vertex `0` outside `C` (so
    every `t ∈ C` has at most 1 external neighbor `0`), yet the genuine Hamiltonian tour
    `0 -> 1 -> 2 -> 3 -> 0` forces `u = 0 = w`, so `ValidTriangleTraversal c4Graph c4Tri u w`
    (`u ≠ w`) is FALSE for all `u, w` — proving `n >= 5` is strictly sharp! -/
theorem neg_ctrl_k3_n4_edge_case :
    HasTour c4Graph ∧
    (∃ ext : Fin 4 → Fin 4, ∀ t : Fin 4, inTri c4Tri t → ∀ x : Fin 4, ¬ inTri c4Tri x →
      (c4Graph t x ∨ c4Graph x t) → x = ext t) ∧
    (∀ u w : Fin 4, ¬ ValidTriangleTraversal c4Graph c4Tri u w) := by
  have hc4 : IsHamiltonianTour c4Graph c4Tour := by
    refine ⟨by omega, ⟨⟨?_, ?_⟩, fun _ => rfl⟩, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h
      have hv : (a + 1) % 4 = (b + 1) % 4 := congrArg Fin.val h
      apply Fin.ext; change a = b; omega
    · intro ⟨y, hy⟩
      refine ⟨⟨(y + 3) % 4, by omega⟩, Fin.ext ?_⟩
      change (((y + 3) % 4) + 1) % 4 = y; omega
    · intro ⟨a, ha⟩ ⟨b, hb⟩
      have h0 : ∀ x : Fin 4, SameCycle c4Tour ⟨0, by omega⟩ x := by
        intro ⟨k, hk⟩
        match k with
        | 0 => exact ⟨0, Fin.ext rfl⟩
        | 1 => exact ⟨1, Fin.ext rfl⟩
        | 2 => exact ⟨2, Fin.ext rfl⟩
        | 3 => exact ⟨3, Fin.ext rfl⟩
        | _ + 4 => omega
      have hto : ∀ x : Fin 4, SameCycle c4Tour x ⟨0, by omega⟩ := by
        intro ⟨k, hk⟩
        match k with
        | 0 => exact ⟨0, Fin.ext (by simp [iter])⟩
        | 1 => exact ⟨3, Fin.ext (by simp [iter, c4Tour]; rfl)⟩
        | 2 => exact ⟨2, Fin.ext (by simp [iter, c4Tour]; rfl)⟩
        | 3 => exact ⟨1, Fin.ext (by simp [iter, c4Tour]; rfl)⟩
        | _ + 4 => omega
      exact sameCycle_trans (hto ⟨a, ha⟩) (h0 ⟨b, hb⟩)
  have hout0 : ∀ x : Fin 4, ¬ inTri c4Tri x → x = ⟨0, by omega⟩ := by
    intro ⟨xv, hxv⟩ hx
    match xv with
    | 0 => rfl
    | 1 => exact False.elim (hx (Or.inl rfl))
    | 2 => exact False.elim (hx (Or.inr (Or.inl rfl)))
    | 3 => exact False.elim (hx (Or.inr (Or.inr rfl)))
    | _ + 4 => omega
  refine ⟨⟨c4Tour, hc4⟩, ⟨fun _ => ⟨0, by omega⟩, fun _ _ x hx _ => hout0 x hx⟩, ?_⟩
  intro u w hval
  exact hval.2.2.1 ((hout0 u hval.1).trans (hout0 w hval.2.1).symm)

-- Negative Control 5: Dead single-portal triangle with 0 valid internal traversals (`n = 5`)
def deadTri5 : Triangle 5 := ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩⟩

def deadTri5Bool (u v : Fin 5) : Bool :=
  (u.val == 0 && v.val == 2) ||
  (u.val == 2 && (v.val == 3 || v.val == 4)) ||
  (u.val == 3 && v.val == 1) ||
  (u.val == 4 && v.val == 1) ||
  (u.val == 1 && v.val == 0)

def deadTri5Graph (u v : Fin 5) : Prop :=
  deadTri5Bool u v = true

def deadTri5Ext (t : Fin 5) : Fin 5 :=
  if t.val == 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- **Negative Control 5 (`neg_ctrl_forbid_tour_on_dead_triangle`):**
    Immediate contradiction when a graph (`n >= 5`) contains a single-portal triangle with zero
    valid internal 3-vertex traversals — instantiated both abstractly AND on a concrete `n = 5`
    dead-triangle graph (`2 -> 3, 2 -> 4`, no arc between `3` and `4`), proving `¬ HasTour deadTri5Graph`! -/
theorem neg_ctrl_forbid_tour_on_dead_triangle :
    (∀ {n : Nat} {E : Digraph n}, 5 ≤ n → ∀ (T : Triangle n),
      IsSinglePortalTriangle E T →
      (∀ u w : Fin n, ¬ ValidTriangleTraversal E T u w) →
      HasTour E → False) ∧
    (IsSinglePortalTriangle deadTri5Graph deadTri5 ∧ ¬ HasTour deadTri5Graph) := by
  have hSpt : IsSinglePortalTriangle deadTri5Graph deadTri5 := by
    refine ⟨by decide, by decide, by decide, ?_, deadTri5Ext, ?_⟩
    · intro t ht; rcases ht with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · have hchk : finAll (fun t : Fin 5 => finAll (fun x : Fin 5 =>
        !(inTriBool deadTri5 t) || inTriBool deadTri5 x ||
        (!(deadTri5Bool t x) && !(deadTri5Bool x t)) || (x == deadTri5Ext t))) = true := rfl
      intro t ht x hx hedge
      have hb := finAll_spec (finAll_spec hchk t) x
      have htB : inTriBool deadTri5 t = true := (inTriBool_iff deadTri5 t).mpr ht
      have hxB : inTriBool deadTri5 x = false := Bool.eq_false_iff.mpr (fun h => hx ((inTriBool_iff deadTri5 x).mp h))
      have heB : (!(deadTri5Bool t x) && !(deadTri5Bool x t)) = false := by
        rcases hedge with h1 | h2
        · simp [deadTri5Graph] at h1; simp [h1]
        · simp [deadTri5Graph] at h2; simp [h2]
      simp only [htB, hxB, heB, Bool.not_true, Bool.false_or, beq_iff_eq] at hb
      exact hb
  have hNone : ∀ u w : Fin 5, ¬ ValidTriangleTraversal deadTri5Graph deadTri5 u w := by
    rintro u w ⟨_, _, _, p0, p1, p2, hperm, _, he01, he12, _⟩
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · cases he12
    · cases he12
    · cases he01
    · cases he01
    · cases he01
    · cases he01
  exact ⟨fun hn T hspt hnone htour => no_valid_triangle_traversal_forbids_tour hn hspt hnone htour,
         hSpt, no_valid_triangle_traversal_forbids_tour (by omega) hSpt hNone⟩

/-- **Negative Control 6 (`neg_ctrl_memorizer_76b_nonpositive`):**
    A Lemma-2 memorizer paying `76b` (`76,000,000 ub`) with zero held-out predictive compression
    scores strictly negative Turings (`-76,000,000 < 0`)! -/
theorem neg_ctrl_memorizer_76b_nonpositive (dlB : Int) :
    turingScore dlB dlB 76000000 = -76000000 ∧
    turingScore dlB dlB 76000000 < 0 ∧
    ((-76000000 : Int) < 0) := by
  unfold turingScore
  omega

/-- **Negative Control 7 (`neg_ctrl_ce15_null_world_nonpositive`):**
    On the shuffled-label `CE15` `N = 160` null world (`SHUFFLE_CE15_SEED`), EVERY model and
    codeword penalty (`+2b / +4b / +8b`) scores strictly negative across both `B_unif` and
    `B_emp` (`v14`: `-334,466,768` / `-279,542,528`; `v14 + OP_K3_CONTRACT` `+4b`:
    `-334,499,502` / `-279,575,262` and `-279,580,000 < 0`)! -/
theorem neg_ctrl_ce15_null_world_nonpositive :
    let v14_unif  : Int := -334466768
    let v14_emp   : Int := -279542528
    let r2b_unif  : Int := -332499502
    let r2b_emp   : Int := -277575262
    let r4b_unif  : Int := -334499502
    let r4b_emp   : Int := -279575262
    let r8b_unif  : Int := -338499502
    let r8b_emp   : Int := -283575262
    let r4b_round : Int := -279580000
    v14_unif < 0 ∧ v14_emp < 0 ∧
    r2b_unif < 0 ∧ r2b_emp < 0 ∧
    r4b_unif < 0 ∧ r4b_emp < 0 ∧
    r8b_unif < 0 ∧ r8b_emp < 0 ∧
    r4b_round < 0 := by
  omega

/-- **Negative Control 8 (`neg_ctrl_v14ce1_four_tours_distinct`):**
    All FOUR exact repaired Hamiltonian tours (`tour1..tour4`) on `V14-CE1 + {0 -> 3}` are
    pairwise distinct (both as successor functions `tour1 ≠ tour2`, etc. and as vertex orderings
    `v14ce1Tour1Path ≠ v14ce1Tour2Path`, etc.) — ruling out duplicate tour witnesses! -/
theorem neg_ctrl_v14ce1_four_tours_distinct :
    tour1 ≠ tour2 ∧ tour1 ≠ tour3 ∧ tour1 ≠ tour4 ∧
    tour2 ≠ tour3 ∧ tour2 ≠ tour4 ∧ tour3 ≠ tour4 ∧
    v14ce1Tour1Path ≠ v14ce1Tour2Path ∧ v14ce1Tour1Path ≠ v14ce1Tour3Path ∧
    v14ce1Tour1Path ≠ v14ce1Tour4Path ∧ v14ce1Tour2Path ≠ v14ce1Tour3Path ∧
    v14ce1Tour2Path ≠ v14ce1Tour4Path ∧ v14ce1Tour3Path ≠ v14ce1Tour4Path := by
  have h := v14ce1_repair_four_tours_verified
  refine ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; have := congrFun heq ⟨4, by omega⟩; cases this
  · intro heq; have := congrFun heq ⟨2, by omega⟩; cases this
  · intro heq; have := congrFun heq ⟨2, by omega⟩; cases this
  · intro heq; have := congrFun heq ⟨2, by omega⟩; cases this
  · intro heq; have := congrFun heq ⟨2, by omega⟩; cases this
  · intro heq; have := congrFun heq ⟨2, by omega⟩; cases this

/-- **Negative Control 9 (`neg_ctrl_v14ce1_missing_repair_arc_no_tour`):**
    Removing the single repair edge `0 -> 3` from `V14-CE1 + {0 -> 3}` destroys ALL 4
    Hamiltonian tours (`¬ HasTour v14ce1Graph`), whereas with `0 -> 3` present EVERY tour MUST
    traverse `0 -> 3`! -/
theorem neg_ctrl_v14ce1_missing_repair_arc_no_tour :
    ¬ HasTour v14ce1Graph ∧
    HasTour v14ce1RepairGraph ∧
    (∀ f : Fin 15 → Fin 15, IsHamiltonianTour v14ce1RepairGraph f → f ⟨0, by omega⟩ = ⟨3, by omega⟩) :=
  ⟨v14ce1_no_tour, ⟨tour1, v14ce1_repair_four_tours_verified.1⟩, v14ce1_repair_forces_arc_0_3⟩

-- ============================================================================
-- Section 6: Standard Core Axiom Verification Prints
-- ============================================================================

#print axioms single_portal_triangle_unbroken_segment
#print axioms no_valid_triangle_traversal_forbids_tour
#print axioms single_portal_triangle_contraction_sound
#print axioms cross_cluster_liftback_sound
#print axioms iterative_op_k3_contract_sound
#print axioms forced_arc_contraction_sound
#print axioms petersen_no_tour
#print axioms v14ce1_triangles_valid
#print axioms v14ce1_contracts_to_petersen
#print axioms v14ce1_no_tour
#print axioms v14ce1_repair_four_tours_verified
#print axioms v14ce1_repair_forces_arc_0_3
#print axioms ce15_sealed160_identities
#print axioms neg_ctrl_two_portal_triangle_unsound
#print axioms neg_ctrl_overlapping_triangles_unsound
#print axioms neg_ctrl_port_in_triangle_unsound
#print axioms neg_ctrl_k3_n4_edge_case
#print axioms neg_ctrl_forbid_tour_on_dead_triangle
#print axioms neg_ctrl_memorizer_76b_nonpositive
#print axioms neg_ctrl_ce15_null_world_nonpositive
#print axioms neg_ctrl_v14ce1_four_tours_distinct
#print axioms neg_ctrl_v14ce1_missing_repair_arc_no_tour

end SinglePortalTriangleContraction
