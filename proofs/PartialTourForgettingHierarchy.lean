/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/ham_tour_discovery/merge_quotient/MergeQuotientSoundness.lean

Formal Lean 4 verification of partial-tour merge quotient soundness, exact state-count bounds,
and broken-model negative controls for directed Hamiltonian cycle (open-port convention).

Model-to-system link:
- Mirrors `experiments/ham_tour_discovery/merge_quotient/merge_solver.om` and `ce_hunt.om`:
  open-port digraph on `Fin n` with designated start `0`, finish `1`, interior `I = {v | 2 ≤ v}`,
  closing outside road `1 -> 0`.
- Negative controls formalize the exact global-minimum counterexamples discovered by `ce_hunt.om`
  across all 1,056,896 open-port digraphs on n ∈ {4, 5, 6}:
    1) R_DEG minimal CE:         n=5, |E|=6,  adj = [24, 0, 24, 4, 2]
    2) R_ORBIT_COUNT minimal CE: n=6, |E|=10, adj = [12, 0, 48, 48, 10, 6]
- Zero `sorry`, zero `native_decide`, standard core axioms only (`#print axioms` checked).
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Basic

namespace MergeQuotient

/-- Open-port directed graph on `Fin n` (n ≥ 2) with designated start `0` and finish `1`. -/
structure OpenDigraph (n : Nat) where
  edge : Fin n → Fin n → Prop
  loopless : ∀ v, ¬ edge v v

/-- Interior vertices: `{v : Fin n | 2 ≤ v.val}` (computable via `List.finRange`, no `Fintype` needed). -/
def interior (n : Nat) : Finset (Fin n) :=
  (List.finRange n).toFinset.filter (fun v => 2 ≤ v.val)

lemma mem_interior {n : Nat} (x : Fin n) : x ∈ interior n ↔ 2 ≤ x.val := by
  simp [interior]

/-- A directed walk of edges `u → w₁ → ... → wₖ → finish` (where `w = []` means `u → finish`). -/
def ValidChain {n : Nat} (G : OpenDigraph n) (u finish : Fin n) : List (Fin n) → Prop
  | []      => G.edge u finish
  | w :: ws => G.edge u w ∧ ValidChain G w finish ws

/-- A valid Hamiltonian completion from visited interior set `S` and current town `u` to `finish`. -/
def ValidCompletion {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u : Fin n) (ws : List (Fin n)) : Prop :=
  ws.Nodup ∧
  (∀ x, x ∈ ws ↔ x ∈ interior n \ S) ∧
  ValidChain G u finish ws

/-- Exact yes/no completion predicate for state `(S, u)`. -/
def CanComplete {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u : Fin n) : Prop :=
  ∃ ws, ValidCompletion G finish S u ws

/-- A concrete partial route `(0, v₁, ..., vₖ)` determines `(S, u)` by its visited set and endpoint. -/
def RouteState {n : Nat} (p : List (Fin n)) (u : Fin n) : Finset (Fin n) × Fin n :=
  (p.toFinset.filter (fun v => 2 ≤ v.val), u)

/-! ## 1. Held–Karp Soundness (Order of Earlier Visits Can Be Forgotten) -/

/-- Two partial routes with the same visited interior set `S` and same endpoint `u`
    have the exact same set of valid completions, hence identical completion truth. -/
theorem held_karp_sound {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (p₁ p₂ : List (Fin n)) (u₁ u₂ : Fin n)
    (hEq : RouteState p₁ u₁ = RouteState p₂ u₂) :
    CanComplete G finish (RouteState p₁ u₁).1 (RouteState p₁ u₁).2 ↔
    CanComplete G finish (RouteState p₂ u₂).1 (RouteState p₂ u₂).2 := by
  rw [hEq]

/-! ## 2. Full Endpoint-Fixing Automorphism Quotient Soundness (`AUT_QUOTIENT`) -/

/-- Endpoint-fixing directed graph automorphism `σ ∈ Aut_{0,1}(G)`. -/
def IsAut01 {n : Nat} (G : OpenDigraph n) (start finish : Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  σ start = start ∧ σ finish = finish ∧ (∀ a b, G.edge (σ a) (σ b) ↔ G.edge a b)

lemma isAut01_inv {n : Nat} {G : OpenDigraph n} {s f : Fin n} {σ : Equiv.Perm (Fin n)}
    (h : IsAut01 G s f σ) : IsAut01 G s f σ.symm := by
  rcases h with ⟨hs, hf, he⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (Equiv.symm_apply_eq σ).2 hs.symm
  · exact (Equiv.symm_apply_eq σ).2 hf.symm
  · intro a b
    have h1 := he (σ.symm a) (σ.symm b)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm

lemma isAut01_comp {n : Nat} {G : OpenDigraph n} {s f : Fin n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : IsAut01 G s f σ) (hτ : IsAut01 G s f τ) : IsAut01 G s f (τ.trans σ) := by
  rcases hσ with ⟨hs1, hf1, he1⟩
  rcases hτ with ⟨hs2, hf2, he2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [Equiv.trans_apply, hs2, hs1]
  · simp [Equiv.trans_apply, hf2, hf1]
  · intro a b
    simp only [Equiv.trans_apply]
    rw [he1, he2]

lemma isAut01_mem_interior {n : Nat} (hn : 2 ≤ n) {G : OpenDigraph n} {σ : Equiv.Perm (Fin n)}
    (hσ : IsAut01 G ⟨0, by omega⟩ ⟨1, by omega⟩ σ) (x : Fin n) :
    σ x ∈ interior n ↔ x ∈ interior n := by
  rcases hσ with ⟨h0, h1, _⟩
  rw [mem_interior, mem_interior]
  constructor
  · intro h2
    by_contra hlt
    have hcases : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
      match hxv : x.val with
      | 0 => exact Or.inl (Fin.ext hxv)
      | 1 => exact Or.inr (Fin.ext hxv)
      | _ + 2 => omega
    rcases hcases with hx0 | hx1
    · rw [hx0, h0] at h2; omega
    · rw [hx1, h1] at h2; omega
  · intro h2
    by_contra hlt
    have hcases : σ x = ⟨0, by omega⟩ ∨ σ x = ⟨1, by omega⟩ := by
      match hxv : (σ x).val with
      | 0 => exact Or.inl (Fin.ext hxv)
      | 1 => exact Or.inr (Fin.ext hxv)
      | _ + 2 => omega
    rcases hcases with h | h
    · have hx0 : x = ⟨0, by omega⟩ := σ.injective (h.trans h0.symm)
      rw [hx0] at h2; omega
    · have hx1 : x = ⟨1, by omega⟩ := σ.injective (h.trans h1.symm)
      rw [hx1] at h2; omega

lemma validChain_map {n : Nat} {G : OpenDigraph n} {s f : Fin n} {σ : Equiv.Perm (Fin n)}
    (hσ : IsAut01 G s f σ) :
    ∀ (u : Fin n) (ws : List (Fin n)),
      ValidChain G u f ws → ValidChain G (σ u) f (ws.map σ) := by
  intro u ws
  induction ws generalizing u with
  | nil =>
    intro h
    simp only [List.map_nil, ValidChain]
    rw [← hσ.2.1]
    exact (hσ.2.2 u f).2 h
  | cons w rest ih =>
    intro ⟨h1, h2⟩
    simp only [List.map_cons, ValidChain]
    exact ⟨(hσ.2.2 u w).2 h1, ih w h2⟩

/-- Core Relabeling Theorem (`AUT_QUOTIENT` Soundness):
    If `σ ∈ Aut_{0,1}(G)` maps `(S₁, u₁)` to `(S₂, u₂)`, then every valid completion from
    `(S₁, u₁)` relabels via `σ` into a valid completion from `(S₂, u₂)` (and conversely via `σ⁻¹`). -/
theorem aut_quotient_sound {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n)
    (σ : Equiv.Perm (Fin n)) (hσ : IsAut01 G ⟨0, by omega⟩ ⟨1, by omega⟩ σ)
    (S : Finset (Fin n)) (u : Fin n) :
    CanComplete G ⟨1, by omega⟩ S u ↔
    CanComplete G ⟨1, by omega⟩ (S.image σ) (σ u) := by
  have fwd : ∀ (τ : Equiv.Perm (Fin n)),
      IsAut01 G ⟨0, by omega⟩ ⟨1, by omega⟩ τ →
      ∀ (T : Finset (Fin n)) (v : Fin n),
        CanComplete G ⟨1, by omega⟩ T v →
        CanComplete G ⟨1, by omega⟩ (T.image τ) (τ v) := by
    intro τ hτ T v ⟨ws, hnd, hmem, hch⟩
    refine ⟨ws.map τ, hnd.map τ.injective, ?_, validChain_map hτ v ws hch⟩
    intro y
    constructor
    · intro hy
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      have hx' := (hmem x).1 hx
      rw [Finset.mem_sdiff] at hx' ⊢
      refine ⟨(isAut01_mem_interior hn hτ x).2 hx'.1, ?_⟩
      intro hmemT
      rcases Finset.mem_image.1 hmemT with ⟨z, hz, hzeq⟩
      have : z = x := τ.injective hzeq
      subst this
      exact hx'.2 hz
    · intro hy
      rw [Finset.mem_sdiff] at hy
      refine List.mem_map.2 ⟨τ.symm y, ?_, Equiv.apply_symm_apply τ y⟩
      rw [hmem, Finset.mem_sdiff]
      have hτinv := isAut01_inv hτ
      refine ⟨(isAut01_mem_interior hn hτinv y).2 hy.1, ?_⟩
      intro hmemT
      apply hy.2
      exact Finset.mem_image.2 ⟨τ.symm y, hmemT, Equiv.apply_symm_apply τ y⟩
  constructor
  · exact fwd σ hσ S u
  · intro h
    have h2 := fwd σ.symm (isAut01_inv hσ) (S.image σ) (σ u) h
    have hS : (S.image σ).image σ.symm = S := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨σ x, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply σ x⟩
    simpa [hS, Equiv.symm_apply_apply] using h2

/-! ## 3. Twin Equivalence Relation, Homogeneity & `TWIN_QUOTIENT` Soundness -/

/-- Two interior vertices `a, b` are transposition-interchangeable (`a ~ b`) iff
    `a = b` or swapping `a ↔ b` is in `Aut_{0,1}(G)`. -/
def TwinRel {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n) (a b : Fin n) : Prop :=
  a ∈ interior n ∧ b ∈ interior n ∧
  (a = b ∨ IsAut01 G ⟨0, by omega⟩ ⟨1, by omega⟩ (Equiv.swap a b))

theorem twinRel_refl {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n) {a : Fin n}
    (ha : a ∈ interior n) : TwinRel hn G a a :=
  ⟨ha, ha, Or.inl rfl⟩

theorem twinRel_symm {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n) {a b : Fin n}
    (h : TwinRel hn G a b) : TwinRel hn G b a := by
  rcases h with ⟨ha, hb, rfl | haut⟩
  · exact ⟨ha, hb, Or.inl rfl⟩
  · rw [Equiv.swap_comm] at haut
    exact ⟨hb, ha, Or.inr haut⟩

/-- Key conjugation lemma: for distinct `a, b, c`, `swap a c = (swap a b).trans ((swap b c).trans (swap a b))`. -/
lemma swap_conj_eq {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a c = (Equiv.swap a b).trans ((Equiv.swap b c).trans (Equiv.swap a b)) := by
  ext x
  simp only [Equiv.trans_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    · by_cases hxc : x = c
      · subst hxc
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
            Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Transitivity of `TwinRel`: `a ~ b` and `b ~ c` implies `a ~ c` (by group conjugation!). -/
theorem twinRel_trans {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n) {a b c : Fin n}
    (hab : TwinRel hn G a b) (hbc : TwinRel hn G b c) : TwinRel hn G a c := by
  rcases hab with ⟨ha, hb, rfl | h1⟩
  · exact hbc
  · rcases hbc with ⟨_, hc, rfl | h2⟩
    · exact ⟨ha, hc, Or.inr h1⟩
    · by_cases hac : a = c
      · exact ⟨ha, hc, Or.inl hac⟩
      · by_cases h_ab : a = b
        · subst h_ab; exact ⟨ha, hc, Or.inr h2⟩
        · by_cases h_bc : b = c
          · subst h_bc; exact ⟨ha, hc, Or.inr h1⟩
          · refine ⟨ha, hc, Or.inr ?_⟩
            rw [swap_conj_eq h_ab h_bc hac]
            exact isAut01_comp (isAut01_comp h1 h2) h1

/-- Homogeneity of every twin pair: internal edges between distinct twins are bidirectional (`IND` or `CLQ`). -/
theorem twin_homogeneity {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n) {a b : Fin n}
    (h : TwinRel hn G a b) : G.edge a b ↔ G.edge b a := by
  rcases h with ⟨_, _, rfl | haut⟩
  · exact Iff.rfl
  · have h1 := haut.2.2 a b
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using h1.symm

/-- Every permutation preserving twin classes lies in `Aut_{0,1}(G)` (generated by twin transpositions). -/
def PreservesTwinClasses {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n) (σ : Equiv.Perm (Fin n)) : Prop :=
  σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
  σ ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
  ∀ x ∈ interior n, TwinRel hn G x (σ x)

/-- Any finite-support permutation whose orbits stay inside twin classes is in `Aut_{0,1}(G)`.
    (Direct proof: check every edge `(a, b)` via at most two twin transpositions!) -/
theorem preservesTwinClasses_isAut01 {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n)
    (σ : Equiv.Perm (Fin n)) (h : PreservesTwinClasses hn G σ) :
    IsAut01 G ⟨0, by omega⟩ ⟨1, by omega⟩ σ := by
  rcases h with ⟨h0, h1, htw⟩
  refine ⟨h0, h1, ?_⟩
  -- Helper: any single twin step `x ~ y` preserves edges to any `z ≠ x, y`, and `edge x y ↔ edge y x`.
  have hstep : ∀ x y z : Fin n, TwinRel hn G x y → z ≠ x → z ≠ y →
      (G.edge x z ↔ G.edge y z) ∧ (G.edge z x ↔ G.edge z y) := by
    intro x y z hxy hzx hzy
    rcases hxy with ⟨_, _, rfl | haut⟩
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · have e1 := haut.2.2 x z
      have e2 := haut.2.2 z x
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hzx hzy] at e1 e2
      exact ⟨e1.symm, e2.symm⟩
  -- Helper: if `a ~ a'` and `b ~ b'` and `a ≠ b`, `a' ≠ b'`, then `edge a' b' ↔ edge a b`.
  have hpair : ∀ a b a' b' : Fin n,
      (a = a' ∨ TwinRel hn G a a') → (b = b' ∨ TwinRel hn G b b') →
      a ≠ b → a' ≠ b' → (G.edge a' b' ↔ G.edge a b) := by
    intro a b a' b' ha hb hab ha'b'
    rcases ha with rfl | ha_tw
    · rcases hb with rfl | hb_tw
      · exact Iff.rfl
      · exact ((hstep b b' a hb_tw hab ha'b').2).symm
    · rcases hb with rfl | hb_tw
      · exact ((hstep a a' b ha_tw hab.symm ha'b'.symm).1).symm
      · by_cases ha'b : a' = b
        · subst ha'b
          -- a ~ a' and a' ~ b', so a ~ b'
          have hab' : TwinRel hn G a b' := twinRel_trans hn G ha_tw hb_tw
          by_cases hab'eq : a = b'
          · subst hab'eq
            exact twin_homogeneity hn G (twinRel_symm hn G ha_tw)
          · -- edge a' b' ↔ edge a' a (via b' ~ a, since a' ≠ a and a' ≠ b') ↔ edge a a'
            have h1 := (hstep b' a a' (twinRel_symm hn G hab') ha'b' (Ne.symm hab)).2
            have h2 := twin_homogeneity hn G ha_tw
            exact h1.trans h2.symm
        · -- Step 1: edge a' b' ↔ edge a' b (since b ~ b', a' ≠ b, a' ≠ b')
          have h1 := ((hstep b b' a' hb_tw ha'b ha'b').2).symm
          -- Step 2: edge a' b ↔ edge a b (since a ~ a', b ≠ a, b ≠ a')
          have h2 := ((hstep a a' b ha_tw hab.symm (Ne.symm ha'b)).1).symm
          exact h1.trans h2
  intro a b
  by_cases hab : a = b
  · subst hab
    exact ⟨fun hx => False.elim (G.loopless _ hx), fun hx => False.elim (G.loopless _ hx)⟩
  · have ha : a = σ a ∨ TwinRel hn G a (σ a) := by
      by_cases hai : a ∈ interior n
      · exact Or.inr (htw a hai)
      · left
        have hlt : a.val < 2 := by
          rw [mem_interior] at hai; omega
        match hav : a.val with
        | 0 => have ha0 : a = ⟨0, by omega⟩ := Fin.ext hav; rw [ha0, h0]
        | 1 => have ha1 : a = ⟨1, by omega⟩ := Fin.ext hav; rw [ha1, h1]
        | _ + 2 => omega
    have hb : b = σ b ∨ TwinRel hn G b (σ b) := by
      by_cases hbi : b ∈ interior n
      · exact Or.inr (htw b hbi)
      · left
        have hlt : b.val < 2 := by
          rw [mem_interior] at hbi; omega
        match hbv : b.val with
        | 0 => have hb0 : b = ⟨0, by omega⟩ := Fin.ext hbv; rw [hb0, h0]
        | 1 => have hb1 : b = ⟨1, by omega⟩ := Fin.ext hbv; rw [hb1, h1]
        | _ + 2 => omega
    exact hpair a b (σ a) (σ b) ha hb hab (fun heq => hab (σ.injective heq))

/-- `TWIN_QUOTIENT` Soundness Theorem:
    Any permutation `σ` preserving twin classes (which exists whenever `|S₁ ∩ C| = |S₂ ∩ C|` for every
    twin class `C` and `u₁ ~ u₂`, by choosing bijections inside each class!) preserves exact completion truth. -/
theorem twin_quotient_sound {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n)
    (σ : Equiv.Perm (Fin n)) (h : PreservesTwinClasses hn G σ)
    (S : Finset (Fin n)) (u : Fin n) :
    CanComplete G ⟨1, by omega⟩ S u ↔
    CanComplete G ⟨1, by omega⟩ (S.image σ) (σ u) :=
  aut_quotient_sound hn G σ (preservesTwinClasses_isAut01 hn G σ h) S u

/-! ## 4. Exact State-Count Bound for `TWIN_QUOTIENT` -/

/-- Exact non-root twin-quotient state count for class sizes `ms = [m₁, ..., m_q]`:
    `∑_j m_j * ∏_{i ≠ j} (m_i + 1)`. -/
def prodPlusOne : List Nat → Nat
  | []      => 1
  | m :: ms => (m + 1) * prodPlusOne ms

def twinStateCount : List Nat → Nat
  | []      => 0
  | m :: ms => m * prodPlusOne ms + (m + 1) * twinStateCount ms

theorem twinStateCount_single (r : Nat) : twinStateCount [r] = r := by
  simp [twinStateCount, prodPlusOne]

lemma prodPlusOne_replicate_one (k : Nat) : prodPlusOne (List.replicate k 1) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, prodPlusOne, ih, Nat.pow_succ]
    rw [Nat.mul_comm]

theorem twinStateCount_all_distinct (r : Nat) (hr : 1 ≤ r) :
    twinStateCount (List.replicate r 1) = r * 2 ^ (r - 1) := by
  cases r with
  | zero => omega
  | succ k =>
    clear hr
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp [twinStateCount, prodPlusOne]
    | succ k ih =>
      rw [show List.replicate (k + 1 + 1) 1 = 1 :: List.replicate (k + 1) 1 from rfl]
      simp only [twinStateCount, prodPlusOne_replicate_one, ih, Nat.one_mul]
      rw [Nat.pow_succ, show 1 + 1 = 2 from rfl]
      calc 2 ^ (k + 1) + 2 * ((k + 1) * 2 ^ k)
          = 2 ^ k * 2 + (k + 1) * (2 ^ k * 2) := by
            rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm 2 (2 ^ k)]
        _ = (1 + (k + 1)) * (2 ^ k * 2) := by
            rw [Nat.add_mul 1 (k + 1) (2 ^ k * 2), Nat.one_mul]
        _ = (k + 1 + 1) * (2 ^ k * 2) := by rw [Nat.add_comm 1 (k + 1)]

lemma add_one_le_pow_two (m : Nat) (hm : 1 ≤ m) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ihk =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk := ihk (by omega)
      have hpow : 2 ^ (k' + 1 + 1) = 2 ^ (k' + 1) * 2 := Nat.pow_succ 2 (k' + 1)
      omega

lemma prodPlusOne_le_pow_two (ms : List Nat) (hpos : ∀ m ∈ ms, 1 ≤ m) :
    prodPlusOne ms ≤ 2 ^ ms.sum := by
  induction ms with
  | nil => simp [prodPlusOne]
  | cons m ms ih =>
    have hm : 1 ≤ m := hpos m (by simp)
    have hms : ∀ x ∈ ms, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    have h1 : m + 1 ≤ 2 ^ m := add_one_le_pow_two m hm
    have h2 := ih hms
    simp only [prodPlusOne, List.sum_cons, Nat.pow_add]
    exact Nat.mul_le_mul h1 h2

lemma mul_pow_bound (m : Nat) : m ≤ m * 2 ^ (m - 1) := by
  have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  exact Nat.le_mul_of_pos_right m (by omega)

/-- Worst-case state-count bound: for every partition `ms` of `r` into positive class sizes,
    `twinStateCount ms ≤ r * 2^(r - 1)` (Held–Karp bound), with equality at all singletons
    and linear collapse `twinStateCount [r] = r` when all interior towns are twins. -/
theorem twinStateCount_le_hk (ms : List Nat) (hpos : ∀ m ∈ ms, 1 ≤ m) :
    twinStateCount ms ≤ ms.sum * 2 ^ (ms.sum - 1) := by
  induction ms with
  | nil => simp [twinStateCount]
  | cons m ms ih =>
    have hm : 1 ≤ m := hpos m (by simp)
    have hms : ∀ x ∈ ms, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [twinStateCount, List.sum_cons]
    cases ms with
    | nil =>
      simp only [prodPlusOne, twinStateCount, List.sum_nil, Nat.add_zero, Nat.mul_one, Nat.mul_zero]
      exact mul_pow_bound m
    | cons m2 ms2 =>
      have hsum2 : 1 ≤ (m2 :: ms2).sum := by
        have hm2 : 1 ≤ m2 := hms m2 (by simp)
        simp only [List.sum_cons]; omega
      set S := (m2 :: ms2).sum with hS_def
      have hp1 : prodPlusOne (m2 :: ms2) ≤ 2 ^ S := prodPlusOne_le_pow_two (m2 :: ms2) hms
      have hp2 : twinStateCount (m2 :: ms2) ≤ S * 2 ^ (S - 1) := ih hms
      have hm1 : m + 1 ≤ 2 ^ m := add_one_le_pow_two m hm
      have hexp1 : 2 ^ S ≤ 2 ^ (m + S - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hexp2 : 2 ^ m * 2 ^ (S - 1) = 2 ^ (m + S - 1) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have t1 : m * prodPlusOne (m2 :: ms2) ≤ m * 2 ^ (m + S - 1) :=
        Nat.mul_le_mul_left m (Nat.le_trans hp1 hexp1)
      have t2 : (m + 1) * twinStateCount (m2 :: ms2) ≤ S * 2 ^ (m + S - 1) := by
        calc (m + 1) * twinStateCount (m2 :: ms2)
            ≤ 2 ^ m * (S * 2 ^ (S - 1)) := Nat.mul_le_mul hm1 hp2
          _ = S * (2 ^ m * 2 ^ (S - 1)) := by rw [Nat.mul_left_comm]
          _ = S * 2 ^ (m + S - 1) := by rw [hexp2]
      calc m * prodPlusOne (m2 :: ms2) + (m + 1) * twinStateCount (m2 :: ms2)
          ≤ m * 2 ^ (m + S - 1) + S * 2 ^ (m + S - 1) := Nat.add_le_add t1 t2
        _ = (m + S) * 2 ^ (m + S - 1) := (Nat.add_mul m S (2 ^ (m + S - 1))).symm

/-! ## 5. Residual Open-Port Digraph Isomorphism Soundness (`RESIDUAL_ISO`) -/

/-- A residual isomorphism between `(S₁, u₁)` and `(S₂, u₂)` is a bijection `φ` from
    `I \ S₁` onto `I \ S₂` preserving outgoing edges from `u₁ ↦ u₂`, internal edges on unvisited
    vertices, and incoming edges to `finish`. -/
structure ResidualIso {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S₁ : Finset (Fin n)) (u₁ : Fin n) (S₂ : Finset (Fin n)) (u₂ : Fin n) where
  toFun : Fin n → Fin n
  injOn : ∀ x ∈ interior n \ S₁, ∀ y ∈ interior n \ S₁, toFun x = toFun y → x = y
  mapsTo : ∀ x, x ∈ interior n \ S₁ → toFun x ∈ interior n \ S₂
  surjOn : ∀ y, y ∈ interior n \ S₂ → ∃ x ∈ interior n \ S₁, toFun x = y
  edge_u : ∀ x ∈ interior n \ S₁, G.edge u₁ x → G.edge u₂ (toFun x)
  edge_int : ∀ x ∈ interior n \ S₁, ∀ y ∈ interior n \ S₁, G.edge x y → G.edge (toFun x) (toFun y)
  edge_fin : ∀ x ∈ interior n \ S₁, G.edge x finish → G.edge (toFun x) finish
  edge_u_fin : (interior n \ S₁ = ∅) → G.edge u₁ finish → G.edge u₂ finish

lemma validChain_resIso {n : Nat} {G : OpenDigraph n} {f : Fin n}
    {S₁ S₂ : Finset (Fin n)} {u₁ u₂ : Fin n} (φ : ResidualIso G f S₁ u₁ S₂ u₂) :
    ∀ (ws : List (Fin n)),
      (∀ x ∈ ws, x ∈ interior n \ S₁) →
      (ws = [] → interior n \ S₁ = ∅) →
      ValidChain G u₁ f ws →
      ValidChain G u₂ f (ws.map φ.toFun) := by
  intro ws
  cases ws with
  | nil =>
    intro _ hemp hch
    exact φ.edge_u_fin (hemp rfl) hch
  | cons w rest =>
    intro hmem _ ⟨huw, hrest⟩
    simp only [List.map_cons, ValidChain]
    refine ⟨φ.edge_u w (hmem w (by simp)) huw, ?_⟩
    have step : ∀ (v : Fin n) (xs : List (Fin n)),
        v ∈ interior n \ S₁ →
        (∀ x ∈ xs, x ∈ interior n \ S₁) →
        ValidChain G v f xs →
        ValidChain G (φ.toFun v) f (xs.map φ.toFun) := by
      intro v xs
      induction xs generalizing v with
      | nil =>
        intro hv _ hvf
        exact φ.edge_fin v hv hvf
      | cons x xs' ih =>
        intro hv hxs ⟨hvx, hrest'⟩
        simp only [List.map_cons, ValidChain]
        exact ⟨φ.edge_int v hv x (hxs x (by simp)) hvx,
               ih x (hxs x (by simp)) (fun z hz => hxs z (by simp [hz])) hrest'⟩
    exact step w rest (hmem w (by simp)) (fun z hz => hmem z (by simp [hz])) hrest

theorem residual_iso_sound_fwd {n : Nat} {G : OpenDigraph n} {f : Fin n}
    {S₁ S₂ : Finset (Fin n)} {u₁ u₂ : Fin n}
    (φ : ResidualIso G f S₁ u₁ S₂ u₂) :
    CanComplete G f S₁ u₁ → CanComplete G f S₂ u₂ := by
  rintro ⟨ws, hnd, hmem, hch⟩
  refine ⟨ws.map φ.toFun, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    exact φ.injOn x ((hmem x).1 hx) y ((hmem y).1 hy) hxy
  · intro y
    constructor
    · intro hy
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      exact φ.mapsTo x ((hmem x).1 hx)
    · intro hy
      rcases φ.surjOn y hy with ⟨x, hx, rfl⟩
      exact List.mem_map.2 ⟨x, (hmem x).2 hx, rfl⟩
  · refine validChain_resIso φ ws (fun x hx => (hmem x).1 hx) ?_ hch
    intro hnil
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have := (hmem x).2 hx
    rw [hnil] at this
    exact List.not_mem_nil this

/-- Bidirectional Residual Isomorphism Soundness (`RESIDUAL_ISO`):
    Whenever `(S₁, u₁)` and `(S₂, u₂)` admit mutually valid residual isomorphisms
    (covering both active `R_act` and induced `R_ind` remaining digraphs),
    they have the exact same yes/no Hamiltonian completion truth. -/
theorem residual_iso_sound_iff {n : Nat} {G : OpenDigraph n} {f : Fin n}
    {S₁ S₂ : Finset (Fin n)} {u₁ u₂ : Fin n}
    (φ : ResidualIso G f S₁ u₁ S₂ u₂) (ψ : ResidualIso G f S₂ u₂ S₁ u₁) :
    CanComplete G f S₁ u₁ ↔ CanComplete G f S₂ u₂ :=
  ⟨residual_iso_sound_fwd φ, residual_iso_sound_fwd ψ⟩

/-! ## 5b. Concrete Rigid-Map Residual Merge on `V4-CE1` (`|Aut_{0,1}| = 1`, `48 → 37` `R_ind`, `29` `R_act`) -/

/-- Exact `V4-CE1` open-port digraph (`8 96 0 168 38 196 28 146 74`):
    0->{5,6}, 2->{3,5,7}, 3->{1,2,5}, 4->{2,6,7}, 5->{2,3,4}, 6->{1,4,7}, 7->{1,3,6}. -/
def v4ce1Edge : Fin 8 → Fin 8 → Bool
  | 0, 5 => true | 0, 6 => true
  | 2, 3 => true | 2, 5 => true | 2, 7 => true
  | 3, 1 => true | 3, 2 => true | 3, 5 => true
  | 4, 2 => true | 4, 6 => true | 4, 7 => true
  | 5, 2 => true | 5, 3 => true | 5, 4 => true
  | 6, 1 => true | 6, 4 => true | 6, 7 => true
  | 7, 1 => true | 7, 3 => true | 7, 6 => true
  | _, _ => false

def v4ce1Graph : OpenDigraph 8 where
  edge a b := v4ce1Edge a b = true
  loopless := by
    have h : ∀ v : Fin 8, ¬(v4ce1Edge v v = true) := by decide
    exact h

/-- `V4-CE1` is strictly rigid: the ONLY endpoint-fixing directed automorphism is the identity. -/
theorem v4_ce1_strictly_rigid (σ : Equiv.Perm (Fin 8))
    (hσ : IsAut01 v4ce1Graph 0 1 σ) : σ = Equiv.refl (Fin 8) := by
  rcases hσ with ⟨h0, h1, he⟩
  dsimp [v4ce1Graph] at he
  have h5 : σ 5 = 5 := by
    have e05 : v4ce1Edge 0 (σ 5) = true := by
      have := (he 0 5).2 (by decide); rw [h0] at this; exact this
    have e51 : v4ce1Edge (σ 5) 1 = false := by
      by_contra h
      have h' : v4ce1Edge (σ 5) 1 = true := by cases hx : v4ce1Edge (σ 5) 1 <;> simp_all
      have : v4ce1Edge 5 1 = true := (he 5 1).1 (by rw [h1]; exact h')
      exact absurd this (by decide)
    have h : ∀ y : Fin 8, v4ce1Edge 0 y = true → v4ce1Edge y 1 = false → y = 5 := by decide
    exact h (σ 5) e05 e51
  have h6 : σ 6 = 6 := by
    have e06 : v4ce1Edge 0 (σ 6) = true := by
      have := (he 0 6).2 (by decide); rw [h0] at this; exact this
    have e61 : v4ce1Edge (σ 6) 1 = true := by
      have := (he 6 1).2 (by decide); rw [h1] at this; exact this
    have h : ∀ y : Fin 8, v4ce1Edge 0 y = true → v4ce1Edge y 1 = true → y = 6 := by decide
    exact h (σ 6) e06 e61
  have h3 : σ 3 = 3 := by
    have e53 : v4ce1Edge 5 (σ 3) = true := by
      have := (he 5 3).2 (by decide); rw [h5] at this; exact this
    have e31 : v4ce1Edge (σ 3) 1 = true := by
      have := (he 3 1).2 (by decide); rw [h1] at this; exact this
    have h : ∀ y : Fin 8, v4ce1Edge 5 y = true → v4ce1Edge y 1 = true → y = 3 := by decide
    exact h (σ 3) e53 e31
  have h2 : σ 2 = 2 := by
    have e52 : v4ce1Edge 5 (σ 2) = true := by
      have := (he 5 2).2 (by decide); rw [h5] at this; exact this
    have e25 : v4ce1Edge (σ 2) 5 = true := by
      have := (he 2 5).2 (by decide); rw [h5] at this; exact this
    have ne3 : σ 2 ≠ 3 := fun h => by have := σ.injective (h.trans h3.symm); exact absurd this (by decide)
    have h : ∀ y : Fin 8, v4ce1Edge 5 y = true → v4ce1Edge y 5 = true → y ≠ 3 → y = 2 := by decide
    exact h (σ 2) e52 e25 ne3
  have h4 : σ 4 = 4 := by
    have e54 : v4ce1Edge 5 (σ 4) = true := by
      have := (he 5 4).2 (by decide); rw [h5] at this; exact this
    have ne2 : σ 4 ≠ 2 := fun h => by have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
    have ne3 : σ 4 ≠ 3 := fun h => by have := σ.injective (h.trans h3.symm); exact absurd this (by decide)
    have h : ∀ y : Fin 8, v4ce1Edge 5 y = true → y ≠ 2 → y ≠ 3 → y = 4 := by decide
    exact h (σ 4) e54 ne2 ne3
  have h7 : σ 7 = 7 := by
    have e67 : v4ce1Edge 6 (σ 7) = true := by
      have := (he 6 7).2 (by decide); rw [h6] at this; exact this
    have ne1 : σ 7 ≠ 1 := fun h => by have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
    have ne4 : σ 7 ≠ 4 := fun h => by have := σ.injective (h.trans h4.symm); exact absurd this (by decide)
    have h : ∀ y : Fin 8, v4ce1Edge 6 y = true → y ≠ 1 → y ≠ 4 → y = 7 := by decide
    exact h (σ 7) e67 ne1 ne4
  exact Equiv.ext fun x =>
    match x with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨2, _⟩ => h2
    | ⟨3, _⟩ => h3
    | ⟨4, _⟩ => h4
    | ⟨5, _⟩ => h5
    | ⟨6, _⟩ => h6
    | ⟨7, _⟩ => h7

/-- Residual bijection mapping `{6 (u₁), 4, 3, 1}` to `{3 (u₂), 2, 6, 1}` on `V4-CE1`. -/
def v4ResMap : Fin 8 → Fin 8
  | 6 => 3 | 4 => 2 | 3 => 6 | 1 => 1 | x => x

/-- Concrete Rigid-Map Residual Merge Theorem:
    On strictly rigid `V4-CE1` (`|Aut_{0,1}| = 1`), both partial routes `0 → 5 → 2 → 7 → 6`
    and `0 → 5 → 4 → 7 → 3` are valid reachable simple paths whose induced (and active)
    remaining directed graphs on `{6, 4, 3, 1}` and `{3, 2, 6, 1}` are isomorphic via
    `v4ResMap` (`6 ↦ 3, 4 ↦ 2, 3 ↦ 6, 1 ↦ 1`). -/
theorem v4_ce1_rigid_residual_merge :
    (v4ce1Edge 0 5 = true ∧ v4ce1Edge 5 2 = true ∧ v4ce1Edge 2 7 = true ∧ v4ce1Edge 7 6 = true) ∧
    (v4ce1Edge 0 5 = true ∧ v4ce1Edge 5 4 = true ∧ v4ce1Edge 4 7 = true ∧ v4ce1Edge 7 3 = true) ∧
    (v4ResMap 6 = 3 ∧ v4ResMap 1 = 1 ∧
      ∀ a ∈ ({6, 4, 3, 1} : Finset (Fin 8)), ∀ b ∈ ({6, 4, 3, 1} : Finset (Fin 8)),
        v4ce1Edge (v4ResMap a) (v4ResMap b) = v4ce1Edge a b) := by
  decide

/-! ## 6. Broken-Model Negative Controls (Kernel-Checked by `decide`, Zero `native_decide`) -/

/-- Minimal `R_DEG` counterexample (`n = 5, |E| = 6`, `adj = [24, 0, 24, 4, 2]`, `B_strong = 1`):
    Edges: 0->3, 0->4, 2->3, 2->4, 3->2, 4->1 (closing 1->0). -/
def gDegEdge : Fin 5 → Fin 5 → Bool
  | 0, 3 => true | 0, 4 => true
  | 2, 3 => true | 2, 4 => true
  | 3, 2 => true | 4, 1 => true
  | _, _ => false

def inDeg5 (u : Fin 5) : Nat := ((List.finRange 5).filter (fun v => gDegEdge v u)).length
def outDeg5 (u : Fin 5) : Nat := ((List.finRange 5).filter (fun v => gDegEdge u v)).length

/-- Broken-Model Control 1 (`R_DEG` Refuted):
    Towns 3 and 4 have identical `(in_deg, out_deg) = (2, 1)`, so `P₁ = [0, 3]` and `P₂ = [0, 4]`
    receive the exact same `R_DEG` state. Yet `P₁` completes via `3 -> 2 -> 4 -> 1` while `P₂` has
    ZERO valid completions (exhaustive over both permutations of `{2, 3}`). -/
theorem r_deg_counterexample_refuted :
    inDeg5 3 = inDeg5 4 ∧ outDeg5 3 = outDeg5 4 ∧
    (gDegEdge 0 3 = true ∧ gDegEdge 3 2 = true ∧ gDegEdge 2 4 = true ∧ gDegEdge 4 1 = true) ∧
    (gDegEdge 0 4 = true ∧
      ∀ (w₁ w₂ : Fin 5), w₁ ∈ ({2, 3} : Finset (Fin 5)) → w₂ ∈ ({2, 3} : Finset (Fin 5)) →
        w₁ ≠ w₂ → ¬(gDegEdge 4 w₁ = true ∧ gDegEdge w₁ w₂ = true ∧ gDegEdge w₂ 1 = true)) := by
  decide

/-- Minimal `R_ORBIT_COUNT` / `R_1WL_END` / `R_1WL` counterexample
    (`n = 6, |E| = 10`, `adj = [12, 0, 48, 48, 10, 6]`, `B_strong = 1`):
    Edges: 0->{2,3}, 2->{4,5}, 3->{4,5}, 4->{1,3}, 5->{1,2} (closing 1->0). -/
def gOrbEdge : Fin 6 → Fin 6 → Bool
  | 0, 2 => true | 0, 3 => true
  | 2, 4 => true | 2, 5 => true
  | 3, 4 => true | 3, 5 => true
  | 4, 1 => true | 4, 3 => true
  | 5, 1 => true | 5, 2 => true
  | _, _ => false

/-- Involution `σ = (2 3)(4 5)` fixing `0` and `1`. -/
def sigmaOrb : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

/-- Broken-Model Control 2 (`R_ORBIT_COUNT` & `R_1WL_END` Refuted):
    `σ = (2 3)(4 5)` is a true endpoint-fixing directed automorphism of `gOrbEdge`, so
    `O₀ = {2, 3}` and `O₁ = {4, 5}` are true `Aut_{0,1}` vertex orbits!
    Partial routes `P₁ = [0, 2, 4]` and `P₂ = [0, 3, 4]` share:
      - the EXACT SAME endpoint `u = 4`, AND
      - the EXACT SAME orbit visit counts `(1 in O₀, 1 in O₁)`.
    Yet `P₁` completes via `4 -> 3 -> 5 -> 1`, while `P₂` has ZERO valid completions over `{2, 5}`! -/
theorem r_orbit_count_counterexample_refuted :
    (sigmaOrb 0 = 0 ∧ sigmaOrb 1 = 1 ∧
      (∀ x : Fin 6, sigmaOrb (sigmaOrb x) = x) ∧
      (∀ a b : Fin 6, gOrbEdge (sigmaOrb a) (sigmaOrb b) = gOrbEdge a b)) ∧
    (gOrbEdge 0 2 = true ∧ gOrbEdge 2 4 = true ∧
      gOrbEdge 4 3 = true ∧ gOrbEdge 3 5 = true ∧ gOrbEdge 5 1 = true) ∧
    (gOrbEdge 0 3 = true ∧ gOrbEdge 3 4 = true ∧
      ∀ (w₁ w₂ : Fin 6), w₁ ∈ ({2, 5} : Finset (Fin 6)) → w₂ ∈ ({2, 5} : Finset (Fin 6)) →
        w₁ ≠ w₂ → ¬(gOrbEdge 4 w₁ = true ∧ gOrbEdge w₁ w₂ = true ∧ gOrbEdge w₂ 1 = true)) := by
  decide

/-! ## 7. Direct Two-Town Finish Rule (`k = 2`) Exactness & `15/64`, `8/36` Combinatorics -/

/-- Exactness of the Direct Two-Town Finish rule:
    When exactly two distinct interior towns `{a, b}` remain unvisited (`interior n \ S = {a, b}`),
    state `(S, u)` can complete to finish `1` if and only if either `u → a → b → 1` or `u → b → a → 1`
    is present in `G`. -/
theorem direct2_sound_iff {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n)
    (S : Finset (Fin n)) (u a b : Fin n) (hab : a ≠ b)
    (hrem : interior n \ S = {a, b}) :
    CanComplete G ⟨1, by omega⟩ S u ↔
      (G.edge u a ∧ G.edge a b ∧ G.edge b ⟨1, by omega⟩) ∨
      (G.edge u b ∧ G.edge b a ∧ G.edge a ⟨1, by omega⟩) := by
  constructor
  · rintro ⟨ws, hnd, hmem, hch⟩
    have ha : a ∈ ws := (hmem a).2 (by simp [hrem])
    have hb : b ∈ ws := (hmem b).2 (by simp [hrem])
    have hsub : ∀ x ∈ ws, x = a ∨ x = b := by
      intro x hx
      have hx' := (hmem x).1 hx
      simpa [hrem] using hx'
    match ws with
    | [] => simp at ha
    | [w₁] =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    | [w₁, w₂] =>
      have hne : w₁ ≠ w₂ := by
        simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
        exact hnd.1
      have hw₁ := hsub w₁ (by simp)
      have hw₂ := hsub w₂ (by simp)
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl hch
      · exact Or.inr hch
      · exact absurd rfl hne
    | w₁ :: w₂ :: w₃ :: rest =>
      have h12 : w₁ ≠ w₂ := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.1.1
      have h13 : w₁ ≠ w₃ := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.1.2.1
      have h23 : w₂ ≠ w₃ := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.2.1.1
      have hw₁ := hsub w₁ (by simp)
      have hw₂ := hsub w₂ (by simp)
      have hw₃ := hsub w₃ (by simp)
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;> rcases hw₃ with rfl | rfl
      · exact absurd rfl h12
      · exact absurd rfl h12
      · exact absurd rfl h13
      · exact absurd rfl h23
      · exact absurd rfl h23
      · exact absurd rfl h13
      · exact absurd rfl h12
      · exact absurd rfl h12
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨[a, b], ?_, ?_, h1, h2, h3⟩
      · simp [hab]
      · intro x; simp [hrem]
    · refine ⟨[b, a], ?_, ?_, h1, h2, h3⟩
      · simp [hab.symm]
      · intro x; simp [hrem, or_comm]

/-- 6-bit encoding `(u->a, a->1, a->b, u->b, b->1, b->a)` (`b0..b5`) for the Direct Two-Town Finish rule:
    returns `true` iff `u → a → b → 1` (`b0 ∧ b2 ∧ b4`) or `u → b → a → 1` (`b3 ∧ b5 ∧ b1`). -/
def direct2CanFinishBits (k : Nat) : Bool :=
  let b0 := (k >>> 0) &&& 1 == 1
  let b1 := (k >>> 1) &&& 1 == 1
  let b2 := (k >>> 2) &&& 1 == 1
  let b3 := (k >>> 3) &&& 1 == 1
  let b4 := (k >>> 4) &&& 1 == 1
  let b5 := (k >>> 5) &&& 1 == 1
  (b0 && b2 && b4) || (b3 && b5 && b1)

def direct2CanFinish (m : Fin 64) : Bool :=
  direct2CanFinishBits m.val

/-- Exact `15 / 64` count of completable 6-bit configurations (`49 / 64` dead). -/
theorem direct2_15_of_64 :
    ((List.finRange 64).filter direct2CanFinish).length = 15 ∧
    ((List.finRange 64).filter (fun m => !direct2CanFinish m)).length = 49 := by
  decide

/-- Swap the two 3-bit profiles `ta = (b0, b1, b2)` and `tb = (b3, b4, b5)` (relabeling `a ↔ b`). -/
def swapAB (m : Fin 64) : Fin 64 :=
  let ta := m.val % 8
  let tb := m.val / 8
  ⟨tb + ta * 8, by omega⟩

/-- Canonical `R_act` key for `k = 2` up to `a ↔ b` symmetry. -/
def rActK2Key (m : Fin 64) : Nat :=
  let ta := m.val &&& 7
  let tb := (m.val >>> 3) &&& 7
  if ta < tb then tb ||| (ta <<< 3) else ta ||| (tb <<< 3)

def dedupNatAux : List Nat → List Nat → List Nat
  | [], acc      => acc.reverse
  | x :: xs, acc => dedupNatAux xs (if acc.contains x then acc else x :: acc)

def dedupNat (xs : List Nat) : List Nat :=
  dedupNatAux xs []

def rActK2KeyFast (m : Fin 64) : Nat :=
  let ta := m.val % 8
  let tb := m.val / 8
  if ta < tb then tb + ta * 8 else ta + tb * 8

lemma rActK2Key_eq_fast : ∀ m : Fin 64, rActK2Key m = rActK2KeyFast m := by
  decide

def rActK2Keys : List Nat :=
  dedupNat ((List.finRange 64).map rActK2Key)

lemma rActK2Keys_eq_fast :
    rActK2Keys = dedupNat ((List.finRange 64).map rActK2KeyFast) :=
  congrArg dedupNat (List.map_congr_left (fun m _ => rActK2Key_eq_fast m))

set_option maxRecDepth 2048 in
/-- Exact `R_act` quotient combinatorics at `k = 2`:
    swapping `a ↔ b` preserves finishability across all 64 bitmasks, and the quotient collapses
    the 64 configurations to 36 canonical keys, of which exactly 8 permit a finish and 28 are dead. -/
theorem direct2_quotient_8_of_36 :
    (∀ m : Fin 64, direct2CanFinish (swapAB m) = direct2CanFinish m) ∧
    rActK2Keys.length = 36 ∧
    (rActK2Keys.filter direct2CanFinishBits).length = 8 ∧
    (rActK2Keys.filter (fun k => !direct2CanFinishBits k)).length = 28 := by
  rw [rActK2Keys_eq_fast]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-! ## 8. Direct Three-Town Finish (`k = 3`) & Precomputed 4 KiB Answer Table (`1,194 / 4,096`) -/

/-- Exactness of the Direct Three-Town Finish rule:
    When exactly three pairwise distinct interior towns `{a, b, c}` remain unvisited
    (`interior n \ S = {a, b, c}`), `(S, u)` can complete to finish `1` if and only if
    at least one of the 6 ascending routes `(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)`
    is valid in `G`. -/
theorem direct3_sound_iff {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n)
    (S : Finset (Fin n)) (u a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrem : interior n \ S = {a, b, c}) :
    CanComplete G ⟨1, by omega⟩ S u ↔
      (G.edge u a ∧ G.edge a b ∧ G.edge b c ∧ G.edge c ⟨1, by omega⟩) ∨
      (G.edge u a ∧ G.edge a c ∧ G.edge c b ∧ G.edge b ⟨1, by omega⟩) ∨
      (G.edge u b ∧ G.edge b a ∧ G.edge a c ∧ G.edge c ⟨1, by omega⟩) ∨
      (G.edge u b ∧ G.edge b c ∧ G.edge c a ∧ G.edge a ⟨1, by omega⟩) ∨
      (G.edge u c ∧ G.edge c a ∧ G.edge a b ∧ G.edge b ⟨1, by omega⟩) ∨
      (G.edge u c ∧ G.edge c b ∧ G.edge b a ∧ G.edge a ⟨1, by omega⟩) := by
  constructor
  · rintro ⟨ws, hnd, hmem, hch⟩
    have ha : a ∈ ws := (hmem a).2 (by simp [hrem])
    have hb : b ∈ ws := (hmem b).2 (by simp [hrem])
    have hc : c ∈ ws := (hmem c).2 (by simp [hrem])
    have hsub : ∀ x ∈ ws, x = a ∨ x = b ∨ x = c := by
      intro x hx
      have hx' := (hmem x).1 hx
      simpa [hrem] using hx'
    match ws with
    | [] => simp at ha
    | [w₁] =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    | [w₁, w₂] =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with h1 | h1 <;> rcases hc with h2 | h2
      · exact absurd h1.symm hab
      · exact absurd h1.symm hab
      · exact absurd h2.symm hac
      · exact absurd (h1.trans h2.symm) hbc
      · exact absurd (h1.trans h2.symm) hbc
      · exact absurd h2.symm hac
      · exact absurd h1.symm hab
      · exact absurd h1.symm hab
    | [w₁, w₂, w₃] =>
      have h12 : w₁ ≠ w₂ := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.1.1
      have h13 : w₁ ≠ w₃ := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.1.2.1
      have h23 : w₂ ≠ w₃ := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.2.1.1
      have hw₁ := hsub w₁ (by simp)
      have hw₂ := hsub w₂ (by simp)
      have hw₃ := hsub w₃ (by simp)
      rcases hw₁ with rfl | rfl | rfl <;>
        rcases hw₂ with rfl | rfl | rfl <;>
        rcases hw₃ with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl h12
        | exact absurd rfl h13
        | exact absurd rfl h23
        | exact Or.inl hch
        | exact Or.inr (Or.inl hch)
        | exact Or.inr (Or.inr (Or.inl hch))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hch)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hch))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hch))))
    | w₁ :: w₂ :: w₃ :: w₄ :: rest =>
      have h12 : w₁ ≠ w₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
      have h13 : w₁ ≠ w₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
      have h14 : w₁ ≠ w₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
      have h23 : w₂ ≠ w₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
      have h24 : w₂ ≠ w₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
      have h34 : w₃ ≠ w₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
      have hw₁ := hsub w₁ (by simp)
      have hw₂ := hsub w₂ (by simp)
      have hw₃ := hsub w₃ (by simp)
      have hw₄ := hsub w₄ (by simp)
      rcases hw₁ with rfl | rfl | rfl <;>
        rcases hw₂ with rfl | rfl | rfl <;>
        rcases hw₃ with rfl | rfl | rfl <;>
        rcases hw₄ with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl h12
        | exact absurd rfl h13
        | exact absurd rfl h14
        | exact absurd rfl h23
        | exact absurd rfl h24
        | exact absurd rfl h34
  · rintro (h | h | h | h | h | h)
    · refine ⟨[a, b, c], ?_, ?_, h⟩
      · simp [hab, hac, hbc]
      · intro x; simp [hrem]
    · refine ⟨[a, c, b], ?_, ?_, h⟩
      · simp [hab, hac, hbc.symm]
      · intro x; simp [hrem]; tauto
    · refine ⟨[b, a, c], ?_, ?_, h⟩
      · simp [hab.symm, hac, hbc]
      · intro x; simp [hrem]; tauto
    · refine ⟨[b, c, a], ?_, ?_, h⟩
      · simp [hab.symm, hac.symm, hbc]
      · intro x; simp [hrem]; tauto
    · refine ⟨[c, a, b], ?_, ?_, h⟩
      · simp [hab, hac.symm, hbc.symm]
      · intro x; simp [hrem]; tauto
    · refine ⟨[c, b, a], ?_, ?_, h⟩
      · simp [hab.symm, hac.symm, hbc.symm]
      · intro x; simp [hrem]; tauto

/-- 12-bit precomputed 4 KiB answer table function `lut3Code`:
    bits `(0:u→a, 1:u→b, 2:u→c, 3:a→b, 4:a→c, 5:b→a, 6:b→c, 7:c→a, 8:c→b, 9:a→1, 10:b→1, 11:c→1)`.
    Returns `0` for a dead end, or `1..6` for the first valid ascending visit order. -/
def lut3Code (m : Nat) : Nat :=
  if m &&& 2121 == 2121 then 1
  else if m &&& 1297 == 1297 then 2
  else if m &&& 2098 == 2098 then 3
  else if m &&& 706 == 706 then 4
  else if m &&& 1164 == 1164 then 5
  else if m &&& 804 == 804 then 6
  else 0

/-- Exact bit-level model of `DIRECT_3`'s short-circuit 3-branch evaluation tree (`dir3_try_branch`). -/
def direct3TreeCode (m : Nat) : Nat :=
  let bit (k : Nat) : Bool := (m >>> k) &&& 1 == 1
  if bit 0 && bit 3 && bit 6 && bit 11 then 1
  else if bit 0 && bit 4 && bit 8 && bit 10 then 2
  else if bit 1 && bit 5 && bit 4 && bit 11 then 3
  else if bit 1 && bit 6 && bit 7 && bit 9 then 4
  else if bit 2 && bit 7 && bit 3 && bit 10 then 5
  else if bit 2 && bit 8 && bit 5 && bit 9 then 6
  else 0

def sum64 (f : Nat → Nat) (base : Nat) : Nat :=
  (List.finRange 64).foldl (fun acc i => acc + f (base + i.val)) 0

def sum4096 (f : Nat → Nat) : Nat :=
  (List.finRange 64).foldl (fun acc hi => acc + sum64 f (hi.val * 64)) 0

set_option maxRecDepth 8192 in
/-- Exact `1,194 / 4,096` live (`2,902 / 4,096` dead) count for the 4 KiB 3-town answer table,
    kernel-checked by `decide` (zero `native_decide`). -/
theorem lut3_1194_of_4096 :
    sum4096 (fun m => if lut3Code m != 0 then 1 else 0) = 1194 ∧
    sum4096 (fun m => if lut3Code m == 0 then 1 else 0) = 2902 ∧
    (sum4096 (fun m => if lut3Code m == 1 then 1 else 0) +
     sum4096 (fun m => if lut3Code m == 2 then 1 else 0) +
     sum4096 (fun m => if lut3Code m == 3 then 1 else 0) +
     sum4096 (fun m => if lut3Code m == 4 then 1 else 0) +
     sum4096 (fun m => if lut3Code m == 5 then 1 else 0) +
     sum4096 (fun m => if lut3Code m == 6 then 1 else 0)) = 1194 := by
  decide

/-- Bit-exact equivalence between the 4 KiB answer table `lut3Code` and `DIRECT_3`'s short-circuit
    tree `direct3TreeCode` across all `4,096` 12-bit directed road patterns (verdict AND witness order). -/
theorem lut3_matches_direct3_all_4096 :
    ∀ hi : Fin 64, ∀ lo : Fin 64,
      lut3Code (hi.val * 64 + lo.val) = direct3TreeCode (hi.val * 64 + lo.val) := by
  decide

/-! ## 9. Uniform-Optimal Adaptive Inspection (`DT_UNIF_3`, `73`-Node Minimized DAG) & Exact `5.833` Receipt -/

/-- Frozen `73`-node minimized DAG of the exact $3^{12}$-state uniform-optimal adaptive decision tree
    represented as a structurally finite `DTNode` tree with DAG sharing (`let n0 .. n72`). -/
inductive DTNode where
  | leaf (code : Nat)
  | branch (bit : Nat) (lo hi : DTNode)

def dtUnif3Root : DTNode :=
  let l0 := DTNode.leaf 0
  let l1 := DTNode.leaf 1
  let l2 := DTNode.leaf 2
  let l3 := DTNode.leaf 3
  let l4 := DTNode.leaf 4
  let l5 := DTNode.leaf 5
  let l6 := DTNode.leaf 6
  let n0 := DTNode.branch 5 l0 l6
  let n1 := DTNode.branch 2 l0 n0
  let n2 := DTNode.branch 7 n1 l4
  let n3 := DTNode.branch 1 n1 n2
  let n4 := DTNode.branch 8 l0 l6
  let n5 := DTNode.branch 9 l0 l6
  let n6 := DTNode.branch 9 l0 n3
  let n7 := DTNode.branch 8 l0 n5
  let n8 := DTNode.branch 2 l0 n7
  let n9 := DTNode.branch 3 l0 l5
  let n10 := DTNode.branch 2 l0 n9
  let n11 := DTNode.branch 3 n0 l5
  let n12 := DTNode.branch 2 l0 n11
  let n13 := DTNode.branch 1 n12 l4
  let n14 := DTNode.branch 7 l0 l5
  let n15 := DTNode.branch 3 l0 n14
  let n16 := DTNode.branch 2 l0 n15
  let n17 := DTNode.branch 5 l0 n5
  let n18 := DTNode.branch 2 l0 n17
  let n19 := DTNode.branch 9 n10 n13
  let n20 := DTNode.branch 7 n18 n19
  let n21 := DTNode.branch 4 n20 l2
  let n22 := DTNode.branch 10 l0 l5
  let n23 := DTNode.branch 3 l0 n22
  let n24 := DTNode.branch 2 l0 n23
  let n25 := DTNode.branch 10 n4 l5
  let n26 := DTNode.branch 3 n4 n25
  let n27 := DTNode.branch 2 l0 n26
  let n28 := DTNode.branch 6 n27 l4
  let n29 := DTNode.branch 9 n24 l4
  let n30 := DTNode.branch 1 n24 n29
  let n31 := DTNode.branch 7 l0 n30
  let n32 := DTNode.branch 10 n6 n21
  let n33 := DTNode.branch 9 n24 n28
  let n34 := DTNode.branch 8 n31 n32
  let n35 := DTNode.branch 7 n8 n33
  let n36 := DTNode.branch 9 l0 l4
  let n37 := DTNode.branch 7 l0 n36
  let n38 := DTNode.branch 5 n37 l3
  let n39 := DTNode.branch 1 n18 n38
  let n40 := DTNode.branch 5 l0 n4
  let n41 := DTNode.branch 2 l0 n40
  let n42 := DTNode.branch 7 n41 l4
  let n43 := DTNode.branch 1 n41 n42
  let n44 := DTNode.branch 1 l0 n38
  let n45 := DTNode.branch 10 n39 l2
  let n46 := DTNode.branch 9 l0 n43
  let n47 := DTNode.branch 8 n44 n45
  let n48 := DTNode.branch 4 n46 n47
  let n49 := DTNode.branch 3 n48 l1
  let n50 := DTNode.branch 5 l0 n7
  let n51 := DTNode.branch 11 n8 l3
  let n52 := DTNode.branch 1 n8 n51
  let n53 := DTNode.branch 5 l0 n52
  let n54 := DTNode.branch 11 n16 l3
  let n55 := DTNode.branch 5 n16 n54
  let n56 := DTNode.branch 1 n16 n55
  let n57 := DTNode.branch 8 n56 l2
  let n58 := DTNode.branch 10 n50 l5
  let n59 := DTNode.branch 6 n24 n29
  let n60 := DTNode.branch 7 n50 n58
  let n61 := DTNode.branch 3 n50 n60
  let n62 := DTNode.branch 2 l0 n61
  let n63 := DTNode.branch 10 n53 n57
  let n64 := DTNode.branch 4 n62 n63
  let n65 := DTNode.branch 11 n34 n49
  let n66 := DTNode.branch 7 l0 n59
  let n67 := DTNode.branch 11 n35 l3
  let n68 := DTNode.branch 4 n35 n67
  let n69 := DTNode.branch 5 n66 n68
  let n70 := DTNode.branch 1 n62 n69
  let n71 := DTNode.branch 6 n64 n65
  DTNode.branch 0 n70 n71

def evalDTNode : DTNode → Nat → Nat → Nat × Nat
  | .leaf c, _, rds => (c, rds)
  | .branch b lo hi, m, rds =>
    if m.testBit b then evalDTNode hi m (rds + 1) else evalDTNode lo m (rds + 1)

def evalDTUnif3Code (m : Nat) : Nat := (evalDTNode dtUnif3Root m 0).1
def evalDTUnif3Reads (m : Nat) : Nat := (evalDTNode dtUnif3Root m 0).2

/-- Exact `DIRECT_3` short-circuit road-read count on 12-bit mask `m`. -/
def d3BrReads (m ux xy yz z1 xz zy y1 : Nat) : Nat × Bool :=
  let bit (k : Nat) : Bool := (m >>> k) &&& 1 == 1
  if !bit ux then (1, false)
  else
    let (r1, ok1) :=
      if !bit xy then (2, false)
      else if !bit yz then (3, false)
      else if !bit z1 then (4, false)
      else (4, true)
    if ok1 then (r1, true)
    else if !bit xz then (r1 + 1, false)
    else if !bit zy then (r1 + 2, false)
    else if !bit y1 then (r1 + 3, false)
    else (r1 + 3, true)

def direct3Reads (m : Nat) : Nat :=
  let (ra, oka) := d3BrReads m 0 3 6 11 4 8 10
  if oka then ra
  else
    let (rb, okb) := d3BrReads m 1 5 4 11 6 7 9
    if okb then ra + rb
    else
      let (rc, _) := d3BrReads m 2 7 3 10 8 5 9
      ra + rb + rc

set_option maxRecDepth 16384 in
/-- Exact `0 / 4,096` verdict and ascending witness-order agreement of the `73`-node `DT_UNIF_3` DAG
    against `lut3Code` across all `4,096` 12-bit endings. -/
theorem dt_unif3_matches_lut3_all_4096 :
    ∀ hi : Fin 64, ∀ lo : Fin 64,
      evalDTUnif3Code (hi.val * 64 + lo.val) = lut3Code (hi.val * 64 + lo.val) := by
  decide

set_option maxRecDepth 16384 in
/-- Exact uniform-prior road-read statistics for `DT_UNIF_3` across all `4,096` endings:
    total `23,892` reads (`23892 / 4096 = 5.8330078125`), `512` settled in `3` reads, `4` in `12` reads. -/
theorem dt_unif3_exact_uniform_stats :
    sum4096 evalDTUnif3Reads = 23892 ∧
    sum4096 (fun m => if evalDTUnif3Reads m == 3 then 1 else 0) = 512 ∧
    sum4096 (fun m => if evalDTUnif3Reads m == 12 then 1 else 0) = 4 := by
  decide

set_option maxRecDepth 16384 in
/-- Exact uniform-prior road-read statistics for frozen `DIRECT_3` across all `4,096` endings:
    total `28,725` reads (`28725 / 4096 = 7.012939453125`), `512` settled in `3` reads. -/
theorem direct3_exact_uniform_reads :
    sum4096 direct3Reads = 28725 ∧
    sum4096 (fun m => if direct3Reads m == 3 then 1 else 0) = 512 := by
  decide

/-! ## 10. Word-Parallel Bitmask Leaf Recursion & Entry/Exit Filter Soundness (`BM_LEAF_k`) -/

/-- Exact inductive step for `CanComplete`: when at least one interior vertex remains unvisited,
    a valid completion exists iff there is an unvisited neighbor `w` of `u` from which
    the remaining `interior n \ insert w S` can be completed. -/
theorem canComplete_step_iff {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u : Fin n) (hne : (interior n \ S).Nonempty) :
    CanComplete G finish S u ↔
      ∃ w ∈ interior n \ S, G.edge u w ∧ CanComplete G finish (insert w S) w := by
  constructor
  · rintro ⟨ws, hnd, hmem, hch⟩
    cases ws with
    | nil =>
      rcases hne with ⟨x, hx⟩
      have := (hmem x).2 hx
      simp at this
    | cons w ws' =>
      rcases List.nodup_cons.mp hnd with ⟨hw_not_in, hnd'⟩
      rcases hch with ⟨huw, hch'⟩
      have hw_mem : w ∈ interior n \ S := (hmem w).1 (by simp)
      refine ⟨w, hw_mem, huw, ws', hnd', ?_, hch'⟩
      intro x
      rw [Finset.sdiff_insert, Finset.mem_erase]
      constructor
      · intro hx
        have hx_ne : x ≠ w := fun h => hw_not_in (h ▸ hx)
        exact ⟨hx_ne, (hmem x).1 (by simp [hx])⟩
      · rintro ⟨hx_ne, hx_diff⟩
        have hx_cons := (hmem x).2 hx_diff
        simp only [List.mem_cons] at hx_cons
        exact hx_cons.resolve_left hx_ne
  · rintro ⟨w, hw_mem, huw, ws', hnd', hmem', hch'⟩
    have hw_not_in : w ∉ ws' := by
      intro hw_in
      have := (hmem' w).1 hw_in
      rw [Finset.sdiff_insert, Finset.mem_erase] at this
      exact this.1 rfl
    refine ⟨w :: ws', List.nodup_cons.mpr ⟨hw_not_in, hnd'⟩, ?_, ⟨huw, hch'⟩⟩
    intro x
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact hw_mem
      · have := (hmem' x).1 hx
        rw [Finset.sdiff_insert, Finset.mem_erase] at this
        exact this.2
    · intro hx_diff
      by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr ((hmem' x).2 (by rw [Finset.sdiff_insert, Finset.mem_erase]; exact ⟨hxw, hx_diff⟩))

private lemma validChain_last_edge {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    ∀ (u : Fin n) (ws : List (Fin n)), ws ≠ [] → ValidChain G u finish ws →
      ∃ z ∈ ws, G.edge z finish
  | _, [], hne, _ => absurd rfl hne
  | _, [z], _, ⟨_, hzf⟩ => ⟨z, by simp, hzf⟩
  | _, w :: w' :: ws', _, ⟨_, hch⟩ => by
    rcases validChain_last_edge G finish w (w' :: ws') (List.cons_ne_nil _ _) hch with ⟨z, hz, hzf⟩
    exact ⟨z, List.mem_cons_of_mem w hz, hzf⟩

/-- Soundness of the `2`/`3`/`5`-op word-parallel entry/exit filter in `bm_bench.om` and `k4_enum.om`:
    any completable non-empty leaf must have (1) at least one entry edge `u → w`,
    (2) at least one exit edge `z → finish`, and (3) when `|U| ≥ 2`, distinct entry and exit vertices
    `w ≠ z` (so `ent = 0`, `ex = 0`, or `ent = ex = {w}` all prove `¬ CanComplete`). -/
theorem bitmask_entry_exit_necessary {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u : Fin n)
    (hcomp : CanComplete G finish S u) (hne : (interior n \ S).Nonempty) :
    (∃ w ∈ interior n \ S, G.edge u w) ∧
    (∃ z ∈ interior n \ S, G.edge z finish) ∧
    (2 ≤ (interior n \ S).card →
      ∃ w ∈ interior n \ S, ∃ z ∈ interior n \ S, w ≠ z ∧ G.edge u w ∧ G.edge z finish) := by
  rcases hcomp with ⟨ws, hnd, hmem, hch⟩
  cases ws with
  | nil =>
    rcases hne with ⟨x, hx⟩
    have := (hmem x).2 hx
    simp at this
  | cons w ws' =>
    rcases List.nodup_cons.mp hnd with ⟨hw_not_in, hnd'⟩
    rcases hch with ⟨huw, hch'⟩
    have hw_mem : w ∈ interior n \ S := (hmem w).1 (by simp)
    have hexit : ∃ z ∈ interior n \ S, G.edge z finish := by
      rcases validChain_last_edge G finish u (w :: ws') (List.cons_ne_nil _ _) ⟨huw, hch'⟩ with ⟨z, hz, hzf⟩
      exact ⟨z, (hmem z).1 hz, hzf⟩
    refine ⟨⟨w, hw_mem, huw⟩, hexit, ?_⟩
    intro hcard
    cases ws' with
    | nil =>
      have hsub : interior n \ S ⊆ {w} := by
        intro x hx
        have := (hmem x).2 hx
        simp at this
        simp [this]
      have hle : (interior n \ S).card ≤ 1 := by
        calc (interior n \ S).card ≤ ({w} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton w
      omega
    | cons w' ws'' =>
      rcases validChain_last_edge G finish w (w' :: ws'') (List.cons_ne_nil _ _) hch' with ⟨z, hz, hzf⟩
      have hz_mem : z ∈ interior n \ S := (hmem z).1 (List.mem_cons_of_mem w hz)
      have hwz : w ≠ z := fun h => hw_not_in (h ▸ hz)
      exact ⟨w, hw_mem, z, hz_mem, hwz, huw, hzf⟩

/-- Computable 4-bit `(ent, ex)` early-kill predicate matching `k4_enum.om` and `bm_bench.om`. -/
def k4FilterKilled (ent ex : Nat) : Bool :=
  (ent == 0) || (ex == 0) || ((ent == ex) && ((ent &&& (ent - 1)) == 0))

def countK4Pairs (f : Nat → Nat → Bool) : Nat :=
  (List.range 16).foldl (fun acc ent =>
    acc + (List.range 16).foldl (fun acc2 ex =>
      if f ent ex then acc2 + 1 else acc2) 0) 0

/-- Exact `k = 4` uniform early-kill count across all `256` `(ent, ex)` pairs (`2^20 = 256 × 4,096`):
    `16` killed by `ent = 0` (`65,536`), `15` by `ex = 0` (`61,440`), `4` by `ent = ex = {w}` (`16,384`),
    total `35 / 256` (`143,360 / 1,048,576 = 13.67%`) killed in `≤ 5` word ops. -/
theorem k4_entry_exit_filter_exact :
    countK4Pairs (fun ent _ => ent == 0) = 16 ∧
    countK4Pairs (fun ent ex => (ent != 0) && (ex == 0)) = 15 ∧
    countK4Pairs (fun ent ex => (ent != 0) && (ex != 0) && (ent == ex) && ((ent &&& (ent - 1)) == 0)) = 4 ∧
    countK4Pairs k4FilterKilled = 35 := by
  decide

/-! ## 11. Word-Parallel Forced-Move, Zero-Degree & Hybrid Composition Soundness (`BM_FORCED_k`, `UNIFIED`) -/

private lemma validChain_mem_pred {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    ∀ (u w : Fin n) (ws : List (Fin n)),
      ValidChain G u finish ws → w ∈ ws →
        (∃ ws', ws = w :: ws') ∨ (∃ x ∈ ws, G.edge x w)
  | _, _, [], _, hw => by simp at hw
  | _, w, a :: ws', ⟨_, hch⟩, hw => by
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Or.inl ⟨ws', rfl⟩
    · rcases validChain_mem_pred G finish a w ws' hch hw' with ⟨ws'', rfl⟩ | ⟨x, hx, hxw⟩
      · exact Or.inr ⟨a, List.mem_cons_self, hch.1⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hxw⟩

private lemma validChain_mem_succ {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    ∀ (u w : Fin n) (ws : List (Fin n)),
      ValidChain G u finish ws → w ∈ ws →
        G.edge w finish ∨ (∃ x ∈ ws, G.edge w x)
  | _, _, [], _, hw => by simp at hw
  | _, w, [a], ⟨_, hch⟩, hw => by
    simp only [List.mem_singleton] at hw
    subst hw
    exact Or.inl hch
  | _, w, a :: b :: ws', ⟨_, hch⟩, hw => by
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Or.inr ⟨b, List.mem_cons_of_mem w List.mem_cons_self, hch.1⟩
    · rcases validChain_mem_succ G finish a w (b :: ws') hch hw' with hwf | ⟨x, hx, hwx⟩
      · exact Or.inl hwf
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hwx⟩

/-- Forced-move soundness: if an unvisited town `w ∈ interior n \ S` has no incoming edge
    from any unvisited town in `interior n \ S`, then EVERY valid completion from `(S, u)`
    must visit `w` immediately first (`ws = w :: ws'`). Hence collapsing `ent := {w}`
    preserves both `CanComplete` truth and the exact ascending-lexicographical first witness. -/
theorem forced_next_of_no_internal_pred {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u w : Fin n) (hw : w ∈ interior n \ S)
    (hno : ∀ x ∈ interior n \ S, ¬ G.edge x w) :
    ∀ ws, ValidCompletion G finish S u ws → ∃ ws', ws = w :: ws' := by
  intro ws ⟨_, hmem, hch⟩
  have hw_ws : w ∈ ws := (hmem w).2 hw
  rcases validChain_mem_pred G finish u w ws hch hw_ws with hhead | ⟨x, hx_ws, hxw⟩
  · exact hhead
  · exact absurd hxw (hno x ((hmem x).1 hx_ws))

/-- Two-stranded-towns impossibility: if two distinct unvisited towns `w₁ ≠ w₂` both have
    no incoming edge from `interior n \ S`, then `¬ CanComplete G finish S u`. -/
theorem two_no_internal_pred_dead {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u w₁ w₂ : Fin n)
    (hw₁ : w₁ ∈ interior n \ S) (hw₂ : w₂ ∈ interior n \ S) (hne : w₁ ≠ w₂)
    (hno₁ : ∀ x ∈ interior n \ S, ¬ G.edge x w₁)
    (hno₂ : ∀ x ∈ interior n \ S, ¬ G.edge x w₂) :
    ¬ CanComplete G finish S u := by
  rintro ⟨ws, hvc⟩
  rcases forced_next_of_no_internal_pred G finish S u w₁ hw₁ hno₁ ws hvc with ⟨ws₁, h1⟩
  rcases forced_next_of_no_internal_pred G finish S u w₂ hw₂ hno₂ ws hvc with ⟨ws₂, h2⟩
  rw [h1] at h2
  exact hne (List.cons.inj h2).1

/-- Dead-end sink impossibility: if any unvisited town `w ∈ interior n \ S` has neither
    an outgoing edge into `interior n \ S` nor an exit edge to `finish`, then
    `¬ CanComplete G finish S u`. -/
theorem dead_end_in_unvisited_dead {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u w : Fin n) (hw : w ∈ interior n \ S)
    (hno_out : ∀ x ∈ interior n \ S, ¬ G.edge w x) (hno_fin : ¬ G.edge w finish) :
    ¬ CanComplete G finish S u := by
  rintro ⟨ws, _, hmem, hch⟩
  have hw_ws : w ∈ ws := (hmem w).2 hw
  rcases validChain_mem_succ G finish u w ws hch hw_ws with hwf | ⟨x, hx_ws, hwx⟩
  · exact hno_fin hwf
  · exact hno_out x ((hmem x).1 hx_ws) hwx

/-- Hybrid composition soundness (`AUT/TWIN + BM_LEAF/BM_FORCED`): if `σ ∈ Aut_{0,1}(G)` maps
    `(S, u)` to `(S.image σ, σ u)`, then any exact leaf decision procedure `P` satisfying
    `∀ S' u', P S' u' ↔ CanComplete G ⟨1, hn⟩ S' u'` agrees identically on both states. -/
theorem aut_leaf_composition_sound {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n)
    (σ : Equiv.Perm (Fin n)) (hσ : IsAut01 G ⟨0, by omega⟩ ⟨1, by omega⟩ σ)
    (P : Finset (Fin n) → Fin n → Prop)
    (hP : ∀ S' u', P S' u' ↔ CanComplete G ⟨1, by omega⟩ S' u')
    (S : Finset (Fin n)) (u : Fin n) :
    P S u ↔ P (S.image σ) (σ u) := by
  rw [hP, hP]
  exact aut_quotient_sound hn G σ hσ S u

/-! ## 12. Two-Sided Unit Propagation Soundness (`BM_UNIT`: Forced-Last & Unique-Target Rules) -/

private lemma validChain_last_of_no_succ {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    ∀ (u w : Fin n) (ws : List (Fin n)),
      ValidChain G u finish ws → w ∈ ws →
      (∀ x ∈ ws, ¬ G.edge w x) →
      G.edge w finish ∧ ws.getLast? = some w
  | _, _, [], _, hw, _ => by simp at hw
  | _, w, [a], ⟨_, hch⟩, hw, _ => by
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨hch, rfl⟩
  | _, w, a :: b :: ws', ⟨_, hch⟩, hw, hno => by
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact absurd hch.1 (hno b (List.mem_cons_of_mem w List.mem_cons_self))
    · have hno' : ∀ x ∈ b :: ws', ¬ G.edge w x :=
        fun x hx => hno x (List.mem_cons_of_mem a hx)
      rcases validChain_last_of_no_succ G finish a w (b :: ws') hch hw' hno' with ⟨hwf, hlast⟩
      exact ⟨hwf, by simpa using hlast⟩

/-- Forced-last soundness: if `w ∈ interior n \ S` has no outgoing edge into `interior n \ S`,
    then in any valid completion `ws`, `G.edge w finish` and `ws.getLast? = some w`.
    In particular, if `2 ≤ (interior n \ S).card`, `ws` cannot begin with `w`. -/
theorem forced_last_of_no_internal_succ {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u w : Fin n) (hw : w ∈ interior n \ S)
    (hno : ∀ x ∈ interior n \ S, ¬ G.edge w x) :
    ∀ ws, ValidCompletion G finish S u ws →
      G.edge w finish ∧ ws.getLast? = some w ∧
      (2 ≤ (interior n \ S).card → ∀ ws', ws ≠ w :: ws') := by
  intro ws ⟨hnd, hmem, hch⟩
  have hw_ws : w ∈ ws := (hmem w).2 hw
  have hno_ws : ∀ x ∈ ws, ¬ G.edge w x := fun x hx => hno x ((hmem x).1 hx)
  rcases validChain_last_of_no_succ G finish u w ws hch hw_ws hno_ws with ⟨hwf, hlast⟩
  refine ⟨hwf, hlast, ?_⟩
  intro hcard ws' hws
  subst hws
  cases ws' with
  | nil =>
    have hsub : interior n \ S ⊆ {w} := by
      intro x hx
      have := (hmem x).2 hx
      simp at this
      simp [this]
    have hle : (interior n \ S).card ≤ 1 := by
      calc (interior n \ S).card ≤ ({w} : Finset (Fin n)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton w
    omega
  | cons b bs =>
    exact hno b ((hmem b).1 (List.mem_cons_of_mem w List.mem_cons_self)) hch.2.1

/-- Two-forced-exits impossibility: if two distinct `w₁ ≠ w₂ ∈ interior n \ S` both have
    no outgoing edge into `interior n \ S`, then `¬ CanComplete G finish S u`. -/
theorem two_no_internal_succ_dead {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u w₁ w₂ : Fin n)
    (hw₁ : w₁ ∈ interior n \ S) (hw₂ : w₂ ∈ interior n \ S) (hne : w₁ ≠ w₂)
    (hno₁ : ∀ x ∈ interior n \ S, ¬ G.edge w₁ x)
    (hno₂ : ∀ x ∈ interior n \ S, ¬ G.edge w₂ x) :
    ¬ CanComplete G finish S u := by
  rintro ⟨ws, hvc⟩
  have h1 := (forced_last_of_no_internal_succ G finish S u w₁ hw₁ hno₁ ws hvc).2.1
  have h2 := (forced_last_of_no_internal_succ G finish S u w₂ hw₂ hno₂ ws hvc).2.1
  rw [h1] at h2
  exact hne (Option.some.inj h2)

private lemma validChain_unique_succ_mem_tail {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    ∀ (u w v : Fin n) (ws : List (Fin n)),
      ValidChain G u finish ws → w ∈ ws →
      ¬ G.edge w finish → (∀ x ∈ ws, G.edge w x → x = v) →
      ∃ p q, ws = p ++ w :: v :: q
  | _, _, _, [], _, hw, _, _ => by simp at hw
  | _, w, _, [a], ⟨_, hch⟩, hw, hnf, _ => by
    simp only [List.mem_singleton] at hw
    subst hw
    exact absurd hch hnf
  | _, w, v, a :: b :: ws', ⟨_, hch⟩, hw, hnf, huniq => by
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · have hbv : b = v := huniq b (List.mem_cons_of_mem w List.mem_cons_self) hch.1
      subst hbv
      exact ⟨[], ws', rfl⟩
    · have huniq' : ∀ x ∈ b :: ws', G.edge w x → x = v :=
        fun x hx hwx => huniq x (List.mem_cons_of_mem a hx) hwx
      rcases validChain_unique_succ_mem_tail G finish a w v (b :: ws') hch hw' hnf huniq' with ⟨p, q, hpq⟩
      exact ⟨a :: p, q, by simp [hpq]⟩

/-- Unique-target early-entry prohibition (`ent &= ~om` in `bm_unit_bench.om`):
    if `w ∈ interior n \ S` cannot exit to `finish` and has unique internal successor `v`,
    then NO valid completion from `(S, u)` can visit `v` first (`ws ≠ v :: ws'`). -/
theorem unique_target_forbids_early_entry {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u w v : Fin n)
    (hw : w ∈ interior n \ S) (hnf : ¬ G.edge w finish)
    (huniq : ∀ x ∈ interior n \ S, G.edge w x → x = v) :
    ∀ ws, ValidCompletion G finish S u ws → ∀ ws', ws ≠ v :: ws' := by
  intro ws ⟨hnd, hmem, hch⟩ ws' hws
  subst hws
  have hw_ws : w ∈ v :: ws' := (hmem w).2 hw
  have huniq_ws : ∀ x ∈ v :: ws', G.edge w x → x = v :=
    fun x hx hwx => huniq x ((hmem x).1 hx) hwx
  rcases validChain_unique_succ_mem_tail G finish u w v (v :: ws') hch hw_ws hnf huniq_ws with ⟨p, q, hpq⟩
  cases p with
  | nil =>
    have hvw : v = w := (List.cons.inj hpq).1
    subst hvw
    rcases List.nodup_cons.mp hnd with ⟨hv_not, _⟩
    have hv_in : v ∈ ws' := by
      have htail : ws' = v :: q := (List.cons.inj hpq).2
      rw [htail]
      exact List.mem_cons_self
    exact hv_not hv_in
  | cons a p' =>
    have hva : v = a := (List.cons.inj hpq).1
    subst hva
    rcases List.nodup_cons.mp hnd with ⟨hv_not, _⟩
    have hv_in : v ∈ ws' := by
      have htail : ws' = p' ++ w :: v :: q := (List.cons.inj hpq).2
      rw [htail]
      simp
    exact hv_not hv_in

/-- Unique-target collision impossibility (`fout_t & om != 0` in `bm_unit_bench.om`):
    if two distinct `w₁ ≠ w₂ ∈ interior n \ S` both cannot exit to `finish` and share the
    exact same unique internal successor `v`, then `¬ CanComplete G finish S u`. -/
theorem unique_target_collision_dead {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u w₁ w₂ v : Fin n)
    (hw₁ : w₁ ∈ interior n \ S) (hw₂ : w₂ ∈ interior n \ S) (hne : w₁ ≠ w₂)
    (hnf₁ : ¬ G.edge w₁ finish) (hnf₂ : ¬ G.edge w₂ finish)
    (huniq₁ : ∀ x ∈ interior n \ S, G.edge w₁ x → x = v)
    (huniq₂ : ∀ x ∈ interior n \ S, G.edge w₂ x → x = v) :
    ¬ CanComplete G finish S u := by
  rintro ⟨ws, hnd, hmem, hch⟩
  have hu1 : ∀ x ∈ ws, G.edge w₁ x → x = v := fun x hx hwx => huniq₁ x ((hmem x).1 hx) hwx
  have hu2 : ∀ x ∈ ws, G.edge w₂ x → x = v := fun x hx hwx => huniq₂ x ((hmem x).1 hx) hwx
  rcases validChain_unique_succ_mem_tail G finish u w₁ v ws hch ((hmem w₁).2 hw₁) hnf₁ hu1 with ⟨p₁, q₁, hp₁⟩
  rcases validChain_unique_succ_mem_tail G finish u w₂ v ws hch ((hmem w₂).2 hw₂) hnf₂ hu2 with ⟨p₂, q₂, hp₂⟩
  have hv1 : ws[p₁.length + 1]'(by rw [hp₁]; simp) = v := by simp [hp₁]
  have hv2 : ws[p₂.length + 1]'(by rw [hp₂]; simp) = v := by simp [hp₂]
  have hlen1 : p₁.length + 1 = p₂.length + 1 :=
    (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm)
  have hlen : p₁.length = p₂.length := Nat.succ.inj hlen1
  have hw1 : ws[p₁.length]'(by rw [hp₁]; simp) = w₁ := by simp [hp₁]
  have hw2 : ws[p₂.length]'(by rw [hp₂]; simp) = w₂ := by simp [hp₂]
  have hw1' : ws[p₂.length]'(by rw [hp₂]; simp) = w₁ := by simpa [hlen] using hw1
  exact hne (hw1'.symm.trans hw2)

/-! ## 13. Bitmask Reachability (`BM_REACH`) & Word-Parallel Meet-in-the-Middle (`BM_MITM`) Soundness -/

/-- Directed reachability from `a` to `b` via intermediate vertices inside `U` (and `b ∈ U`). -/
inductive CanReachIn {n : Nat} (G : OpenDigraph n) (U : Finset (Fin n)) : Fin n → Fin n → Prop
  | single {a b : Fin n} : b ∈ U → G.edge a b → CanReachIn G U a b
  | step {a b c : Fin n} : b ∈ U → G.edge a b → CanReachIn G U b c → CanReachIn G U a c

private lemma validChain_fwd_reach {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (U : Finset (Fin n)) :
    ∀ (u : Fin n) (ws : List (Fin n)),
      ValidChain G u finish ws → (∀ y ∈ ws, y ∈ U) →
      ∀ x ∈ ws, CanReachIn G U u x
  | _, [], _, _, _, hx => by simp at hx
  | u, w :: ws', ⟨huw, hch⟩, hsub, x, hx => by
    have hwU : w ∈ U := hsub w List.mem_cons_self
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact CanReachIn.single hwU huw
    · exact CanReachIn.step hwU huw
        (validChain_fwd_reach G finish U w ws' hch (fun y hy => hsub y (List.mem_cons_of_mem w hy)) x hx')

private lemma validChain_bwd_reach {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (U : Finset (Fin n)) :
    ∀ (u : Fin n) (ws : List (Fin n)),
      ValidChain G u finish ws → (∀ y ∈ ws, y ∈ U) →
      ∀ x ∈ ws, CanReachIn G (insert finish U) x finish
  | _, [], _, _, _, hx => by simp at hx
  | _, [w], ⟨_, hwf⟩, _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact CanReachIn.single (Finset.mem_insert_self finish U) hwf
  | _, w :: w' :: ws', ⟨_, hch⟩, hsub, x, hx => by
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · have hw'U : w' ∈ insert finish U :=
        Finset.mem_insert_of_mem (hsub w' (List.mem_cons_of_mem x List.mem_cons_self))
      exact CanReachIn.step hw'U hch.1
        (validChain_bwd_reach G finish U x (w' :: ws') hch
          (fun y hy => hsub y (List.mem_cons_of_mem x hy)) w' List.mem_cons_self)
    · exact validChain_bwd_reach G finish U w (w' :: ws') hch
        (fun y hy => hsub y (List.mem_cons_of_mem w hy)) x hx'

/-- Soundness of forward & backward bitmask reachability (`BM_REACH` in `bm_unit_bench.om`):
    every unvisited vertex `x ∈ U = interior n \ S` must be forward-reachable from `u` inside `U`
    and backward-reachable to `finish` inside `{finish} ∪ U`. -/
theorem reachability_necessary {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (S : Finset (Fin n)) (u : Fin n) (hcomp : CanComplete G finish S u) :
    ∀ x ∈ interior n \ S,
      CanReachIn G (interior n \ S) u x ∧
      CanReachIn G (insert finish (interior n \ S)) x finish := by
  rcases hcomp with ⟨ws, _, hmem, hch⟩
  intro x hx
  have hsub : ∀ y ∈ ws, y ∈ interior n \ S := fun y hy => (hmem y).1 hy
  exact ⟨validChain_fwd_reach G finish (interior n \ S) u ws hch hsub x ((hmem x).2 hx),
         validChain_bwd_reach G finish (interior n \ S) u ws hch hsub x ((hmem x).2 hx)⟩

/-- Left half of a Meet-in-the-Middle split: a simple path from `start` visiting exactly `L`
    and terminating at `u ∈ L`. -/
def ValidLeftHalf {n : Nat} (G : OpenDigraph n) (start : Fin n)
    (L : Finset (Fin n)) (u : Fin n) : Prop :=
  ∃ p : List (Fin n), (p ++ [u]).Nodup ∧ (∀ x, x ∈ p ++ [u] ↔ x ∈ L) ∧ ValidChain G start u p

/-- Right half of a Meet-in-the-Middle split: a simple path starting at `v ∈ R`,
    visiting exactly `R`, and exiting to `finish`. -/
def ValidRightHalf {n : Nat} (G : OpenDigraph n) (finish : Fin n)
    (R : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ q : List (Fin n), (v :: q).Nodup ∧ (∀ x, x ∈ v :: q ↔ x ∈ R) ∧ ValidChain G v finish q

private lemma validChain_append_iff {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    ∀ (a u v : Fin n) (p q : List (Fin n)),
      ValidChain G a finish (p ++ u :: v :: q) ↔
        ValidChain G a u p ∧ G.edge u v ∧ ValidChain G v finish q
  | a, u, v, [], q => by
    simp [ValidChain]
  | a, u, v, w :: ps, q => by
    simp only [List.cons_append, ValidChain]
    rw [validChain_append_iff G finish w u v ps q]
    tauto

private lemma validChain_append_mid_iff {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    ∀ (a u m v : Fin n) (p q : List (Fin n)),
      ValidChain G a finish (p ++ u :: m :: v :: q) ↔
        ValidChain G a u p ∧ G.edge u m ∧ G.edge m v ∧ ValidChain G v finish q
  | a, u, m, v, [], q => by
    simp [ValidChain]
  | a, u, m, v, w :: ps, q => by
    simp only [List.cons_append, ValidChain]
    rw [validChain_append_mid_iff G finish w u m v ps q]
    tauto

private lemma ne_nil_concat {α : Type*} :
    ∀ (l : List α), l ≠ [] → ∃ p u, l = p ++ [u]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
    let ⟨p, u, hp⟩ := ne_nil_concat (y :: rest) (List.cons_ne_nil y rest)
    ⟨x :: p, u, by simp [hp]⟩

private lemma list_split_even {α : Type*} {h : Nat} (hh : 1 ≤ h) (ws : List α)
    (hlen : ws.length = 2 * h) :
    ∃ p u v q, ws = p ++ u :: v :: q ∧ (p ++ [u]).length = h ∧ (v :: q).length = h := by
  have h1 : (ws.take h).length = h := by simp [hlen]; omega
  have h2 : (ws.drop h).length = h := by simp [hlen]; omega
  have hne1 : ws.take h ≠ [] := by intro he; rw [he] at h1; simp at h1; omega
  have hne2 : ws.drop h ≠ [] := by intro he; rw [he] at h2; simp at h2; omega
  obtain ⟨p, u, hpu⟩ := ne_nil_concat (ws.take h) hne1
  cases hdrop : ws.drop h with
  | nil => exact absurd hdrop hne2
  | cons v q =>
    refine ⟨p, u, v, q, ?_, ?_, ?_⟩
    · have hcat := List.take_append_drop h ws
      rw [hpu, hdrop] at hcat
      simpa [List.append_assoc] using hcat.symm
    · rw [← hpu]; exact h1
    · rw [← hdrop]; exact h2

private lemma list_split_odd {α : Type*} {h : Nat} (hh : 1 ≤ h) (ws : List α)
    (hlen : ws.length = 2 * h + 1) :
    ∃ p u m v q, ws = p ++ u :: m :: v :: q ∧ (p ++ [u]).length = h ∧ (v :: q).length = h := by
  have h1 : (ws.take h).length = h := by simp [hlen]; omega
  have h2 : (ws.drop h).length = h + 1 := by simp [hlen]; omega
  have hne1 : ws.take h ≠ [] := by intro he; rw [he] at h1; simp at h1; omega
  obtain ⟨p, u, hpu⟩ := ne_nil_concat (ws.take h) hne1
  cases hdrop : ws.drop h with
  | nil => rw [hdrop] at h2; simp at h2
  | cons m rest =>
    cases hrest : rest with
    | nil => rw [hdrop, hrest] at h2; simp at h2; omega
    | cons v q =>
      refine ⟨p, u, m, v, q, ?_, ?_, ?_⟩
      · have hcat := List.take_append_drop h ws
        rw [hpu, hdrop, hrest] at hcat
        simpa [List.append_assoc] using hcat.symm
      · rw [← hpu]; exact h1
      · rw [hdrop, hrest] at h2; simp at h2 ⊢; omega

/-- Even-`r` Word-Parallel Meet-in-the-Middle Exactness (`mitm_bench.om`):
    when `|interior n| = 2h` (`h ≥ 1`), a Hamiltonian completion from `start` to `finish`
    exists iff `interior n` partitions into disjoint `h`-sets `L, R` with a valid left half
    ending at `u ∈ L`, a valid right half starting at `v ∈ R`, and bridging edge `u → v`. -/
theorem mitm_split_even_iff {n h : Nat} (hh : 1 ≤ h) (G : OpenDigraph n)
    (start finish : Fin n) (hcard : (interior n).card = 2 * h) :
    CanComplete G finish ∅ start ↔
      ∃ L R : Finset (Fin n), Disjoint L R ∧ L ∪ R = interior n ∧
        L.card = h ∧ R.card = h ∧
        ∃ u v : Fin n, ValidLeftHalf G start L u ∧ ValidRightHalf G finish R v ∧ G.edge u v := by
  constructor
  · rintro ⟨ws, hnd, hmem, hch⟩
    have hmem' : ∀ x, x ∈ ws ↔ x ∈ interior n := by
      intro x; simpa using hmem x
    have hto : ws.toFinset = interior n := by
      ext x; simp [hmem']
    have hlen : ws.length = 2 * h := by
      rw [← List.toFinset_card_of_nodup hnd, hto, hcard]
    rcases list_split_even hh ws hlen with ⟨p, u, v, q, hws, hlp, hlq⟩
    subst hws
    have hnd_split : (p ++ [u]).Nodup ∧ (v :: q).Nodup ∧ Disjoint (p ++ [u]).toFinset (v :: q).toFinset := by
      have hcat : p ++ u :: v :: q = (p ++ [u]) ++ (v :: q) := by simp [List.append_assoc]
      rw [hcat, List.nodup_append] at hnd
      refine ⟨hnd.1, hnd.2.1, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hnd.2.2 x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
    rcases hnd_split with ⟨hndL, hndR, hdisj⟩
    have hch_split := (validChain_append_iff G finish start u v p q).mp hch
    refine ⟨(p ++ [u]).toFinset, (v :: q).toFinset, hdisj, ?_, ?_, ?_, u, v,
            ⟨p, hndL, fun x => by simp [or_comm], hch_split.1⟩,
            ⟨q, hndR, fun x => by simp, hch_split.2.2⟩,
            hch_split.2.1⟩
    · ext x
      simp only [Finset.mem_union, List.mem_toFinset, ← hmem']
      simp; tauto
    · rw [List.toFinset_card_of_nodup hndL, hlp]
    · rw [List.toFinset_card_of_nodup hndR, hlq]
  · rintro ⟨L, R, hdisj, hunion, _, _, u, v, ⟨p, hndL, hmemL, hchL⟩, ⟨q, hndR, hmemR, hchR⟩, huv⟩
    refine ⟨p ++ u :: v :: q, ?_, ?_, (validChain_append_iff G finish start u v p q).mpr ⟨hchL, huv, hchR⟩⟩
    · have hcat : p ++ u :: v :: q = (p ++ [u]) ++ (v :: q) := by simp [List.append_assoc]
      rw [hcat, List.nodup_append]
      refine ⟨hndL, hndR, ?_⟩
      intro x hx y hy hxy
      subst hxy
      exact Finset.disjoint_left.mp hdisj ((hmemL x).1 hx) ((hmemR x).1 hy)
    · intro x
      have hcat : p ++ u :: v :: q = (p ++ [u]) ++ (v :: q) := by simp [List.append_assoc]
      rw [hcat, List.mem_append, hmemL, hmemR, ← Finset.mem_union, hunion]
      simp

/-- Odd-`r` Word-Parallel Meet-in-the-Middle 1-Vertex-Bridge Exactness (`mitm_bench.om`):
    when `|interior n| = 2h + 1` (`h ≥ 1`), a Hamiltonian completion from `start` to `finish`
    exists iff `interior n` partitions into `L ∪ {m} ∪ R` with `|L| = |R| = h`, valid left half
    ending at `u`, valid right half starting at `v`, and bridging edges `u → m` and `m → v`. -/
theorem mitm_split_odd_iff {n h : Nat} (hh : 1 ≤ h) (G : OpenDigraph n)
    (start finish : Fin n) (hcard : (interior n).card = 2 * h + 1) :
    CanComplete G finish ∅ start ↔
      ∃ (m : Fin n) (L R : Finset (Fin n)),
        m ∈ interior n ∧ m ∉ L ∧ m ∉ R ∧ Disjoint L R ∧
        L ∪ insert m R = interior n ∧ L.card = h ∧ R.card = h ∧
        ∃ u v : Fin n, ValidLeftHalf G start L u ∧ ValidRightHalf G finish R v ∧
          G.edge u m ∧ G.edge m v := by
  constructor
  · rintro ⟨ws, hnd, hmem, hch⟩
    have hmem' : ∀ x, x ∈ ws ↔ x ∈ interior n := by
      intro x; simpa using hmem x
    have hto : ws.toFinset = interior n := by
      ext x; simp [hmem']
    have hlen : ws.length = 2 * h + 1 := by
      rw [← List.toFinset_card_of_nodup hnd, hto, hcard]
    rcases list_split_odd hh ws hlen with ⟨p, u, m, v, q, hws, hlp, hlq⟩
    subst hws
    have hcat : p ++ u :: m :: v :: q = (p ++ [u]) ++ (m :: v :: q) := by simp [List.append_assoc]
    rw [hcat, List.nodup_append] at hnd
    rcases hnd with ⟨hndL, hndMR, hdisj_raw⟩
    rcases List.nodup_cons.mp hndMR with ⟨hm_not_R, hndR⟩
    have hdisj : Disjoint (p ++ [u]).toFinset (v :: q).toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hdisj_raw x (List.mem_toFinset.mp hx1) x (List.mem_cons_of_mem m (List.mem_toFinset.mp hx2)) rfl
    have hm_not_L : m ∉ (p ++ [u]).toFinset := by
      intro hmL
      exact hdisj_raw m (List.mem_toFinset.mp hmL) m List.mem_cons_self rfl
    have hch_split := (validChain_append_mid_iff G finish start u m v p q).mp hch
    refine ⟨m, (p ++ [u]).toFinset, (v :: q).toFinset, ?_, hm_not_L, by simpa using hm_not_R, hdisj,
            ?_, ?_, ?_, u, v,
            ⟨p, hndL, fun x => by simp [or_comm], hch_split.1⟩,
            ⟨q, hndR, fun x => by simp, hch_split.2.2.2⟩,
            hch_split.2.1, hch_split.2.2.1⟩
    · exact (hmem' m).1 (by simp)
    · ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, ← hmem']
      simp; tauto
    · rw [List.toFinset_card_of_nodup hndL, hlp]
    · rw [List.toFinset_card_of_nodup hndR, hlq]
  · rintro ⟨m, L, R, _, hmL, hmR, hdisj, hunion, _, _, u, v,
            ⟨p, hndL, hmemL, hchL⟩, ⟨q, hndR, hmemR, hchR⟩, hum, hmv⟩
    refine ⟨p ++ u :: m :: v :: q, ?_, ?_,
            (validChain_append_mid_iff G finish start u m v p q).mpr ⟨hchL, hum, hmv, hchR⟩⟩
    · have hcat : p ++ u :: m :: v :: q = (p ++ [u]) ++ (m :: v :: q) := by simp [List.append_assoc]
      rw [hcat, List.nodup_append]
      refine ⟨hndL, List.nodup_cons.mpr ⟨fun h => hmR ((hmemR m).1 h), hndR⟩, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hmL ((hmemL x).1 hx)
      · exact Finset.disjoint_left.mp hdisj ((hmemL x).1 hx) ((hmemR x).1 hy')
    · intro x
      have hcat : p ++ u :: m :: v :: q = (p ++ [u]) ++ (m :: v :: q) := by simp [List.append_assoc]
      rw [hcat, List.mem_append, List.mem_cons, hmemL, hmemR]
      have h1 : x ∈ L ∨ x = m ∨ x ∈ R ↔ x ∈ L ∪ insert m R := by
        simp [Finset.mem_union, Finset.mem_insert]; tauto
      rw [h1, hunion]
      simp

/-! ## 16. Exact Algebraic Forgetting: Inclusion-Exclusion (`IE_EXACT`, `IE_TWIN`, `IE_PARITY`)
    & Additional Broken-Model Negative Controls -/

/-- All lists of length `k` whose elements are drawn from `A`. -/
def allListsOfLen {α : Type*} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => A.flatMap (fun a => (allListsOfLen A k).map (a :: ·))

/-- All sublists of `I` (ordered powerset of `I`). -/
def sublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: l => sublists l ++ (sublists l).map (a :: ·)

/-- Alternating-sign sum `∑_{A ∈ xs} (-1)^(r - |A|) * f A`. -/
def altSignSum {α : Type*} (r : Nat) (f : List α → Int) (xs : List (List α)) : Int :=
  xs.foldr (fun A acc => (-1 : Int) ^ (r - A.length) * f A + acc) 0

/-- Decidable `ValidChain` checker via `Classical.dec`. -/
noncomputable def validChainB {n : Nat} (G : OpenDigraph n) (finish : Fin n) :
    Fin n → List (Fin n) → Bool := by
  classical
  exact fun u ws => decide (ValidChain G u finish ws)

/-- Exact list of valid walks of length `k + 1` from `start` to `finish` staying inside `A`. -/
noncomputable def walksInList {n : Nat} (G : OpenDigraph n) (start finish : Fin n)
    (k : Nat) (A : List (Fin n)) : List (List (Fin n)) :=
  (allListsOfLen A k).filter (fun ws => validChainB G finish start ws)

/-- Exact count `W_{k+1}(start → finish | A)`. -/
noncomputable def WalksIn {n : Nat} (G : OpenDigraph n) (start finish : Fin n)
    (k : Nat) (A : List (Fin n)) : Nat :=
  (walksInList G start finish k A).length

/-- Exact list of directed Hamiltonian walks visiting nodup interior list `I`. -/
noncomputable def hamWalksList {n : Nat} (G : OpenDigraph n) (start finish : Fin n)
    (I : List (Fin n)) : List (List (Fin n)) :=
  (walksInList G start finish I.length I).filter (fun ws => decide ws.Nodup)

/-- Exact `#P` count of directed Hamiltonian `start → finish` paths over `I`. -/
noncomputable def HamCount {n : Nat} (G : OpenDigraph n) (start finish : Fin n)
    (I : List (Fin n)) : Nat :=
  (hamWalksList G start finish I).length

private lemma mem_allListsOfLen {α : Type*} :
    ∀ (A : List α) (k : Nat) (ws : List α),
      ws ∈ allListsOfLen A k ↔ ws.length = k ∧ ∀ x ∈ ws, x ∈ A
  | _, 0, [] => by simp [allListsOfLen]
  | _, 0, _ :: _ => by simp [allListsOfLen]
  | A, k + 1, [] => by simp [allListsOfLen]
  | A, k + 1, a :: ws => by
    simp only [allListsOfLen, List.mem_flatMap, List.mem_map, List.cons.injEq]
    constructor
    · rintro ⟨a', ha', ws', hws', rfl, rfl⟩
      have ih := (mem_allListsOfLen A k ws').mp hws'
      refine ⟨by simp [ih.1], ?_⟩
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha'
      · exact ih.2 x hx'
    · rintro ⟨hlen, hmem⟩
      refine ⟨a, hmem a List.mem_cons_self, ws, ?_, rfl, rfl⟩
      exact (mem_allListsOfLen A k ws).mpr
        ⟨by simpa using hlen, fun x hx => hmem x (List.mem_cons_of_mem a hx)⟩

private lemma nodup_allListsOfLen {α : Type*} {A : List α} (hA : A.Nodup) :
    ∀ k : Nat, (allListsOfLen A k).Nodup
  | 0 => by simp [allListsOfLen]
  | k + 1 => by
    simp only [allListsOfLen]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      exact (nodup_allListsOfLen hA k).map (fun _ _ h => (List.cons.inj h).2)
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij ws h1 h2
      rcases List.mem_map.mp h1 with ⟨_, _, h1e⟩
      rcases List.mem_map.mp h2 with ⟨_, _, h2e⟩
      have ha : A[i] = A[j] := by
        have := h1e.trans h2e.symm
        exact (List.cons.inj this).1
      exact Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hA).mp ha)

private lemma allListsOfLen_map {α β : Type*} (f : α → β) :
    ∀ (A : List α) (k : Nat),
      allListsOfLen (A.map f) k = (allListsOfLen A k).map (List.map f)
  | _, 0 => by simp [allListsOfLen]
  | A, k + 1 => by
    simp only [allListsOfLen, List.flatMap_map, List.map_flatMap, List.map_map]
    congr 1
    funext a
    rw [allListsOfLen_map f A k, List.map_map]
    rfl

private lemma altSignSum_append {α : Type*} (r : Nat) (f : List α → Int)
    (xs ys : List (List α)) :
    altSignSum r f (xs ++ ys) = altSignSum r f xs + altSignSum r f ys := by
  induction xs with
  | nil => simp [altSignSum]
  | cons A xs ih =>
    simp only [List.cons_append, altSignSum, List.foldr_cons] at ih ⊢
    omega

private lemma altSignSum_congr {α : Type*} (r : Nat) {f g : List α → Int}
    (xs : List (List α)) (h : ∀ A ∈ xs, f A = g A) :
    altSignSum r f xs = altSignSum r g xs := by
  induction xs with
  | nil => rfl
  | cons A xs ih =>
    simp only [altSignSum, List.foldr_cons] at ih ⊢
    rw [h A List.mem_cons_self, ih (fun B hB => h B (List.mem_cons_of_mem A hB))]

private lemma altSignSum_add {α : Type*} (r : Nat) (f g : List α → Int) (xs : List (List α)) :
    altSignSum r (fun A => f A + g A) xs = altSignSum r f xs + altSignSum r g xs := by
  induction xs with
  | nil => simp [altSignSum]
  | cons A xs ih =>
    simp only [altSignSum, List.foldr_cons] at ih ⊢
    have hmul : (-1 : Int) ^ (r - A.length) * (f A + g A) =
        (-1 : Int) ^ (r - A.length) * f A + (-1 : Int) ^ (r - A.length) * g A := Int.mul_add _ _ _
    omega

private lemma altSignSum_zero {α : Type*} (r : Nat) (xs : List (List α)) :
    altSignSum r (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons A xs ih =>
    simp only [altSignSum, List.foldr_cons] at ih ⊢
    rw [ih]; simp

private lemma altSignSum_foldr_swap {α β : Type*} (r : Nat) (g : β → List α → Int)
    (xs : List (List α)) (ws : List β) :
    altSignSum r (fun A => ws.foldr (fun w acc => g w A + acc) 0) xs =
    ws.foldr (fun w acc => altSignSum r (fun A => g w A) xs + acc) 0 := by
  induction ws with
  | nil => simpa using altSignSum_zero r xs
  | cons w ws ih =>
    simp only [List.foldr_cons]
    rw [altSignSum_add, ih]

private lemma mem_sublists_len_le {α : Type*} :
    ∀ {I A : List α}, A ∈ sublists I → A.length ≤ I.length
  | [], A, h => by simp [sublists] at h; subst h; simp
  | a :: l, A, h => by
    simp only [sublists, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨B, hB, rfl⟩
    · have := mem_sublists_len_le h1; simp; omega
    · have := mem_sublists_len_le hB; simp; omega

private lemma mem_sublists_nodup {α : Type*} :
    ∀ {I A : List α}, I.Nodup → A ∈ sublists I → A.Nodup
  | [], A, _, h => by simp [sublists] at h; subst h; exact List.nodup_nil
  | a :: l, A, hnd, h => by
    rcases List.nodup_cons.mp hnd with ⟨hal, hl⟩
    simp only [sublists, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨B, hB, rfl⟩
    · exact mem_sublists_nodup hl h1
    · refine List.nodup_cons.mpr ⟨?_, mem_sublists_nodup hl hB⟩
      intro haB
      have hsub : ∀ {I' B' : List α}, B' ∈ sublists I' → ∀ x ∈ B', x ∈ I' := by
        intro I'
        induction I' with
        | nil => intro B' hB' x hx; simp [sublists] at hB'; subst hB'; simp at hx
        | cons b m ihm =>
          intro B' hB' x hx
          simp only [sublists, List.mem_append, List.mem_map] at hB'
          rcases hB' with h1' | ⟨C, hC, rfl⟩
          · exact List.mem_cons_of_mem b (ihm h1' x hx)
          · rw [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem b (ihm hC x hx')
      exact hal (hsub hB a haB)

private lemma altSignSum_indicator {α : Type*} [DecidableEq α] (ws : List α) :
    ∀ (I : List α), I.Nodup →
      altSignSum I.length (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) (sublists I) =
      if (∀ x ∈ ws, x ∈ I) ∧ (∀ x ∈ I, x ∈ ws) then 1 else 0
  | [], _ => by
    simp only [sublists, altSignSum, List.foldr_cons, List.foldr_nil, List.length_nil,
      Nat.sub_zero, Int.add_zero, List.not_mem_nil, imp_false, IsEmpty.forall_iff]
    by_cases h : ∀ x : α, x ∉ ws <;> simp [h]
  | a :: l, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hal, hl⟩
    simp only [sublists, List.length_cons]
    rw [altSignSum_append]
    have h1 : altSignSum (l.length + 1) (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) (sublists l) =
        - altSignSum l.length (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) (sublists l) := by
      have hneg : ∀ (xs : List (List α)), (∀ A ∈ xs, A.length ≤ l.length) →
          altSignSum (l.length + 1) (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) xs =
          - altSignSum l.length (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) xs := by
        intro xs hxs
        induction xs with
        | nil => simp [altSignSum]
        | cons A xs ih =>
          have hAl : A.length ≤ l.length := hxs A List.mem_cons_self
          have hsub : l.length + 1 - A.length = (l.length - A.length) + 1 := by omega
          simp only [altSignSum, List.foldr_cons] at ih ⊢
          rw [ih (fun B hB => hxs B (List.mem_cons_of_mem A hB)), hsub]
          have hpow : (-1 : Int) ^ ((l.length - A.length) + 1) = -((-1 : Int) ^ (l.length - A.length)) := by
            rw [Int.pow_succ]; omega
          rw [hpow, Int.neg_mul]
          omega
      exact hneg (sublists l) (fun A hA => mem_sublists_len_le hA)
    have h2 : altSignSum (l.length + 1) (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0)
        ((sublists l).map (a :: ·)) =
        altSignSum l.length (fun A => if ∀ x ∈ ws.filter (· != a), x ∈ A then (1 : Int) else 0) (sublists l) := by
      have hmap : ∀ (xs : List (List α)),
          altSignSum (l.length + 1) (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) (xs.map (a :: ·)) =
          altSignSum l.length (fun A => if ∀ x ∈ ws.filter (· != a), x ∈ A then (1 : Int) else 0) xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons A xs ih =>
          simp only [List.map_cons, altSignSum, List.foldr_cons, List.length_cons,
            Nat.add_sub_add_right] at ih ⊢
          rw [ih]
          have hiff : (∀ x ∈ ws, x ∈ a :: A) ↔ (∀ x ∈ ws.filter (· != a), x ∈ A) := by
            simp only [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
            constructor
            · intro h x ⟨hxw, hxa⟩
              rcases h x hxw with rfl | hxA
              · exact absurd rfl hxa
              · exact hxA
            · intro h x hxw
              by_cases hxa : x = a
              · exact Or.inl hxa
              · exact Or.inr (h x ⟨hxw, hxa⟩)
          simp only [hiff]
      exact hmap (sublists l)
    rw [h1, h2, altSignSum_indicator ws l hl, altSignSum_indicator (ws.filter (· != a)) l hl]
    by_cases ha_in : a ∈ ws
    · have hnot : ¬ (∀ x ∈ ws, x ∈ l) := fun h => hal (h a ha_in)
      have hiff : ((∀ x ∈ ws.filter (· != a), x ∈ l) ∧ (∀ x ∈ l, x ∈ ws.filter (· != a))) ↔
          ((∀ x ∈ ws, x ∈ a :: l) ∧ (∀ x ∈ a :: l, x ∈ ws)) := by
        simp only [List.mem_filter, bne_iff_ne, ne_eq, List.mem_cons]
        constructor
        · rintro ⟨hf1, hf2⟩
          refine ⟨fun x hxw => ?_, fun x hx => ?_⟩
          · by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr (hf1 x ⟨hxw, hxa⟩)
          · rcases hx with rfl | hxl
            · exact ha_in
            · exact (hf2 x hxl).1
        · rintro ⟨hf1, hf2⟩
          refine ⟨fun x ⟨hxw, hxa⟩ => ?_, fun x hxl => ?_⟩
          · rcases hf1 x hxw with rfl | hxl
            · exact absurd rfl hxa
            · exact hxl
          · exact ⟨hf2 x (Or.inr hxl), fun h => hal (h ▸ hxl)⟩
      have h0 : ¬ ((∀ x ∈ ws, x ∈ l) ∧ ∀ x ∈ l, x ∈ ws) := fun h => hnot h.1
      rw [ite_eq_right h0]
      by_cases hp : (∀ x ∈ ws, x ∈ a :: l) ∧ ∀ x ∈ a :: l, x ∈ ws
      · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]; omega
      · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]; omega
    · have hflt : ws.filter (· != a) = ws := by
        rw [List.filter_eq_self]
        intro x hxw
        simp only [bne_iff_ne, ne_eq]
        intro hxa
        exact ha_in (hxa ▸ hxw)
      have hnot : ¬ (∀ x ∈ a :: l, x ∈ ws) := fun h => ha_in (h a List.mem_cons_self)
      have h0 : ¬ ((∀ x ∈ ws, x ∈ a :: l) ∧ ∀ x ∈ a :: l, x ∈ ws) := fun h => hnot h.2
      rw [hflt, ite_eq_right h0]
      omega

/-- Exact Inclusion-Exclusion Theorem for Open-Port Directed Hamiltonian Cycles (`IE_EXACT`):
    forgetting the visited subset completely and summing alternating walk counts over all
    sublists `A` of a nodup interior list `I` recovers the exact integer `#Ham(start → finish)`. -/
theorem ie_exact_count_eq {n : Nat} (G : OpenDigraph n) (start finish : Fin n)
    (I : List (Fin n)) (hI : I.Nodup) :
    altSignSum I.length (fun A => (WalksIn G start finish I.length A : Int)) (sublists I) =
    (HamCount G start finish I : Int) := by
  let W := walksInList G start finish I.length I
  have hW_nd : W.Nodup := (nodup_allListsOfLen hI I.length).filter _
  have hWalks : ∀ A ∈ sublists I,
      (WalksIn G start finish I.length A : Int) =
      W.foldr (fun ws acc => (if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) + acc) 0 := by
    intro A hA
    have hA_nd : A.Nodup := mem_sublists_nodup hI hA
    have hsub_AI : ∀ x ∈ A, x ∈ I := by
      have aux : ∀ {I' A' : List (Fin n)}, A' ∈ sublists I' → ∀ x ∈ A', x ∈ I' := by
        intro I'
        induction I' with
        | nil => intro A' hA' x hx; simp [sublists] at hA'; subst hA'; simp at hx
        | cons b m ihm =>
          intro A' hA' x hx
          simp only [sublists, List.mem_append, List.mem_map] at hA'
          rcases hA' with h1 | ⟨B, hB, rfl⟩
          · exact List.mem_cons_of_mem b (ihm h1 x hx)
          · rw [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem b (ihm hB x hx')
      exact aux hA
    have hfold : ∀ (l : List (List (Fin n))),
        l.foldr (fun ws acc => (if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) + acc) 0 =
        ((l.filter (fun ws => decide (∀ x ∈ ws, x ∈ A))).length : Int) := by
      intro l
      induction l with
      | nil => simp
      | cons ws l ih =>
        simp only [List.foldr_cons, List.filter_cons, ih]
        by_cases h : ∀ x ∈ ws, x ∈ A
        · rw [ite_eq_left h, decide_eq_true h, ite_eq_left rfl, List.length_cons]; omega
        · rw [ite_eq_right h, decide_eq_false h]; simp
    rw [hfold W]
    have hcard : (walksInList G start finish I.length A).length =
        (W.filter (fun ws => decide (∀ x ∈ ws, x ∈ A))).length := by
      have h1 : (walksInList G start finish I.length A).Nodup :=
        (nodup_allListsOfLen hA_nd I.length).filter _
      have h2 : (W.filter (fun ws => decide (∀ x ∈ ws, x ∈ A))).Nodup := hW_nd.filter _
      have hset : (walksInList G start finish I.length A).toFinset =
          (W.filter (fun ws => decide (∀ x ∈ ws, x ∈ A))).toFinset := by
        ext ws
        simp only [List.mem_toFinset, walksInList, W, List.mem_filter, mem_allListsOfLen,
          decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hlen, hmemA⟩, hvc⟩
          exact ⟨⟨⟨hlen, fun x hx => hsub_AI x (hmemA x hx)⟩, hvc⟩, hmemA⟩
        · rintro ⟨⟨⟨hlen, _⟩, hvc⟩, hmemA⟩
          exact ⟨⟨hlen, hmemA⟩, hvc⟩
      rw [← List.toFinset_card_of_nodup h1, ← List.toFinset_card_of_nodup h2, hset]
    exact congrArg Int.ofNat hcard
  rw [altSignSum_congr I.length (sublists I) hWalks]
  rw [altSignSum_foldr_swap]
  have hstep : ∀ (l : List (List (Fin n))),
      (∀ ws ∈ l, ws.length = I.length ∧ ∀ x ∈ ws, x ∈ I) →
      l.foldr (fun ws acc =>
        altSignSum I.length (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) (sublists I) + acc) 0 =
      ((l.filter (fun ws => decide ws.Nodup)).length : Int) := by
    intro l hl
    induction l with
    | nil => simp
    | cons ws l ih =>
      have ⟨hlen, hmemI⟩ := hl ws List.mem_cons_self
      simp only [List.foldr_cons, List.filter_cons]
      have hind : altSignSum I.length (fun A => if ∀ x ∈ ws, x ∈ A then (1 : Int) else 0) (sublists I) =
          if (∀ x ∈ ws, x ∈ I) ∧ ∀ x ∈ I, x ∈ ws then (1 : Int) else 0 := by
        convert altSignSum_indicator ws I hI
      rw [ih (fun w hw => hl w (List.mem_cons_of_mem ws hw)), hind]
      have hnd_iff : (∀ x ∈ I, x ∈ ws) ↔ ws.Nodup := by
        have hsub : ws.toFinset ⊆ I.toFinset := by
          intro x hx; exact List.mem_toFinset.mpr (hmemI x (List.mem_toFinset.mp hx))
        constructor
        · intro hsurj
          have heq : ws.toFinset = I.toFinset := by
            ext x; simp only [List.mem_toFinset]; exact ⟨hmemI x, hsurj x⟩
          have hcard : ws.toFinset.card = ws.length := by
            rw [heq, List.toFinset_card_of_nodup hI, hlen]
          have nodup_of_card : ∀ (u : List (Fin n)), u.toFinset.card = u.length → u.Nodup := by
            intro u
            induction u with
            | nil => intro _; exact List.nodup_nil
            | cons x t iht =>
              intro hc
              by_cases hxt : x ∈ t
              · have h1 : (x :: t).toFinset = t.toFinset := by
                  ext y; simp only [List.mem_toFinset, List.mem_cons]
                  exact ⟨fun hy => hy.elim (fun h => h ▸ hxt) id, Or.inr⟩
                have hle : t.toFinset.card ≤ t.length := List.toFinset_card_le t
                rw [h1, List.length_cons] at hc
                omega
              · have h1 : (x :: t).toFinset.card = t.toFinset.card + 1 := by
                  rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hxt)]
                rw [h1, List.length_cons] at hc
                exact List.nodup_cons.mpr ⟨hxt, iht (by omega)⟩
          exact nodup_of_card ws hcard
        · intro hnd
          have hcard : ws.toFinset.card = I.toFinset.card := by
            rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hI, hlen]
          have heq : ws.toFinset = I.toFinset := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          intro x hxI
          exact List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hxI)
      by_cases hnd : ws.Nodup
      · rw [ite_eq_left ⟨hmemI, hnd_iff.mpr hnd⟩, decide_eq_true hnd, ite_eq_left rfl, List.length_cons]; omega
      · rw [ite_eq_right (fun h => hnd (hnd_iff.mp h.2)), decide_eq_false hnd]; simp
  exact hstep W (fun ws hws => (mem_allListsOfLen I I.length ws).mp (List.mem_filter.mp hws).1)

/-- Exact 64-bit Ring Wraparound Theorem (`ie_bench.om`): for `r ≤ 20` (`n ≤ 22`),
    every possible Hamiltonian tour count satisfies `0 ≤ c ≤ r! ≤ 20! < 2^64`, so evaluating
    the Inclusion-Exclusion sum modulo `2^64` recovers `#Ham` with zero overflow ambiguity. -/
theorem ie_u64_exact_of_r_le_20 (r c : Nat) (hr : r ≤ 20) (hc : c ≤ Nat.factorial r) :
    ((c : Int) % (2 ^ 64 : Int)) = (c : Int) := by
  have h20 : Nat.factorial 20 < 2 ^ 64 := by decide
  have hle : Nat.factorial r ≤ Nat.factorial 20 := Nat.factorial_le hr
  have hlt : (c : Int) < (2 ^ 64 : Int) := by exact_mod_cast (lt_of_le_of_lt (le_trans hc hle) h20)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg c) hlt

private lemma validChain_map_aut {n : Nat} {G : OpenDigraph n} {start finish : Fin n}
    {σ : Equiv.Perm (Fin n)} (hσ : IsAut01 G start finish σ) :
    ∀ (u : Fin n) (ws : List (Fin n)),
      ValidChain G (σ u) finish (ws.map σ) ↔ ValidChain G u finish ws
  | u, [] => by
    simp only [List.map_nil, ValidChain]
    have h := hσ.2.2 u finish
    rw [hσ.2.1] at h
    exact h
  | u, w :: ws => by
    simp only [List.map_cons, ValidChain]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hσ.2.2 u w).1 h1, (validChain_map_aut hσ w ws).1 h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hσ.2.2 u w).2 h1, (validChain_map_aut hσ w ws).2 h2⟩⟩

/-- Twin-Quotient Inclusion-Exclusion Invariance (`IE_TWIN`): any twin-class-preserving
    permutation `σ` induces an exact walk-count invariance `WalksIn (A.map σ) = WalksIn A`,
    so `WalksIn` depends only on the number of active vertices chosen inside each twin class. -/
theorem ie_twin_invariant {n : Nat} (hn : 2 ≤ n) (G : OpenDigraph n) (k : Nat)
    (A : List (Fin n)) (σ : Equiv.Perm (Fin n)) (hσ : PreservesTwinClasses hn G σ) :
    WalksIn G ⟨0, by omega⟩ ⟨1, by omega⟩ k (A.map σ) =
    WalksIn G ⟨0, by omega⟩ ⟨1, by omega⟩ k A := by
  have haut : IsAut01 G ⟨0, by omega⟩ ⟨1, by omega⟩ σ := preservesTwinClasses_isAut01 hn G σ hσ
  simp only [WalksIn, walksInList, allListsOfLen_map, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr ?_
  intro ws _
  classical
  simp only [validChainB, Function.comp_apply, decide_eq_decide]
  have h := validChain_map_aut haut ⟨0, by omega⟩ ws
  rwa [haut.1] at h

/-- 64-Way SWAR `F_2` Parity Soundness (`IE_PARITY`): if `#Ham(start → finish)` is odd,
    a directed Hamiltonian completion is guaranteed to exist (`YES` is 100% sound). -/
theorem ie_parity_sound_yes {n : Nat} (G : OpenDigraph n) (start finish : Fin n)
    (I : List (Fin n)) (hI_nd : I.Nodup) (hI_mem : ∀ x, x ∈ I ↔ x ∈ interior n)
    (hodd : HamCount G start finish I % 2 = 1) :
    CanComplete G finish ∅ start := by
  have hne : hamWalksList G start finish I ≠ [] := by
    intro hemp
    rw [HamCount, hemp, List.length_nil] at hodd
    omega
  cases hlist : hamWalksList G start finish I with
  | nil => exact absurd hlist hne
  | cons ws rest =>
    have hmem : ws ∈ hamWalksList G start finish I := by rw [hlist]; exact List.mem_cons_self
    simp only [hamWalksList, walksInList, List.mem_filter, mem_allListsOfLen,
      validChainB, decide_eq_true_eq] at hmem
    rcases hmem with ⟨⟨⟨hlen, hsubI⟩, hvc⟩, hnd⟩
    refine ⟨ws, hnd, ?_, hvc⟩
    have hsub : ws.toFinset ⊆ I.toFinset := by
      intro x hx; exact List.mem_toFinset.mpr (hsubI x (List.mem_toFinset.mp hx))
    have hcard : ws.toFinset.card = I.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hI_nd, hlen]
    have heq : ws.toFinset = I.toFinset := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro x
    simp only [Finset.sdiff_empty]
    rw [← List.mem_toFinset, heq, List.mem_toFinset]
    exact hI_mem x

/-! ## 17. Additional Broken-Model Negative Controls (`R_DEG_END` & Even `IE_PARITY`) -/

/-- Global-minimum `R_DEG_END` counterexample (`n = 6, |E| = 9`, `adj = [24, 0, 24, 36, 6, 2]`):
    routes `[0, 4, 2]` (`YES`: `2 -> 3 -> 5 -> 1`) and `[0, 3, 2]` (`NO`) share identical
    `(in_deg, out_deg)` class counts AND the exact same endpoint `u = 2`. -/
def rDegEndEdge (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 3 => true | 0, 4 => true
  | 2, 3 => true | 2, 4 => true
  | 3, 2 => true | 3, 5 => true
  | 4, 1 => true | 4, 2 => true
  | 5, 1 => true
  | _, _ => false

def rDegEndGraph : OpenDigraph 6 where
  edge u v := rDegEndEdge u v = true
  loopless := by decide

theorem neg_ctrl_r_deg_end_counterexample_refuted :
    -- Both 3 and 4 have identical (in_deg, out_deg) = (2, 2), and both routes end at exact u = 2:
    ((List.finRange 6).countP (fun x => rDegEndEdge x 3) =
      (List.finRange 6).countP (fun x => rDegEndEdge x 4)) ∧
    ((List.finRange 6).countP (fun x => rDegEndEdge 3 x) =
      (List.finRange 6).countP (fun x => rDegEndEdge 4 x)) ∧
    CanComplete rDegEndGraph 1 {4, 2} 2 ∧
    ¬ CanComplete rDegEndGraph 1 {3, 2} 2 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨[3, 5], by decide, ?_, ⟨rfl, rfl, rfl⟩⟩
    intro x
    revert x
    decide
  · rintro ⟨ws, hnd, hmem, hch⟩
    have h4 : (4 : Fin 6) ∈ ws := (hmem 4).2 (by decide)
    have h5 : (5 : Fin 6) ∈ ws := (hmem 5).2 (by decide)
    have hlen : ws.length = 2 := by
      have hset : ws.toFinset = ({4, 5} : Finset (Fin 6)) := by
        ext x; simp only [List.mem_toFinset, hmem]; revert x; decide
      rw [← List.toFinset_card_of_nodup hnd, hset]; decide
    cases ws with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp at hlen
        | nil =>
          have ha : a = 4 ∨ a = 5 := by
            have hdec : ∀ y : Fin 6, y ∈ interior 6 \ {3, 2} → y = 4 ∨ y = 5 := by decide
            exact hdec a ((hmem a).1 List.mem_cons_self)
          rcases ha with rfl | rfl
          · have hb : b = 5 := by
              have h5' : (5 : Fin 6) ∈ [4, b] := h5
              simp at h5'; exact h5'.symm
            subst hb
            have : rDegEndEdge 4 5 = true := hch.2.1
            revert this; decide
          · have : rDegEndEdge 2 5 = true := hch.1
            revert this; decide

/-- Broken-model negative control for `IE_PARITY`: on the complete open-port graph `K_4`
    (`0 -> {2,3}`, `2 <-> 3`, `{2,3} -> 1`), there are exactly `2` Hamiltonian tours, so
    `HamCount % 2 = 0` even though `CanComplete` is `True` — proving `parity = 0` is strictly
    `UNDECIDED` and NEVER a sound `NO` refutation. -/
def k4OpenEdge (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 2 => true | 0, 3 => true
  | 2, 3 => true | 2, 1 => true
  | 3, 2 => true | 3, 1 => true
  | _, _ => false

def k4OpenGraph : OpenDigraph 4 where
  edge u v := k4OpenEdge u v = true
  loopless := by decide

theorem neg_ctrl_ie_parity_even_nonzero :
    HamCount k4OpenGraph 0 1 [2, 3] = 2 ∧
    HamCount k4OpenGraph 0 1 [2, 3] % 2 = 0 ∧
    CanComplete k4OpenGraph 1 ∅ 0 := by
  have hcnt : HamCount k4OpenGraph 0 1 [2, 3] = 2 := by
    have hall : allListsOfLen ([2, 3] : List (Fin 4)) 2 = [[2, 2], [2, 3], [3, 2], [3, 3]] := rfl
    have h22 : validChainB k4OpenGraph 1 0 [2, 2] = false := by
      have hn : ¬ ValidChain k4OpenGraph 0 1 [2, 2] := fun h => by
        have : k4OpenEdge 2 2 = true := h.2.1; revert this; decide
      unfold validChainB; exact @decide_eq_false _ (Classical.propDecidable _) hn
    have h23 : validChainB k4OpenGraph 1 0 [2, 3] = true := by
      have hy : ValidChain k4OpenGraph 0 1 [2, 3] := ⟨rfl, rfl, rfl⟩
      unfold validChainB; exact @decide_eq_true _ (Classical.propDecidable _) hy
    have h32 : validChainB k4OpenGraph 1 0 [3, 2] = true := by
      have hy : ValidChain k4OpenGraph 0 1 [3, 2] := ⟨rfl, rfl, rfl⟩
      unfold validChainB; exact @decide_eq_true _ (Classical.propDecidable _) hy
    have h33 : validChainB k4OpenGraph 1 0 [3, 3] = false := by
      have hn : ¬ ValidChain k4OpenGraph 0 1 [3, 3] := fun h => by
        have : k4OpenEdge 3 3 = true := h.2.1; revert this; decide
      unfold validChainB; exact @decide_eq_false _ (Classical.propDecidable _) hn
    simp only [HamCount, hamWalksList, walksInList, List.length_cons, List.length_nil, hall,
      List.filter_cons, List.filter_nil, h22, h23, h32, h33]
    decide
  refine ⟨hcnt, by rw [hcnt], ?_⟩
  refine ⟨[2, 3], by decide, ?_, ⟨rfl, rfl, rfl⟩⟩
  intro x
  revert x
  decide

end MergeQuotient

#print axioms MergeQuotient.held_karp_sound
#print axioms MergeQuotient.aut_quotient_sound
#print axioms MergeQuotient.twinRel_refl
#print axioms MergeQuotient.twinRel_symm
#print axioms MergeQuotient.twinRel_trans
#print axioms MergeQuotient.twin_homogeneity
#print axioms MergeQuotient.preservesTwinClasses_isAut01
#print axioms MergeQuotient.twin_quotient_sound
#print axioms MergeQuotient.twinStateCount_single
#print axioms MergeQuotient.twinStateCount_all_distinct
#print axioms MergeQuotient.twinStateCount_le_hk
#print axioms MergeQuotient.residual_iso_sound_fwd
#print axioms MergeQuotient.residual_iso_sound_iff
#print axioms MergeQuotient.v4_ce1_strictly_rigid
#print axioms MergeQuotient.v4_ce1_rigid_residual_merge
#print axioms MergeQuotient.r_deg_counterexample_refuted
#print axioms MergeQuotient.r_orbit_count_counterexample_refuted
#print axioms MergeQuotient.direct2_sound_iff
#print axioms MergeQuotient.direct2_15_of_64
#print axioms MergeQuotient.direct2_quotient_8_of_36
#print axioms MergeQuotient.direct3_sound_iff
#print axioms MergeQuotient.lut3_1194_of_4096
#print axioms MergeQuotient.lut3_matches_direct3_all_4096
#print axioms MergeQuotient.dt_unif3_matches_lut3_all_4096
#print axioms MergeQuotient.dt_unif3_exact_uniform_stats
#print axioms MergeQuotient.direct3_exact_uniform_reads
#print axioms MergeQuotient.canComplete_step_iff
#print axioms MergeQuotient.bitmask_entry_exit_necessary
#print axioms MergeQuotient.k4_entry_exit_filter_exact
#print axioms MergeQuotient.forced_next_of_no_internal_pred
#print axioms MergeQuotient.two_no_internal_pred_dead
#print axioms MergeQuotient.dead_end_in_unvisited_dead
#print axioms MergeQuotient.aut_leaf_composition_sound
#print axioms MergeQuotient.forced_last_of_no_internal_succ
#print axioms MergeQuotient.two_no_internal_succ_dead
#print axioms MergeQuotient.unique_target_forbids_early_entry
#print axioms MergeQuotient.unique_target_collision_dead
#print axioms MergeQuotient.reachability_necessary
#print axioms MergeQuotient.mitm_split_even_iff
#print axioms MergeQuotient.mitm_split_odd_iff
#print axioms MergeQuotient.ie_exact_count_eq
#print axioms MergeQuotient.ie_u64_exact_of_r_le_20
#print axioms MergeQuotient.ie_twin_invariant
#print axioms MergeQuotient.ie_parity_sound_yes
#print axioms MergeQuotient.neg_ctrl_r_deg_end_counterexample_refuted
#print axioms MergeQuotient.neg_ctrl_ie_parity_even_nonzero
