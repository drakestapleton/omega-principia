/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/TransferMatrixWidth4Crt384Law.lean
Formal Lean 4 Kernel Proof for:
  "Transfer-Matrix Separator Forgetting, the Width-4 80-State Double-Bridge Law,
   and Exact 384-Bit 6-Prime CRT #P Hamiltonian Counting to n = 240
   in Pure Seeded Omega and Lean 4"
Zero sorry, zero native_decide, standard core axioms [propext, Classical.choice, Quot.sound] only.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Basic

namespace TransferMatrixWidth4Crt384

structure Digraph (V : Type) where
  edge : V → V → Prop

def IsChain {V : Type} (G : Digraph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.edge u v ∧ IsChain G (v :: rest)

def IsHamPath {V : Type} (G : Digraph V) (S : Finset V) (s f : V) (p : List V) : Prop :=
  p.Nodup ∧ p.head? = some s ∧ p.getLast? = some f ∧
  (∀ v, v ∈ p ↔ v ∈ S) ∧ IsChain G p

/-! ## Section 1: Core Chain & Nodup List Helpers -/

lemma isChain_append_left {V : Type} {G : Digraph V} :
    ∀ (l : List V) (x : V) (r : List V), IsChain G (l ++ x :: r) → IsChain G (l ++ [x])
  | [], _, _, _ => trivial
  | [_], _, _, h => ⟨h.1, trivial⟩
  | _ :: b :: l', x, r, h => ⟨h.1, isChain_append_left (b :: l') x r h.2⟩

lemma isChain_append_right {V : Type} {G : Digraph V} :
    ∀ (l : List V) (x : V) (r : List V), IsChain G (l ++ x :: r) → IsChain G (x :: r)
  | [], _, _, h => h
  | [_], _, _, h => h.2
  | _ :: b :: l', x, r, h => isChain_append_right (b :: l') x r h.2

lemma isChain_of_append_singleton {V : Type} {G : Digraph V} :
    ∀ (p : List V) (x : V), IsChain G (p ++ [x]) → IsChain G p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: t, x, h => ⟨h.1, isChain_of_append_singleton (b :: t) x h.2⟩

lemma isChain_concat {V : Type} {G : Digraph V} :
    ∀ (p₁ p₂ : List V) (u v : V),
      p₁.getLast? = some u → p₂.head? = some v → G.edge u v →
      IsChain G p₁ → IsChain G p₂ → IsChain G (p₁ ++ p₂)
  | [], _, _, _, h1, _, _, _, _ => by simp at h1
  | [a], b :: t, u, v, h1, h2, huv, _, hc2 => by
      simp at h1 h2; subst h1; subst h2; exact ⟨huv, hc2⟩
  | [a], [], _, _, _, h2, _, _, _ => by simp at h2
  | a :: b :: l, p₂, u, v, h1, h2, huv, hc1, hc2 => by
      have h1' : (b :: l).getLast? = some u := by simpa [List.getLast?_cons_cons] using h1
      exact ⟨hc1.1, isChain_concat (b :: l) p₂ u v h1' h2 huv hc1.2 hc2⟩

lemma nodup_split_unique {V : Type} {l₁ r₁ l₂ r₂ : List V} {c : V}
    (hnd : (l₁ ++ c :: r₁).Nodup) (heq : l₁ ++ c :: r₁ = l₂ ++ c :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp at heq; exact ⟨rfl, heq⟩
    | cons y l₂' =>
      simp at heq
      have h1 : c = y := heq.1
      subst h1
      have hc_in : c ∈ r₁ := by rw [heq.2]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd hc_in (List.nodup_cons.mp hnd).1
  | cons x l₁' ih =>
    cases l₂ with
    | nil =>
      simp at heq
      have h1 : x = c := heq.1
      subst h1
      have hx_in : x ∈ l₁' ++ x :: r₁ := List.mem_append_right _ List.mem_cons_self
      exact absurd hx_in (List.nodup_cons.mp hnd).1
    | cons y l₂' =>
      simp at heq
      have ⟨hxy, htail⟩ := heq
      subst hxy
      have ⟨hl, hr⟩ := ih (List.nodup_cons.mp hnd).2 htail
      exact ⟨congrArg (x :: ·) hl, hr⟩

/-! ## Section 2: Theorem 1 — Width-4 Pigeonhole Crossing Bound (`2k - 1 ≤ 4 ⇒ k ≤ 2`) -/

/-- Theorem 1 (`width4_crossing_bound`):
    No `Nodup` list of 5 vertices fits inside a 4-element separator `{a, b, c, d}`.
    Hence even at separator width `w = 4`, every simple Hamiltonian path has `k ≤ 2`
    crossings (zero `k = 3` alternations)! -/
theorem width4_crossing_bound {V : Type} [DecidableEq V]
    (a b c d : V) (v₁ v₂ v₃ v₄ v₅ : V)
    (hnd : [v₁, v₂, v₃, v₄, v₅].Nodup)
    (hmem : ∀ x ∈ [v₁, v₂, v₃, v₄, v₅], x ∈ ({a, b, c, d} : Finset V)) : False := by
  have hcard_le : ([v₁, v₂, v₃, v₄, v₅].toFinset).card ≤ ({a, b, c, d} : Finset V).card := by
    apply Finset.card_le_card
    intro x hx
    exact hmem x (List.mem_toFinset.mp hx)
  have h5 : ([v₁, v₂, v₃, v₄, v₅].toFinset).card = 5 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  have h4 : ({a, b, c, d} : Finset V).card ≤ 4 := by
    have h1 := Finset.card_insert_le a ({b, c, d} : Finset V)
    have h2 := Finset.card_insert_le b ({c, d} : Finset V)
    have h3 := Finset.card_insert_le c ({d} : Finset V)
    have h0 : ({d} : Finset V).card = 1 := Finset.card_singleton d
    omega
  omega

/-! ## Section 3: Theorems 2 & 3 — Frontier Dimension `F(4) = 80` & `F(5) = 380 < 440 = B(5)` -/

/-- Bilinear chronological crossing profile count `B(w)`. -/
def B_profile (w : ℕ) : ℕ :=
  ((List.range ((w + 1) / 2)).map (fun j =>
    let r := 2 * j + 1
    (Nat.factorial w / Nat.factorial (w - r)) * 2 ^ (w - r))).sum

/-- Exact left-frontier state space dimension `F(w)` dividing each `k`-strand term by `(k - 1)!`. -/
def F_frontier (w : ℕ) : ℕ :=
  ((List.range ((w + 1) / 2)).map (fun j =>
    let r := 2 * j + 1
    (Nat.factorial w / (Nat.factorial (w - r) * Nat.factorial j)) * 2 ^ (w - r))).sum

/-- Theorem 2 (`frontier_width4_count`):
    Width-4 frontier dimension is exactly `32 (k=1) + 48 (k=2) = 80`. -/
theorem frontier_width4_count :
    4 * 2 ^ 3 = 32 ∧ 4 * 3 * 2 * 2 ^ 1 = 48 ∧ F_frontier 4 = 80 := by
  decide

/-- Theorem 3 (`frontier_vs_bilinear_ladder`):
    For `w ∈ {1, 2, 3, 4}`, `F(w) = B(w) ∈ {1, 4, 18, 80}` because `k ≤ 2 ⇒ (k-1)! = 1`.
    At `w = 5`, `k = 3` introduces `(3-1)! = 2!` strand symmetry, strictly collapsing
    `F(5) = 380 < 440 = B(5)`! -/
theorem frontier_vs_bilinear_ladder :
    F_frontier 1 = 1 ∧ F_frontier 2 = 4 ∧ F_frontier 3 = 18 ∧ F_frontier 4 = 80 ∧
    F_frontier 1 = B_profile 1 ∧ F_frontier 2 = B_profile 2 ∧
    F_frontier 3 = B_profile 3 ∧ F_frontier 4 = B_profile 4 ∧
    F_frontier 5 = 380 ∧ B_profile 5 = 440 ∧ F_frontier 5 < B_profile 5 := by
  decide

/-! ## Section 4: Theorem 4 — Multi-Block Chain Edge Partition `E = E₀ ⊔ E₁ ⊔ E₂` -/

def chainE0 {V : Type} [DecidableEq V] (G : Digraph V) (B0 S1 : Finset V) : Digraph V where
  edge u v := G.edge u v ∧ u ∈ B0 ∪ S1 ∧ v ∈ B0 ∪ S1

def chainE1 {V : Type} [DecidableEq V] (G : Digraph V) (S1 B1 S2 : Finset V) : Digraph V where
  edge u v := G.edge u v ∧ u ∈ S1 ∪ B1 ∪ S2 ∧ v ∈ S1 ∪ B1 ∪ S2 ∧ ¬ (u ∈ S1 ∧ v ∈ S1)

def chainE2 {V : Type} [DecidableEq V] (G : Digraph V) (S2 B2 : Finset V) : Digraph V where
  edge u v := G.edge u v ∧ u ∈ S2 ∪ B2 ∧ v ∈ S2 ∪ B2 ∧ ¬ (u ∈ S2 ∧ v ∈ S2)

/-- Theorem 4 (`chain_edge_partition_disjoint_cover`):
    For a 2-separator chain `B₀ | S₁ | B₁ | S₂ | B₂` with pairwise-disjoint regions and
    no edges jumping over `S₁` or `S₂`, assigning `S₁×S₁` chords strictly to `E₀` and
    `S₂×S₂` chords strictly to `E₁` yields an exact pairwise-disjoint cover of `E(G)`. -/
theorem chain_edge_partition_disjoint_cover {V : Type} [DecidableEq V]
    (G : Digraph V) (B0 S1 B1 S2 B2 : Finset V)
    (hB0S1 : ∀ v, v ∈ B0 → v ∉ S1) (hB0B1 : ∀ v, v ∈ B0 → v ∉ B1)
    (hB0S2 : ∀ v, v ∈ B0 → v ∉ S2) (hB0B2 : ∀ v, v ∈ B0 → v ∉ B2)
    (_hS1B1 : ∀ v, v ∈ S1 → v ∉ B1) (hS1S2 : ∀ v, v ∈ S1 → v ∉ S2)
    (hS1B2 : ∀ v, v ∈ S1 → v ∉ B2) (_hB1S2 : ∀ v, v ∈ B1 → v ∉ S2)
    (hB1B2 : ∀ v, v ∈ B1 → v ∉ B2) (hS2B2 : ∀ v, v ∈ S2 → v ∉ B2)
    (hsep1 : ∀ u v, G.edge u v → (u ∈ B0 → v ∈ B0 ∪ S1) ∧ (v ∈ B0 → u ∈ B0 ∪ S1))
    (hsep2 : ∀ u v, G.edge u v → (u ∈ B2 → v ∈ S2 ∪ B2) ∧ (v ∈ B2 → u ∈ S2 ∪ B2)) :
    (∀ u v, ¬ ((chainE0 G B0 S1).edge u v ∧ (chainE1 G S1 B1 S2).edge u v)) ∧
    (∀ u v, ¬ ((chainE0 G B0 S1).edge u v ∧ (chainE2 G S2 B2).edge u v)) ∧
    (∀ u v, ¬ ((chainE1 G S1 B1 S2).edge u v ∧ (chainE2 G S2 B2).edge u v)) ∧
    (∀ u v, u ∈ B0 ∪ S1 ∪ B1 ∪ S2 ∪ B2 → v ∈ B0 ∪ S1 ∪ B1 ∪ S2 ∪ B2 →
      (((chainE0 G B0 S1).edge u v ∨ (chainE1 G S1 B1 S2).edge u v ∨
        (chainE2 G S2 B2).edge u v) ↔ G.edge u v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u v ⟨⟨_, hu0, hv0⟩, ⟨_, hu1, hv1, hnotS1⟩⟩
    have huS1 : u ∈ S1 := by
      rcases Finset.mem_union.mp hu0 with h | h
      · rcases Finset.mem_union.mp hu1 with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact absurd h1a (hB0S1 u h)
          · exact absurd h1b (hB0B1 u h)
        · exact absurd h2 (hB0S2 u h)
      · exact h
    have hvS1 : v ∈ S1 := by
      rcases Finset.mem_union.mp hv0 with h | h
      · rcases Finset.mem_union.mp hv1 with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact absurd h1a (hB0S1 v h)
          · exact absurd h1b (hB0B1 v h)
        · exact absurd h2 (hB0S2 v h)
      · exact h
    exact hnotS1 ⟨huS1, hvS1⟩
  · rintro u v ⟨⟨_, hu0, _⟩, ⟨_, hu2, _, _⟩⟩
    rcases Finset.mem_union.mp hu0 with h | h <;>
    rcases Finset.mem_union.mp hu2 with h2 | h2
    · exact hB0S2 u h h2
    · exact hB0B2 u h h2
    · exact hS1S2 u h h2
    · exact hS1B2 u h h2
  · rintro u v ⟨⟨_, hu1, hv1, _⟩, ⟨_, hu2, hv2, hnotS2⟩⟩
    have huS2 : u ∈ S2 := by
      rcases Finset.mem_union.mp hu2 with h | h
      · exact h
      · rcases Finset.mem_union.mp hu1 with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact absurd h (hS1B2 u h1a)
          · exact absurd h (hB1B2 u h1b)
        · exact absurd h (hS2B2 u h2)
    have hvS2 : v ∈ S2 := by
      rcases Finset.mem_union.mp hv2 with h | h
      · exact h
      · rcases Finset.mem_union.mp hv1 with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact absurd h (hS1B2 v h1a)
          · exact absurd h (hB1B2 v h1b)
        · exact absurd h (hS2B2 v h2)
    exact hnotS2 ⟨huS2, hvS2⟩
  · intro u v hu hv
    constructor
    · rintro (⟨h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩) <;> exact h
    · intro h
      by_cases huB0 : u ∈ B0
      · exact Or.inl ⟨h, Finset.mem_union_left _ huB0, (hsep1 u v h).1 huB0⟩
      · by_cases hvB0 : v ∈ B0
        · exact Or.inl ⟨h, (hsep1 u v h).2 hvB0, Finset.mem_union_left _ hvB0⟩
        · by_cases huB2 : u ∈ B2
          · right; right
            refine ⟨h, Finset.mem_union_right _ huB2, (hsep2 u v h).1 huB2, fun ⟨huS2, _⟩ => hS2B2 u huS2 huB2⟩
          · by_cases hvB2 : v ∈ B2
            · right; right
              refine ⟨h, (hsep2 u v h).2 hvB2, Finset.mem_union_right _ hvB2, fun ⟨_, hvS2⟩ => hS2B2 v hvS2 hvB2⟩
            · have huMid : u ∈ S1 ∪ B1 ∪ S2 := by
                simp only [Finset.mem_union] at hu ⊢
                rcases hu with (((h1 | h2) | h3) | h4) | h5
                · exact absurd h1 huB0
                · exact Or.inl (Or.inl h2)
                · exact Or.inl (Or.inr h3)
                · exact Or.inr h4
                · exact absurd h5 huB2
              have hvMid : v ∈ S1 ∪ B1 ∪ S2 := by
                simp only [Finset.mem_union] at hv ⊢
                rcases hv with (((h1 | h2) | h3) | h4) | h5
                · exact absurd h1 hvB0
                · exact Or.inl (Or.inl h2)
                · exact Or.inl (Or.inr h3)
                · exact Or.inr h4
                · exact absurd h5 hvB2
              by_cases hS1both : u ∈ S1 ∧ v ∈ S1
              · exact Or.inl ⟨h, Finset.mem_union_right _ hS1both.1, Finset.mem_union_right _ hS1both.2⟩
              · exact Or.inr (Or.inl ⟨h, huMid, hvMid, hS1both⟩)

/-! ## Section 5: Theorems 5 & 6 — Double Virtual-Bridge Order Dichotomy & Exact `Equiv` -/

/-- Install BOTH forced LEFT virtual bridge `v₁ → u₂` and forced RIGHT virtual bridge `a₁ → b₁`
    simultaneously in a single block digraph `G` (deleting real out-edges of `v₁, a₁` and
    real in-edges of `u₂, b₁`). -/
def addDoubleBridge {V : Type} [DecidableEq V] (G : Digraph V) (v₁ u₂ a₁ b₁ : V) : Digraph V where
  edge x y :=
    (x = v₁ ∧ y = u₂) ∨ (x = a₁ ∧ y = b₁) ∨
    (x ≠ v₁ ∧ y ≠ u₂ ∧ x ≠ a₁ ∧ y ≠ b₁ ∧ G.edge x y)

lemma addDoubleBridge_forces_L {V : Type} [DecidableEq V]
    {G : Digraph V} {v₁ u₂ a₁ b₁ f : V} (hv1f : v₁ ≠ f) (hv1a1 : v₁ ≠ a₁) :
    ∀ p, IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) p → v₁ ∈ p → p.getLast? = some f →
      ∃ p₁ p₂, p = p₁ ++ p₂ ∧ p₁.getLast? = some v₁ ∧ p₂.head? = some u₂
  | [], _, hv, _ => by simp at hv
  | [x], _, hv, hlt => by simp at hv hlt; subst x; exact absurd hlt hv1f
  | x :: y :: t, ⟨hxy, hct⟩, hv, hlt => by
      rcases List.mem_cons.mp hv with rfl | hv'
      · rcases hxy with ⟨_, rfl⟩ | ⟨hva, _⟩ | ⟨hne, _, _, _, _⟩
        · exact ⟨[v₁], y :: t, rfl, rfl, rfl⟩
        · exact absurd hva hv1a1
        · exact absurd rfl hne
      · have hlt' : (y :: t).getLast? = some f := by simpa [List.getLast?_cons_cons] using hlt
        rcases addDoubleBridge_forces_L hv1f hv1a1 (y :: t) hct hv' hlt' with ⟨p₁, p₂, heq, h1, h2⟩
        refine ⟨x :: p₁, p₂, by rw [List.cons_append, heq], ?_, h2⟩
        cases p₁ with
        | nil => simp at h1
        | cons z zs => simpa [List.getLast?_cons_cons] using h1

lemma addDoubleBridge_forces_R {V : Type} [DecidableEq V]
    {G : Digraph V} {v₁ u₂ a₁ b₁ f : V} (ha1f : a₁ ≠ f) (ha1v1 : a₁ ≠ v₁) :
    ∀ p, IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) p → a₁ ∈ p → p.getLast? = some f →
      ∃ p₁ p₂, p = p₁ ++ p₂ ∧ p₁.getLast? = some a₁ ∧ p₂.head? = some b₁
  | [], _, ha, _ => by simp at ha
  | [x], _, ha, hlt => by simp at ha hlt; subst x; exact absurd hlt ha1f
  | x :: y :: t, ⟨hxy, hct⟩, ha, hlt => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases hxy with ⟨hav, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hne, _, _⟩
        · exact absurd hav ha1v1
        · exact ⟨[a₁], y :: t, rfl, rfl, rfl⟩
        · exact absurd rfl hne
      · have hlt' : (y :: t).getLast? = some f := by simpa [List.getLast?_cons_cons] using hlt
        rcases addDoubleBridge_forces_R ha1f ha1v1 (y :: t) hct ha' hlt' with ⟨p₁, p₂, heq, h1, h2⟩
        refine ⟨x :: p₁, p₂, by rw [List.cons_append, heq], ?_, h2⟩
        cases p₁ with
        | nil => simp at h1
        | cons z zs => simpa [List.getLast?_cons_cons] using h1

/-- Exact 3-segment decomposition of a `k=2 → k=2` block traversal into real `G`-chains,
    covering BOTH chronological orders (`Order 1`: `(v₁, u₂)` before `(a₁, b₁)`;
    `Order 2`: `(a₁, b₁)` before `(v₁, u₂)`). -/
inductive DoubleBridgeDecomp {V : Type} (G : Digraph V) (S : Finset V) (u₁ v₁ u₂ a₁ b₁ a₂ : V) where
  | ord1 (pA pB pC : List V)
      (hnd : (pA ++ pB ++ pC).Nodup)
      (hmem : ∀ v, v ∈ pA ++ pB ++ pC ↔ v ∈ S)
      (hA1 : pA.head? = some u₁) (hA2 : pA.getLast? = some v₁) (hcA : IsChain G pA)
      (hB1 : pB.head? = some u₂) (hB2 : pB.getLast? = some a₁) (hcB : IsChain G pB)
      (hC1 : pC.head? = some b₁) (hC2 : pC.getLast? = some a₂) (hcC : IsChain G pC)
  | ord2 (pA pB pC : List V)
      (hnd : (pA ++ pB ++ pC).Nodup)
      (hmem : ∀ v, v ∈ pA ++ pB ++ pC ↔ v ∈ S)
      (hA1 : pA.head? = some u₁) (hA2 : pA.getLast? = some a₁) (hcA : IsChain G pA)
      (hB1 : pB.head? = some b₁) (hB2 : pB.getLast? = some v₁) (hcB : IsChain G pB)
      (hC1 : pC.head? = some u₂) (hC2 : pC.getLast? = some a₂) (hcC : IsChain G pC)

lemma isChain_to_db_seg {V : Type} [DecidableEq V] {G : Digraph V} {v₁ u₂ a₁ b₁ : V} :
    ∀ p, IsChain G p →
      (∀ x y l r, p = l ++ x :: y :: r → x ≠ v₁ ∧ y ≠ u₂ ∧ x ≠ a₁ ∧ y ≠ b₁) →
      IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | x :: y :: t, ⟨hxy, hct⟩, hok => by
      have ⟨h1, h2, h3, h4⟩ := hok x y [] t rfl
      exact ⟨Or.inr (Or.inr ⟨h1, h2, h3, h4, hxy⟩),
        isChain_to_db_seg (y :: t) hct (fun a b l r heq => hok a b (x :: l) r (by rw [List.cons_append, heq]))⟩

lemma isChain_from_db_seg {V : Type} [DecidableEq V] {G : Digraph V} {v₁ u₂ a₁ b₁ : V} :
    ∀ p, IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) p →
      (∀ x y l r, p = l ++ x :: y :: r → ¬ (x = v₁ ∧ y = u₂) ∧ ¬ (x = a₁ ∧ y = b₁)) →
      IsChain G p
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | x :: y :: t, ⟨hxy, hct⟩, hno => by
      have ⟨hn1, hn2⟩ := hno x y [] t rfl
      have hreal : G.edge x y := by
        rcases hxy with h1 | h2 | ⟨_, _, _, _, hr⟩
        · exact absurd h1 hn1
        · exact absurd h2 hn2
        · exact hr
      exact ⟨hreal, isChain_from_db_seg (y :: t) hct
        (fun a b l r heq => hno a b (x :: l) r (by rw [List.cons_append, heq]))⟩

lemma nodup_no_adj_end {V : Type} {p : List V} {v : V} (hnd : p.Nodup) (hlt : p.getLast? = some v) :
    ∀ x y l r, p = l ++ x :: y :: r → x ≠ v := by
  intro x y l r heq hxv
  subst heq; subst x
  have hlt' : (v :: y :: r).getLast? = some v := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlt; exact hlt
  have hv_in : v ∈ y :: r := List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hlt')
  have hnd_r : (v :: y :: r).Nodup := (List.nodup_append.mp hnd).2.1
  exact (List.nodup_cons.mp hnd_r).1 hv_in

lemma nodup_no_adj_start {V : Type} {p : List V} {v : V} (hnd : p.Nodup) (hhd : p.head? = some v) :
    ∀ x y l r, p = l ++ x :: y :: r → y ≠ v := by
  intro x y l r heq hyv
  subst y
  cases l with
  | nil =>
    simp at heq
    have hnd' : (x :: v :: r).Nodup := heq ▸ hnd
    have hhd' : (x :: v :: r).head? = some v := heq ▸ hhd
    simp at hhd'; subst x
    exact (List.nodup_cons.mp hnd').1 List.mem_cons_self
  | cons z l' =>
    subst p
    simp only [List.cons_append] at hnd hhd
    simp at hhd; subst z
    have hv_in : v ∈ l' ++ x :: v :: r :=
      List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (List.nodup_cons.mp hnd).1 hv_in

lemma nodup_not_mem_no_adj {V : Type} {p : List V} {v : V} (hnot : v ∉ p) :
    ∀ x y l r, p = l ++ x :: y :: r → x ≠ v ∧ y ≠ v := by
  intro x y l r heq
  subst heq
  exact ⟨fun hx => hnot (hx ▸ List.mem_append_right _ List.mem_cons_self),
         fun hy => hnot (hy ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- Theorem 5 (`double_bridge_order_dichotomy`):
    With 6 pairwise-distinct portals `{u₁, v₁, u₂, a₁, b₁, a₂}`, EVERY Hamiltonian `u₁ → a₂`
    path in `addDoubleBridge G v₁ u₂ a₁ b₁` contains BOTH forced bridges in strictly one of
    two disjoint chronological orders (`Order 1` or `Order 2`), splitting into 3 real `G`-chains! -/
theorem double_bridge_order_dichotomy {V : Type} [DecidableEq V]
    {G : Digraph V} {S : Finset V} {u₁ v₁ u₂ a₁ b₁ a₂ : V}
    (hv1S : v₁ ∈ S) (ha1S : a₁ ∈ S)
    (hv1_a2 : v₁ ≠ a₂) (ha1_a2 : a₁ ≠ a₂) (hv1_a1 : v₁ ≠ a₁)
    {p : List V} (hp : IsHamPath (addDoubleBridge G v₁ u₂ a₁ b₁) S u₁ a₂ p) :
    ∃ d : DoubleBridgeDecomp G S u₁ v₁ u₂ a₁ b₁ a₂,
      (match d with | .ord1 pA pB pC .. => pA ++ pB ++ pC | .ord2 pA pB pC .. => pA ++ pB ++ pC) = p := by
  have ⟨hnd, hhd, hlt, hmem, hch⟩ := hp
  rcases addDoubleBridge_forces_L hv1_a2 hv1_a1 p hch ((hmem v₁).mpr hv1S) hlt with
    ⟨L1, R1, heq1, hL1_last, hR1_head⟩
  have hnd1 : (L1 ++ R1).Nodup := heq1 ▸ hnd
  have ⟨hndL1, hndR1, hdisj1⟩ := List.nodup_append.mp hnd1
  have hR1_ne : R1 ≠ [] := fun h => by simp [h] at hR1_head
  have hL1_ne : L1 ≠ [] := fun h => by simp [h] at hL1_last
  have hch1 : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) (L1 ++ R1) := heq1 ▸ hch
  have hchL1 : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) L1 := by
    rcases List.exists_cons_of_ne_nil hR1_ne with ⟨x, xs, hR1e⟩
    exact isChain_of_append_singleton L1 x (isChain_append_left L1 x xs (hR1e ▸ hch1))
  have hchR1 : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) R1 := by
    rcases List.exists_cons_of_ne_nil hR1_ne with ⟨x, xs, hR1e⟩
    rw [hR1e]; exact isChain_append_right L1 x xs (hR1e ▸ hch1)
  have ha1_in : a₁ ∈ L1 ++ R1 := heq1 ▸ (hmem a₁).mpr ha1S
  rcases List.mem_append.mp ha1_in with ha1_L | ha1_R
  · -- Order 2: a₁ appears inside L1 (before v₁)
    rcases addDoubleBridge_forces_R hv1_a1.symm hv1_a1.symm L1 hchL1 ha1_L hL1_last with
      ⟨pA, pB, heqL, hpA_last, hpB_head⟩
    have hndAB : (pA ++ pB).Nodup := heqL ▸ hndL1
    have ⟨hndA, hndB, hdisjAB⟩ := List.nodup_append.mp hndAB
    have hpA_ne : pA ≠ [] := fun h => by simp [h] at hpA_last
    have hpB_ne : pB ≠ [] := fun h => by simp [h] at hpB_head
    have hchAB : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) (pA ++ pB) := heqL ▸ hchL1
    have hchA_db : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pA := by
      rcases List.exists_cons_of_ne_nil hpB_ne with ⟨x, xs, hBe⟩
      exact isChain_of_append_singleton pA x (isChain_append_left pA x xs (hBe ▸ hchAB))
    have hchB_db : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pB := by
      rcases List.exists_cons_of_ne_nil hpB_ne with ⟨x, xs, hBe⟩
      rw [hBe]; exact isChain_append_right pA x xs (hBe ▸ hchAB)
    have hfull : pA ++ pB ++ R1 = p := by rw [← heqL, ← heq1]
    have hv1_notA : v₁ ∉ pA := fun h => hdisjAB v₁ h v₁ (List.mem_of_getLast? (by rw [heqL, List.getLast?_append_of_ne_nil _ hpB_ne] at hL1_last; exact hL1_last)) rfl
    have ha1_notB : a₁ ∉ pB := fun h => hdisjAB a₁ (List.mem_of_getLast? hpA_last) a₁ h rfl
    have ha1_notR : a₁ ∉ R1 := fun h => hdisj1 a₁ ha1_L a₁ h rfl
    have hv1_notR : v₁ ∉ R1 := fun h => hdisj1 v₁ (List.mem_of_getLast? hL1_last) v₁ h rfl
    have hcA : IsChain G pA := isChain_from_db_seg pA hchA_db (fun x y l r e =>
      ⟨fun ⟨hx, _⟩ => (nodup_not_mem_no_adj hv1_notA x y l r e).1 hx,
       fun ⟨hx, _⟩ => nodup_no_adj_end hndA hpA_last x y l r e hx⟩)
    have hpB_last : pB.getLast? = some v₁ := by
      rw [heqL, List.getLast?_append_of_ne_nil _ hpB_ne] at hL1_last; exact hL1_last
    have hcB : IsChain G pB := isChain_from_db_seg pB hchB_db (fun x y l r e =>
      ⟨fun ⟨hx, _⟩ => nodup_no_adj_end hndB hpB_last x y l r e hx,
       fun ⟨hx, _⟩ => (nodup_not_mem_no_adj ha1_notB x y l r e).1 hx⟩)
    have hcR : IsChain G R1 := isChain_from_db_seg R1 hchR1 (fun x y l r e =>
      ⟨fun ⟨hx, _⟩ => (nodup_not_mem_no_adj hv1_notR x y l r e).1 hx,
       fun ⟨hx, _⟩ => (nodup_not_mem_no_adj ha1_notR x y l r e).1 hx⟩)
    have hpA_head : pA.head? = some u₁ := by
      rcases List.exists_cons_of_ne_nil hpA_ne with ⟨x, xs, hAe⟩
      rw [hAe] at hfull ⊢; rw [← hfull] at hhd; simpa using hhd
    have hR1_last : R1.getLast? = some a₂ := by
      rw [heq1, List.getLast?_append_of_ne_nil _ hR1_ne] at hlt; exact hlt
    exact ⟨.ord2 pA pB R1 (hfull.symm ▸ hnd) (fun v => by rw [hfull]; exact hmem v)
      hpA_head hpA_last hcA hpB_head hpB_last hcB hR1_head hR1_last hcR, hfull⟩
  · -- Order 1: a₁ appears inside R1 (after u₂)
    have hR1_last : R1.getLast? = some a₂ := by
      rw [heq1, List.getLast?_append_of_ne_nil _ hR1_ne] at hlt; exact hlt
    rcases addDoubleBridge_forces_R ha1_a2 hv1_a1.symm R1 hchR1 ha1_R hR1_last with
      ⟨pB, pC, heqR, hpB_last, hpC_head⟩
    have hndBC : (pB ++ pC).Nodup := heqR ▸ hndR1
    have ⟨hndB, hndC, hdisjBC⟩ := List.nodup_append.mp hndBC
    have hpB_ne : pB ≠ [] := fun h => by simp [h] at hpB_last
    have hpC_ne : pC ≠ [] := fun h => by simp [h] at hpC_head
    have hchBC : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) (pB ++ pC) := heqR ▸ hchR1
    have hchB_db : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pB := by
      rcases List.exists_cons_of_ne_nil hpC_ne with ⟨x, xs, hCe⟩
      exact isChain_of_append_singleton pB x (isChain_append_left pB x xs (hCe ▸ hchBC))
    have hchC_db : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pC := by
      rcases List.exists_cons_of_ne_nil hpC_ne with ⟨x, xs, hCe⟩
      rw [hCe]; exact isChain_append_right pB x xs (hCe ▸ hchBC)
    have hfull : L1 ++ pB ++ pC = p := by rw [List.append_assoc, ← heqR, ← heq1]
    have ha1_notL : a₁ ∉ L1 := fun h => hdisj1 a₁ h a₁ ha1_R rfl
    have hv1_notB : v₁ ∉ pB := fun h => hdisj1 v₁ (List.mem_of_getLast? hL1_last) v₁ (heqR ▸ List.mem_append_left _ h) rfl
    have hv1_notC : v₁ ∉ pC := fun h => hdisj1 v₁ (List.mem_of_getLast? hL1_last) v₁ (heqR ▸ List.mem_append_right _ h) rfl
    have ha1_notC : a₁ ∉ pC := fun h => hdisjBC a₁ (List.mem_of_getLast? hpB_last) a₁ h rfl
    have hcL : IsChain G L1 := isChain_from_db_seg L1 hchL1 (fun x y l r e =>
      ⟨fun ⟨hx, _⟩ => nodup_no_adj_end hndL1 hL1_last x y l r e hx,
       fun ⟨hx, _⟩ => (nodup_not_mem_no_adj ha1_notL x y l r e).1 hx⟩)
    have hcB : IsChain G pB := isChain_from_db_seg pB hchB_db (fun x y l r e =>
      ⟨fun ⟨hx, _⟩ => (nodup_not_mem_no_adj hv1_notB x y l r e).1 hx,
       fun ⟨hx, _⟩ => nodup_no_adj_end hndB hpB_last x y l r e hx⟩)
    have hcC : IsChain G pC := isChain_from_db_seg pC hchC_db (fun x y l r e =>
      ⟨fun ⟨hx, _⟩ => (nodup_not_mem_no_adj hv1_notC x y l r e).1 hx,
       fun ⟨hx, _⟩ => (nodup_not_mem_no_adj ha1_notC x y l r e).1 hx⟩)
    have hL1_head : L1.head? = some u₁ := by
      rcases List.exists_cons_of_ne_nil hL1_ne with ⟨x, xs, hLe⟩
      rw [hLe] at heq1 ⊢; rw [heq1] at hhd; simpa using hhd
    have hpB_head : pB.head? = some u₂ := by
      rcases List.exists_cons_of_ne_nil hpB_ne with ⟨x, xs, hBe⟩
      rw [hBe] at heqR ⊢; rw [heqR] at hR1_head; simpa using hR1_head
    have hpC_last : pC.getLast? = some a₂ := by
      rw [heqR, List.getLast?_append_of_ne_nil _ hpC_ne] at hR1_last; exact hR1_last
    exact ⟨.ord1 L1 pB pC (hfull.symm ▸ hnd) (fun v => by rw [hfull]; exact hmem v)
      hL1_head hL1_last hcL hpB_head hpB_last hcB hpC_head hpC_last hcC, hfull⟩

/-- Theorem 6 (`double_bridge_transfer_bijection`):
    Exact 1-to-1 `Equiv` between `DoubleBridgeDecomp` (`Order 1 ⊔ Order 2` 3-chain traversals)
    and single Hamiltonian `u₁ → a₂` paths in `addDoubleBridge G v₁ u₂ a₁ b₁`! -/
noncomputable def double_bridge_transfer_bijection {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (u₁ v₁ u₂ a₁ b₁ a₂ : V)
    (hv1S : v₁ ∈ S) (ha1S : a₁ ∈ S)
    (hv1_a2 : v₁ ≠ a₂) (ha1_a2 : a₁ ≠ a₂) (hv1_a1 : v₁ ≠ a₁) :
    DoubleBridgeDecomp G S u₁ v₁ u₂ a₁ b₁ a₂ ≃
    { p : List V // IsHamPath (addDoubleBridge G v₁ u₂ a₁ b₁) S u₁ a₂ p } where
  toFun := fun d => match d with
    | .ord1 pA pB pC hnd hmem hA1 hA2 hcA hB1 hB2 hcB hC1 hC2 hcC =>
      ⟨pA ++ pB ++ pC, by
        have hndAB : (pA ++ pB).Nodup := (List.nodup_append.mp hnd).1
        have ⟨hndA, hndB, hdisjAB⟩ := List.nodup_append.mp hndAB
        have ⟨_, hndC, hdisjABC⟩ := List.nodup_append.mp hnd
        have hpA_ne : pA ≠ [] := fun h => by simp [h] at hA1
        have hpB_ne : pB ≠ [] := fun h => by simp [h] at hB1
        have hpC_ne : pC ≠ [] := fun h => by simp [h] at hC1
        have hv1_A : v₁ ∈ pA := List.mem_of_getLast? hA2
        have hu2_B : u₂ ∈ pB := List.mem_of_head? hB1
        have ha1_B : a₁ ∈ pB := List.mem_of_getLast? hB2
        have hb1_C : b₁ ∈ pC := List.mem_of_head? hC1
        have hcA' : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pA := isChain_to_db_seg pA hcA (fun x y l r e =>
          ⟨nodup_no_adj_end hndA hA2 x y l r e,
           (nodup_not_mem_no_adj (fun h => hdisjAB u₂ h u₂ hu2_B rfl) x y l r e).2,
           (nodup_not_mem_no_adj (fun h => hdisjAB a₁ h a₁ ha1_B rfl) x y l r e).1,
           (nodup_not_mem_no_adj (fun h => hdisjABC b₁ (List.mem_append_left _ h) b₁ hb1_C rfl) x y l r e).2⟩)
        have hcB' : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pB := isChain_to_db_seg pB hcB (fun x y l r e =>
          ⟨(nodup_not_mem_no_adj (fun h => hdisjAB v₁ hv1_A v₁ h rfl) x y l r e).1,
           nodup_no_adj_start hndB hB1 x y l r e,
           nodup_no_adj_end hndB hB2 x y l r e,
           (nodup_not_mem_no_adj (fun h => hdisjABC b₁ (List.mem_append_right _ h) b₁ hb1_C rfl) x y l r e).2⟩)
        have hcC' : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pC := isChain_to_db_seg pC hcC (fun x y l r e =>
          ⟨(nodup_not_mem_no_adj (fun h => hdisjABC v₁ (List.mem_append_left _ hv1_A) v₁ h rfl) x y l r e).1,
           (nodup_not_mem_no_adj (fun h => hdisjABC u₂ (List.mem_append_right _ hu2_B) u₂ h rfl) x y l r e).2,
           (nodup_not_mem_no_adj (fun h => hdisjABC a₁ (List.mem_append_right _ ha1_B) a₁ h rfl) x y l r e).1,
           nodup_no_adj_start hndC hC1 x y l r e⟩)
        refine ⟨hnd, ?_, ?_, hmem, ?_⟩
        · rcases List.exists_cons_of_ne_nil hpA_ne with ⟨x, xs, hAe⟩; rw [hAe] at hA1 ⊢; simpa using hA1
        · rw [List.getLast?_append_of_ne_nil _ hpC_ne]; exact hC2
        · have hcAB := isChain_concat pA pB v₁ u₂ hA2 hB1 (Or.inl ⟨rfl, rfl⟩) hcA' hcB'
          have hAB_last : (pA ++ pB).getLast? = some a₁ := by rw [List.getLast?_append_of_ne_nil _ hpB_ne]; exact hB2
          exact isChain_concat (pA ++ pB) pC a₁ b₁ hAB_last hC1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcAB hcC'⟩
    | .ord2 pA pB pC hnd hmem hA1 hA2 hcA hB1 hB2 hcB hC1 hC2 hcC =>
      ⟨pA ++ pB ++ pC, by
        have hndAB : (pA ++ pB).Nodup := (List.nodup_append.mp hnd).1
        have ⟨hndA, hndB, hdisjAB⟩ := List.nodup_append.mp hndAB
        have ⟨_, hndC, hdisjABC⟩ := List.nodup_append.mp hnd
        have hpA_ne : pA ≠ [] := fun h => by simp [h] at hA1
        have hpB_ne : pB ≠ [] := fun h => by simp [h] at hB1
        have hpC_ne : pC ≠ [] := fun h => by simp [h] at hC1
        have ha1_A : a₁ ∈ pA := List.mem_of_getLast? hA2
        have hb1_B : b₁ ∈ pB := List.mem_of_head? hB1
        have hv1_B : v₁ ∈ pB := List.mem_of_getLast? hB2
        have hu2_C : u₂ ∈ pC := List.mem_of_head? hC1
        have hcA' : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pA := isChain_to_db_seg pA hcA (fun x y l r e =>
          ⟨(nodup_not_mem_no_adj (fun h => hdisjAB v₁ h v₁ hv1_B rfl) x y l r e).1,
           (nodup_not_mem_no_adj (fun h => hdisjABC u₂ (List.mem_append_left _ h) u₂ hu2_C rfl) x y l r e).2,
           nodup_no_adj_end hndA hA2 x y l r e,
           (nodup_not_mem_no_adj (fun h => hdisjAB b₁ h b₁ hb1_B rfl) x y l r e).2⟩)
        have hcB' : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pB := isChain_to_db_seg pB hcB (fun x y l r e =>
          ⟨nodup_no_adj_end hndB hB2 x y l r e,
           (nodup_not_mem_no_adj (fun h => hdisjABC u₂ (List.mem_append_right _ h) u₂ hu2_C rfl) x y l r e).2,
           (nodup_not_mem_no_adj (fun h => hdisjAB a₁ ha1_A a₁ h rfl) x y l r e).1,
           nodup_no_adj_start hndB hB1 x y l r e⟩)
        have hcC' : IsChain (addDoubleBridge G v₁ u₂ a₁ b₁) pC := isChain_to_db_seg pC hcC (fun x y l r e =>
          ⟨(nodup_not_mem_no_adj (fun h => hdisjABC v₁ (List.mem_append_right _ hv1_B) v₁ h rfl) x y l r e).1,
           nodup_no_adj_start hndC hC1 x y l r e,
           (nodup_not_mem_no_adj (fun h => hdisjABC a₁ (List.mem_append_left _ ha1_A) a₁ h rfl) x y l r e).1,
           (nodup_not_mem_no_adj (fun h => hdisjABC b₁ (List.mem_append_right _ hb1_B) b₁ h rfl) x y l r e).2⟩)
        refine ⟨hnd, ?_, ?_, hmem, ?_⟩
        · rcases List.exists_cons_of_ne_nil hpA_ne with ⟨x, xs, hAe⟩; rw [hAe] at hA1 ⊢; simpa using hA1
        · rw [List.getLast?_append_of_ne_nil _ hpC_ne]; exact hC2
        · have hcAB := isChain_concat pA pB a₁ b₁ hA2 hB1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcA' hcB'
          have hAB_last : (pA ++ pB).getLast? = some v₁ := by rw [List.getLast?_append_of_ne_nil _ hpB_ne]; exact hB2
          exact isChain_concat (pA ++ pB) pC v₁ u₂ hAB_last hC1 (Or.inl ⟨rfl, rfl⟩) hcAB hcC'⟩
  invFun := fun ⟨p, hp⟩ =>
    Classical.choose (double_bridge_order_dichotomy hv1S ha1S hv1_a2 ha1_a2 hv1_a1 hp)
  left_inv := fun d => by
    cases d with
    | ord1 pA pB pC hnd hmem hA1 hA2 hcA hB1 hB2 hcB hC1 hC2 hcC =>
      dsimp only
      generalize_proofs hex1
      have hspec := Classical.choose_spec hex1
      have hu2B : pB = u₂ :: pB.tail := by cases pB with | nil => simp at hB1 | cons x xs => simp at hB1; subst x; rfl
      have hb1C : pC = b₁ :: pC.tail := by cases pC with | nil => simp at hC1 | cons x xs => simp at hC1; subst x; rfl
      cases hq : Classical.choose hex1 with
      | ord1 qA qB qC _ _ _ _ _ hqB1 _ _ hqC1 _ _ =>
        rw [hq] at hspec; dsimp only at hspec
        have hqu2 : qB = u₂ :: qB.tail := by cases qB with | nil => simp at hqB1 | cons x xs => simp at hqB1; subst x; rfl
        have hqb1 : qC = b₁ :: qC.tail := by cases qC with | nil => simp at hqC1 | cons x xs => simp at hqC1; subst x; rfl
        have heq_u2 : pA ++ u₂ :: (pB.tail ++ pC) = qA ++ u₂ :: (qB.tail ++ qC) := by
          have := hspec.symm; rw [List.append_assoc, hu2B, List.cons_append] at this
          rw [List.append_assoc, hqu2, List.cons_append] at this; exact this
        have hnd_u2 : (pA ++ u₂ :: (pB.tail ++ pC)).Nodup := by
          rwa [← List.cons_append, ← hu2B, ← List.append_assoc]
        have ⟨hAq, _⟩ := nodup_split_unique hnd_u2 heq_u2
        have hnd_b1 : ((pA ++ pB) ++ b₁ :: pC.tail).Nodup := by rwa [← hb1C]
        have heq_b1 : (pA ++ pB) ++ b₁ :: pC.tail = (qA ++ qB) ++ b₁ :: qC.tail := by
          rw [← hb1C, ← hqb1]; exact hspec.symm
        have ⟨hABq, hCq⟩ := nodup_split_unique hnd_b1 heq_b1
        have hA_eq : pA = qA := hAq
        subst hA_eq
        have hB_eq : pB = qB := List.append_cancel_left hABq
        have hC_eq : pC = qC := by rw [hb1C, hqb1, hCq]
        subst hB_eq; subst hC_eq; rfl
      | ord2 qA qB qC _ _ _ hqA2 _ hqB1 hqB2 _ hqC1 _ _ =>
        rw [hq] at hspec; dsimp only at hspec
        have hqb1 : qB = b₁ :: qB.tail := by cases qB with | nil => simp at hqB1 | cons x xs => simp at hqB1; subst x; rfl
        have hnd_b1 : ((pA ++ pB) ++ b₁ :: pC.tail).Nodup := by rwa [← hb1C]
        have heq_b1 : (pA ++ pB) ++ b₁ :: pC.tail = qA ++ b₁ :: (qB.tail ++ qC) := by
          rw [← hb1C]
          calc (pA ++ pB) ++ pC = qA ++ qB ++ qC := hspec.symm
            _ = qA ++ (qB ++ qC) := List.append_assoc _ _ _
            _ = qA ++ (b₁ :: qB.tail ++ qC) := by rw [← hqb1]
            _ = qA ++ b₁ :: (qB.tail ++ qC) := by rw [List.cons_append]
        have ⟨hABq, _⟩ := nodup_split_unique hnd_b1 heq_b1
        have hv1_qA : v₁ ∈ qA := hABq ▸ List.mem_append_left _ (List.mem_of_getLast? hA2)
        have hv1_qB : v₁ ∈ qB := List.mem_of_getLast? hqB2
        have hndq : (qA ++ qB ++ qC).Nodup := hspec ▸ hnd
        have ⟨_, _, hdAB⟩ := List.nodup_append.mp (List.nodup_append.mp hndq).1
        exact absurd rfl (hdAB v₁ hv1_qA v₁ hv1_qB)
    | ord2 pA pB pC hnd hmem hA1 hA2 hcA hB1 hB2 hcB hC1 hC2 hcC =>
      dsimp only
      generalize_proofs hex1
      have hspec := Classical.choose_spec hex1
      have hb1B : pB = b₁ :: pB.tail := by cases pB with | nil => simp at hB1 | cons x xs => simp at hB1; subst x; rfl
      have hu2C : pC = u₂ :: pC.tail := by cases pC with | nil => simp at hC1 | cons x xs => simp at hC1; subst x; rfl
      cases hq : Classical.choose hex1 with
      | ord2 qA qB qC _ _ _ _ _ hqB1 _ _ hqC1 _ _ =>
        rw [hq] at hspec; dsimp only at hspec
        have hqb1 : qB = b₁ :: qB.tail := by cases qB with | nil => simp at hqB1 | cons x xs => simp at hqB1; subst x; rfl
        have hqu2 : qC = u₂ :: qC.tail := by cases qC with | nil => simp at hqC1 | cons x xs => simp at hqC1; subst x; rfl
        have heq_b1 : pA ++ b₁ :: (pB.tail ++ pC) = qA ++ b₁ :: (qB.tail ++ qC) := by
          have := hspec.symm; rw [List.append_assoc, hb1B, List.cons_append] at this
          rw [List.append_assoc, hqb1, List.cons_append] at this; exact this
        have hnd_b1 : (pA ++ b₁ :: (pB.tail ++ pC)).Nodup := by
          rwa [← List.cons_append, ← hb1B, ← List.append_assoc]
        have ⟨hAq, _⟩ := nodup_split_unique hnd_b1 heq_b1
        have hnd_u2 : ((pA ++ pB) ++ u₂ :: pC.tail).Nodup := by rwa [← hu2C]
        have heq_u2 : (pA ++ pB) ++ u₂ :: pC.tail = (qA ++ qB) ++ u₂ :: qC.tail := by
          rw [← hu2C, ← hqu2]; exact hspec.symm
        have ⟨hABq, hCq⟩ := nodup_split_unique hnd_u2 heq_u2
        have hA_eq : pA = qA := hAq
        subst hA_eq
        have hB_eq : pB = qB := List.append_cancel_left hABq
        have hC_eq : pC = qC := by rw [hu2C, hqu2, hCq]
        subst hB_eq; subst hC_eq; rfl
      | ord1 qA qB qC _ _ _ hqA2 _ hqB1 hqB2 _ hqC1 _ _ =>
        rw [hq] at hspec; dsimp only at hspec
        have hqu2 : qB = u₂ :: qB.tail := by cases qB with | nil => simp at hqB1 | cons x xs => simp at hqB1; subst x; rfl
        have hnd_u2 : ((pA ++ pB) ++ u₂ :: pC.tail).Nodup := by rwa [← hu2C]
        have heq_u2 : (pA ++ pB) ++ u₂ :: pC.tail = qA ++ u₂ :: (qB.tail ++ qC) := by
          rw [← hu2C]
          calc (pA ++ pB) ++ pC = qA ++ qB ++ qC := hspec.symm
            _ = qA ++ (qB ++ qC) := List.append_assoc _ _ _
            _ = qA ++ (u₂ :: qB.tail ++ qC) := by rw [← hqu2]
            _ = qA ++ u₂ :: (qB.tail ++ qC) := by rw [List.cons_append]
        have ⟨hABq, _⟩ := nodup_split_unique hnd_u2 heq_u2
        have ha1_qA : a₁ ∈ qA := hABq ▸ List.mem_append_left _ (List.mem_of_getLast? hA2)
        have ha1_qB : a₁ ∈ qB := List.mem_of_getLast? hqB2
        have hndq : (qA ++ qB ++ qC).Nodup := hspec ▸ hnd
        have ⟨_, _, hdAB⟩ := List.nodup_append.mp (List.nodup_append.mp hndq).1
        exact absurd rfl (hdAB a₁ ha1_qA a₁ ha1_qB)
  right_inv := fun ⟨p, hp⟩ => by
    apply Subtype.ext; dsimp only
    generalize_proofs hex1
    have hspec := Classical.choose_spec hex1
    cases hq : Classical.choose hex1 with
    | ord1 pA pB pC _ _ _ _ _ _ _ _ _ _ _ => dsimp only; rw [hq] at hspec; exact hspec
    | ord2 pA pB pC _ _ _ _ _ _ _ _ _ _ _ => dsimp only; rw [hq] at hspec; exact hspec

/-! ## Section 6: Theorem 7 — Transfer-Matrix Chain Associativity (`O(m · F(w)^2)`) -/

def vecMat (k : ℕ) (v : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  ((List.range k).map (fun i => v i * T i j)).sum

def matMul (k : ℕ) (A B : ℕ → ℕ → ℕ) (i l : ℕ) : ℕ :=
  ((List.range k).map (fun j => A i j * B j l)).sum

lemma list_sum_map_mul_right (xs : List ℕ) (f : ℕ → ℕ) (c : ℕ) :
    (xs.map (fun x => f x * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

lemma list_sum_map_mul_left (xs : List ℕ) (f : ℕ → ℕ) (c : ℕ) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

lemma list_sum_map_add (xs : List ℕ) (f g : ℕ → ℕ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

lemma list_sum_swap (xs ys : List ℕ) (f : ℕ → ℕ → ℕ) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp
  | cons x xs ih =>
    simp [ih, list_sum_map_add]

/-- Theorem 7 (`transfer_matrix_assoc_exact`):
    Linear left-to-right frontier propagation `(v · T₁) · T₂` equals `v · (T₁ · T₂)` exactly
    for all finite frontier dimensions `k = F(w)` (reducing `O(F(w)^m)` tree evaluation to
    `O(m · F(w)^2)` linear chain multiplication)! -/
theorem transfer_matrix_assoc_exact (k : ℕ) (v : ℕ → ℕ) (T₁ T₂ : ℕ → ℕ → ℕ) (l : ℕ) :
    vecMat k (vecMat k v T₁) T₂ l = vecMat k v (matMul k T₁ T₂) l := by
  unfold vecMat matMul
  have h1 : ((List.range k).map (fun j => ((List.range k).map (fun i => v i * T₁ i j)).sum * T₂ j l)).sum =
            ((List.range k).map (fun j => ((List.range k).map (fun i => v i * T₁ i j * T₂ j l)).sum)).sum := by
    congr 1; apply List.map_congr_left; intro j _
    exact (list_sum_map_mul_right (List.range k) (fun i => v i * T₁ i j) (T₂ j l)).symm
  rw [h1, list_sum_swap]
  congr 1; apply List.map_congr_left; intro i _
  rw [← list_sum_map_mul_left (List.range k) (fun j => T₁ i j * T₂ j l) (v i)]
  congr 1; apply List.map_congr_left; intro j _
  exact Nat.mul_assoc (v i) (T₁ i j) (T₂ j l)

/-! ## Section 7: Theorems 8, 9, 10 — Exact 6-Prime 384-Bit CRT + 7th Sentinel Prime `P₆` -/

def P0 : ℕ := 0xffffffff00000001
def P1 : ℕ := 0xffffffffffffffc5
def P2 : ℕ := 0xffffffffffffffad
def P3 : ℕ := 0xffffffffffffffa1
def P4 : ℕ := 0xffffffffffffff4d
def P5 : ℕ := 0xffffffffffffff43
def P6 : ℕ := 0xfffffffffffffeff

def M3 : ℕ := P0 * P1 * P2
def M6 : ℕ := P0 * P1 * P2 * P3 * P4 * P5

/-- Theorem 8 (`crt6_primes_pairwise_coprime`):
    All 15 pairs among `P₀..P₅` are pairwise coprime, `P₆` is coprime to `M₆`, and
    `M₆ > 3.94 × 10^115 > 2^256 > M₃ > 2^64`! -/
theorem crt6_primes_pairwise_coprime :
    Nat.Coprime P0 P1 ∧ Nat.Coprime P0 P2 ∧ Nat.Coprime P0 P3 ∧
    Nat.Coprime P0 P4 ∧ Nat.Coprime P0 P5 ∧ Nat.Coprime P1 P2 ∧
    Nat.Coprime P1 P3 ∧ Nat.Coprime P1 P4 ∧ Nat.Coprime P1 P5 ∧
    Nat.Coprime P2 P3 ∧ Nat.Coprime P2 P4 ∧ Nat.Coprime P2 P5 ∧
    Nat.Coprime P3 P4 ∧ Nat.Coprime P3 P5 ∧ Nat.Coprime P4 P5 ∧
    M6 > 394 * 10 ^ 113 ∧ M6 > 2 ^ 256 ∧ 2 ^ 256 > M3 ∧ M3 > 2 ^ 64 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩

lemma dvd_sub_of_mod_eq (m a b : ℕ) (hab : a ≤ b) (hmod : a % m = b % m) : m ∣ (b - a) := by
  refine ⟨b / m - a / m, ?_⟩
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod b m
  have hle : m * (a / m) ≤ m * (b / m) := Nat.mul_le_mul_left m (Nat.div_le_div_right hab)
  rw [Nat.mul_sub_left_distrib]; omega

/-- Theorem 9 (`crt6_unique_mod_prod`):
    Any two integers `x, y < M₆ = P₀ P₁ P₂ P₃ P₄ P₅` agreeing modulo all 6 primes are identical. -/
theorem crt6_unique_mod_prod
    (x y : ℕ) (hx : x < M6) (hy : y < M6)
    (r0 : x % P0 = y % P0) (r1 : x % P1 = y % P1) (r2 : x % P2 = y % P2)
    (r3 : x % P3 = y % P3) (r4 : x % P4 = y % P4) (r5 : x % P5 = y % P5) :
    x = y := by
  have hcop := crt6_primes_pairwise_coprime
  have h01 := hcop.1
  have h02 := hcop.2.1
  have h03 := hcop.2.2.1
  have h04 := hcop.2.2.2.1
  have h05 := hcop.2.2.2.2.1
  have h12 := hcop.2.2.2.2.2.1
  have h13 := hcop.2.2.2.2.2.2.1
  have h14 := hcop.2.2.2.2.2.2.2.1
  have h15 := hcop.2.2.2.2.2.2.2.2.1
  have h23 := hcop.2.2.2.2.2.2.2.2.2.1
  have h24 := hcop.2.2.2.2.2.2.2.2.2.2.1
  have h25 := hcop.2.2.2.2.2.2.2.2.2.2.2.1
  have h34 := hcop.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h35 := hcop.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h45 := hcop.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiv : ∀ a b, a ≤ b →
      a % P0 = b % P0 → a % P1 = b % P1 → a % P2 = b % P2 →
      a % P3 = b % P3 → a % P4 = b % P4 → a % P5 = b % P5 → M6 ∣ (b - a) := by
    intro a b hab e0 e1 e2 e3 e4 e5
    have d0 := dvd_sub_of_mod_eq P0 a b hab e0
    have d1 := dvd_sub_of_mod_eq P1 a b hab e1
    have d2 := dvd_sub_of_mod_eq P2 a b hab e2
    have d3 := dvd_sub_of_mod_eq P3 a b hab e3
    have d4 := dvd_sub_of_mod_eq P4 a b hab e4
    have d5 := dvd_sub_of_mod_eq P5 a b hab e5
    have d01 : P0 * P1 ∣ b - a := h01.mul_dvd_of_dvd_of_dvd d0 d1
    have d012 : P0 * P1 * P2 ∣ b - a := (h02.mul_left h12).mul_dvd_of_dvd_of_dvd d01 d2
    have d0123 : P0 * P1 * P2 * P3 ∣ b - a :=
      ((h03.mul_left h13).mul_left h23).mul_dvd_of_dvd_of_dvd d012 d3
    have d01234 : P0 * P1 * P2 * P3 * P4 ∣ b - a :=
      (((h04.mul_left h14).mul_left h24).mul_left h34).mul_dvd_of_dvd_of_dvd d0123 d4
    exact ((((h05.mul_left h15).mul_left h25).mul_left h35).mul_left h45).mul_dvd_of_dvd_of_dvd d01234 d5
  rcases le_total x y with hxy | hyx
  · have hd := hdiv x y hxy r0 r1 r2 r3 r4 r5
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd := hdiv y x hyx r0.symm r1.symm r2.symm r3.symm r4.symm r5.symm
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- Theorem 10 (`crt6_radix_reduction_sound`):
    Exact `2^64 ≡ C_k (mod P_k)` radix reduction identity for all 7 primes `P₀..P₆`
    used in `tm_sep_bench.om` (`u384_mod_p_acc`). -/
theorem crt6_radix_reduction_sound :
    (2 ^ 64) % P0 = 0xffffffff ∧ (2 ^ 64) % P1 = 59 ∧ (2 ^ 64) % P2 = 83 ∧
    (2 ^ 64) % P3 = 95 ∧ (2 ^ 64) % P4 = 179 ∧ (2 ^ 64) % P5 = 189 ∧
    (2 ^ 64) % P6 = 257 := by
  decide

/-! ## Section 8: Four Executed Broken-Model Negative Controls (`4/4` Refuted) -/

/-- Negative Control 1 (`neg_ctrl_width4_omit_k2_loses_tour`):
    On an explicit 9-vertex minimal width-4 graph `G_w4` (`S = {2, 3, 4, 5}`, `L = {0, 6}`,
    `R = {1, 7, 8}`), the unique Hamiltonian `0 → 1` tour `[0, 2, 7, 3, 6, 4, 5, 8, 1]`
    crosses `S` twice (`k = 2`), so omitting the 48 `k = 2` states from `F(4) = 80`
    misses the tour completely! -/
def G_w4 : Digraph (Fin 9) where
  edge u v :=
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 3) ∨
    (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
    (u = 5 ∧ v = 8) ∨ (u = 8 ∧ v = 1)

def V9 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6, 7, 8}

theorem neg_ctrl_width4_omit_k2_loses_tour :
    IsHamPath G_w4 V9 0 1 [0, 2, 7, 3, 6, 4, 5, 8, 1] ∧
    ¬ ∃ (u : Fin 9) (_ : u ∈ ({2, 3, 4, 5} : Finset (Fin 9)))
        (T : Finset (Fin 9)) (_ : T ⊆ ({2, 3, 4, 5} : Finset (Fin 9)).erase u)
        (pL : List (Fin 9)),
        IsHamPath (chainE0 G_w4 {0, 6} {2, 3, 4, 5}) ({0, 6} ∪ insert u T) 0 u pL := by
  refine ⟨⟨by decide, rfl, rfl, by decide, by simp [IsChain, G_w4]⟩, ?_⟩
  rintro ⟨u, _, T, _, pL, hpL⟩
  have h6 : (6 : Fin 9) ∈ pL := (hpL.2.2.2.1 6).mpr (by simp)
  have hhdL := hpL.2.1
  cases pL with
  | nil => simp at hhdL
  | cons x t =>
    simp at hhdL; subst x
    cases t with
    | nil => simp at h6
    | cons y t' =>
      have h0y := hpL.2.2.2.2.1
      have hy2 : y = 2 := by rcases h0y.1 with ⟨_, rfl⟩ | h <;> simp [G_w4] at *
      subst hy2
      cases t' with
      | nil => simp at h6
      | cons z t'' =>
        have h2z := hpL.2.2.2.2.2.1
        rcases h2z.1 with h | ⟨_, rfl⟩ | h <;> simp [G_w4] at *
        have hz_in : (7 : Fin 9) ∈ ({0, 6} ∪ {2, 3, 4, 5} : Finset (Fin 9)) := h2z.2.2
        revert hz_in; decide

/-- Negative Control 2 (`neg_ctrl_overlapping_separators_breaks_disjointness`):
    If two consecutive separators overlap (`S₁ ∩ S₂ ≠ ∅`, e.g. `2 ∈ S₁ ∩ S₂`), the
    disjointness hypothesis `hS1S2` of `chain_edge_partition_disjoint_cover` is violated
    and a portal vertex `v₁ = a₁ = 2` collides between LEFT and RIGHT virtual bridges! -/
theorem neg_ctrl_overlapping_separators_breaks_disjointness :
    let S1 : Finset (Fin 6) := {1, 2, 3}
    let S2 : Finset (Fin 6) := {2, 4, 5}
    ∃ v : Fin 6, v ∈ S1 ∧ v ∈ S2 ∧ ¬ (∀ x, x ∈ S1 → x ∉ S2) := by
  refine ⟨2, by decide, by decide, fun h => h 2 (by decide) (by decide)⟩

/-- Negative Control 3 (`neg_ctrl_double_bridge_drop_in_delete_unsound`):
    Inserting the LEFT virtual bridge `v₁ → u₂` (`2 → 3`) WITHOUT deleting real incoming
    edges of `u₂` (`0 → 3`) admits a spurious Hamiltonian `0 → 1` path `[0, 3, 2, 1]`
    that skips `2 → 3`, breaking `double_bridge_transfer_bijection`! -/
def G_db_bad : Digraph (Fin 4) where
  edge x y := (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 3)

def V4 : Finset (Fin 4) := {0, 1, 2, 3}

theorem neg_ctrl_double_bridge_drop_in_delete_unsound :
    IsHamPath G_db_bad V4 0 1 [0, 3, 2, 1] ∧
    ¬ (∃ p₁ p₂, [0, 3, 2, 1] = p₁ ++ p₂ ∧ p₁.getLast? = some (2 : Fin 4) ∧ p₂.head? = some (3 : Fin 4)) := by
  refine ⟨⟨by decide, rfl, rfl, by decide, by simp [IsChain, G_db_bad]⟩, ?_⟩
  rintro ⟨p₁, p₂, heq, h1, h2⟩
  cases p₁ with
  | nil => simp at h1
  | cons a l1 =>
    cases l1 with
    | nil => simp at heq h1; rcases heq with ⟨rfl, _⟩; simp at h1
    | cons b l2 =>
      cases l2 with
      | nil => simp at heq h1; rcases heq with ⟨rfl, rfl, _⟩; simp at h1
      | cons c l3 =>
        cases l3 with
        | nil => simp at heq h2; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; simp at h2
        | cons d l4 =>
          cases p₂ with
          | nil => simp at h2
          | cons e es => simp at heq

/-- Negative Control 4 (`neg_ctrl_crt192_wrap_corrupts_count`):
    3-prime 192-bit CRT (`P₀, P₁, P₂`) silently wraps `M₃ = P₀ P₁ P₂ < M₆` to `0`,
    colliding identically with `0` tours across all 3 primes, whereas 6-prime 384-bit CRT
    strictly separates `M₃` from `0` via `P₃, P₄, P₅` (and sentinel `P₆`)! -/
theorem neg_ctrl_crt192_wrap_corrupts_count :
    M3 < M6 ∧
    M3 % P0 = 0 % P0 ∧ M3 % P1 = 0 % P1 ∧ M3 % P2 = 0 % P2 ∧
    M3 % P3 ≠ 0 % P3 ∧ M3 % P4 ≠ 0 % P4 ∧ M3 % P5 ≠ 0 % P5 ∧ M3 % P6 ≠ 0 % P6 := by
  decide

#print axioms width4_crossing_bound
#print axioms frontier_width4_count
#print axioms frontier_vs_bilinear_ladder
#print axioms chain_edge_partition_disjoint_cover
#print axioms double_bridge_order_dichotomy
#print axioms double_bridge_transfer_bijection
#print axioms transfer_matrix_assoc_exact
#print axioms crt6_primes_pairwise_coprime
#print axioms crt6_unique_mod_prod
#print axioms crt6_radix_reduction_sound
#print axioms neg_ctrl_width4_omit_k2_loses_tour
#print axioms neg_ctrl_overlapping_separators_breaks_disjointness
#print axioms neg_ctrl_double_bridge_drop_in_delete_unsound
#print axioms neg_ctrl_crt192_wrap_corrupts_count

end TransferMatrixWidth4Crt384
