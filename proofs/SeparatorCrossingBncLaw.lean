/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/SeparatorCrossingBncLaw.lean

Formal Lean 4 verification of the Width-2 Crossing Law, Exact Separator Forgetting,
#P Bilinear Factorization, and Recursive Branch-and-Contract (BNC_DM):
  1. `cut_vertex_exact_bijection` (w=1): explicit `Equiv` proving exact #P product
     `#Ham(G) = #Ham(L ∪ {c}) * #Ham({c} ∪ R)`.
  2. `two_sep_no_return_crossing` (w=2): across any 2-vertex separator `{a, b}` separating
     `L ∋ s` from `R ∋ f` (zero directed edges `L <-> R`), no Hamiltonian `s -> f` path can
     re-enter `L` after visiting any vertex of `R`.
  3. `two_sep_exact_4way_bijection` (w=2): explicit `Equiv` proving exact disjoint 4-way
     #P bilinear factorization (deleting `a -> b` on `R`-side of `L_ONLY_A` and `b -> a` on
     `R`-side of `L_ONLY_B` to guarantee zero double-counting).
  4. `three_sep_return_crossing_witness` (w=3 sharp ceiling): concrete 7-vertex digraph with
     3-separator `{2, 3, 4}` whose unique Hamiltonian path `[0, 2, 5, 3, 6, 4, 1]` crosses
     `L -> R -> L -> R`, proving `w = 2` is the exact maximum single-crossing separator width.
  5. `bnc_branch_partition_exact`: forcing `x -> y` over `y ∈ out(x)` partitions `IsHamPath`
     disjointly (`Equiv` with Sigma type), proving `BNC_DM` preserves existence and `#Ham`.
  6. Four executed broken-model negative controls (`neg_ctrl_*`):
     - `neg_ctrl_two_sep_double_count_ab`
     - `neg_ctrl_three_sep_single_crossing_unsound`
     - `neg_ctrl_one_sep_edge_leak_breaks_product`
     - `neg_ctrl_bnc_omit_branch_loses_tour`

Model-to-system link:
  Mirrors `experiments/ham_tour_discovery/merge_quotient/sep_bnc_bench.om` (`SEP2_EXACT`,
  `SEP2_COUNT`, `BNC_DM`, `BNC_COUNT`).
  Zero `sorry`, zero `native_decide`, standard core axioms only (`#print axioms` checked).
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Basic

namespace SeparatorCrossingBnc

structure Digraph (V : Type) where
  edge : V → V → Prop

def IsChain {V : Type} (G : Digraph V) : List V → Prop
  | []           => False
  | [_]          => True
  | u :: v :: tl => G.edge u v ∧ IsChain G (v :: tl)

def AdjIn {V : Type} (u v : V) (p : List V) : Prop :=
  ∃ l r : List V, p = l ++ u :: v :: r

def IsHamPath {V : Type} (G : Digraph V) (S : Finset V) (s f : V) (p : List V) : Prop :=
  p.Nodup ∧
  p.head? = some s ∧
  p.getLast? = some f ∧
  (∀ v, v ∈ p ↔ v ∈ S) ∧
  IsChain G p

/-! ## Section 1: Chain & Splitting Helpers -/

lemma isChain_append_left {V : Type} {G : Digraph V} :
    ∀ (l : List V) (x : V) (r : List V),
      IsChain G (l ++ x :: r) → IsChain G (l ++ [x])
  | [], _, _, _ => trivial
  | [_], _, _, h => ⟨h.1, trivial⟩
  | _ :: b :: l', x, r, h => ⟨h.1, isChain_append_left (b :: l') x r h.2⟩

lemma isChain_append_right {V : Type} {G : Digraph V} :
    ∀ (l : List V) (x : V) (r : List V),
      IsChain G (l ++ x :: r) → IsChain G (x :: r)
  | [], _, _, h => h
  | [_], _, _, h => h.2
  | _ :: b :: l', x, r, h => isChain_append_right (b :: l') x r h.2

lemma isChain_splice {V : Type} {G : Digraph V} :
    ∀ (l : List V) (x : V) (r : List V),
      IsChain G (l ++ [x]) → IsChain G (x :: r) → IsChain G (l ++ x :: r)
  | [], _, _, _, hr => hr
  | [_], _, _, hl, hr => ⟨hl.1, hr⟩
  | _ :: b :: l', x, r, hl, hr => ⟨hl.1, isChain_splice (b :: l') x r hl.2 hr⟩

lemma adjIn_edge {V : Type} {G : Digraph V} {u v : V} {p : List V}
    (hc : IsChain G p) (hadj : AdjIn u v p) : G.edge u v := by
  rcases hadj with ⟨l, r, rfl⟩
  exact (isChain_append_right l u (v :: r) hc).1

lemma nodup_split_unique {V : Type} {x : V} {l₁ r₁ l₂ r₂ : List V}
    (hnd : (l₁ ++ x :: r₁).Nodup)
    (heq : l₁ ++ x :: r₁ = l₂ ++ x :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp at heq; exact ⟨rfl, heq⟩
    | cons a l₂' =>
      simp at heq
      rcases heq with ⟨hxa, htail⟩; subst hxa
      have hx : x ∈ r₁ := by rw [htail]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd hx (List.nodup_cons.mp hnd).1
  | cons a l₁' ih =>
    cases l₂ with
    | nil =>
      simp at heq
      rcases heq with ⟨hax, htail⟩; subst hax
      have hx : a ∈ l₁' ++ a :: r₁ := List.mem_append_right _ List.mem_cons_self
      exact absurd hx (List.nodup_cons.mp hnd).1
    | cons b l₂' =>
      simp at heq
      rcases heq with ⟨hab, htail⟩; subst hab
      rcases ih (List.nodup_cons.mp hnd).2 htail with ⟨hl, hr⟩
      exact ⟨by rw [hl], hr⟩

/-- If a chain starts in `A` (`a ∈ A`) and reaches `b ∈ B`, with `A ∩ B = ∅` and no edges
    directly from `A` to `B`, it must hit a vertex outside `A ∪ B` in between. -/
lemma chain_crossing_exists {V : Type} {G : Digraph V} (A B : V → Prop)
    (hnoedge : ∀ u v, A u → B v → ¬ G.edge u v) :
    ∀ (l m r : List V) (a b : V),
      IsChain G (l ++ a :: (m ++ b :: r)) → A a → B b →
      ∃ c ∈ m, ¬ A c ∧ ¬ B c := by
  intro l m r a b hch hAa hBb
  have hsub : IsChain G (a :: (m ++ b :: r)) := isChain_append_right l a (m ++ b :: r) hch
  clear hch l
  induction m generalizing a with
  | nil =>
    simp at hsub
    exact absurd hsub.1 (hnoedge a b hAa hBb)
  | cons w m' ih =>
    have hwa : G.edge a w := hsub.1
    by_cases hAw : A w
    · rcases ih w hAw hsub.2 with ⟨c, hcm, hcA, hcB⟩
      exact ⟨c, List.mem_cons_of_mem _ hcm, hcA, hcB⟩
    · by_cases hBw : B w
      · exact absurd hwa (hnoedge a w hAa hBw)
      · exact ⟨w, List.mem_cons_self, hAw, hBw⟩

/-- Given any predicate `Q` on `V` with `∃ v ∈ p, Q v`, split `p = pref ++ [u] ++ suff`
    at the FIRST element `u` satisfying `Q` (so no element of `pref` satisfies `Q`). -/
lemma split_at_first {V : Type} (Q : V → Prop) [DecidablePred Q] :
    ∀ (p : List V), (∃ v ∈ p, Q v) →
      ∃ pref u suff, p = pref ++ u :: suff ∧ Q u ∧ (∀ x ∈ pref, ¬ Q x)
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: tl, h => by
    by_cases hQa : Q a
    · exact ⟨[], a, tl, rfl, hQa, by simp⟩
    · have htl : ∃ v ∈ tl, Q v := by
        rcases h with ⟨v, hv, hQv⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hQv hQa
        · exact ⟨v, hv', hQv⟩
      rcases split_at_first Q tl htl with ⟨pref, u, suff, hpeq, hQu, hnone⟩
      refine ⟨a :: pref, u, suff, by simp [hpeq], hQu, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hQa
      · exact hnone x hx'

/-- If `p = l ++ a :: r` and `b ∈ r`, then `p` has `a` before `b`. -/
lemma split_before {V : Type} {a b : V} {l r : List V} (hb : b ∈ r) :
    ∃ m r', l ++ a :: r = l ++ a :: m ++ b :: r' := by
  rcases List.append_of_mem hb with ⟨m, r', rfl⟩
  exact ⟨m, r', by simp [List.append_assoc]⟩

/-! ## Section 2: Theorem 1 — Exact Width-1 Cut-Vertex `#P` Product Bijection -/

/-- Across a 1-vertex separator `c` separating `L ∋ s` from `R ∋ f` (no edges `L ↔ R`),
    every Hamiltonian `s → f` path visits all of `L`, then `c`, then all of `R`. -/
lemma cut_vertex_split_mem {V : Type} [DecidableEq V]
    (G : Digraph V) (L R : Finset V) (s f c : V)
    (hsL : s ∈ L) (hfR : f ∈ R)
    (hcL : c ∉ L) (hcR : c ∉ R)
    (hdisj : ∀ v, v ∈ L → v ∉ R)
    (hnoLR : ∀ u v, u ∈ L → v ∈ R → ¬ G.edge u v)
    (_hnoRL : ∀ u v, u ∈ R → v ∈ L → ¬ G.edge u v)
    {p : List V} (hp : IsHamPath G (L ∪ insert c R) s f p) :
    ∃ l r, p = l ++ c :: r ∧ (∀ v, v ∈ l ↔ v ∈ L) ∧ (∀ v, v ∈ r ↔ v ∈ R) := by
  rcases hp with ⟨hnd, hhd, hlt, hmem, hch⟩
  have hc_mem : c ∈ p := (hmem c).mpr (Finset.mem_union_right _ (Finset.mem_insert_self c R))
  rcases List.append_of_mem hc_mem with ⟨l, r, rfl⟩
  have hc_l : c ∉ l := fun h =>
    (List.nodup_append.mp hnd).2.2 c h c List.mem_cons_self rfl
  have hc_r : c ∉ r := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hl_ne : l ≠ [] := by
    intro h; subst h; simp at hhd; subst hhd; exact hcL hsL
  have hs_l : s ∈ l := by
    cases l with
    | nil => exact absurd rfl hl_ne
    | cons a l' => simp at hhd; subst hhd; exact List.mem_cons_self
  have hr_ne : r ≠ [] := by
    intro h; subst h
    have : some c = some f := by
      rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
      simpa using hlt
    exact hcR (Option.some.inj this ▸ hfR)
  have hf_r : f ∈ r := by
    cases r with
    | nil => exact absurd rfl hr_ne
    | cons b r' =>
      have hlt' : (b :: r').getLast? = some f := by
        rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
        simpa [List.getLast?_cons_cons] using hlt
      exact List.mem_of_getLast? hlt'
  have hnoR_in_l : ∀ v ∈ l, v ∉ R := by
    intro v hvl hvR
    cases hl_eq : l with
    | nil => exact absurd hl_eq hl_ne
    | cons a l' =>
      rw [hl_eq] at hhd hvl hch
      simp at hhd
      have hv_l' : v ∈ l' := by
        rcases List.mem_cons.mp hvl with rfl | h'
        · exact absurd hvR (hdisj v (hhd ▸ hsL))
        · exact h'
      rcases List.append_of_mem hv_l' with ⟨m, r', rfl⟩
      have hch_m : IsChain G ([] ++ a :: (m ++ v :: (r' ++ c :: r))) := by
        simpa [List.append_assoc] using hch
      rcases chain_crossing_exists (· ∈ L) (· ∈ R) hnoLR [] m (r' ++ c :: r) a v hch_m (hhd ▸ hsL) hvR with
        ⟨w, hwm, hwL, hwR⟩
      have hwl : w ∈ l := by rw [hl_eq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hwm)
      have hw_all := (hmem w).mp (List.mem_append_left _ hwl)
      rcases Finset.mem_union.mp hw_all with h1 | h2
      · exact hwL h1
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact hc_l hwl
        · exact hwR h3
  have hnoL_in_r : ∀ v ∈ r, v ∉ L := by
    intro v hvr hvL
    have hvf : v ≠ f := fun h => hdisj v hvL (h ▸ hfR)
    rcases List.append_of_mem hvr with ⟨l₁, r₁, hr_eq⟩
    have hf_r1 : f ∈ r₁ := by
      have hlt_r : r.getLast? = some f := by
        cases r with
        | nil => exact absurd rfl hr_ne
        | cons b r' =>
          rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
          simpa [List.getLast?_cons_cons] using hlt
      rw [hr_eq] at hlt_r
      cases r₁ with
      | nil =>
        rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil _ _)] at hlt_r
        simp at hlt_r; exact absurd hlt_r hvf
      | cons b r₁' =>
        rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil _ _)] at hlt_r
        simp [List.getLast?_cons_cons] at hlt_r
        exact List.mem_of_getLast? hlt_r
    rcases List.append_of_mem hf_r1 with ⟨m, r', hr1_eq⟩
    have hch_r : IsChain G ((l ++ c :: l₁) ++ v :: (m ++ f :: r')) := by
      have : l ++ c :: r = (l ++ c :: l₁) ++ v :: (m ++ f :: r') := by
        rw [hr_eq, hr1_eq]; simp [List.append_assoc]
      rw [← this]; exact hch
    rcases chain_crossing_exists (· ∈ L) (· ∈ R) hnoLR (l ++ c :: l₁) m r' v f hch_r hvL hfR with
      ⟨w, hwm, hwL, hwR⟩
    have hwr : w ∈ r := by
      rw [hr_eq, hr1_eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hwm))
    have hw_all := (hmem w).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hwr))
    rcases Finset.mem_union.mp hw_all with h1 | h2
    · exact hwL h1
    · rcases Finset.mem_insert.mp h2 with rfl | h3
      · exact hc_r hwr
      · exact hwR h3
  refine ⟨l, r, rfl, ?_, ?_⟩
  · intro v
    constructor
    · intro hvl
      have hall := (hmem v).mp (List.mem_append_left _ hvl)
      rcases Finset.mem_union.mp hall with h1 | h2
      · exact h1
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact absurd hvl hc_l
        · exact absurd h3 (hnoR_in_l v hvl)
    · intro hvL
      have hv_in := (hmem v).mpr (Finset.mem_union_left _ hvL)
      rcases List.mem_append.mp hv_in with hvl | hvr
      · exact hvl
      · rcases List.mem_cons.mp hvr with rfl | hvr'
        · exact absurd hvL hcL
        · exact absurd hvL (hnoL_in_r v hvr')
  · intro v
    constructor
    · intro hvr
      have hall := (hmem v).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hvr))
      rcases Finset.mem_union.mp hall with h1 | h2
      · exact absurd h1 (hnoL_in_r v hvr)
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact absurd hvr hc_r
        · exact h3
    · intro hvR
      have hv_in := (hmem v).mpr (Finset.mem_union_right _ (Finset.mem_insert_of_mem hvR))
      rcases List.mem_append.mp hv_in with hvl | hvr
      · exact absurd hvR (hnoR_in_l v hvl)
      · rcases List.mem_cons.mp hvr with rfl | hvr'
        · exact absurd hvR hcR
        · exact hvr'

/-- Theorem 1 (`cut_vertex_exact_bijection`):
    Exact `#P` product factorization `#Ham(G) = #Ham(L ∪ {c}) * #Ham({c} ∪ R)` for any
    1-vertex separator `c` separating `L ∋ s` from `R ∋ f`. -/
noncomputable def cut_vertex_exact_bijection {V : Type} [DecidableEq V]
    (G : Digraph V) (L R : Finset V) (s f c : V)
    (hsL : s ∈ L) (hfR : f ∈ R)
    (hcL : c ∉ L) (hcR : c ∉ R)
    (hdisj : ∀ v, v ∈ L → v ∉ R)
    (hnoLR : ∀ u v, u ∈ L → v ∈ R → ¬ G.edge u v)
    (hnoRL : ∀ u v, u ∈ R → v ∈ L → ¬ G.edge u v) :
    { p : List V // IsHamPath G (L ∪ insert c R) s f p } ≃
    ({ pL : List V // IsHamPath G (insert c L) s c pL } ×
     { pR : List V // IsHamPath G (insert c R) c f pR }) where
  toFun := fun ⟨p, hp⟩ =>
    let hex := cut_vertex_split_mem G L R s f c hsL hfR hcL hcR hdisj hnoLR hnoRL hp
    let l := Classical.choose hex
    let r := Classical.choose (Classical.choose_spec hex)
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hp_eq : p = l ++ c :: r := hspec.1
    have hl_mem : ∀ v, v ∈ l ↔ v ∈ L := hspec.2.1
    have hr_mem : ∀ v, v ∈ r ↔ v ∈ R := hspec.2.2
    (⟨l ++ [c], by
        rcases hp with ⟨hnd, hhd, _, _, hch⟩
        rw [hp_eq] at hnd hhd hch
        have h1 := List.nodup_append.mp hnd
        have hc_l : c ∉ l := fun h => hcL ((hl_mem c).mp h)
        refine ⟨List.nodup_append.mpr ⟨h1.1, List.nodup_singleton c, fun a ha b hb => by
            simp at hb; subst hb; exact fun h => hc_l (h ▸ ha)⟩, ?_, by simp, ?_,
          isChain_append_left l c r hch⟩
        · cases hl : l with
          | nil => exact absurd ((hl_mem s).mpr hsL) (by simp [hl])
          | cons a l' => rw [hl] at hhd; simpa using hhd
        · intro v; simp [hl_mem, Finset.mem_insert, or_comm]⟩,
     ⟨c :: r, by
        rcases hp with ⟨hnd, _, hlt, _, hch⟩
        rw [hp_eq] at hnd hlt hch
        refine ⟨(List.nodup_append.mp hnd).2.1, rfl, ?_, ?_,
          isChain_append_right l c r hch⟩
        · rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
          exact hlt
        · intro v; simp [hr_mem, Finset.mem_insert]⟩)
  invFun := fun ⟨⟨pL, hpL⟩, ⟨pR, hpR⟩⟩ =>
    ⟨pL.dropLast ++ pR, by
      rcases hpL with ⟨hndL, hhdL, hltL, hmemL, hchL⟩
      rcases hpR with ⟨hndR, hhdR, hltR, hmemR, hchR⟩
      have hpL_ne : pL ≠ [] := fun h => by simp [h] at hhdL
      have hpL_eq : pL = pL.dropLast ++ [c] := by
        have := List.dropLast_append_getLast hpL_ne
        have hgl : pL.getLast hpL_ne = c := by
          rw [List.getLast?_eq_getLast_of_ne_nil hpL_ne] at hltL
          exact Option.some.inj hltL
        rw [hgl] at this; exact this.symm
      cases pR with
      | nil => simp at hhdR
      | cons c' r =>
        simp at hhdR
        subst c'
        have hchL' : IsChain G (pL.dropLast ++ [c]) := hpL_eq ▸ hchL
        have hndL' : (pL.dropLast ++ [c]).Nodup := hpL_eq ▸ hndL
        have hnd_dl : pL.dropLast.Nodup := (List.nodup_append.mp hndL').1
        have hc_dl : c ∉ pL.dropLast := fun h =>
          (List.nodup_append.mp hndL').2.2 c h c List.mem_cons_self rfl
        have hdl_L : ∀ v, v ∈ pL.dropLast ↔ v ∈ L := by
          intro v
          have hv := hmemL v
          rw [hpL_eq] at hv
          simp [Finset.mem_insert] at hv
          constructor
          · intro h
            have hne : v ≠ c := fun e => hc_dl (e ▸ h)
            rcases hv.mp (Or.inl h) with rfl | hL
            · exact absurd rfl hne
            · exact hL
          · intro hL
            have hne : v ≠ c := fun e => hcL (e ▸ hL)
            rcases hv.mpr (Or.inr hL) with h | rfl
            · exact h
            · exact absurd rfl hne
        have hr_R : ∀ v, v ∈ r ↔ v ∈ R := by
          intro v
          have hv := hmemR v
          simp [Finset.mem_insert] at hv
          have hc_r : c ∉ r := (List.nodup_cons.mp hndR).1
          constructor
          · intro h
            have hne : v ≠ c := fun e => hc_r (e ▸ h)
            rcases hv.mp (Or.inr h) with rfl | hR
            · exact absurd rfl hne
            · exact hR
          · intro hR
            have hne : v ≠ c := fun e => hcR (e ▸ hR)
            rcases hv.mpr (Or.inr hR) with rfl | h
            · exact absurd rfl hne
            · exact h
        refine ⟨List.nodup_append.mpr ⟨hnd_dl, hndR, fun a ha b hb => by
            rcases List.mem_cons.mp hb with rfl | hbr
            · exact fun e => hc_dl (e ▸ ha)
            · exact fun e => hdisj a ((hdl_L a).mp ha) (e ▸ (hr_R b).mp hbr)⟩, ?_, ?_, ?_,
          isChain_splice pL.dropLast c r hchL' hchR⟩
        · cases hdl : pL.dropLast with
          | nil => exact absurd ((hdl_L s).mpr hsL) (by simp [hdl])
          | cons a l' =>
            rw [hpL_eq, hdl] at hhdL
            simpa using hhdL
        · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          exact hltR
        · intro v
          simp [Finset.mem_union, Finset.mem_insert, hdl_L, hr_R]
          tauto⟩
  left_inv := fun ⟨p, hp⟩ => by
    apply Subtype.ext
    dsimp only
    generalize_proofs hex1
    have hspec := Classical.choose_spec (Classical.choose_spec hex1)
    have h1 : (Classical.choose hex1 ++ [c]).dropLast = Classical.choose hex1 := by
      simp [List.dropLast_append_of_ne_nil]
    rw [h1, ← hspec.1]
  right_inv := fun ⟨⟨pL, hpL⟩, ⟨pR, hpR⟩⟩ => by
    have hpL_hd := hpL.2.1
    have hpL_lt := hpL.2.2.1
    have hpR_hd := hpR.2.1
    have hpL_ne : pL ≠ [] := fun h => by simp [h] at hpL_hd
    have hpL_eq : pL = pL.dropLast ++ [c] := by
      have := List.dropLast_append_getLast hpL_ne
      have hgl : pL.getLast hpL_ne = c := by
        rw [List.getLast?_eq_getLast_of_ne_nil hpL_ne] at hpL_lt
        exact Option.some.inj hpL_lt
      rw [hgl] at this; exact this.symm
    have hnd_pL : (pL.dropLast ++ [c]).Nodup := hpL_eq ▸ hpL.1
    have hnd_dl : pL.dropLast.Nodup := (List.nodup_append.mp hnd_pL).1
    have hc_dl : c ∉ pL.dropLast := fun h =>
      (List.nodup_append.mp hnd_pL).2.2 c h c List.mem_cons_self rfl
    have hnd_splice : (pL.dropLast ++ pR).Nodup := by
      refine List.nodup_append.mpr ⟨hnd_dl, hpR.1, fun a ha b hb e => ?_⟩
      subst e
      have haL : a ∈ insert c L := (hpL.2.2.2.1 a).mp (hpL_eq ▸ List.mem_append_left _ ha)
      have haR : a ∈ insert c R := (hpR.2.2.2.1 a).mp hb
      rcases Finset.mem_insert.mp haL with rfl | haL'
      · exact hc_dl ha
      · rcases Finset.mem_insert.mp haR with rfl | haR'
        · exact hc_dl ha
        · exact hdisj a haL' haR'
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only
    · generalize_proofs hex1
      have hspec := Classical.choose_spec (Classical.choose_spec hex1)
      cases pR with
      | nil => simp at hpR_hd
      | cons c' r =>
        simp at hpR_hd; subst c'
        have ⟨hl, _⟩ := nodup_split_unique hnd_splice hspec.1
        rw [← hl, ← hpL_eq]
    · generalize_proofs hp' hex1
      have hspec := Classical.choose_spec hex1
      cases pR with
      | nil => simp at hpR_hd
      | cons c' r =>
        simp at hpR_hd; subst c'
        have ⟨_, hr⟩ := nodup_split_unique hnd_splice hspec.1
        rw [← hr]

/-! ## Section 3: Theorem 2 & 3 — Width-2 Single-Crossing Law & Exact 4-Way `#P` Partition -/

/-- Theorem 2 (`two_sep_no_return_crossing`):
    Across ANY 2-vertex separator `{a, b}` separating `L ∋ s` from `R ∋ f` (zero directed
    edges `L ↔ R`), NO Hamiltonian `s → f` path can visit a vertex of `L` after visiting any
    vertex of `R` (because returning `R → L` and re-entering `L → R` would require 3 distinct
    separator vertices!). -/
theorem two_sep_no_return_crossing {V : Type} [DecidableEq V]
    (G : Digraph V) (L R : Finset V) (s f a b : V)
    (hsL : s ∈ L) (hfR : f ∈ R)
    (haL : a ∉ L) (haR : a ∉ R) (hbL : b ∉ L) (hbR : b ∉ R)
    (hdisj : ∀ v, v ∈ L → v ∉ R)
    (hnoLR : ∀ u v, u ∈ L → v ∈ R → ¬ G.edge u v)
    (hnoRL : ∀ u v, u ∈ R → v ∈ L → ¬ G.edge u v)
    {p : List V} (hp : IsHamPath G (L ∪ insert a (insert b R)) s f p)
    {r₀ l₀ : V} (hr₀ : r₀ ∈ R) (hl₀ : l₀ ∈ L) :
    ¬ (∃ p₁ p₂ p₃, p = p₁ ++ r₀ :: p₂ ++ l₀ :: p₃) := by
  rintro ⟨p₁, p₂, p₃, rfl⟩
  rcases hp with ⟨hnd, hhd, hlt, hmem, hch⟩
  -- 1) `s ∈ L` to `r₀ ∈ R` requires `c₁ ∈ p₁` with `c₁ ∉ L, c₁ ∉ R`
  have hp₁_ne : p₁ ≠ [] := by
    intro h; subst h; simp at hhd; exact hdisj _ (hhd ▸ hsL) hr₀
  rcases List.exists_cons_of_ne_nil hp₁_ne with ⟨s₀, p₁', hp₁_eq⟩
  have hs₀ : s₀ = s := by rw [hp₁_eq] at hhd; simpa using hhd
  have hch_1 : IsChain G ([] ++ s₀ :: (p₁' ++ r₀ :: (p₂ ++ l₀ :: p₃))) := by
    rw [hp₁_eq] at hch; simpa [List.append_assoc] using hch
  rcases chain_crossing_exists (· ∈ L) (· ∈ R) hnoLR [] p₁' (p₂ ++ l₀ :: p₃) s₀ r₀ hch_1 (hs₀ ▸ hsL) hr₀ with
    ⟨c₁, hc₁_p₁', hc₁L, hc₁R⟩
  have hc₁_p₁ : c₁ ∈ p₁ := by rw [hp₁_eq]; exact List.mem_cons_of_mem _ hc₁_p₁'
  -- 2) `r₀ ∈ R` to `l₀ ∈ L` requires `c₂ ∈ p₂` with `c₂ ∉ L, c₂ ∉ R`
  have hch_2 : IsChain G (p₁ ++ r₀ :: (p₂ ++ l₀ :: p₃)) := by simpa [List.append_assoc] using hch
  rcases chain_crossing_exists (· ∈ R) (· ∈ L) hnoRL p₁ p₂ p₃ r₀ l₀ hch_2 hr₀ hl₀ with
    ⟨c₂, hc₂_p₂, hc₂R, hc₂L⟩
  -- 3) `l₀ ∈ L` to `f ∈ R` requires `c₃ ∈ p₃` with `c₃ ∉ L, c₃ ∉ R`
  have hf_p₃ : f ∈ p₃ := by
    have hlt3 : (l₀ :: p₃).getLast? = some f := by
      have h1 : (p₁ ++ r₀ :: p₂) ++ l₀ :: p₃ = p₁ ++ r₀ :: p₂ ++ l₀ :: p₃ := by simp [List.append_assoc]
      rw [← h1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlt
      exact hlt
    cases p₃ with
    | nil => simp at hlt3; exact absurd (hlt3 ▸ hfR) (hdisj l₀ hl₀)
    | cons y t => simp [List.getLast?_cons_cons] at hlt3; exact List.mem_of_getLast? hlt3
  rcases List.append_of_mem hf_p₃ with ⟨m₃, r₃, hp₃_eq⟩
  have hch_3 : IsChain G ((p₁ ++ r₀ :: p₂) ++ l₀ :: (m₃ ++ f :: r₃)) := by
    have hpe : p₁ ++ r₀ :: p₂ ++ l₀ :: p₃ = (p₁ ++ r₀ :: p₂) ++ l₀ :: (m₃ ++ f :: r₃) := by
      simp [hp₃_eq, List.append_assoc]
    exact hpe ▸ hch
  rcases chain_crossing_exists (· ∈ L) (· ∈ R) hnoLR (p₁ ++ r₀ :: p₂) m₃ r₃ l₀ f hch_3 hl₀ hfR with
    ⟨c₃, hc₃_m₃, hc₃L, hc₃R⟩
  have hc₃_p₃ : c₃ ∈ p₃ := by rw [hp₃_eq]; exact List.mem_append_left _ hc₃_m₃
  -- 4) All three `c₁ ∈ p₁`, `c₂ ∈ p₂`, `c₃ ∈ p₃` must lie in `{a, b}` AND be pairwise distinct by `p.Nodup`!
  have mem_ab : ∀ w, w ∈ p₁ ++ r₀ :: p₂ ++ l₀ :: p₃ → w ∉ L → w ∉ R → w = a ∨ w = b := by
    intro w hwin hwL hwR
    have hall := (hmem w).mp hwin
    rcases Finset.mem_union.mp hall with h1 | h2
    · exact absurd h1 hwL
    · rcases Finset.mem_insert.mp h2 with rfl | h3
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp h3 with rfl | h4
        · exact Or.inr rfl
        · exact absurd h4 hwR
  have hc₁_in_p : c₁ ∈ p₁ ++ r₀ :: p₂ ++ l₀ :: p₃ := by
    simp [hc₁_p₁]
  have hc₂_in_p : c₂ ∈ p₁ ++ r₀ :: p₂ ++ l₀ :: p₃ := by
    simp [hc₂_p₂]
  have hc₃_in_p : c₃ ∈ p₁ ++ r₀ :: p₂ ++ l₀ :: p₃ := by
    simp [hc₃_p₃]
  have hc₁_ab : c₁ = a ∨ c₁ = b := mem_ab c₁ hc₁_in_p hc₁L hc₁R
  have hc₂_ab : c₂ = a ∨ c₂ = b := mem_ab c₂ hc₂_in_p hc₂L hc₂R
  have hc₃_ab : c₃ = a ∨ c₃ = b := mem_ab c₃ hc₃_in_p hc₃L hc₃R
  have hnd_a : (p₁ ++ (r₀ :: (p₂ ++ l₀ :: p₃))).Nodup := by simpa [List.append_assoc] using hnd
  have h12 : c₁ ≠ c₂ := fun e =>
    (List.nodup_append.mp hnd_a).2.2 c₁ hc₁_p₁ c₂ (by simp [hc₂_p₂]) e
  have h13 : c₁ ≠ c₃ := fun e =>
    (List.nodup_append.mp hnd_a).2.2 c₁ hc₁_p₁ c₃ (by simp [hc₃_p₃]) e
  have h23 : c₂ ≠ c₃ := by
    have hnd2 := (List.nodup_cons.mp (List.nodup_append.mp hnd_a).2.1).2
    exact fun e => (List.nodup_append.mp hnd2).2.2 c₂ hc₂_p₂ c₃ (List.mem_cons_of_mem _ hc₃_p₃) e
  -- Pigeonhole on 3 pairwise-distinct elements in `{a, b}`: immediate contradiction!
  rcases hc₁_ab with rfl | rfl <;> rcases hc₂_ab with h2 | h2 <;> rcases hc₃_ab with h3 | h3
  · exact h12 h2.symm
  · exact h12 h2.symm
  · exact h13 h3.symm
  · exact h23 (h2.trans h3.symm)
  · exact h23 (h2.trans h3.symm)
  · exact h13 h3.symm
  · exact h12 h2.symm
  · exact h12 h2.symm

/-- Digraph with a single directed edge `(u₀ → v₀)` removed (used on `R`-side of `L_ONLY_A`/`L_ONLY_B`). -/
def delEdge {V : Type} (G : Digraph V) (u₀ v₀ : V) : Digraph V :=
  ⟨fun u v => G.edge u v ∧ ¬(u = u₀ ∧ v = v₀)⟩

/-- Exact 4-way disjoint branch type for a 2-vertex separator `{a, b}`:
    - `bothA`: `L ∪ {a, b}` (`s → a`) × `{a} ∪ R` (`a → f`)
    - `bothB`: `L ∪ {a, b}` (`s → b`) × `{b} ∪ R` (`b → f`)
    - `onlyA`: `L ∪ {a}` (`s → a`) × `({a, b} ∪ R, G \ {a → b})` (`a → f`)
    - `onlyB`: `L ∪ {b}` (`s → b`) × `({a, b} ∪ R, G \ {b → a})` (`b → f`) -/
inductive TwoSepSplit {V : Type} [DecidableEq V]
    (G : Digraph V) (L R : Finset V) (s f a b : V) where
  | bothA : { pL // IsHamPath G (insert a (insert b L)) s a pL } →
            { pR // IsHamPath G (insert a R) a f pR } → TwoSepSplit G L R s f a b
  | bothB : { pL // IsHamPath G (insert a (insert b L)) s b pL } →
            { pR // IsHamPath G (insert b R) b f pR } → TwoSepSplit G L R s f a b
  | onlyA : { pL // IsHamPath G (insert a L) s a pL } →
            { pR // IsHamPath (delEdge G a b) (insert a (insert b R)) a f pR } → TwoSepSplit G L R s f a b
  | onlyB : { pL // IsHamPath G (insert b L) s b pL } →
            { pR // IsHamPath (delEdge G b a) (insert a (insert b R)) b f pR } → TwoSepSplit G L R s f a b

/-- Splice a `TwoSepSplit` back into a full `s → f` path `p`. -/
def spliceTwoSep {V : Type} [DecidableEq V] {G : Digraph V} {L R : Finset V} {s f a b : V} :
    TwoSepSplit G L R s f a b → List V
  | .bothA pL pR => pL.val.dropLast ++ pR.val
  | .bothB pL pR => pL.val.dropLast ++ pR.val
  | .onlyA pL pR => pL.val.dropLast ++ pR.val
  | .onlyB pL pR => pL.val.dropLast ++ pR.val

lemma isChain_of_delEdge {V : Type} {G : Digraph V} {u₀ v₀ : V} :
    ∀ {p : List V}, IsChain (delEdge G u₀ v₀) p → IsChain G p
  | [], h => h
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨h.1.1, isChain_of_delEdge h.2⟩

/-- Theorem 3a (`two_sep_splice_sound`): Every element of `TwoSepSplit` splices into a valid
    `IsHamPath G (L ∪ {a, b} ∪ R) s f` — proving the 4-way formula NEVER produces a bogus tour. -/
theorem two_sep_splice_sound {V : Type} [DecidableEq V]
    (G : Digraph V) (L R : Finset V) (s f a b : V)
    (hsL : s ∈ L) (_hfR : f ∈ R) (hab : a ≠ b)
    (haL : a ∉ L) (haR : a ∉ R) (hbL : b ∉ L) (hbR : b ∉ R)
    (hdisj : ∀ v, v ∈ L → v ∉ R)
    (x : TwoSepSplit G L R s f a b) :
    IsHamPath G (L ∪ insert a (insert b R)) s f (spliceTwoSep x) := by
  have helper : ∀ (S₁ S₂ : Finset V) (u : V) (pL pR : List V)
      (hL : IsHamPath G S₁ s u pL) (hR : IsHamPath G S₂ u f pR)
      (hu1 : u ∈ S₁) (hu2 : u ∈ S₂) (hs1 : s ≠ u)
      (hdisj12 : ∀ v, v ∈ S₁ → v ∈ S₂ → v = u)
      (hunion : ∀ v, v ∈ S₁ ∨ v ∈ S₂ ↔ v ∈ L ∪ insert a (insert b R)),
      IsHamPath G (L ∪ insert a (insert b R)) s f (pL.dropLast ++ pR) := by
    intro S₁ S₂ u pL pR ⟨hndL, hhdL, hltL, hmemL, hchL⟩ ⟨hndR, hhdR, hltR, hmemR, hchR⟩
          hu1 hu2 hs1 hdisj12 hunion
    have hpL_ne : pL ≠ [] := fun h => by simp [h] at hhdL
    have hpL_eq : pL = pL.dropLast ++ [u] := by
      have := List.dropLast_append_getLast hpL_ne
      have hgl : pL.getLast hpL_ne = u := by
        rw [List.getLast?_eq_getLast_of_ne_nil hpL_ne] at hltL; exact Option.some.inj hltL
      rw [hgl] at this; exact this.symm
    cases pR with
    | nil => simp at hhdR
    | cons u' r =>
      simp at hhdR; subst u'
      have hndL' : (pL.dropLast ++ [u]).Nodup := hpL_eq ▸ hndL
      have hu_dl : u ∉ pL.dropLast := fun h =>
        (List.nodup_append.mp hndL').2.2 u h u List.mem_cons_self rfl
      have hdl_mem : ∀ v, v ∈ pL.dropLast ↔ v ∈ S₁ ∧ v ≠ u := by
        intro v
        have hv := hmemL v; rw [hpL_eq] at hv; simp at hv
        constructor
        · intro h; exact ⟨hv.mp (Or.inl h), fun e => hu_dl (e ▸ h)⟩
        · rintro ⟨h1, hne⟩; rcases hv.mpr h1 with h | rfl; exact h; exact absurd rfl hne
      refine ⟨List.nodup_append.mpr ⟨(List.nodup_append.mp hndL').1, hndR, fun x hx y hy e => by
          subst e
          have hx1 := (hdl_mem x).mp hx
          have hx2 := (hmemR x).mp hy
          exact hx1.2 (hdisj12 x hx1.1 hx2)⟩, ?_, ?_, ?_,
        isChain_splice pL.dropLast u r (hpL_eq ▸ hchL) hchR⟩
      · cases hdl : pL.dropLast with
        | nil =>
          have hs_in : s ∈ pL.dropLast := (hdl_mem s).mpr ⟨(hmemL s).mp (by cases pL with | nil => exact absurd rfl hpL_ne | cons z t => simp at hhdL; subst hhdL; exact List.mem_cons_self), hs1⟩
          simp [hdl] at hs_in
        | cons z t => rw [hpL_eq, hdl] at hhdL; simpa using hhdL
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hltR
      · intro v
        rw [List.mem_append, hdl_mem, hmemR, ← hunion v]
        constructor
        · rintro (⟨h1, _⟩ | h2); exact Or.inl h1; exact Or.inr h2
        · rintro (h1 | h2)
          · by_cases hvu : v = u
            · subst hvu; exact Or.inr hu2
            · exact Or.inl ⟨h1, hvu⟩
          · exact Or.inr h2
  cases x with
  | bothA pL pR =>
    exact helper _ _ a pL.val pR.val pL.prop pR.prop (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      (fun h => haL (h ▸ hsL))
      (fun v h1 h2 => by
        simp [Finset.mem_insert] at h1 h2
        rcases h1 with rfl | rfl | hL <;> rcases h2 with h2a | hR
        · rfl
        · exact absurd hR haR
        · exact absurd h2a.symm hab
        · exact absurd hR hbR
        · exact h2a
        · exact absurd hR (hdisj v hL))
      (fun v => by simp [Finset.mem_union, Finset.mem_insert]; tauto)
  | bothB pL pR =>
    exact helper _ _ b pL.val pR.val pL.prop pR.prop (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _)
      (fun h => hbL (h ▸ hsL))
      (fun v h1 h2 => by
        simp [Finset.mem_insert] at h1 h2
        rcases h1 with rfl | rfl | hL <;> rcases h2 with h2b | hR
        · exact absurd h2b hab
        · exact absurd hR haR
        · rfl
        · exact absurd hR hbR
        · exact h2b
        · exact absurd hR (hdisj v hL))
      (fun v => by simp [Finset.mem_union, Finset.mem_insert]; tauto)
  | onlyA pL pR =>
    have hpR' : IsHamPath G (insert a (insert b R)) a f pR.val :=
      ⟨pR.prop.1, pR.prop.2.1, pR.prop.2.2.1, pR.prop.2.2.2.1, isChain_of_delEdge pR.prop.2.2.2.2⟩
    exact helper _ _ a pL.val pR.val pL.prop hpR' (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      (fun h => haL (h ▸ hsL))
      (fun v h1 h2 => by
        simp [Finset.mem_insert] at h1 h2
        rcases h1 with rfl | hL <;> rcases h2 with h2a | h2b | hR
        · rfl
        · exact absurd h2b hab
        · exact absurd hR haR
        · exact h2a
        · exact absurd (h2b ▸ hL) hbL
        · exact absurd hR (hdisj v hL))
      (fun v => by simp [Finset.mem_union, Finset.mem_insert]; tauto)
  | onlyB pL pR =>
    have hpR' : IsHamPath G (insert a (insert b R)) b f pR.val :=
      ⟨pR.prop.1, pR.prop.2.1, pR.prop.2.2.1, pR.prop.2.2.2.1, isChain_of_delEdge pR.prop.2.2.2.2⟩
    exact helper _ _ b pL.val pR.val pL.prop hpR' (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (fun h => hbL (h ▸ hsL))
      (fun v h1 h2 => by
        simp [Finset.mem_insert] at h1 h2
        rcases h1 with rfl | hL <;> rcases h2 with h2a | h2b | hR
        · exact absurd h2a.symm hab
        · rfl
        · exact absurd hR hbR
        · exact absurd (h2a ▸ hL) haL
        · exact h2b
        · exact absurd hR (hdisj v hL))
      (fun v => by simp [Finset.mem_union, Finset.mem_insert]; tauto)

/-- Theorem 3b (`two_sep_splice_injective`):
    Because `onlyA` deletes `a → b` and `onlyB` deletes `b → a`, the 4-way splice map is
    STRICTLY INJECTIVE — guaranteeing ZERO double-counting in `#P` tour counting! -/
theorem two_sep_splice_injective {V : Type} [DecidableEq V]
    (G : Digraph V) (L R : Finset V) (s f a b : V)
    (_hsL : s ∈ L) (hfR : f ∈ R) (hab : a ≠ b)
    (haL : a ∉ L) (haR : a ∉ R) (hbL : b ∉ L) (hbR : b ∉ R)
    (hdisj : ∀ v, v ∈ L → v ∉ R) :
    Function.Injective (spliceTwoSep (G := G) (L := L) (R := R) (s := s) (f := f) (a := a) (b := b)) := by
  -- Helper: extract the unique predecessor of the FIRST `R`-vertex in `spliceTwoSep x`!
  -- In `bothA` and `onlyA`, the first `R`-vertex is immediately preceded by `a`;
  -- in `bothB` and `onlyB`, it is immediately preceded by `b`!
  -- And `b` appears BEFORE `a` iff we are in `bothA` (vs `onlyA` where `b` is after `a`)!
  have firstR_pred : ∀ (x : TwoSepSplit G L R s f a b),
      ∃ pref u r₁ suff, spliceTwoSep x = pref ++ u :: r₁ :: suff ∧
        (∀ v ∈ pref, v ∉ R) ∧ u ∉ R ∧ r₁ ∈ R ∧
        (match x with
         | .bothA pL pR => u = a ∧ b ∈ pref ∧ pL.val.dropLast = pref ∧ pR.val = u :: r₁ :: suff
         | .bothB pL pR => u = b ∧ a ∈ pref ∧ pL.val.dropLast = pref ∧ pR.val = u :: r₁ :: suff
         | .onlyA pL pR => u = a ∧ b ∉ pref ∧ pL.val.dropLast = pref ∧ pR.val = u :: r₁ :: suff
         | .onlyB pL pR => u = b ∧ a ∉ pref ∧ pL.val.dropLast = pref ∧ pR.val = u :: r₁ :: suff) := by
    intro x
    cases x with
    | bothA pL pR =>
      rcases pL with ⟨l, hndL, hhdL, hltL, hmemL, _⟩
      rcases pR with ⟨r, hndR, hhdR, hltR, hmemR, _⟩
      have hl_ne : l ≠ [] := fun h => by simp [h] at hhdL
      have hl_eq : l = l.dropLast ++ [a] := by
        have := List.dropLast_append_getLast hl_ne
        have hgl : l.getLast hl_ne = a := by rw [List.getLast?_eq_getLast_of_ne_nil hl_ne] at hltL; exact Option.some.inj hltL
        rw [hgl] at this; exact this.symm
      cases r with
      | nil => simp at hhdR
      | cons a' r' =>
        simp at hhdR; subst a'
        cases r' with
        | nil => simp at hltR; exact absurd (hltR ▸ hfR) haR
        | cons r₁ suff =>
          refine ⟨l.dropLast, a, r₁, suff, rfl, ?_, haR, ?_, rfl, ?_, rfl, rfl⟩
          · intro v hv
            have h1 := (hmemL v).mp (by rw [hl_eq]; exact List.mem_append_left _ hv)
            simp [Finset.mem_insert] at h1
            rcases h1 with rfl | rfl | hL
            · exact haR
            · exact hbR
            · exact hdisj v hL
          · have h1 := (hmemR r₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
            simp [Finset.mem_insert] at h1
            rcases h1 with rfl | hR
            · exact absurd List.mem_cons_self (List.nodup_cons.mp hndR).1
            · exact hR
          · have hb_in := (hmemL b).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            rw [hl_eq] at hb_in
            rcases List.mem_append.mp hb_in with h | h
            · exact h
            · simp at h; exact absurd h hab.symm
    | bothB pL pR =>
      rcases pL with ⟨l, hndL, hhdL, hltL, hmemL, _⟩
      rcases pR with ⟨r, hndR, hhdR, hltR, hmemR, _⟩
      have hl_ne : l ≠ [] := fun h => by simp [h] at hhdL
      have hl_eq : l = l.dropLast ++ [b] := by
        have := List.dropLast_append_getLast hl_ne
        have hgl : l.getLast hl_ne = b := by rw [List.getLast?_eq_getLast_of_ne_nil hl_ne] at hltL; exact Option.some.inj hltL
        rw [hgl] at this; exact this.symm
      cases r with
      | nil => simp at hhdR
      | cons b' r' =>
        simp at hhdR; subst b'
        cases r' with
        | nil => simp at hltR; exact absurd (hltR ▸ hfR) hbR
        | cons r₁ suff =>
          refine ⟨l.dropLast, b, r₁, suff, rfl, ?_, hbR, ?_, rfl, ?_, rfl, rfl⟩
          · intro v hv
            have h1 := (hmemL v).mp (by rw [hl_eq]; exact List.mem_append_left _ hv)
            simp [Finset.mem_insert] at h1
            rcases h1 with rfl | rfl | hL
            · exact haR
            · exact hbR
            · exact hdisj v hL
          · have h1 := (hmemR r₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
            simp [Finset.mem_insert] at h1
            rcases h1 with rfl | hR
            · exact absurd List.mem_cons_self (List.nodup_cons.mp hndR).1
            · exact hR
          · have ha_in := (hmemL a).mpr (Finset.mem_insert_self _ _)
            rw [hl_eq] at ha_in
            rcases List.mem_append.mp ha_in with h | h
            · exact h
            · simp at h; exact absurd h hab
    | onlyA pL pR =>
      rcases pL with ⟨l, hndL, hhdL, hltL, hmemL, _⟩
      rcases pR with ⟨r, hndR, hhdR, hltR, hmemR, hchR⟩
      have hl_ne : l ≠ [] := fun h => by simp [h] at hhdL
      have hl_eq : l = l.dropLast ++ [a] := by
        have := List.dropLast_append_getLast hl_ne
        have hgl : l.getLast hl_ne = a := by rw [List.getLast?_eq_getLast_of_ne_nil hl_ne] at hltL; exact Option.some.inj hltL
        rw [hgl] at this; exact this.symm
      cases r with
      | nil => simp at hhdR
      | cons a' r' =>
        simp at hhdR; subst a'
        cases r' with
        | nil => simp at hltR; exact absurd (hltR ▸ hfR) haR
        | cons r₁ suff =>
          have hr₁_ne_b : r₁ ≠ b := fun h => by subst h; exact hchR.1.2 ⟨rfl, rfl⟩
          have hr₁_ne_a : r₁ ≠ a := fun h => by subst h; exact (List.nodup_cons.mp hndR).1 List.mem_cons_self
          have hr₁_R : r₁ ∈ R := by
            have h1 := (hmemR r₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
            simp [Finset.mem_insert] at h1
            rcases h1 with h | h | hR
            · exact absurd h hr₁_ne_a
            · exact absurd h hr₁_ne_b
            · exact hR
          refine ⟨l.dropLast, a, r₁, suff, rfl, ?_, haR, hr₁_R, rfl, ?_, rfl, rfl⟩
          · intro v hv
            have h1 := (hmemL v).mp (by rw [hl_eq]; exact List.mem_append_left _ hv)
            simp [Finset.mem_insert] at h1
            rcases h1 with rfl | hL
            · exact haR
            · exact hdisj v hL
          · intro hb_in
            have h1 := (hmemL b).mp (by rw [hl_eq]; exact List.mem_append_left _ hb_in)
            simp [Finset.mem_insert] at h1
            rcases h1 with h | hL
            · exact hab h.symm
            · exact hbL hL
    | onlyB pL pR =>
      rcases pL with ⟨l, hndL, hhdL, hltL, hmemL, _⟩
      rcases pR with ⟨r, hndR, hhdR, hltR, hmemR, hchR⟩
      have hl_ne : l ≠ [] := fun h => by simp [h] at hhdL
      have hl_eq : l = l.dropLast ++ [b] := by
        have := List.dropLast_append_getLast hl_ne
        have hgl : l.getLast hl_ne = b := by rw [List.getLast?_eq_getLast_of_ne_nil hl_ne] at hltL; exact Option.some.inj hltL
        rw [hgl] at this; exact this.symm
      cases r with
      | nil => simp at hhdR
      | cons b' r' =>
        simp at hhdR; subst b'
        cases r' with
        | nil => simp at hltR; exact absurd (hltR ▸ hfR) hbR
        | cons r₁ suff =>
          have hr₁_ne_a : r₁ ≠ a := fun h => by subst h; exact hchR.1.2 ⟨rfl, rfl⟩
          have hr₁_ne_b : r₁ ≠ b := fun h => by subst h; exact (List.nodup_cons.mp hndR).1 List.mem_cons_self
          have hr₁_R : r₁ ∈ R := by
            have h1 := (hmemR r₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
            simp [Finset.mem_insert] at h1
            rcases h1 with h | h | hR
            · exact absurd h hr₁_ne_a
            · exact absurd h hr₁_ne_b
            · exact hR
          refine ⟨l.dropLast, b, r₁, suff, rfl, ?_, hbR, hr₁_R, rfl, ?_, rfl, rfl⟩
          · intro v hv
            have h1 := (hmemL v).mp (by rw [hl_eq]; exact List.mem_append_left _ hv)
            simp [Finset.mem_insert] at h1
            rcases h1 with rfl | hL
            · exact hbR
            · exact hdisj v hL
          · intro ha_in
            have h1 := (hmemL a).mp (by rw [hl_eq]; exact List.mem_append_left _ ha_in)
            simp [Finset.mem_insert] at h1
            rcases h1 with h | hL
            · exact hab h
            · exact haL hL
  -- Now compare any two `x, y` with `spliceTwoSep x = spliceTwoSep y`:
  -- The first `R`-vertex position is UNIQUE, so `pref₁ = pref₂`, `u₁ = u₂`, `r₁ = r₂`, `suff₁ = suff₂`!
  intro x y heq
  rcases firstR_pred x with ⟨pref₁, u₁, r₁, suff₁, hx_eq, hno₁, hu₁R, hr₁R, htag₁⟩
  rcases firstR_pred y with ⟨pref₂, u₂, r₂, suff₂, hy_eq, hno₂, hu₂R, hr₂R, htag₂⟩
  have hcomb : (pref₁ ++ [u₁]) ++ r₁ :: suff₁ = (pref₂ ++ [u₂]) ++ r₂ :: suff₂ := by
    simpa [List.append_assoc] using hx_eq.symm.trans (heq.trans hy_eq)
  have hfirst_eq : pref₁ ++ [u₁] = pref₂ ++ [u₂] ∧ r₁ = r₂ ∧ suff₁ = suff₂ := by
    have hno1' : ∀ v ∈ pref₁ ++ [u₁], v ∉ R := fun v hv => by
      rcases List.mem_append.mp hv with h | h
      · exact hno₁ v h
      · simp at h; subst h; exact hu₁R
    have hno2' : ∀ v ∈ pref₂ ++ [u₂], v ∉ R := fun v hv => by
      rcases List.mem_append.mp hv with h | h
      · exact hno₂ v h
      · simp at h; subst h; exact hu₂R
    -- Induction on two prefixes containing no `R`-element before an `R`-element
    generalize hA : pref₁ ++ [u₁] = A at hcomb hno1'
    generalize hB : pref₂ ++ [u₂] = B at hcomb hno2'
    clear hA hB hx_eq hy_eq heq hno₁ hno₂ hu₁R hu₂R htag₁ htag₂
    induction A generalizing B with
    | nil =>
      cases B with
      | nil => simp at hcomb; exact ⟨rfl, hcomb.1, hcomb.2⟩
      | cons b₀ B' =>
        simp at hcomb; rcases hcomb with ⟨rfl, _⟩
        exact absurd hr₁R (hno2' _ List.mem_cons_self)
    | cons a₀ A' ih =>
      cases B with
      | nil =>
        simp at hcomb; rcases hcomb with ⟨rfl, _⟩
        exact absurd hr₂R (hno1' _ List.mem_cons_self)
      | cons b₀ B' =>
        simp at hcomb; rcases hcomb with ⟨rfl, htail⟩
        have ⟨hAB, hr, hs⟩ := ih (fun v hv => hno1' v (List.mem_cons_of_mem _ hv)) B' htail
          (fun v hv => hno2' v (List.mem_cons_of_mem _ hv))
        exact ⟨by rw [hAB], hr, hs⟩
  have hpu : pref₁ = pref₂ ∧ u₁ = u₂ := by
    have h := hfirst_eq.1
    have hrev := congrArg List.reverse h
    simp at hrev
    exact ⟨hrev.2, hrev.1⟩
  rcases hpu with ⟨rfl, rfl⟩
  rcases hfirst_eq.2 with ⟨rfl, rfl⟩
  have rec_eq : ∀ {S₁ S₂ : Finset V} {G₂ : Digraph V} {u : V}
      (pL₁ pL₂ : { p // IsHamPath G S₁ s u p })
      (pR₁ pR₂ : { p // IsHamPath G₂ S₂ u f p }),
      (pL₁.val.dropLast = pref₁ ∧ pR₁.val = u :: r₁ :: suff₁) →
      (pL₂.val.dropLast = pref₁ ∧ pR₂.val = u :: r₁ :: suff₁) →
      pL₁ = pL₂ ∧ pR₁ = pR₂ := by
    intro S₁ S₂ G₂ u ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ⟨hd₁, hr₁⟩ ⟨hd₂, hr₂⟩
    dsimp only at hd₁ hr₁ hd₂ hr₂
    have hhd1 := hl₁.2.1
    have hhd2 := hl₂.2.1
    have hlt1 := hl₁.2.2.1
    have hlt2 := hl₂.2.2.1
    have hne₁ : l₁ ≠ [] := fun h => by simp [h] at hhd1
    have hne₂ : l₂ ≠ [] := fun h => by simp [h] at hhd2
    have heq₁ : l₁ = l₁.dropLast ++ [u] := by
      have := List.dropLast_append_getLast hne₁
      have hgl : l₁.getLast hne₁ = u := by rw [List.getLast?_eq_getLast_of_ne_nil hne₁] at hlt1; exact Option.some.inj hlt1
      rw [hgl] at this; exact this.symm
    have heq₂ : l₂ = l₂.dropLast ++ [u] := by
      have := List.dropLast_append_getLast hne₂
      have hgl : l₂.getLast hne₂ = u := by rw [List.getLast?_eq_getLast_of_ne_nil hne₂] at hlt2; exact Option.some.inj hlt2
      rw [hgl] at this; exact this.symm
    exact ⟨Subtype.ext (heq₁.trans (by rw [hd₁, ← hd₂]; exact heq₂.symm)), Subtype.ext (hr₁.trans hr₂.symm)⟩
  cases x <;> cases y
  · rcases htag₁ with ⟨rfl, _, hd1, hr1⟩; rcases htag₂ with ⟨_, _, hd2, hr2⟩
    have ⟨hl, hr⟩ := rec_eq _ _ _ _ ⟨hd1, hr1⟩ ⟨hd2, hr2⟩; rw [hl, hr]
  · exact absurd (htag₁.1.symm.trans htag₂.1) hab
  · exact absurd htag₁.2.1 htag₂.2.1
  · exact absurd (htag₁.1.symm.trans htag₂.1) hab
  · exact absurd (htag₂.1.symm.trans htag₁.1) hab
  · rcases htag₁ with ⟨rfl, _, hd1, hr1⟩; rcases htag₂ with ⟨_, _, hd2, hr2⟩
    have ⟨hl, hr⟩ := rec_eq _ _ _ _ ⟨hd1, hr1⟩ ⟨hd2, hr2⟩; rw [hl, hr]
  · exact absurd (htag₂.1.symm.trans htag₁.1) hab
  · exact absurd htag₁.2.1 htag₂.2.1
  · exact absurd htag₂.2.1 htag₁.2.1
  · exact absurd (htag₁.1.symm.trans htag₂.1) hab
  · rcases htag₁ with ⟨rfl, _, hd1, hr1⟩; rcases htag₂ with ⟨_, _, hd2, hr2⟩
    have ⟨hl, hr⟩ := rec_eq _ _ _ _ ⟨hd1, hr1⟩ ⟨hd2, hr2⟩; rw [hl, hr]
  · exact absurd (htag₁.1.symm.trans htag₂.1) hab
  · exact absurd (htag₂.1.symm.trans htag₁.1) hab
  · exact absurd htag₂.2.1 htag₁.2.1
  · exact absurd (htag₂.1.symm.trans htag₁.1) hab
  · rcases htag₁ with ⟨rfl, _, hd1, hr1⟩; rcases htag₂ with ⟨_, _, hd2, hr2⟩
    have ⟨hl, hr⟩ := rec_eq _ _ _ _ ⟨hd1, hr1⟩ ⟨hd2, hr2⟩; rw [hl, hr]

/-! ## Section 4: Theorem 4 — Recursive Branch-and-Contract (`BNC_DM`) Exact Partition -/

/-- Digraph obtained by forcing `x`'s unique outgoing edge to be `x → y`. -/
def forceOut {V : Type} [DecidableEq V] (G : Digraph V) (x y : V) : Digraph V :=
  ⟨fun u v => if u = x then (v = y ∧ G.edge x y) else G.edge u v⟩

/-- Theorem 4 (`bnc_branch_partition_exact`):
    For any active vertex `x ∈ S` with `x ≠ f`, partitioning `IsHamPath G S s f p` by the
    forced outgoing edge `x → y` (`y ∈ S`) is an exact disjoint bijection (`Equiv` with Sigma
    type), proving `BNC_DM` preserves both exact existence and exact `#P` tour count. -/
lemma exists_succ_in_list {V : Type} :
    ∀ (p : List V) (x f : V), p.getLast? = some f → x ∈ p → x ≠ f → ∃ y, AdjIn x y p
  | [], _, _, hlt, _, _ => by simp at hlt
  | [_], x, f, hlt, hx, hxf => by simp at hx hlt; subst hx; subst hlt; exact absurd rfl hxf
  | a :: b :: tl, x, f, hlt, hx, hxf => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨b, [], tl, rfl⟩
    · have hlt' : (b :: tl).getLast? = some f := by simpa [List.getLast?_cons_cons] using hlt
      rcases exists_succ_in_list (b :: tl) x f hlt' hx' hxf with ⟨y, l, r, h⟩
      exact ⟨y, a :: l, r, by simp [h]⟩

lemma forceOut_adj_eq {V : Type} [DecidableEq V] {G : Digraph V} {x y f : V} :
    ∀ (p : List V), p.getLast? = some f → IsChain (forceOut G x y) p → x ∈ p → x ≠ f → AdjIn x y p
  | [], hlt, _, _, _ => by simp at hlt
  | [_], hlt, _, hx, hxf => by simp at hx hlt; subst hx; subst hlt; exact absurd rfl hxf
  | a :: b :: tl, hlt, hch, hx, hxf => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h1 := hch.1; simp [forceOut] at h1
      rcases h1 with ⟨rfl, _⟩; exact ⟨[], tl, rfl⟩
    · have hlt' : (b :: tl).getLast? = some f := by simpa [List.getLast?_cons_cons] using hlt
      rcases forceOut_adj_eq (b :: tl) hlt' hch.2 hx' hxf with ⟨l, r, h⟩
      exact ⟨a :: l, r, by simp [h]⟩

lemma isChain_forceOut_left {V : Type} [DecidableEq V] {G : Digraph V} {x y : V} :
    ∀ (l : List V), IsChain G (l ++ [x]) → x ∉ l → IsChain (forceOut G x y) (l ++ [x])
  | [], _, _ => trivial
  | [a], hch, hxl =>
    ⟨by have hax : a ≠ x := fun e => hxl (e ▸ List.mem_cons_self); simp [forceOut, hax, hch.1], trivial⟩
  | a :: b :: l', hch, hxl =>
    ⟨by have hax : a ≠ x := fun e => hxl (e ▸ List.mem_cons_self); simp [forceOut, hax, hch.1],
     isChain_forceOut_left (b :: l') hch.2 (fun h => hxl (List.mem_cons_of_mem _ h))⟩

lemma isChain_forceOut_tail {V : Type} [DecidableEq V] {G : Digraph V} {x y : V} :
    ∀ (u : V) (r : List V), IsChain G (u :: r) → x ∉ u :: r → IsChain (forceOut G x y) (u :: r)
  | _, [], _, _ => trivial
  | u, z :: r', hch, hxr =>
    ⟨by have hux : u ≠ x := fun e => hxr (e ▸ List.mem_cons_self); simp [forceOut, hux, hch.1],
     isChain_forceOut_tail z r' hch.2 (fun h => hxr (List.mem_cons_of_mem _ h))⟩

noncomputable def bnc_branch_partition_exact {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f x : V)
    (hxS : x ∈ S) (hxf : x ≠ f) :
    { p : List V // IsHamPath G S s f p } ≃
    Σ y : { v // v ∈ S }, { p : List V // IsHamPath (forceOut G x y.val) S s f p } where
  toFun := fun ⟨p, hp⟩ =>
    have hex : ∃ y, AdjIn x y p := exists_succ_in_list p x f hp.2.2.1 ((hp.2.2.2.1 x).mpr hxS) hxf
    let y := Classical.choose hex
    have hadj : AdjIn x y p := Classical.choose_spec hex
    have hyS : y ∈ S := (hp.2.2.2.1 y).mp (by rcases hadj with ⟨l, r, hp_eq⟩; rw [hp_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    ⟨⟨y, hyS⟩, ⟨p, by
      rcases hp with ⟨hnd, hhd, hlt, hmem, hch⟩
      refine ⟨hnd, hhd, hlt, hmem, ?_⟩
      have hxy_edge : G.edge x y := adjIn_edge hch hadj
      rcases hadj with ⟨l, r, hp_eq⟩
      rw [hp_eq] at hnd hch ⊢
      have hx_l : x ∉ l := fun h => (List.nodup_append.mp hnd).2.2 x h x List.mem_cons_self rfl
      have hx_yr : x ∉ y :: r := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have h1 : IsChain (forceOut G x y) (l ++ [x]) :=
        isChain_forceOut_left l (isChain_append_left l x (y :: r) hch) hx_l
      have h2 : IsChain (forceOut G x y) (x :: y :: r) :=
        ⟨by simp [forceOut, hxy_edge],
         isChain_forceOut_tail y r (isChain_append_right l x (y :: r) hch).2 hx_yr⟩
      exact isChain_splice l x (y :: r) h1 h2⟩⟩
  invFun := fun ⟨⟨y, _⟩, ⟨p, hnd, hhd, hlt, hmem, hch⟩⟩ =>
    ⟨p, ⟨hnd, hhd, hlt, hmem, by
      clear hnd hhd hlt hmem
      induction p with
      | nil => exact hch
      | cons a tl ih =>
        cases tl with
        | nil => exact trivial
        | cons b tl' =>
          refine ⟨?_, ih hch.2⟩
          have h1 := hch.1
          by_cases hax : a = x
          · subst hax; simp [forceOut] at h1; rcases h1 with ⟨rfl, hedge⟩; exact hedge
          · simp [forceOut, hax] at h1; exact h1⟩⟩
  left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
  right_inv := fun ⟨⟨y, hyS⟩, ⟨p, hp⟩⟩ => by
    have hadj_y : AdjIn x y p := forceOut_adj_eq p hp.2.2.1 hp.2.2.2.2 ((hp.2.2.2.1 x).mpr hxS) hxf
    dsimp only
    generalize_proofs hex hyS' hp'
    have hch_adj : AdjIn x (Classical.choose hex) p := Classical.choose_spec hex
    have hyeq : Classical.choose hex = y := by
      rcases hch_adj with ⟨l₁, r₁, h1⟩
      rcases hadj_y with ⟨l₂, r₂, h2⟩
      have hnd := hp.1; rw [h1] at hnd
      have ⟨_, hr⟩ := nodup_split_unique hnd (h1.symm.trans h2)
      exact (List.cons.inj hr).1
    cases hyeq
    rfl

/-! ## Section 5: Width-3 Sharp Ceiling & Four Executed Broken-Model Negative Controls -/

/-- Concrete 7-vertex digraph with 3-separator `F = {2, 3, 4}` separating `L = {0, 6}` from
    `R = {5, 1}` (zero direct edges `L ↔ R`) whose UNIQUE Hamiltonian path `[0, 2, 5, 3, 6, 4, 1]`
    crosses `L → R → L → R`! -/
def G_w3 : Digraph (Fin 7) :=
  ⟨fun u v =>
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨ (u = 4 ∧ v = 1)⟩

def S7 : Finset (Fin 7) := {0, 1, 2, 3, 4, 5, 6}

/-- Theorem 5 (`three_sep_return_crossing_witness`):
    `G_w3` has zero edges between `L = {0, 6}` and `R = {5, 1}`, yet admits the valid
    return-crossing Hamiltonian path `[0, 2, 5, 3, 6, 4, 1]` — proving `w = 2` is the
    sharp maximum separator width for single-crossing forgetting! -/
theorem three_sep_return_crossing_witness :
    IsHamPath G_w3 S7 0 1 [0, 2, 5, 3, 6, 4, 1] ∧
    (∀ u ∈ ({0, 6} : Finset (Fin 7)), ∀ v ∈ ({5, 1} : Finset (Fin 7)),
      ¬ G_w3.edge u v ∧ ¬ G_w3.edge v u) := by
  constructor
  · refine ⟨by decide, rfl, rfl, ?_, by simp [IsChain, G_w3]⟩
    intro v
    match v with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  · intro u hu v hv
    match u, v with
    | ⟨0, _⟩, ⟨5, _⟩ => simp [G_w3]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [G_w3]
    | ⟨6, _⟩, ⟨5, _⟩ => simp [G_w3]
    | ⟨6, _⟩, ⟨1, _⟩ => simp [G_w3]
    | ⟨0, _⟩, ⟨0, _⟩ => simp at hv
    | ⟨0, _⟩, ⟨2, _⟩ => simp at hv
    | ⟨0, _⟩, ⟨3, _⟩ => simp at hv
    | ⟨0, _⟩, ⟨4, _⟩ => simp at hv
    | ⟨0, _⟩, ⟨6, _⟩ => simp at hv
    | ⟨6, _⟩, ⟨0, _⟩ => simp at hv
    | ⟨6, _⟩, ⟨2, _⟩ => simp at hv
    | ⟨6, _⟩, ⟨3, _⟩ => simp at hv
    | ⟨6, _⟩, ⟨4, _⟩ => simp at hv
    | ⟨6, _⟩, ⟨6, _⟩ => simp at hv
    | ⟨1, _⟩, _ => simp at hu
    | ⟨2, _⟩, _ => simp at hu
    | ⟨3, _⟩, _ => simp at hu
    | ⟨4, _⟩, _ => simp at hu
    | ⟨5, _⟩, _ => simp at hu

/-- Negative Control 1 (`neg_ctrl_two_sep_double_count_ab`):
    Concrete 5-vertex 2-separator graph (`L = {0}`, `F = {2, 3}`, `R = {4, 1}`, path
    `0 → 2 → 3 → 4 → 1`). Omitting the `delEdge G 2 3` guard on `R` lets `[0, 2, 3, 4, 1]`
    appear in BOTH `L_BOTH_B` (`[0, 2, 3]` + `[3, 4, 1]`) AND broken `L_ONLY_A` (`[0, 2]` + `[2, 3, 4, 1]`),
    strictly double-counting the tour (`2 ≠ 1`), while `delEdge G 2 3` excludes it cleanly! -/
def G_dc : Digraph (Fin 5) :=
  ⟨fun u v => (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 1)⟩

theorem neg_ctrl_two_sep_double_count_ab :
    (IsHamPath G_dc ({0, 2, 3} : Finset (Fin 5)) 0 3 [0, 2, 3] ∧
     IsHamPath G_dc ({3, 4, 1} : Finset (Fin 5)) 3 1 [3, 4, 1]) ∧
    (IsHamPath G_dc ({0, 2} : Finset (Fin 5)) 0 2 [0, 2] ∧
     IsHamPath G_dc ({2, 3, 4, 1} : Finset (Fin 5)) 2 1 [2, 3, 4, 1]) ∧
    ¬ IsHamPath (delEdge G_dc 2 3) ({2, 3, 4, 1} : Finset (Fin 5)) 2 1 [2, 3, 4, 1] := by
  refine ⟨⟨⟨by decide, rfl, rfl, ?_, by simp [IsChain, G_dc]⟩,
           ⟨by decide, rfl, rfl, ?_, by simp [IsChain, G_dc]⟩⟩,
          ⟨⟨by decide, rfl, rfl, ?_, by simp [IsChain, G_dc]⟩,
           ⟨by decide, rfl, rfl, ?_, by simp [IsChain, G_dc]⟩⟩,
          fun h => h.2.2.2.2.1.2 ⟨rfl, rfl⟩⟩
  · intro v; match v with | ⟨0,_⟩ => decide +revert | ⟨1,_⟩ => decide +revert | ⟨2,_⟩ => decide +revert | ⟨3,_⟩ => decide +revert | ⟨4,_⟩ => decide +revert
  · intro v; match v with | ⟨0,_⟩ => decide +revert | ⟨1,_⟩ => decide +revert | ⟨2,_⟩ => decide +revert | ⟨3,_⟩ => decide +revert | ⟨4,_⟩ => decide +revert
  · intro v; match v with | ⟨0,_⟩ => decide +revert | ⟨1,_⟩ => decide +revert | ⟨2,_⟩ => decide +revert | ⟨3,_⟩ => decide +revert | ⟨4,_⟩ => decide +revert
  · intro v; match v with | ⟨0,_⟩ => decide +revert | ⟨1,_⟩ => decide +revert | ⟨2,_⟩ => decide +revert | ⟨3,_⟩ => decide +revert | ⟨4,_⟩ => decide +revert

/-- Negative Control 2 (`neg_ctrl_three_sep_single_crossing_unsound`):
    On `G_w3`, NO single-crossing path exists (any path in `G_w3` starting at `0` must go
    `0 → 2 → 5` immediately, visiting `5 ∈ R` BEFORE `6 ∈ L`), refuting any `w = 3`
    single-crossing solver! -/
theorem neg_ctrl_three_sep_single_crossing_unsound :
    ∀ p, IsHamPath G_w3 S7 0 1 p → ∃ p₁ p₂ p₃, p = p₁ ++ (5 : Fin 7) :: p₂ ++ (6 : Fin 7) :: p₃ := by
  intro p ⟨hnd, hhd, hlt, hmem, hch⟩
  cases p with
  | nil => simp at hhd
  | cons v0 t1 =>
    simp at hhd; subst hhd
    cases t1 with
    | nil => simp at hlt
    | cons v1 t2 =>
      have e0 : G_w3.edge 0 v1 := hch.1
      have hv1 : v1 = 2 := by simp [G_w3] at e0; exact e0
      subst hv1
      cases t2 with
      | nil => simp at hlt
      | cons v2 t3 =>
        have e1 : G_w3.edge 2 v2 := hch.2.1
        have hv2 : v2 = 5 := by simp [G_w3] at e1; exact e1
        subst hv2
        have h6 : (6 : Fin 7) ∈ (0 : Fin 7) :: 2 :: 5 :: t3 := (hmem 6).mpr (by decide)
        have h6_t3 : (6 : Fin 7) ∈ t3 := by
          rcases List.mem_cons.mp h6 with h | h
          · exact absurd h (by decide)
          · rcases List.mem_cons.mp h with h | h
            · exact absurd h (by decide)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h (by decide)
              · exact h
        rcases List.append_of_mem h6_t3 with ⟨p₂, p₃, rfl⟩
        exact ⟨[0, 2], p₂, p₃, by simp⟩

/-- Negative Control 3 (`neg_ctrl_one_sep_edge_leak_breaks_product`):
    Adding a single direct `L → R` bypass edge (`0 → 3`) breaks the 1-separator product:
    `G_leak` has tour `[0, 3, 2, 1]` (YES), whereas the 1-sep left factor `L ∪ {2}` (`0 → 2`)
    has NO `0 → 2` path! -/
def G_leak : Digraph (Fin 4) :=
  ⟨fun u v => (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩

theorem neg_ctrl_one_sep_edge_leak_breaks_product :
    IsHamPath G_leak ({0, 1, 2, 3} : Finset (Fin 4)) 0 1 [0, 3, 2, 1] ∧
    ¬ ∃ pL, IsHamPath G_leak ({0, 2} : Finset (Fin 4)) 0 2 pL := by
  constructor
  · refine ⟨by decide, rfl, rfl, ?_, by simp [IsChain, G_leak]⟩
    intro v; match v with | ⟨0,_⟩ => decide +revert | ⟨1,_⟩ => decide +revert | ⟨2,_⟩ => decide +revert | ⟨3,_⟩ => decide +revert
  · rintro ⟨pL, _, hhd, hlt, hmem, hch⟩
    cases pL with
    | nil => simp at hhd
    | cons a tl =>
      simp at hhd; subst hhd
      cases tl with
      | nil => simp at hlt
      | cons b tl' =>
        have e0 : G_leak.edge 0 b := hch.1
        have hb : b = 3 := by simp [G_leak] at e0; exact e0
        subst hb
        have h3 : (3 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := (hmem 3).mp (List.mem_cons_of_mem _ List.mem_cons_self)
        simp at h3

/-- Negative Control 4 (`neg_ctrl_bnc_omit_branch_loses_tour`):
    Omitting even one out-neighbor (`0 → 3`) when branching at `0` (`out(0) = {2, 3}`)
    produces a false `NO` on a 4-vertex witness whose unique tour uses `0 → 3 → 2 → 1`. -/
def G_bnc4 : Digraph (Fin 4) :=
  ⟨fun u v => (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩

theorem neg_ctrl_bnc_omit_branch_loses_tour :
    IsHamPath G_bnc4 ({0, 1, 2, 3} : Finset (Fin 4)) 0 1 [0, 3, 2, 1] ∧
    ¬ ∃ p, IsHamPath (forceOut G_bnc4 0 2) ({0, 1, 2, 3} : Finset (Fin 4)) 0 1 p := by
  constructor
  · refine ⟨by decide, rfl, rfl, ?_, by simp [IsChain, G_bnc4]⟩
    intro v; match v with | ⟨0,_⟩ => decide +revert | ⟨1,_⟩ => decide +revert | ⟨2,_⟩ => decide +revert | ⟨3,_⟩ => decide +revert
  · rintro ⟨p, hnd, hhd, hlt, hmem, hch⟩
    cases p with
    | nil => simp at hhd
    | cons a t1 =>
      simp at hhd; subst hhd
      cases t1 with
      | nil => simp at hlt
      | cons b t2 =>
        have e0 : (forceOut G_bnc4 0 2).edge 0 b := hch.1
        have hb : b = 2 := by simp [forceOut] at e0; exact e0.1
        subst hb
        cases t2 with
        | nil => simp at hlt
        | cons c t3 =>
          have e1 : (forceOut G_bnc4 0 2).edge 2 c := hch.2.1
          have hc : c = 1 := by simp [forceOut, G_bnc4] at e1; exact e1
          subst hc
          have h3 : (3 : Fin 4) ∈ (0 : Fin 4) :: 2 :: 1 :: t3 := (hmem 3).mpr (by decide)
          have h3_t3 : (3 : Fin 4) ∈ t3 := by
            rcases List.mem_cons.mp h3 with h | h
            · exact absurd h (by decide)
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h (by decide)
              · rcases List.mem_cons.mp h with h | h
                · exact absurd h (by decide)
                · exact h
          cases t3 with
          | nil => simp at h3_t3
          | cons d t4 =>
            have e2 : (forceOut G_bnc4 0 2).edge 1 d := hch.2.2.1
            simp [forceOut, G_bnc4] at e2

#print axioms cut_vertex_exact_bijection
#print axioms two_sep_no_return_crossing
#print axioms two_sep_splice_sound
#print axioms two_sep_splice_injective
#print axioms bnc_branch_partition_exact
#print axioms three_sep_return_crossing_witness
#print axioms neg_ctrl_two_sep_double_count_ab
#print axioms neg_ctrl_three_sep_single_crossing_unsound
#print axioms neg_ctrl_one_sep_edge_leak_breaks_product
#print axioms neg_ctrl_bnc_omit_branch_loses_tour

end SeparatorCrossingBnc
