/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/ForcedChainContractionPhaseLaw.lean

Formal Lean 4 verification of:
  1. Exact forced-out and forced-in edge elimination (`forced_out_elim_iff`, `forced_in_elim_iff`),
  2. Premature 2-cycle and start-to-finish shortcut elimination
     (`premature_2cycle_elim_iff`, `premature_sf_shortcut_elim_iff`),
  3. Unified forced-chain contraction bijection (`chain_contract_bijection`) covering interior,
     start-anchored, and finish-anchored contractions — proving exact #P tour-count invariance
     `#Ham(G) = #Ham(G')`,
  4. Dulmage-Mendelsohn non-cover edge elimination (`dm_noncover_edge_elim_iff`),
  5. Odd-modulus residue-block sharding exactness & bit-0 alternation
     (`odd_mod_block_partition_exact`, `odd_mod_flips_bit0`),
  6. Four executed broken-model negative controls (`neg_ctrl_*`).

Model-to-system link:
  Mirrors `experiments/ham_tour_discovery/merge_quotient/contract_bench.om` (`DM_CONTRACT`,
  `OMEGA_HAM_EXACT`, `CONTRACT_IE`) and `ie_bench.om` (`--mod-range`).
  Zero `sorry`, zero `native_decide`, standard core axioms only (`#print axioms` checked).
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Basic

namespace ForcedChainContraction

/-- Directed graph on an arbitrary vertex type `V`. -/
structure Digraph (V : Type) where
  edge : V → V → Prop

/-- A non-empty directed path `v₀ → v₁ → ... → vₖ` in `G`. -/
def IsChain {V : Type} (G : Digraph V) : List V → Prop
  | []           => False
  | [_]          => True
  | u :: v :: tl => G.edge u v ∧ IsChain G (v :: tl)

/-- Adjacency of two consecutive elements `(u, v)` inside a list `p`. -/
def AdjIn {V : Type} (u v : V) (p : List V) : Prop :=
  ∃ l r : List V, p = l ++ u :: v :: r

/-- Exact Hamiltonian `s → ... → f` path visiting every vertex of `S : Finset V` once. -/
def IsHamPath {V : Type} (G : Digraph V) (S : Finset V) (s f : V) (p : List V) : Prop :=
  p.Nodup ∧
  p.head? = some s ∧
  p.getLast? = some f ∧
  (∀ v, v ∈ p ↔ v ∈ S) ∧
  IsChain G p

/-! ## Section 1: Structural List & Chain Lemmas -/

lemma isChain_append_right {V : Type} {G : Digraph V} :
    ∀ (l r : List V), IsChain G (l ++ r) → r ≠ [] → IsChain G r
  | [], r, h, _ => h
  | [_], r, h, hr => by
    cases r with
    | nil => exact absurd rfl hr
    | cons v tl => exact h.2
  | u :: v :: tl, r, h, hr =>
    isChain_append_right (v :: tl) r h.2 hr

lemma adjIn_edge {V : Type} {G : Digraph V} {u v : V} {p : List V}
    (hc : IsChain G p) (hadj : AdjIn u v p) : G.edge u v := by
  rcases hadj with ⟨l, r, rfl⟩
  have hsub : IsChain G (u :: v :: r) :=
    isChain_append_right l (u :: v :: r) hc (List.cons_ne_nil _ _)
  exact hsub.1

lemma exists_succ_of_mem_ne_last {V : Type} :
    ∀ (p : List V) (x f : V),
      p.getLast? = some f → x ∈ p → x ≠ f → ∃ y, AdjIn x y p
  | [], _, _, hlast, _, _ => by simp at hlast
  | [a], x, f, hlast, hmem, hne => by
    simp at hlast hmem
    subst hmem; subst hlast
    exact absurd rfl hne
  | a :: b :: tl, x, f, hlast, hmem, hne => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨b, [], tl, rfl⟩
    · have hlast' : (b :: tl).getLast? = some f := by
        simpa [List.getLast?_cons_cons] using hlast
      rcases exists_succ_of_mem_ne_last (b :: tl) x f hlast' hmem' hne with ⟨y, l, r, heq⟩
      exact ⟨y, a :: l, r, by simp [heq]⟩

lemma exists_pred_of_mem_ne_head {V : Type} :
    ∀ (p : List V) (y s : V),
      p.head? = some s → y ∈ p → y ≠ s → ∃ x, AdjIn x y p
  | [], _, _, hhead, _, _ => by simp at hhead
  | [a], y, s, hhead, hmem, hne => by
    simp at hhead hmem
    subst hmem; subst hhead
    exact absurd rfl hne
  | a :: b :: tl, y, s, hhead, hmem, hne => by
    simp at hhead
    subst hhead
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hmem' with rfl | hmem''
      · exact ⟨a, [], tl, rfl⟩
      · by_cases hby : y = b
        · subst hby; exact ⟨a, [], tl, rfl⟩
        · rcases exists_pred_of_mem_ne_head (b :: tl) y b rfl hmem' hby with ⟨x, l, r, heq⟩
          exact ⟨x, a :: l, r, by simp [heq]⟩

lemma nodup_split_unique {V : Type} {x : V} {l₁ r₁ l₂ r₂ : List V}
    (hnd : (l₁ ++ x :: r₁).Nodup)
    (heq : l₁ ++ x :: r₁ = l₂ ++ x :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp at heq
      exact ⟨rfl, heq⟩
    | cons a l₂' =>
      simp at heq
      rcases heq with ⟨hxa, htail⟩
      subst hxa
      have hx : x ∈ r₁ := by
        rw [htail]
        exact List.mem_append_right _ List.mem_cons_self
      have hnot : x ∉ r₁ := (List.nodup_cons.mp hnd).1
      exact absurd hx hnot
  | cons a l₁' ih =>
    cases l₂ with
    | nil =>
      simp at heq
      rcases heq with ⟨hax, htail⟩
      subst hax
      have hx : a ∈ l₁' ++ a :: r₁ :=
        List.mem_append_right _ List.mem_cons_self
      have hnot : a ∉ l₁' ++ a :: r₁ := (List.nodup_cons.mp hnd).1
      exact absurd hx hnot
    | cons b l₂' =>
      simp at heq
      rcases heq with ⟨hab, htail⟩
      subst hab
      have hnd' : (l₁' ++ x :: r₁).Nodup := (List.nodup_cons.mp hnd).2
      rcases ih hnd' htail with ⟨hl, hr⟩
      exact ⟨by rw [hl], hr⟩

lemma adjIn_unique_succ {V : Type} {p : List V} {x y₁ y₂ : V}
    (hnd : p.Nodup) (h1 : AdjIn x y₁ p) (h2 : AdjIn x y₂ p) : y₁ = y₂ := by
  rcases h1 with ⟨l₁, r₁, rfl⟩
  rcases h2 with ⟨l₂, r₂, heq⟩
  have ⟨_, hr⟩ := nodup_split_unique hnd heq
  exact (List.cons.inj hr).1

lemma adjIn_unique_pred {V : Type} {p : List V} {x₁ x₂ y : V}
    (hnd : p.Nodup) (h1 : AdjIn x₁ y p) (h2 : AdjIn x₂ y p) : x₁ = x₂ := by
  rcases h1 with ⟨l₁, r₁, rfl⟩
  rcases h2 with ⟨l₂, r₂, heq⟩
  have h1' : (l₁ ++ [x₁]) ++ y :: r₁ = (l₂ ++ [x₂]) ++ y :: r₂ := by
    simpa [List.append_assoc] using heq
  have hnd' : ((l₁ ++ [x₁]) ++ y :: r₁).Nodup := by
    simpa [List.append_assoc] using hnd
  have ⟨hl, _⟩ := nodup_split_unique hnd' h1'
  have hlast := congrArg List.getLast? hl
  simp at hlast
  exact hlast

lemma adjIn_mem_left {V : Type} {u v : V} {p : List V} (h : AdjIn u v p) : u ∈ p := by
  rcases h with ⟨l, r, rfl⟩
  exact List.mem_append_right _ List.mem_cons_self

lemma adjIn_mem_right {V : Type} {u v : V} {p : List V} (h : AdjIn u v p) : v ∈ p := by
  rcases h with ⟨l, r, rfl⟩
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

lemma adjIn_ne {V : Type} {u v : V} {p : List V} (hnd : p.Nodup) (h : AdjIn u v p) : u ≠ v := by
  rcases h with ⟨l, r, rfl⟩
  intro heq
  subst heq
  have hsub : (u :: u :: r).Nodup := (List.nodup_append.mp hnd).2.1
  exact (List.nodup_cons.mp hsub).1 List.mem_cons_self

lemma isChain_mono_on_adj {V : Type} {G₁ G₂ : Digraph V} :
    ∀ (p : List V),
      IsChain G₁ p →
      (∀ u v, AdjIn u v p → G₂.edge u v) →
      IsChain G₂ p
  | [], h, _ => h
  | [_], _, _ => trivial
  | u :: v :: tl, h, hedge => by
    refine ⟨hedge u v ⟨[], tl, rfl⟩, ?_⟩
    apply isChain_mono_on_adj (v :: tl) h.2
    intro a b ⟨l, r, heq⟩
    exact hedge a b ⟨u :: l, r, by simp [heq]⟩

/-! ## Section 2: Forced-Out, Forced-In, 2-Cycle & Shortcut Eliminations -/

/-- Theorem 1 (`forced_out_elim_iff`):
    If `x ∈ S`, `x ≠ f`, and `y` is the unique out-neighbor of `x` in `S`, then deleting every
    edge `u → y` with `u ≠ x` preserves `IsHamPath` pointwise (hence exact `#Ham`). -/
theorem forced_out_elim_iff {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f x y : V)
    (hxS : x ∈ S) (hxf : x ≠ f)
    (huniq : ∀ v ∈ S, G.edge x v → v = y)
    (p : List V) :
    let G' : Digraph V := ⟨fun u v => G.edge u v ∧ ¬(u ≠ x ∧ v = y)⟩
    IsHamPath G S s f p ↔ IsHamPath G' S s f p := by
  intro G'
  constructor
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    refine ⟨adjIn_edge hch hadj, ?_⟩
    rintro ⟨hux, hvy⟩
    subst hvy
    have hx_mem : x ∈ p := (hmem x).mpr hxS
    rcases exists_succ_of_mem_ne_last p x f hlt hx_mem hxf with ⟨w, hadj_xw⟩
    have hwS : w ∈ S := (hmem w).mp (adjIn_mem_right hadj_xw)
    have hwy : w = v := huniq w hwS (adjIn_edge hch hadj_xw)
    subst hwy
    exact hux (adjIn_unique_pred hnd hadj hadj_xw)
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    exact (adjIn_edge hch hadj).1

/-- Theorem 2 (`forced_in_elim_iff`):
    If `y ∈ S`, `y ≠ s`, and `x` is the unique in-neighbor of `y` in `S`, then deleting every
    edge `x → v` with `v ≠ y` preserves `IsHamPath` pointwise (hence exact `#Ham`). -/
theorem forced_in_elim_iff {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f x y : V)
    (hyS : y ∈ S) (hys : y ≠ s)
    (huniq : ∀ u ∈ S, G.edge u y → u = x)
    (p : List V) :
    let G' : Digraph V := ⟨fun u v => G.edge u v ∧ ¬(u = x ∧ v ≠ y)⟩
    IsHamPath G S s f p ↔ IsHamPath G' S s f p := by
  intro G'
  constructor
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    refine ⟨adjIn_edge hch hadj, ?_⟩
    rintro ⟨hux, hvy⟩
    subst hux
    have hy_mem : y ∈ p := (hmem y).mpr hyS
    rcases exists_pred_of_mem_ne_head p y s hhd hy_mem hys with ⟨w, hadj_wy⟩
    have hwS : w ∈ S := (hmem w).mp (adjIn_mem_left hadj_wy)
    have hwx : w = u := huniq w hwS (adjIn_edge hch hadj_wy)
    subst hwx
    exact hvy (adjIn_unique_succ hnd hadj hadj_wy)
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    exact (adjIn_edge hch hadj).1

/-- Theorem 3 (`premature_2cycle_elim_iff`):
    If `x → y` is forced (unique out-neighbor of `x ≠ f`), then `y → x` can never appear in any
    Hamiltonian path `p`, because `x → y → x` violates `p.Nodup`. -/
theorem premature_2cycle_elim_iff {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f x y : V)
    (hxS : x ∈ S) (hxf : x ≠ f)
    (huniq : ∀ v ∈ S, G.edge x v → v = y)
    (p : List V) :
    let G' : Digraph V := ⟨fun u v => G.edge u v ∧ ¬(u = y ∧ v = x)⟩
    IsHamPath G S s f p ↔ IsHamPath G' S s f p := by
  intro G'
  constructor
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    refine ⟨adjIn_edge hch hadj, ?_⟩
    rintro ⟨huy, hvx⟩
    rw [huy, hvx] at hadj
    have hx_mem : x ∈ p := (hmem x).mpr hxS
    rcases exists_succ_of_mem_ne_last p x f hlt hx_mem hxf with ⟨w, hadj_xw⟩
    have hwS : w ∈ S := (hmem w).mp (adjIn_mem_right hadj_xw)
    have hwy : w = y := huniq w hwS (adjIn_edge hch hadj_xw)
    rw [hwy] at hadj_xw
    rcases hadj_xw with ⟨l₁, r₁, rfl⟩
    rcases hadj with ⟨l₂, r₂, heq⟩
    have h1 : (l₁ ++ [x]) ++ y :: r₁ = l₂ ++ y :: x :: r₂ := by
      simpa [List.append_assoc] using heq
    have hnd' : ((l₁ ++ [x]) ++ y :: r₁).Nodup := by
      simpa [List.append_assoc] using hnd
    have ⟨_, hr⟩ := nodup_split_unique hnd' h1
    have hsub : (x :: y :: r₁).Nodup := (List.nodup_append.mp hnd).2.1
    rw [hr] at hsub
    have hx_in : x ∈ y :: x :: r₂ := List.mem_cons_of_mem _ List.mem_cons_self
    exact (List.nodup_cons.mp hsub).1 hx_in
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    exact (adjIn_edge hch hadj).1

/-- Theorem 4 (`premature_sf_shortcut_elim_iff`):
    When `S.card > 2`, the direct shortcut `s → f` can never appear in any `IsHamPath G S s f p`. -/
theorem premature_sf_shortcut_elim_iff {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f : V)
    (hcard : 2 < S.card)
    (p : List V) :
    let G' : Digraph V := ⟨fun u v => G.edge u v ∧ ¬(u = s ∧ v = f)⟩
    IsHamPath G S s f p ↔ IsHamPath G' S s f p := by
  intro G'
  constructor
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    refine ⟨adjIn_edge hch hadj, ?_⟩
    rintro ⟨hus, hvf⟩
    rw [hus, hvf] at hadj
    rcases hadj with ⟨l, r, rfl⟩
    have hl_nil : l = [] := by
      cases l with
      | nil => rfl
      | cons a l' =>
        simp at hhd
        subst hhd
        have hs_in : a ∈ l' ++ a :: f :: r :=
          List.mem_append_right _ List.mem_cons_self
        exact absurd hs_in (List.nodup_cons.mp hnd).1
    subst hl_nil
    have hr_nil : r = [] := by
      cases r with
      | nil => rfl
      | cons b r' =>
        have hlt' : (b :: r').getLast? = some f := by
          simpa [List.getLast?_cons_cons] using hlt
        have hf_in : f ∈ b :: r' := List.mem_of_getLast? hlt'
        have hnd_f : (f :: b :: r').Nodup := (List.nodup_cons.mp hnd).2
        exact absurd hf_in (List.nodup_cons.mp hnd_f).1
    subst hr_nil
    have hto : ([s, f] : List V).toFinset = S := by
      ext z
      have hz := hmem z
      simpa using hz
    have hle : S.card ≤ 2 := by
      rw [← hto]
      calc ([s, f] : List V).toFinset.card
          ≤ ([s, f] : List V).length := List.toFinset_card_le _
        _ = 2 := rfl
    omega
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    exact (adjIn_edge hch hadj).1

/-! ## Section 3: Unified Forced-Chain Contraction Bijection (`#Ham(G) = #Ham(G')`) -/

/-- Contracted digraph `G'` obtained by merging `y` into `x` (dropping any `y → x` 2-cycle). -/
def contractGraph {V : Type} [DecidableEq V] (G : Digraph V) (x y : V) : Digraph V :=
  ⟨fun u v => if u = x then (v ≠ x ∧ G.edge y v) else G.edge u v⟩

/-- Remove `y` from a path `p` (valid when `x` is immediately followed by `y`). -/
def contractPath {V : Type} [DecidableEq V] (y : V) (p : List V) : List V :=
  p.filter (· ≠ y)

/-- Expand `x` back into `x :: y` inside a contracted path `q`. -/
def expandPath {V : Type} [DecidableEq V] (x y : V) : List V → List V
  | []      => []
  | v :: tl => if v = x then x :: y :: expandPath x y tl else v :: expandPath x y tl

lemma contractPath_of_split {V : Type} [DecidableEq V] {x y : V} {l r : List V}
    (hnd : (l ++ x :: y :: r).Nodup) :
    contractPath y (l ++ x :: y :: r) = l ++ x :: r := by
  have hy_l : y ∉ l := by
    intro h
    have := (List.nodup_append.mp hnd).2.2 y h y (List.mem_cons_of_mem _ List.mem_cons_self)
    exact this rfl
  have hxy : x ≠ y := adjIn_ne hnd ⟨l, r, rfl⟩
  have hy_r : y ∉ r := by
    have hsub : (x :: y :: r).Nodup := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp (List.nodup_cons.mp hsub).2).1
  have hfl : l.filter (fun a => !decide (a = y)) = l :=
    List.filter_eq_self.mpr (fun a ha => by
      have hne : a ≠ y := fun h => hy_l (h ▸ ha)
      simp [hne])
  have hfr : r.filter (fun a => !decide (a = y)) = r :=
    List.filter_eq_self.mpr (fun a ha => by
      have hne : a ≠ y := fun h => hy_r (h ▸ ha)
      simp [hne])
  have hxy_b : (!decide (x = y)) = true := by simp [hxy]
  simp only [contractPath, decide_not, List.filter_append, List.filter_cons,
    hxy_b, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfl, hfr]

lemma expandPath_of_split {V : Type} [DecidableEq V] {x y : V} {l r : List V}
    (hnd : (l ++ x :: r).Nodup) :
    expandPath x y (l ++ x :: r) = l ++ x :: y :: r := by
  have hx_l : x ∉ l := by
    intro h
    exact (List.nodup_append.mp hnd).2.2 x h x List.mem_cons_self rfl
  have hx_r : x ∉ r := by
    have hsub : (x :: r).Nodup := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp hsub).1
  have hexp_none : ∀ (xs : List V), x ∉ xs → expandPath x y xs = xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      have hax : a ≠ x := fun h => hxs (h ▸ List.mem_cons_self)
      have htl : x ∉ tl := fun h => hxs (List.mem_cons_of_mem _ h)
      simp [expandPath, hax, ih htl]
  have hexp_app : ∀ (xs ys : List V), expandPath x y (xs ++ ys) = expandPath x y xs ++ expandPath x y ys := by
    intro xs ys
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      by_cases hax : a = x
      · subst hax; simp [expandPath, ih]
      · simp [expandPath, hax, ih]
  rw [hexp_app, hexp_none l hx_l]
  simp [expandPath, hexp_none r hx_r]

lemma isChain_contract_split {V : Type} [DecidableEq V] {G : Digraph V} {x y : V} {l r : List V}
    (hnd : (l ++ x :: y :: r).Nodup)
    (hch : IsChain G (l ++ x :: y :: r)) :
    IsChain (contractGraph G x y) (l ++ x :: r) := by
  induction l with
  | nil =>
    cases r with
    | nil => exact trivial
    | cons w r' =>
      have hxw : w ≠ x := by
        intro h; subst h
        have hmem : w ∈ y :: w :: r' := List.mem_cons_of_mem _ List.mem_cons_self
        exact (List.nodup_cons.mp hnd).1 hmem
      have hrec : IsChain (contractGraph G x y) (w :: r') := by
        apply isChain_mono_on_adj (w :: r') hch.2.2
        intro a b hadj
        have hax : a ≠ x := by
          intro h; subst h
          have ha : a ∈ y :: w :: r' := List.mem_cons_of_mem _ (adjIn_mem_left hadj)
          exact (List.nodup_cons.mp hnd).1 ha
        simp [contractGraph, hax, adjIn_edge hch.2.2 hadj]
      exact ⟨by simp [contractGraph, hxw, hch.2.1], hrec⟩
  | cons a l' ih =>
    have hnd' : (l' ++ x :: y :: r).Nodup := (List.nodup_cons.mp hnd).2
    have hax : a ≠ x := by
      intro h; subst h
      have ha : a ∈ l' ++ a :: y :: r := List.mem_append_right _ List.mem_cons_self
      exact (List.nodup_cons.mp hnd).1 ha
    cases l' with
    | nil =>
      exact ⟨by simp [contractGraph, hax, hch.1], ih hnd' hch.2⟩
    | cons b l'' =>
      exact ⟨by simp [contractGraph, hax, hch.1], ih hnd' hch.2⟩

lemma isChain_expand_split {V : Type} [DecidableEq V] {G : Digraph V} {x y : V} {l r : List V}
    (hnd : (l ++ x :: r).Nodup)
    (hxy_edge : G.edge x y)
    (hch : IsChain (contractGraph G x y) (l ++ x :: r)) :
    IsChain G (l ++ x :: y :: r) := by
  induction l with
  | nil =>
    cases r with
    | nil => exact ⟨hxy_edge, trivial⟩
    | cons w r' =>
      have hyw : G.edge y w := by
        have h1 := hch.1
        simp [contractGraph] at h1
        exact h1.2
      have hrec : IsChain G (w :: r') := by
        apply isChain_mono_on_adj (w :: r') hch.2
        intro a b hadj
        have hax : a ≠ x := by
          intro h; subst h
          exact (List.nodup_cons.mp hnd).1 (adjIn_mem_left hadj)
        have he := adjIn_edge hch.2 hadj
        simp [contractGraph, hax] at he
        exact he
      exact ⟨hxy_edge, hyw, hrec⟩
  | cons a l' ih =>
    have hnd' : (l' ++ x :: r).Nodup := (List.nodup_cons.mp hnd).2
    have hax : a ≠ x := by
      intro h; subst h
      exact (List.nodup_cons.mp hnd).1 (List.mem_append_right _ List.mem_cons_self)
    cases l' with
    | nil =>
      have he := hch.1
      simp [contractGraph, hax] at he
      exact ⟨he, ih hnd' hch.2⟩
    | cons b l'' =>
      have he := hch.1
      simp [contractGraph, hax] at he
      exact ⟨he, ih hnd' hch.2⟩

/-- Theorem 5 (`chain_contract_bijection`):
    Unified exact contraction bijection for forced edge `x → y` (`out(x) = {y}`, `in(y) = {x}`,
    `x ≠ f`, `y ≠ s`, `x ≠ y`). Covers interior `x → y`, start-anchored `s → y`, and
    finish-anchored `x → f` uniformly, proving exact `#Ham(G) = #Ham(G')`. -/
def chain_contract_bijection {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f x y : V)
    (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (hxf : x ≠ f) (hys : y ≠ s)
    (hxy_edge : G.edge x y)
    (hout : ∀ v ∈ S, G.edge x v → v = y)
    (_hin : ∀ u ∈ S, G.edge u y → u = x) :
    { p : List V // IsHamPath G S s f p } ≃
    { q : List V // IsHamPath (contractGraph G x y) (S.erase y) s (if y = f then x else f) q } where
  toFun := fun ⟨p, hnd, hhd, hlt, hmem, hch⟩ =>
    ⟨contractPath y p, by
      have hx_mem : x ∈ p := (hmem x).mpr hxS
      rcases exists_succ_of_mem_ne_last p x f hlt hx_mem hxf with ⟨w, hadj_xw⟩
      have hwS : w ∈ S := (hmem w).mp (adjIn_mem_right hadj_xw)
      have hwy : w = y := hout w hwS (adjIn_edge hch hadj_xw)
      rw [hwy] at hadj_xw
      rcases hadj_xw with ⟨l, r, hp⟩
      subst hp
      rw [contractPath_of_split hnd]
      refine ⟨?_, ?_, ?_, ?_, isChain_contract_split hnd hch⟩
      · have h1 := List.nodup_append.mp hnd
        have h2 := List.nodup_cons.mp h1.2.1
        have h3 := List.nodup_cons.mp h2.2
        refine List.nodup_append.mpr ⟨h1.1, List.nodup_cons.mpr ⟨fun hx => h2.1 (List.mem_cons_of_mem _ hx), h3.2⟩, ?_⟩
        intro a ha b hb
        apply h1.2.2 a ha b
        rcases List.mem_cons.mp hb with rfl | hbr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbr)
      · cases l with
        | nil => simpa using hhd
        | cons a l' => simpa using hhd
      · by_cases hyf : y = f
        · subst hyf
          have hr_nil : r = [] := by
            cases r with
            | nil => rfl
            | cons b r' =>
              have hlt' : (b :: r').getLast? = some y := by
                have := hlt
                rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at this
                simpa [List.getLast?_cons_cons] using this
              have hy_in : y ∈ b :: r' := List.mem_of_getLast? hlt'
              have hsub : (x :: y :: b :: r').Nodup := (List.nodup_append.mp hnd).2.1
              exact absurd hy_in (List.nodup_cons.mp (List.nodup_cons.mp hsub).2).1
          subst hr_nil
          simp
        · cases r with
          | nil =>
            have : some y = some f := by
              rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
              simpa using hlt
            exact absurd (Option.some.inj this) hyf
          | cons b r' =>
            have hlt' : (b :: r').getLast? = some f := by
              rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
              simpa [List.getLast?_cons_cons] using hlt
            rw [ite_eq_right_iff.mpr (fun h => absurd h hyf), List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)]
            simpa [List.getLast?_cons_cons] using hlt'
      · intro v
        rw [Finset.mem_erase, ← hmem v]
        constructor
        · intro hv
          have hvy : v ≠ y := by
            intro h; subst h
            have h1 := List.nodup_append.mp hnd
            have h2 := List.nodup_cons.mp h1.2.1
            have h3 := List.nodup_cons.mp h2.2
            rcases List.mem_append.mp hv with hvl | hvr
            · exact h1.2.2 v hvl v (List.mem_cons_of_mem _ List.mem_cons_self) rfl
            · rcases List.mem_cons.mp hvr with hvx | hvrr
              · exact hxy hvx.symm
              · exact h3.1 hvrr
          refine ⟨hvy, ?_⟩
          rcases List.mem_append.mp hv with hvl | hvr
          · exact List.mem_append_left _ hvl
          · rcases List.mem_cons.mp hvr with rfl | hvrr
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvrr))
        · rintro ⟨hvy, hv⟩
          rcases List.mem_append.mp hv with hvl | hvr
          · exact List.mem_append_left _ hvl
          · rcases List.mem_cons.mp hvr with rfl | hv1
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_cons.mp hv1 with rfl | hvrr
              · exact absurd rfl hvy
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hvrr)⟩
  invFun := fun ⟨q, hnd, hhd, hlt, hmem, hch⟩ =>
    ⟨expandPath x y q, by
      have hx_mem : x ∈ q := (hmem x).mpr (Finset.mem_erase.mpr ⟨hxy, hxS⟩)
      rcases List.append_of_mem hx_mem with ⟨l, r, hq⟩
      subst hq
      rw [expandPath_of_split hnd]
      have hy_q : y ∉ l ++ x :: r := fun h => (Finset.mem_erase.mp ((hmem y).mp h)).1 rfl
      have hy_l : y ∉ l := fun h => hy_q (List.mem_append_left _ h)
      have hy_r : y ∉ r := fun h => hy_q (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      refine ⟨?_, ?_, ?_, ?_, isChain_expand_split hnd hxy_edge hch⟩
      · have h1 := List.nodup_append.mp hnd
        have h2 := List.nodup_cons.mp h1.2.1
        refine List.nodup_append.mpr ⟨h1.1, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hy_r, h2.2⟩⟩, ?_⟩
        · intro hx; rcases List.mem_cons.mp hx with h | h
          · exact hxy h
          · exact h2.1 h
        · intro a ha b hb
          rcases List.mem_cons.mp hb with rfl | hb1
          · exact h1.2.2 a ha b List.mem_cons_self
          · rcases List.mem_cons.mp hb1 with rfl | hbr
            · intro h; subst h; exact hy_l ha
            · exact h1.2.2 a ha b (List.mem_cons_of_mem _ hbr)
      · cases l with
        | nil => simpa using hhd
        | cons a l' => simpa using hhd
      · by_cases hyf : y = f
        · subst hyf
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hlt
          have hr_nil : r = [] := by
            cases r with
            | nil => rfl
            | cons b r' =>
              have hlt' : (b :: r').getLast? = some x := by
                rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
                simpa [List.getLast?_cons_cons] using hlt
              have hx_in : x ∈ b :: r' := List.mem_of_getLast? hlt'
              have hsub : (x :: b :: r').Nodup := (List.nodup_append.mp hnd).2.1
              exact absurd hx_in (List.nodup_cons.mp hsub).1
          subst hr_nil
          simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hyf)] at hlt
          cases r with
          | nil =>
            have : some x = some f := by
              rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
              simpa using hlt
            exact absurd (Option.some.inj this) hxf
          | cons b r' =>
            have hlt' : (b :: r').getLast? = some f := by
              rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
              simpa [List.getLast?_cons_cons] using hlt
            rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)]
            simpa [List.getLast?_cons_cons] using hlt'
      · intro v
        constructor
        · intro hv
          rcases List.mem_append.mp hv with hvl | hvr
          · exact (Finset.mem_erase.mp ((hmem v).mp (List.mem_append_left _ hvl))).2
          · rcases List.mem_cons.mp hvr with rfl | hv1
            · exact hxS
            · rcases List.mem_cons.mp hv1 with rfl | hvrr
              · exact hyS
              · exact (Finset.mem_erase.mp ((hmem v).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hvrr)))).2
        · intro hvS
          by_cases hvy : v = y
          · subst hvy; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · have hvq : v ∈ l ++ x :: r := (hmem v).mpr (Finset.mem_erase.mpr ⟨hvy, hvS⟩)
            rcases List.mem_append.mp hvq with hvl | hvr
            · exact List.mem_append_left _ hvl
            · rcases List.mem_cons.mp hvr with rfl | hvrr
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hvrr))⟩
  left_inv := fun ⟨p, hnd, _, hlt, hmem, hch⟩ => by
    have hx_mem : x ∈ p := (hmem x).mpr hxS
    rcases exists_succ_of_mem_ne_last p x f hlt hx_mem hxf with ⟨w, hadj_xw⟩
    have hwS : w ∈ S := (hmem w).mp (adjIn_mem_right hadj_xw)
    have hwy : w = y := hout w hwS (adjIn_edge hch hadj_xw)
    subst hwy
    rcases hadj_xw with ⟨l, r, hp⟩
    apply Subtype.ext
    dsimp only
    subst hp
    rw [contractPath_of_split hnd]
    have hnd_c : (l ++ x :: r).Nodup := by
      have h1 := List.nodup_append.mp hnd
      have h2 := List.nodup_cons.mp h1.2.1
      have h3 := List.nodup_cons.mp h2.2
      refine List.nodup_append.mpr ⟨h1.1, List.nodup_cons.mpr ⟨fun hx => h2.1 (List.mem_cons_of_mem _ hx), h3.2⟩, ?_⟩
      intro a ha b hb
      apply h1.2.2 a ha b
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbr)
    exact expandPath_of_split hnd_c
  right_inv := fun ⟨q, hnd, _, _, hmem, _⟩ => by
    have hx_mem : x ∈ q := (hmem x).mpr (Finset.mem_erase.mpr ⟨hxy, hxS⟩)
    rcases List.append_of_mem hx_mem with ⟨l, r, hq⟩
    apply Subtype.ext
    dsimp only
    subst hq
    rw [expandPath_of_split hnd]
    have hy_q : y ∉ l ++ x :: r := fun h => (Finset.mem_erase.mp ((hmem y).mp h)).1 rfl
    have hy_l : y ∉ l := fun h => hy_q (List.mem_append_left _ h)
    have hy_r : y ∉ r := fun h => hy_q (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have hnd_e : (l ++ x :: y :: r).Nodup := by
      have h1 := List.nodup_append.mp hnd
      have h2 := List.nodup_cons.mp h1.2.1
      refine List.nodup_append.mpr ⟨h1.1, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hy_r, h2.2⟩⟩, ?_⟩
      · intro hx; rcases List.mem_cons.mp hx with h | h
        · exact hxy h
        · exact h2.1 h
      · intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb1
        · exact h1.2.2 a ha b List.mem_cons_self
        · rcases List.mem_cons.mp hb1 with rfl | hbr
          · intro h; subst h; exact hy_l ha
          · exact h1.2.2 a ha b (List.mem_cons_of_mem _ hbr)
    exact contractPath_of_split hnd_e

/-! ## Section 4: Dulmage-Mendelsohn Non-Cover Edge Elimination -/

/-- A bipartite perfect matching (cycle-path cover) of `B(G, S, s, f)`:
    bijection `M : (S \ {f}) → (S \ {s})` using directed edges of `G`. -/
structure BipartiteCover {V : Type} [DecidableEq V] (G : Digraph V) (S : Finset V) (s f : V) where
  next : V → V
  maps_to : ∀ u ∈ S.erase f, next u ∈ S.erase s
  edge_ok : ∀ u ∈ S.erase f, G.edge u (next u)
  inj_on : ∀ u₁ ∈ S.erase f, ∀ u₂ ∈ S.erase f, next u₁ = next u₂ → u₁ = u₂
  surj_on : ∀ v ∈ S.erase s, ∃ u ∈ S.erase f, next u = v

/-- Every Hamiltonian path `p` induces a `BipartiteCover` containing every edge of `p`. -/
lemma hamPath_induces_cover {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f : V) (p : List V)
    (hp : IsHamPath G S s f p) :
    ∃ M : BipartiteCover G S s f, ∀ u v, AdjIn u v p → u ∈ S.erase f ∧ M.next u = v := by
  rcases hp with ⟨hnd, hhd, hlt, hmem, hch⟩
  classical
  let nextFn : V → V := fun u =>
    if h : u ∈ S.erase f then
      Classical.choose (exists_succ_of_mem_ne_last p u f hlt
        ((hmem u).mpr (Finset.mem_erase.mp h).2) (Finset.mem_erase.mp h).1)
    else u
  have hspec : ∀ u (hu : u ∈ S.erase f), AdjIn u (nextFn u) p := by
    intro u hu
    simp only [nextFn, dite_eq_left_of_eq_true (eq_true hu)]
    exact Classical.choose_spec (exists_succ_of_mem_ne_last p u f hlt
      ((hmem u).mpr (Finset.mem_erase.mp hu).2) (Finset.mem_erase.mp hu).1)
  have hmaps : ∀ u ∈ S.erase f, nextFn u ∈ S.erase s := by
    intro u hu
    have hadj := hspec u hu
    refine Finset.mem_erase.mpr ⟨?_, (hmem _).mp (adjIn_mem_right hadj)⟩
    intro heq
    rcases hadj with ⟨l, r, hp_eq⟩
    rw [heq] at hp_eq
    cases l with
    | nil =>
      rw [hp_eq] at hhd
      simp at hhd
      subst hhd
      exact adjIn_ne hnd ⟨[], r, hp_eq⟩ rfl
    | cons a l' =>
      rw [hp_eq] at hhd hnd
      simp at hhd
      subst hhd
      have hs_in : a ∈ l' ++ u :: a :: r :=
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact (List.nodup_cons.mp hnd).1 hs_in
  refine ⟨⟨nextFn, hmaps,
    fun u hu => adjIn_edge hch (hspec u hu),
    fun u₁ hu₁ u₂ hu₂ heq => by
      have h1 := hspec u₁ hu₁
      rw [heq] at h1
      exact adjIn_unique_pred hnd h1 (hspec u₂ hu₂),
    fun v hv => by
      rcases exists_pred_of_mem_ne_head p v s hhd
        ((hmem v).mpr (Finset.mem_erase.mp hv).2) (Finset.mem_erase.mp hv).1 with ⟨u, hadj_uv⟩
      have huS : u ∈ S := (hmem u).mp (adjIn_mem_left hadj_uv)
      have huf : u ≠ f := by
        intro h; subst h
        rcases hadj_uv with ⟨l, r, hp_eq⟩
        rw [hp_eq] at hlt hnd
        have hlt' : (v :: r).getLast? = some u := by
          rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
          simpa [List.getLast?_cons_cons] using hlt
        have hu_in : u ∈ v :: r := List.mem_of_getLast? hlt'
        have hsub : (u :: v :: r).Nodup := (List.nodup_append.mp hnd).2.1
        exact (List.nodup_cons.mp hsub).1 hu_in
      have hu : u ∈ S.erase f := Finset.mem_erase.mpr ⟨huf, huS⟩
      exact ⟨u, hu, adjIn_unique_succ hnd (hspec u hu) hadj_uv⟩⟩, ?_⟩
  intro u v hadj
  have huS : u ∈ S := (hmem u).mp (adjIn_mem_left hadj)
  have huf : u ≠ f := by
    intro h; subst h
    rcases hadj with ⟨l, r, hp_eq⟩
    rw [hp_eq] at hlt hnd
    have hlt' : (v :: r).getLast? = some u := by
      rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)] at hlt
      simpa [List.getLast?_cons_cons] using hlt
    have hu_in : u ∈ v :: r := List.mem_of_getLast? hlt'
    have hsub : (u :: v :: r).Nodup := (List.nodup_append.mp hnd).2.1
    exact (List.nodup_cons.mp hsub).1 hu_in
  have hu : u ∈ S.erase f := Finset.mem_erase.mpr ⟨huf, huS⟩
  exact ⟨hu, adjIn_unique_succ hnd (hspec u hu) hadj⟩

/-- Theorem 6 (`dm_noncover_edge_elim_iff`):
    If edge `(a, b)` participates in ZERO bipartite perfect matchings of `B(G, S, s, f)`
    (the exact Dulmage-Mendelsohn non-SCC criterion), then deleting `(a, b)` preserves
    `IsHamPath G S s f p` pointwise (hence exact `#Ham`). -/
theorem dm_noncover_edge_elim_iff {V : Type} [DecidableEq V]
    (G : Digraph V) (S : Finset V) (s f a b : V)
    (hnoncover : ∀ M : BipartiteCover G S s f, a ∈ S.erase f → M.next a ≠ b)
    (p : List V) :
    let G' : Digraph V := ⟨fun u v => G.edge u v ∧ ¬(u = a ∧ v = b)⟩
    IsHamPath G S s f p ↔ IsHamPath G' S s f p := by
  intro G'
  constructor
  · intro hp
    rcases hamPath_induces_cover G S s f p hp with ⟨M, hM⟩
    rcases hp with ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    refine ⟨adjIn_edge hch hadj, ?_⟩
    rintro ⟨hua, hvb⟩
    rw [hua, hvb] at hadj
    rcases hM a b hadj with ⟨hu, hnext⟩
    exact hnoncover M hu hnext
  · rintro ⟨hnd, hhd, hlt, hmem, hch⟩
    refine ⟨hnd, hhd, hlt, hmem, ?_⟩
    apply isChain_mono_on_adj p hch
    intro u v hadj
    exact (adjIn_edge hch hadj).1

/-! ## Section 5: Odd-Modulus Residue-Block Sharding Exactness & Bit-0 Alternation -/

/-- Sum of `f` over a list of `Nat` indices. -/
def listSum (f : Nat → Nat) : List Nat → Nat
  | []      => 0
  | x :: xs => f x + listSum f xs

/-- XOR (F_2 parity) of `f` over a list of `Nat` indices. -/
def listXor (f : Nat → Bool) : List Nat → Bool
  | []      => false
  | x :: xs => xor (f x) (listXor f xs)

lemma listSum_add_filter (f : Nat → Nat) (P : Nat → Bool) :
    ∀ (xs : List Nat),
      listSum f (xs.filter P) + listSum f (xs.filter (fun x => !P x)) = listSum f xs
  | [] => rfl
  | x :: xs => by
    cases hP : P x with
    | true =>
      simp [List.filter, hP, listSum]
      have ih := listSum_add_filter f P xs
      omega
    | false =>
      simp [List.filter, hP, listSum]
      have ih := listSum_add_filter f P xs
      omega

lemma listXor_xor_filter (f : Nat → Bool) (P : Nat → Bool) :
    ∀ (xs : List Nat),
      xor (listXor f (xs.filter P)) (listXor f (xs.filter (fun x => !P x))) = listXor f xs
  | [] => rfl
  | x :: xs => by
    have ih := listXor_xor_filter f P xs
    cases hP : P x with
    | true =>
      simp only [List.filter, hP, Bool.not_true, listXor, ← ih]
      cases f x <;> cases listXor f (xs.filter P) <;> cases listXor f (xs.filter (fun x => !P x)) <;> rfl
    | false =>
      simp only [List.filter, hP, Bool.not_false, listXor, ← ih]
      cases f x <;> cases listXor f (xs.filter P) <;> cases listXor f (xs.filter (fun x => !P x)) <;> rfl

/-- Sum of `f` over elements of `xs` whose residue mod `M` is `< k`. -/
def modPrefixSum (M : Nat) (f : Nat → Nat) (xs : List Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => modPrefixSum M f xs k + listSum f (xs.filter (fun x => decide (x % M = k)))

/-- XOR of `f` over elements of `xs` whose residue mod `M` is `< k`. -/
def modPrefixXor (M : Nat) (f : Nat → Bool) (xs : List Nat) : Nat → Bool
  | 0     => false
  | k + 1 => xor (modPrefixXor M f xs k) (listXor f (xs.filter (fun x => decide (x % M = k))))

lemma modPrefixSum_eq_filter (M : Nat) (f : Nat → Nat) (xs : List Nat) :
    ∀ k, modPrefixSum M f xs k = listSum f (xs.filter (fun x => decide (x % M < k)))
  | 0 => by simp [modPrefixSum, listSum]
  | k + 1 => by
    rw [modPrefixSum, modPrefixSum_eq_filter M f xs k]
    have hpart : ∀ (ys : List Nat),
        listSum f (ys.filter (fun x => decide (x % M < k))) +
        listSum f (ys.filter (fun x => decide (x % M = k))) =
        listSum f (ys.filter (fun x => decide (x % M < k + 1))) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y yt ih =>
        by_cases h1 : y % M < k
        · have h2 : ¬(y % M = k) := by omega
          have h3 : y % M < k + 1 := by omega
          simp [List.filter, h1, h2, h3, listSum]; omega
        · by_cases h2 : y % M = k
          · simp [List.filter, h2, listSum]; omega
          · have h3 : ¬(y % M < k + 1) := by omega
            simp [List.filter, h1, h2, h3]; exact ih
    exact hpart xs

lemma modPrefixXor_eq_filter (M : Nat) (f : Nat → Bool) (xs : List Nat) :
    ∀ k, modPrefixXor M f xs k = listXor f (xs.filter (fun x => decide (x % M < k)))
  | 0 => by simp [modPrefixXor, listXor]
  | k + 1 => by
    rw [modPrefixXor, modPrefixXor_eq_filter M f xs k]
    have hpart : ∀ (ys : List Nat),
        xor (listXor f (ys.filter (fun x => decide (x % M < k))))
            (listXor f (ys.filter (fun x => decide (x % M = k)))) =
        listXor f (ys.filter (fun x => decide (x % M < k + 1))) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y yt ih =>
        by_cases h1 : y % M < k
        · have h2 : ¬(y % M = k) := by omega
          have h3 : y % M < k + 1 := by omega
          have hd1 : decide (y % M < k) = true := decide_eq_true h1
          have hd2 : decide (y % M = k) = false := decide_eq_false h2
          have hd3 : decide (y % M < k + 1) = true := decide_eq_true h3
          simp only [List.filter_cons, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte, listXor, ← ih]
          cases f y <;> cases listXor f (yt.filter (fun x => decide (x % M < k))) <;>
            cases listXor f (yt.filter (fun x => decide (x % M = k))) <;> rfl
        · by_cases h2 : y % M = k
          · have h3 : y % M < k + 1 := by omega
            have hd1 : decide (y % M < k) = false := decide_eq_false h1
            have hd2 : decide (y % M = k) = true := decide_eq_true h2
            have hd3 : decide (y % M < k + 1) = true := decide_eq_true h3
            simp only [List.filter_cons, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte, listXor, ← ih]
            cases f y <;> cases listXor f (yt.filter (fun x => decide (x % M < k))) <;>
              cases listXor f (yt.filter (fun x => decide (x % M = k))) <;> rfl
          · have h3 : ¬(y % M < k + 1) := by omega
            have hd1 : decide (y % M < k) = false := decide_eq_false h1
            have hd2 : decide (y % M = k) = false := decide_eq_false h2
            have hd3 : decide (y % M < k + 1) = false := decide_eq_false h3
            simp only [List.filter_cons, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hpart xs

/-- Theorem 7a (`odd_mod_block_partition_exact`):
    For any modulus `M ≥ 1` and any subset list `xs`, summing (for `IE_EXACT`) or XORing
    (for `IE_PARITY_SWAR`) over all `M` residue classes `r ∈ {0, ..., M-1}` reproduces the
    exact full sum / parity with zero duplication and zero omission. -/
theorem odd_mod_block_partition_exact (M : Nat) (hM : 0 < M) (xs : List Nat)
    (f : Nat → Nat) (g : Nat → Bool) :
    modPrefixSum M f xs M = listSum f xs ∧ modPrefixXor M g xs M = listXor g xs := by
  have hall : xs.filter (fun x => decide (x % M < M)) = xs :=
    List.filter_eq_self.mpr (fun x _ => decide_eq_true (Nat.mod_lt x hM))
  constructor
  · rw [modPrefixSum_eq_filter, hall]
  · rw [modPrefixXor_eq_filter, hall]

/-- Theorem 7b (`odd_mod_flips_bit0`):
    For any odd modulus `M` (`M % 2 = 1`, e.g. `M = 101` or `M = 153`), stepping by `M`
    flips bit 0 on every iteration, eliminating bit-0 parity skew across shards. -/
theorem odd_mod_flips_bit0 (M : Nat) (hodd : M % 2 = 1) (a : Nat) :
    (a + M) % 2 ≠ a % 2 := by
  omega

/-! ## Section 6: Four Executed Broken-Model Negative Controls -/

/-- Negative Control 1 (`neg_ctrl_nonforced_contract_unsound`):
    Contracting an edge `2 → 3` that is NOT forced (`in(3) = {0, 2}` has size 2) breaks
    Hamiltonian path existence: `G` has path `0 → 3 → 2 → 1` (YES), whereas `contractGraph G 2 3`
    on `{0, 1, 2}` has NO `0 → ... → 1` Hamiltonian path because `2` loses its incoming edge
    from `3` (`0 → 2` does not exist)! -/
def G_nc1 : Digraph (Fin 4) :=
  ⟨fun u v =>
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 1)⟩

def S4 : Finset (Fin 4) := {0, 1, 2, 3}

theorem neg_ctrl_nonforced_contract_unsound :
    (∃ p, IsHamPath G_nc1 S4 0 1 p) ∧
    ¬(∃ q, IsHamPath (contractGraph G_nc1 2 3) (S4.erase 3) 0 1 q) := by
  constructor
  · refine ⟨[0, 3, 2, 1], by decide, rfl, rfl, ?_, ?_⟩
    · intro v
      match v with
      | ⟨0, _⟩ => decide +revert
      | ⟨1, _⟩ => decide +revert
      | ⟨2, _⟩ => decide +revert
      | ⟨3, _⟩ => decide +revert
    · simp [IsChain, G_nc1]
  · rintro ⟨q, _, hhd, _, hmem, hch⟩
    have h2 : (2 : Fin 4) ∈ q := (hmem 2).mpr (by decide)
    rcases exists_pred_of_mem_ne_head q 2 0 hhd h2 (by decide) with ⟨u, hadj⟩
    have hu_mem : u ∈ S4.erase 3 := (hmem u).mp (adjIn_mem_left hadj)
    have hedge : (contractGraph G_nc1 2 3).edge u 2 := adjIn_edge hch hadj
    match u with
    | ⟨0, _⟩ => simp [contractGraph, G_nc1] at hedge
    | ⟨1, _⟩ => simp [contractGraph, G_nc1] at hedge
    | ⟨2, _⟩ => simp [contractGraph, G_nc1] at hedge
    | ⟨3, _⟩ => simp [S4] at hu_mem

/-- Negative Control 2 (`neg_ctrl_premature_2cycle_creates_bogus_loop`):
    If a broken contractor forgets to drop `y → x` (`v ≠ x`) when merging `y = 3` into `x = 2`
    on a graph with forced `2 → 3` and back-edge `3 → 2`, it creates a bogus self-loop `2 → 2`. -/
def G_nc2 : Digraph (Fin 4) :=
  ⟨fun u v => (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 1)⟩

def brokenContractGraph {V : Type} [DecidableEq V] (G : Digraph V) (x y : V) : Digraph V :=
  ⟨fun u v => if u = x then G.edge y v else G.edge u v⟩

theorem neg_ctrl_premature_2cycle_creates_bogus_loop :
    (brokenContractGraph G_nc2 2 3).edge 2 2 ∧
    ¬(contractGraph G_nc2 2 3).edge 2 2 := by
  simp [brokenContractGraph, contractGraph, G_nc2]

/-- Negative Control 3 (`neg_ctrl_premature_sf_shortcut_breaks_k2`):
    Dropping `s → f` when `S.card = 2` (`S = {0, 1}`) falsely destroys the valid trivial tour `[0, 1]`. -/
def G_nc3 : Digraph (Fin 2) := ⟨fun u v => u = 0 ∧ v = 1⟩
def S2 : Finset (Fin 2) := {0, 1}

theorem neg_ctrl_premature_sf_shortcut_breaks_k2 :
    let G_broken : Digraph (Fin 2) := ⟨fun u v => G_nc3.edge u v ∧ ¬(u = 0 ∧ v = 1)⟩
    (∃ p, IsHamPath G_nc3 S2 0 1 p) ∧ ¬(∃ p, IsHamPath G_broken S2 0 1 p) := by
  intro G_broken
  constructor
  · refine ⟨[0, 1], by decide, rfl, rfl, ?_, ?_⟩
    · intro v
      match v with
      | ⟨0, _⟩ => decide +revert
      | ⟨1, _⟩ => decide +revert
    · simp [IsChain, G_nc3]
  · rintro ⟨p, _, hhd, hlt, hmem, hch⟩
    have h0 : (0 : Fin 2) ∈ p := (hmem 0).mpr (by decide)
    rcases exists_succ_of_mem_ne_last p 0 1 hlt h0 (by decide) with ⟨w, hadj⟩
    have hedge := adjIn_edge hch hadj
    simp [G_broken, G_nc3] at hedge

/-- Negative Control 4 (`neg_ctrl_even_mod_bit0_bias`):
    For even modulus `M = 2`, every element `x` in residue class `0 mod 2` has bit 0 equal to `0`
    (zero odd indices ever land in shard 0), proving why odd `M` (`gcd(M, 2) = 1`) is necessary. -/
theorem neg_ctrl_even_mod_bit0_bias (k : Nat) :
    (2 * k) % 2 = 0 ∧ ¬((2 * k) % 2 = 1) := by
  omega

#print axioms forced_out_elim_iff
#print axioms forced_in_elim_iff
#print axioms premature_2cycle_elim_iff
#print axioms premature_sf_shortcut_elim_iff
#print axioms chain_contract_bijection
#print axioms dm_noncover_edge_elim_iff
#print axioms odd_mod_block_partition_exact
#print axioms odd_mod_flips_bit0
#print axioms neg_ctrl_nonforced_contract_unsound
#print axioms neg_ctrl_premature_2cycle_creates_bogus_loop
#print axioms neg_ctrl_premature_sf_shortcut_breaks_k2
#print axioms neg_ctrl_even_mod_bit0_bias

end ForcedChainContraction
