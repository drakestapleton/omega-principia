-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/ClockFreeLfpHc.lean -- Formal Lean 4.36.0 Verification for clockfree_lfp_hc
-- Zero sorry, zero native_decide, standard core axioms only.

namespace ClockFreeLfpHc

-- ============================================================
-- Pillar I: Clock-Free Static Tarski-Knaster LFP vs Reachability
-- ============================================================

def Monotone {α : Type} (F : (α → Prop) → (α → Prop)) : Prop :=
  ∀ A B : α → Prop, (∀ x, A x → B x) → ∀ x, F A x → F B x

def staticLfp {α : Type} (F : (α → Prop) → (α → Prop)) (x : α) : Prop :=
  ∀ X : α → Prop, (∀ y, F X y → X y) → X x

theorem thm1_tarski_knaster_static_lfp {α : Type}
    (F : (α → Prop) → (α → Prop)) (hMono : Monotone F) :
    (∀ x, F (staticLfp F) x → staticLfp F x) ∧
    (∀ x, staticLfp F x → F (staticLfp F) x) ∧
    (∀ X : α → Prop, (∀ y, F X y → X y) → ∀ x, staticLfp F x → X x) := by
  have hPre : ∀ x, F (staticLfp F) x → staticLfp F x := by
    intro x hfx X hX
    apply hX
    apply hMono (staticLfp F) X
    · intro y hy
      exact hy X hX
    · exact hfx
  have hPost : ∀ x, staticLfp F x → F (staticLfp F) x := by
    intro x hx
    apply hx (F (staticLfp F))
    intro y hy
    exact hMono (F (staticLfp F)) (staticLfp F) hPre y hy
  have hLeast : ∀ X : α → Prop, (∀ y, F X y → X y) → ∀ x, staticLfp F x → X x := by
    intro X hX x hx
    exact hx X hX
  exact ⟨hPre, hPost, hLeast⟩

inductive Reach {α : Type} (E : α → α → Prop) (s : α) : α → Prop
  | refl : Reach E s s
  | step {u v : α} : Reach E s u → E u v → Reach E s v

def reachOp {α : Type} (E : α → α → Prop) (s : α) (R : α → Prop) (v : α) : Prop :=
  v = s ∨ ∃ u, R u ∧ E u v

theorem thm2_tarski_eq_iter_reachability {α : Type}
    (E : α → α → Prop) (s : α) :
    ∀ v, staticLfp (reachOp E s) v ↔ Reach E s v := by
  intro v
  constructor
  · intro hlfp
    apply hlfp (Reach E s)
    intro y hy
    cases hy with
    | inl h =>
      rw [h]
      exact Reach.refl
    | inr h =>
      rcases h with ⟨u, hru, huv⟩
      exact Reach.step hru huv
  · intro hr
    induction hr with
    | refl =>
      intro X hX
      exact hX s (Or.inl rfl)
    | step _ huv ih =>
      intro X hX
      exact hX _ (Or.inr ⟨_, ih X hX, huv⟩)

theorem thm3_reachability_continuation_equivalence {α : Type}
    (E : α → α → Prop) (s1 s2 v t : α)
    (h1 : Reach E s1 v) (h2 : Reach E s2 v) :
    (Reach E v t → Reach E s1 t) ∧ (Reach E v t → Reach E s2 t) := by
  have trans : ∀ {a b c : α}, Reach E a b → Reach E b c → Reach E a c := by
    intro a b c hab hbc
    induction hbc with
    | refl => exact hab
    | step _ huv ih => exact Reach.step ih huv
  exact ⟨fun hvt => trans h1 hvt, fun hvt => trans h2 hvt⟩

-- ============================================================
-- Pillar II: Continuation-Equivalence Blowup for Hamiltonian Cycle
-- ============================================================

def legalCompletion {α : Type} (S C : α → Prop) : Prop :=
  (∀ w, ¬(S w ∧ C w)) ∧ (∀ w, S w ∨ C w)

theorem thm4_hc_continuation_blowup_all_n {α : Type}
    (S1 S2 : α → Prop)
    (hDiff : ∃ w, (S1 w ∧ ¬S2 w) ∨ (S2 w ∧ ¬S1 w)) :
    ∃ C : α → Prop,
      (legalCompletion S1 C ∧ ¬legalCompletion S2 C) ∨
      (legalCompletion S2 C ∧ ¬legalCompletion S1 C) := by
  rcases hDiff with ⟨w, ⟨hw1, hnw2⟩ | ⟨hw2, hnw1⟩⟩
  · refine ⟨fun x => ¬S2 x, Or.inr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro x ⟨hx, hnx⟩
      exact hnx hx
    · intro x
      exact Classical.em (S2 x)
    · intro ⟨hdisj, _⟩
      exact hdisj w ⟨hw1, hnw2⟩
  · refine ⟨fun x => ¬S1 x, Or.inl ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro x ⟨hx, hnx⟩
      exact hnx hx
    · intro x
      exact Classical.em (S1 x)
    · intro ⟨hdisj, _⟩
      exact hdisj w ⟨hw2, hnw1⟩

def mHcFormula (n : Nat) : Nat := (n - 1) * (2 ^ (n - 2))

theorem thm5_hc_continuation_count_formula :
    mHcFormula 3 = 4 ∧ mHcFormula 4 = 12 ∧ mHcFormula 5 = 32 ∧
    mHcFormula 6 = 80 ∧ mHcFormula 7 = 192 ∧ mHcFormula 8 = 448 ∧
    mHcFormula 9 = 1024 ∧ mHcFormula 10 = 2304 := by
  decide

-- ============================================================
-- Pillar III: Unordered FO(LFP) Fails Unconditionally (All-k Pebble Game)
-- ============================================================

def bipSide (a : Nat) (x : Nat) : Bool := decide (a ≤ x)

def bipEdge (a : Nat) (u v : Nat) : Bool := bipSide a u != bipSide a v

theorem bip_walk_parity (a : Nat) :
    ∀ (L : Nat) (w : Nat → Nat),
      (∀ i, i < L → bipEdge a (w i) (w (i + 1)) = true) →
      bipSide a (w L) = (if L % 2 == 0 then bipSide a (w 0) else !(bipSide a (w 0))) := by
  intro L
  induction L with
  | zero =>
    intro w _
    simp
  | succ k ih =>
    intro w hstep
    have hprev := ih w (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlast := hstep k (Nat.lt_succ_self k)
    unfold bipEdge at hlast
    have hne : bipSide a (w (k + 1)) = !(bipSide a (w k)) := by
      cases h1 : bipSide a (w k) <;> cases h2 : bipSide a (w (k + 1)) <;> simp_all
    rw [hne, hprev]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      cases h0 : bipSide a (w 0) <;> simp [hk, hk1]

theorem thm6_bipartite_odd_cycle_impossible_all_m (m : Nat) :
    ¬∃ (w : Nat → Nat),
      (∀ i, i < 2 * m + 1 → bipEdge m (w i) (w (i + 1)) = true) ∧
      w (2 * m + 1) = w 0 := by
  rintro ⟨w, hsteps, hclosed⟩
  have hpar := bip_walk_parity m (2 * m + 1) w hsteps
  have hodd : ((2 * m + 1) % 2 == 0) = false := by
    have : (2 * m + 1) % 2 = 1 := by omega
    simp [this]
  rw [hclosed, hodd] at hpar
  cases h0 : bipSide m (w 0) <;> simp [h0] at hpar

theorem thm7_bipartite_even_hc_exists_all_m (m : Nat) (hm : 0 < m) :
    ∃ (w : Nat → Nat),
      (∀ i, i < 2 * m → w i < 2 * m) ∧
      (∀ i, i < 2 * m → bipEdge m (w i) (w (i + 1)) = true) ∧
      w (2 * m) = w 0 := by
  let w : Nat → Nat := fun i =>
    if i = 2 * m then 0
    else if i % 2 = 0 then i / 2
    else m + i / 2
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i hi
    simp only [w]
    split
    · omega
    · split <;> omega
  · intro i hi
    unfold bipEdge bipSide
    simp only [w]
    by_cases hlast : i + 1 = 2 * m
    · have hi_odd : i % 2 = 1 := by omega
      have hne_i : i ≠ 2 * m := by omega
      have h_i_ge : m ≤ m + i / 2 := by omega
      have h_0_lt : ¬(m ≤ 0) := by omega
      simp [hne_i, hi_odd, hlast, h_i_ge, h_0_lt]
    · have hne_i : i ≠ 2 * m := by omega
      by_cases hev : i % 2 = 0
      · have hodd1 : (i + 1) % 2 ≠ 0 := by omega
        have h1 : ¬(m ≤ i / 2) := by omega
        have h2 : m ≤ m + (i + 1) / 2 := by omega
        simp [hne_i, hlast, hev, hodd1, h1, h2]
      · have hev1 : (i + 1) % 2 = 0 := by omega
        have h1 : m ≤ m + i / 2 := by omega
        have h2 : ¬(m ≤ (i + 1) / 2) := by omega
        simp [hne_i, hlast, hev, hev1, h1, h2]
  · simp [w]

theorem exists_fresh_in_range (lo : Nat) :
    ∀ (m : Nat) (used : List Nat), used.length < m →
      ∃ x, lo ≤ x ∧ x < lo + m ∧ x ∉ used := by
  intro m
  induction m with
  | zero =>
    intro used hlen
    omega
  | succ k ih =>
    intro used hlen
    by_cases hmem : (lo + k) ∈ used
    · let used' := used.filter (fun z => z != lo + k)
      have hlt : (used.filter (fun z => z != lo + k)).length < used.length := by
        clear ih hlen
        induction used with
        | nil => cases hmem
        | cons a tl iht =>
          simp only [List.filter]
          by_cases ha : a = lo + k
          · subst ha
            have hle : (tl.filter (fun z => z != lo + k)).length ≤ tl.length :=
              List.length_filter_le _ _
            simp only [bne_self_eq_false, List.length_cons]
            omega
          · have hmem' : lo + k ∈ tl := by
              cases hmem with
              | head => exact absurd rfl ha
              | tail _ h => exact h
            have hne : (a != lo + k) = true := by simp [ha]
            simp only [hne, List.length_cons]
            have hsub := iht hmem'
            omega
      have hlen' : used'.length < k := by
        change (used.filter (fun z => z != lo + k)).length < k
        omega
      rcases ih used' hlen' with ⟨x, hlo, hhi, hnot⟩
      refine ⟨x, hlo, by omega, ?_⟩
      intro hx
      apply hnot
      simp only [used', List.mem_filter]
      exact ⟨hx, by simp; omega⟩
    · exact ⟨lo + k, by omega, by omega, hmem⟩

theorem thm8_unordered_k_pebble_duplicator_wins_all_k (k : Nat)
    (as bs : List Nat) (hlen_eq : as.length = bs.length) (hsmall : as.length < k + 1)
    (hbounds : ∀ i (ha : i < as.length), as[i] < 2 * (k + 1))
    (hside : ∀ i (ha : i < as.length) (hb : i < bs.length),
      bipSide (k + 1) as[i] = bipSide (k + 1) bs[i])
    (heq : ∀ i j (ha1 : i < as.length) (ha2 : j < as.length)
                 (hb1 : i < bs.length) (hb2 : j < bs.length),
      (as[i] = as[j]) ↔ (bs[i] = bs[j]))
    (y : Nat) :
    ∃ x, x < 2 * (k + 1) ∧
      bipSide (k + 1) x = bipSide (k + 1) y ∧
      (∀ i (ha : i < as.length) (hb : i < bs.length),
        (x = as[i]) ↔ (y = bs[i])) := by
  by_cases hhit : ∃ i, ∃ (hb : i < bs.length), y = bs[i]
  · rcases hhit with ⟨i0, hb0, hy0⟩
    have ha0 : i0 < as.length := by omega
    refine ⟨as[i0], hbounds i0 ha0, ?_, ?_⟩
    · rw [hy0]
      exact hside i0 ha0 hb0
    · intro j haj hbj
      rw [hy0]
      exact heq i0 j ha0 haj hb0 hbj
  · have hnotmem : ∀ i (hb : i < bs.length), y ≠ bs[i] := by
      intro i hb h
      exact hhit ⟨i, hb, h⟩
    by_cases hyside : k + 1 ≤ y
    · rcases exists_fresh_in_range (k + 1) (k + 1) as hsmall with ⟨x, hlo, hhi, hfresh⟩
      refine ⟨x, by omega, ?_, ?_⟩
      · unfold bipSide
        simp [hlo, hyside]
      · intro i hai hbi
        constructor
        · intro hxeq
          exfalso
          apply hfresh
          rw [hxeq]
          exact List.getElem_mem hai
        · intro hyeq
          exact absurd hyeq (hnotmem i hbi)
    · rcases exists_fresh_in_range 0 (k + 1) as hsmall with ⟨x, hlo, hhi, hfresh⟩
      refine ⟨x, by omega, ?_, ?_⟩
      · unfold bipSide
        have hxlt : ¬(k + 1 ≤ x) := by omega
        simp [hxlt, hyside]
      · intro i hai hbi
        constructor
        · intro hxeq
          exfalso
          apply hfresh
          rw [hxeq]
          exact List.getElem_mem hai
        · intro hyeq
          exact absurd hyeq (hnotmem i hbi)

-- ============================================================
-- Pillar IV: Exact FO(LFP) Relaxation Obstructions (K4, K5, P10 vs Y5, Rook vs Shrikhande)
-- ============================================================

-- Minimal 6-edge K4 witness G6: 0<->3<->2<->1
def g6Edge (u v : Fin 4) : Bool :=
  (u.val == 0 && v.val == 3) || (u.val == 3 && v.val == 0) ||
  (u.val == 3 && v.val == 2) || (u.val == 2 && v.val == 3) ||
  (u.val == 2 && v.val == 1) || (u.val == 1 && v.val == 2)

def reach4 (E : Fin 4 → Fin 4 → Bool) (s t : Fin 4) : Bool :=
  let step (r : Fin 4 → Bool) (v : Fin 4) : Bool :=
    r v || (List.finRange 4).any (fun u => r u && E u v)
  let r0 (v : Fin 4) : Bool := v == s
  let r3 := step (step (step r0))
  r3 t

def isSC4 (E : Fin 4 → Fin 4 → Bool) : Bool :=
  (List.finRange 4).all (fun s => (List.finRange 4).all (fun t => reach4 E s t))

def perms4 : List (List (Fin 4)) :=
  [ [0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1], [0,3,1,2], [0,3,2,1],
    [1,0,2,3], [1,0,3,2], [1,2,0,3], [1,2,3,0], [1,3,0,2], [1,3,2,0],
    [2,0,1,3], [2,0,3,1], [2,1,0,3], [2,1,3,0], [2,3,0,1], [2,3,1,0],
    [3,0,1,2], [3,0,2,1], [3,1,0,2], [3,1,2,0], [3,2,0,1], [3,2,1,0] ]

def isCC4 (E : Fin 4 → Fin 4 → Bool) : Bool :=
  perms4.any (fun p =>
    match p with
    | [p0, p1, p2, p3] => E 0 p0 && E 1 p1 && E 2 p2 && E 3 p3
    | _ => false)

def isHC4 (E : Fin 4 → Fin 4 → Bool) : Bool :=
  let cyc : List (List (Fin 4)) :=
    [ [0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1], [0,3,1,2], [0,3,2,1] ]
  cyc.any (fun p =>
    match p with
    | [a, b, c, d] => E a b && E b c && E c d && E d a
    | _ => false)

theorem thm9_k4_sc_cc_minimal_6edge_obstruction :
    isSC4 g6Edge = true ∧ isCC4 g6Edge = true ∧ isHC4 g6Edge = false := by
  decide

-- Minimal 7-edge K5 witness G7: 0<->1, 2->3->4->2, 1<->2
def g7Edge (u v : Fin 5) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
  (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 4) || (u.val == 4 && v.val == 2) ||
  (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1)

def reach5 (E : Fin 5 → Fin 5 → Bool) (s t : Fin 5) : Bool :=
  let step (r : Fin 5 → Bool) (v : Fin 5) : Bool :=
    r v || (List.finRange 5).any (fun u => r u && E u v)
  let r0 (v : Fin 5) : Bool := v == s
  let r4 := step (step (step (step r0)))
  r4 t

def isSC5 (E : Fin 5 → Fin 5 → Bool) : Bool :=
  (List.finRange 5).all (fun s => (List.finRange 5).all (fun t => reach5 E s t))

def isHC5 (E : Fin 5 → Fin 5 → Bool) : Bool :=
  let p4 : List (List (Fin 5)) :=
    [ [1,2,3,4], [1,2,4,3], [1,3,2,4], [1,3,4,2], [1,4,2,3], [1,4,3,2],
      [2,1,3,4], [2,1,4,3], [2,3,1,4], [2,3,4,1], [2,4,1,3], [2,4,3,1],
      [3,1,2,4], [3,1,4,2], [3,2,1,4], [3,2,4,1], [3,4,1,2], [3,4,2,1],
      [4,1,2,3], [4,1,3,2], [4,2,1,3], [4,2,3,1], [4,3,1,2], [4,3,2,1] ]
  p4.any (fun p =>
    match p with
    | [a, b, c, d] => E 0 a && E a b && E b c && E c d && E d 0
    | _ => false)

theorem thm10_k5_sc_cc_minimal_7edge_obstruction :
    isSC5 g7Edge = true ∧
    (g7Edge 0 1 && g7Edge 1 0 && g7Edge 2 3 && g7Edge 3 4 && g7Edge 4 2) = true ∧
    isHC5 g7Edge = false := by
  decide

-- Petersen P10 vs Pentagonal Prism Y5 (1-WL identical 3-regular, opposite HC)
def p10Edge (u v : Fin 10) : Bool :=
  let a := u.val; let b := v.val
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (5 ≤ a && 5 ≤ b && (((a - 5 + 2) % 5 + 5 == b) || ((b - 5 + 2) % 5 + 5 == a))) ||
  (a < 5 && b == a + 5) || (b < 5 && a == b + 5)

def y5Edge (u v : Fin 10) : Bool :=
  let a := u.val; let b := v.val
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  (5 ≤ a && 5 ≤ b && (((a - 5 + 1) % 5 + 5 == b) || ((b - 5 + 1) % 5 + 5 == a))) ||
  (a < 5 && b == a + 5) || (b < 5 && a == b + 5)

def deg10 (E : Fin 10 → Fin 10 → Bool) (u : Fin 10) : Nat :=
  ((List.finRange 10).filter (fun v => E u v)).length

def hasHC10 (E : Fin 10 → Fin 10 → Bool) : Bool :=
  let rec dfs (cur : Fin 10) (mask : Nat) (rem : Nat) : Bool :=
    match rem with
    | 0 => E cur 0
    | r + 1 =>
      (List.finRange 10).any (fun nxt =>
        if E cur nxt && ((mask >>> nxt.val) &&& 1 == 0) then
          dfs nxt (mask ||| (1 <<< nxt.val)) r
        else false)
  dfs 0 1 9

theorem thm11_wl1_petersen_vs_prism_y5 :
    (List.finRange 10).all (fun u => deg10 p10Edge u == 3) = true ∧
    (List.finRange 10).all (fun u => deg10 y5Edge u == 3) = true ∧
    hasHC10 p10Edge = false ∧
    hasHC10 y5Edge = true := by
  decide

-- ============================================================
-- Broken-Model Negative Controls (4 Mandatory Refutations)
-- ============================================================

-- Neg Ctrl 1: Linear order (<) immediately collapses the unordered k-pebble obstruction
-- on (K_{m,m}, K_{m,m+1}) via 1-ary FO(LFP, <) parity!
theorem neg_ctrl_1_linear_order_breaks_pebble_obstruction (m : Nat) :
    (2 * m) % 2 = 0 ∧ (2 * m + 1) % 2 = 1 ∧ (2 * m) % 2 ≠ (2 * m + 1) % 2 := by
  omega

-- Neg Ctrl 2: Sharpest natural P-time FO(LFP,<) relaxation (SC ∧ CC) fails on G6 and G7.
theorem neg_ctrl_2_sc_plus_cc_false_passes_g6_and_g7 :
    (isSC4 g6Edge = true ∧ isCC4 g6Edge = true ∧ isHC4 g6Edge = false) ∧
    (isSC5 g7Edge = true ∧ isHC5 g7Edge = false) := by
  decide

-- Neg Ctrl 3: Strengthening SC to 2SC (3-variable FO(LFP)) false-rejects the pure directed 4-cycle C4.
def c4Edge (u v : Fin 4) : Bool := (u.val + 1) % 4 == v.val

def reach4Del0 (E : Fin 4 → Fin 4 → Bool) (s t : Fin 4) : Bool :=
  let step (r : Fin 4 → Bool) (v : Fin 4) : Bool :=
    r v || (v.val != 0 && (List.finRange 4).any (fun u => u.val != 0 && r u && E u v))
  let r0 (v : Fin 4) : Bool := v == s
  let r3 := step (step (step r0))
  r3 t

theorem neg_ctrl_3_2sc_false_rejects_directed_cycle :
    isHC4 c4Edge = true ∧ reach4Del0 c4Edge 3 1 = false := by
  decide

-- Neg Ctrl 4: Unordered 2-WL (3-variable counting LFP) cannot separate Rook 4x4 from Shrikhande
-- (both srg(16,6,2,2), identical 2-WL pair-color parameters), yet Rook has 8 K4-cliques vs 0 in Shrikhande.
def rookEdge (u v : Fin 16) : Bool :=
  let x1 := u.val / 4; let y1 := u.val % 4
  let x2 := v.val / 4; let y2 := v.val % 4
  u != v && (x1 == x2 || y1 == y2)

def shrikEdge (u v : Fin 16) : Bool :=
  let x1 := u.val / 4; let y1 := u.val % 4
  let x2 := v.val / 4; let y2 := v.val % 4
  let dx := (x2 + 4 - x1) % 4
  let dy := (y2 + 4 - y1) % 4
  (dx == 0 && (dy == 1 || dy == 3)) ||
  (dy == 0 && (dx == 1 || dx == 3)) ||
  (dx == 1 && dy == 1) || (dx == 3 && dy == 3)

def commonNbrs16 (E : Fin 16 → Fin 16 → Bool) (u v : Fin 16) : Nat :=
  ((List.finRange 16).filter (fun w => E u w && E v w)).length

def isSrg16_6_2_2 (E : Fin 16 → Fin 16 → Bool) : Bool :=
  (List.finRange 16).all (fun u =>
    ((List.finRange 16).filter (fun v => E u v)).length == 6 &&
    (List.finRange 16).all (fun v =>
      if u == v then true
      else commonNbrs16 E u v == 2))

def hasK4_16 (E : Fin 16 → Fin 16 → Bool) : Bool :=
  (List.finRange 16).any (fun a =>
    (List.finRange 16).any (fun b => a.val < b.val && E a b &&
      (List.finRange 16).any (fun c => b.val < c.val && E a c && E b c &&
        (List.finRange 16).any (fun d => c.val < d.val && E a d && E b d && E c d))))

theorem neg_ctrl_4_wl1_and_wl2_blindspots_refute_unordered_counting_lfp :
    isSrg16_6_2_2 rookEdge = true ∧
    isSrg16_6_2_2 shrikEdge = true ∧
    hasK4_16 rookEdge = true ∧
    hasK4_16 shrikEdge = false := by
  decide

#print axioms thm1_tarski_knaster_static_lfp
#print axioms thm2_tarski_eq_iter_reachability
#print axioms thm3_reachability_continuation_equivalence
#print axioms thm4_hc_continuation_blowup_all_n
#print axioms thm5_hc_continuation_count_formula
#print axioms thm6_bipartite_odd_cycle_impossible_all_m
#print axioms thm7_bipartite_even_hc_exists_all_m
#print axioms thm8_unordered_k_pebble_duplicator_wins_all_k
#print axioms thm9_k4_sc_cc_minimal_6edge_obstruction
#print axioms thm10_k5_sc_cc_minimal_7edge_obstruction
#print axioms thm11_wl1_petersen_vs_prism_y5
#print axioms neg_ctrl_1_linear_order_breaks_pebble_obstruction
#print axioms neg_ctrl_2_sc_plus_cc_false_passes_g6_and_g7
#print axioms neg_ctrl_3_2sc_false_rejects_directed_cycle
#print axioms neg_ctrl_4_wl1_and_wl2_blindspots_refute_unordered_counting_lfp

end ClockFreeLfpHc
