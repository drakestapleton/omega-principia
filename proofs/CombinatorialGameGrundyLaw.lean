/-
  Track 16: Exact Combinatorial Game Theory Formalization (Standalone Zero-Mathlib Lean 4)
  Covers:
    1. Universal Bouton's Nim Theorem for ALL finite heap lists `L : List Nat`
    2. Universal Sprague-Grundy Disjunctive-Sum Theorem for ALL finite well-founded impartial games
    3. Universal Golden-Ratio Beatty Partition Theorem (zero-float integer proof via irrationality of sqrt(5))
    4. Universal Wythoff P-Position Characterization & Uniqueness Theorem for ALL `(x, y) : Nat × Nat`
    5. Universal Subtraction-Game Periodicity (`{1,3,4}` p=7, `{1,2,5}` p=3, `{1,4,5}` p=8, `{1,3,6}` p=9, `{2,4,7}` p=3)
    6. Universal Guy-Smith Octal-Game Periodicity Theorem + Kernel-Verified Exact Tables for
       Kayles (`0.77`, p=12, n0=71), Dawson's Chess (`0.137`, p=34, n0=52), Dawson's Kayles (`0.07`, p=34, n0=53)
    7. 18 Broken-Model Negative Control Theorems (`neg_ctrl_*`)
-/

namespace CombinatorialGameGrundyLaw

/-! ## Section 0: Core Strong Induction & Nat Helpers (Zero Mathlib) -/

theorem strongNatInd {P : Nat → Prop}
    (step : ∀ n : Nat, (∀ m : Nat, m < n → P m) → P n) : ∀ n : Nat, P n := by
  have aux : ∀ (B n : Nat), n ≤ B → P n := by
    intro B
    induction B with
    | zero =>
      intro n hle
      have h0 : n = 0 := by omega
      subst h0
      exact step 0 (fun m hm => by omega)
    | succ B ih =>
      intro n hle
      exact step n (fun m hm => ih m (by omega))
  intro n
  exact aux n n (Nat.le_refl n)

theorem le_sqrt_of_sq_le {a x : Nat} (h : a * a ≤ x) : a ≤ Nat.sqrt x := by
  have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  by_cases hle : a ≤ Nat.sqrt x
  · exact hle
  · have hge : Nat.sqrt x + 1 ≤ a := by omega
    have hsq : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ a * a := Nat.mul_le_mul hge hge
    omega

theorem mul_sq_assoc (c x : Nat) : (c * x) * (c * x) = (c * c) * (x * x) := by
  calc (c * x) * (c * x) = c * (x * (c * x)) := Nat.mul_assoc c x (c * x)
    _ = c * (c * (x * x)) := by rw [Nat.mul_left_comm x c x]
    _ = (c * c) * (x * x) := (Nat.mul_assoc c c (x * x)).symm

theorem mod5_sq_zero {r : Nat} (hr : r < 5) (h : r * r % 5 = 0) : r = 0 := by
  match r with
  | 0 => rfl
  | 1 | 2 | 3 | 4 => simp at h
  | n + 5 => omega

/-! ## Section 1: Bitwise XOR & Highest-Set-Bit Algebra (Zero Mathlib) -/

theorem xor_comm_nat (a b : Nat) : a ^^^ b = b ^^^ a :=
  Nat.xor_comm a b

theorem xor_assoc_nat (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) :=
  Nat.xor_assoc a b c

theorem xor_self_nat (a : Nat) : a ^^^ a = 0 :=
  Nat.xor_self a

theorem xor_zero_nat (a : Nat) : a ^^^ 0 = a :=
  Nat.xor_zero a

theorem zero_xor_nat (a : Nat) : 0 ^^^ a = a :=
  Nat.zero_xor a

theorem xor_cancel_right_nat (a b c : Nat) (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 : (a ^^^ c) ^^^ c = (b ^^^ c) ^^^ c := congrArg (· ^^^ c) h
  rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_zero] at h1
  exact h1

theorem xor_cancel_left_nat (a b c : Nat) (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b] at h
  exact xor_cancel_right_nat a b c h

theorem xor_eq_zero_iff_eq (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply xor_cancel_right_nat a b b
    rw [Nat.xor_self]
    exact h
  · intro h
    rw [h, Nat.xor_self]

theorem exists_highest_bit (s : Nat) (hs : s ≠ 0) :
    ∃ k : Nat, s.testBit k = true ∧ ∀ j : Nat, j > k → s.testBit j = false := by
  revert hs
  refine strongNatInd (P := fun n => n ≠ 0 → ∃ k, n.testBit k = true ∧ ∀ j, j > k → n.testBit j = false) ?_ s
  intro n ih hn
  by_cases hq : n / 2 = 0
  · refine ⟨0, ?_, ?_⟩
    · have hn1 : n = 1 := by omega
      subst hn1
      decide
    · intro j hj
      have hn1 : n = 1 := by omega
      subst hn1
      cases j with
      | zero => omega
      | succ j' =>
        rw [Nat.testBit_succ]
        simp
  · have hlt : n / 2 < n := by omega
    obtain ⟨k', hk', hhi'⟩ := ih (n / 2) hlt hq
    refine ⟨k' + 1, ?_, ?_⟩
    · rw [Nat.testBit_succ]
      exact hk'
    · intro j hj
      cases j with
      | zero => omega
      | succ j' =>
        rw [Nat.testBit_succ]
        exact hhi' j' (by omega)

theorem lt_of_highest_diff_bit :
    ∀ (k a b : Nat),
      a.testBit k = false →
      b.testBit k = true →
      (∀ j : Nat, j > k → a.testBit j = b.testBit j) →
      a < b
  | 0, a, b, ha, hb, hhi => by
    have hdiv : a / 2 = b / 2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      have hj := hhi (j + 1) (by omega)
      rw [Nat.testBit_succ, Nat.testBit_succ] at hj
      exact hj
    have ha0 : a % 2 = 0 := by
      rw [Nat.testBit_zero] at ha
      have hne : a % 2 ≠ 1 := by
        intro h1; rw [h1] at ha; cases ha
      omega
    have hb0 : b % 2 = 1 := by
      rw [Nat.testBit_zero] at hb
      have : decide (b % 2 = 1) = true := by simpa using hb
      exact of_decide_eq_true this
    omega
  | k + 1, a, b, ha, hb, hhi => by
    rw [Nat.testBit_succ] at ha hb
    have hlt_div : a / 2 < b / 2 := by
      apply lt_of_highest_diff_bit k (a / 2) (b / 2) ha hb
      intro j hj
      have hj' := hhi (j + 1) (by omega)
      rw [Nat.testBit_succ, Nat.testBit_succ] at hj'
      exact hj'
    omega

theorem xor_lt_of_msb {h s k : Nat}
    (hs_k : s.testBit k = true)
    (hs_hi : ∀ j : Nat, j > k → s.testBit j = false)
    (hh_k : h.testBit k = true) :
    (h ^^^ s) < h := by
  apply lt_of_highest_diff_bit k (h ^^^ s) h
  · rw [Nat.testBit_xor, hh_k, hs_k]
    rfl
  · exact hh_k
  · intro j hj
    rw [Nat.testBit_xor, hs_hi j hj, Bool.xor_false]

theorem lt_msb_bits {w v k : Nat}
    (hlt : w < v)
    (hdiff : (w ^^^ v).testBit k = true)
    (hhi : ∀ j : Nat, j > k → (w ^^^ v).testBit j = false) :
    w.testBit k = false ∧ v.testBit k = true := by
  have heq_hi : ∀ j : Nat, j > k → w.testBit j = v.testBit j := by
    intro j hj
    have h0 := hhi j hj
    rw [Nat.testBit_xor] at h0
    cases hwj : w.testBit j <;> cases hvj : v.testBit j <;> simp_all
  rw [Nat.testBit_xor] at hdiff
  cases hwk : w.testBit k <;> cases hvk : v.testBit k
  · simp_all
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hgt : v < w := lt_of_highest_diff_bit k v w hvk hwk (fun j hj => (heq_hi j hj).symm)
    omega
  · simp_all

/-! ## Section 2: Universal Bouton's Nim Theorem (ALL `L : List Nat`) -/

def nimSum : List Nat → Nat
  | [] => 0
  | h :: t => h ^^^ nimSum t

inductive NimMove : List Nat → List Nat → Prop where
  | head {h h' : Nat} {t : List Nat} : h' < h → NimMove (h :: t) (h' :: t)
  | tail {h : Nat} {t t' : List Nat} : NimMove t t' → NimMove (h :: t) (h :: t')

theorem nimSum_nil : nimSum [] = 0 := rfl

theorem nimSum_singleton (n : Nat) : nimSum [n] = n := by
  simp [nimSum]

theorem nimSum_pair_equal (n : Nat) : nimSum [n, n] = 0 := by
  simp [nimSum]

theorem nimSum_append (L1 L2 : List Nat) : nimSum (L1 ++ L2) = nimSum L1 ^^^ nimSum L2 := by
  induction L1 with
  | nil => simp [nimSum]
  | cons h t ih =>
    simp [nimSum, ih, Nat.xor_assoc]

theorem nimMove_changes_nimSum {L L' : List Nat} (hm : NimMove L L') :
    nimSum L' ≠ nimSum L := by
  induction hm with
  | head hlt =>
    intro heq
    simp only [nimSum] at heq
    have hh := xor_cancel_right_nat _ _ _ heq
    omega
  | tail _ ih =>
    intro heq
    simp only [nimSum] at heq
    exact ih (xor_cancel_left_nat _ _ _ heq)

/-- Universal Bouton Part 1: from any zero nim-sum position, EVERY legal move leaves nonzero nim-sum. -/
theorem nim_zero_all_moves_nonzero {L L' : List Nat}
    (hz : nimSum L = 0) (hm : NimMove L L') : nimSum L' ≠ 0 := by
  rw [← hz]
  exact nimMove_changes_nimSum hm

theorem exists_heap_with_bit {L : List Nat} {k : Nat}
    (hb : (nimSum L).testBit k = true) :
    ∃ h : Nat, h ∈ L ∧ h.testBit k = true := by
  induction L with
  | nil =>
    simp [nimSum] at hb
  | cons h t ih =>
    simp only [nimSum, Nat.testBit_xor] at hb
    cases hh : h.testBit k
    · rw [hh, Bool.false_xor] at hb
      obtain ⟨x, hxmem, hxbit⟩ := ih hb
      exact ⟨x, List.mem_cons_of_mem h hxmem, hxbit⟩
    · exact ⟨h, List.mem_cons_self, hh⟩

theorem nim_exists_xor_move {L : List Nat} {s k : Nat}
    (hs_k : s.testBit k = true)
    (hs_hi : ∀ j : Nat, j > k → s.testBit j = false)
    (hex : ∃ h : Nat, h ∈ L ∧ h.testBit k = true) :
    ∃ L' : List Nat, NimMove L L' ∧ nimSum L' = nimSum L ^^^ s := by
  induction L with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex
    cases hmem
  | cons h t ih =>
    cases hh : h.testBit k
    · have hex' : ∃ x : Nat, x ∈ t ∧ x.testBit k = true := by
        obtain ⟨x, hxmem, hxbit⟩ := hex
        rcases List.mem_cons.mp hxmem with rfl | hxt
        · rw [hh] at hxbit; cases hxbit
        · exact ⟨x, hxt, hxbit⟩
      obtain ⟨t', hmt, hst⟩ := ih hex'
      refine ⟨h :: t', NimMove.tail hmt, ?_⟩
      simp only [nimSum, hst, Nat.xor_assoc]
    · have hlt : (h ^^^ s) < h := xor_lt_of_msb hs_k hs_hi hh
      refine ⟨(h ^^^ s) :: t, NimMove.head hlt, ?_⟩
      simp only [nimSum]
      rw [Nat.xor_assoc, Nat.xor_comm s (nimSum t), ← Nat.xor_assoc]

/-- Universal Bouton Part 2: from ANY nonzero nim-sum position, there EXISTS a legal move to nim-sum 0. -/
theorem nim_nonzero_exists_zero_move (L : List Nat) (hnz : nimSum L ≠ 0) :
    ∃ L' : List Nat, NimMove L L' ∧ nimSum L' = 0 := by
  obtain ⟨k, hk, hhi⟩ := exists_highest_bit (nimSum L) hnz
  have hex := exists_heap_with_bit hk
  obtain ⟨L', hm, hs⟩ := nim_exists_xor_move hk hhi hex
  rw [Nat.xor_self] at hs
  exact ⟨L', hm, hs⟩

/-! ## Section 3: Universal Sprague-Grundy Disjunctive-Sum Theorem -/

def mexAux (xs : List Nat) (cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 => if cur ∈ xs then mexAux xs (cur + 1) fuel else cur

def mex (xs : List Nat) : Nat :=
  mexAux xs 0 (xs.length + 1)

theorem mexAux_ge (xs : List Nat) : ∀ (fuel cur : Nat), cur ≤ mexAux xs cur fuel
  | 0, _ => Nat.le_refl _
  | fuel + 1, cur => by
    unfold mexAux
    split
    · exact Nat.le_trans (Nat.le_succ cur) (mexAux_ge xs fuel (cur + 1))
    · exact Nat.le_refl cur

theorem lt_mexAux_mem (xs : List Nat) :
    ∀ (fuel cur v : Nat), cur ≤ v → v < mexAux xs cur fuel → v ∈ xs
  | 0, cur, v, hle, hlt => by
    unfold mexAux at hlt
    omega
  | fuel + 1, cur, v, hle, hlt => by
    unfold mexAux at hlt
    split at hlt
    · rename_i hmem
      by_cases heq : v = cur
      · subst heq; exact hmem
      · exact lt_mexAux_mem xs fuel (cur + 1) v (by omega) hlt
    · omega

theorem nodup_pigeonhole :
    ∀ (ys zs : List Nat), ys.Nodup → zs.length < ys.length → ∃ v : Nat, v ∈ ys ∧ v ∉ zs
  | [], zs, _, hlt => by simp at hlt
  | y :: ys', zs, hnd, hlt => by
    by_cases hy : y ∈ zs
    · have hnd' : ys'.Nodup := (List.nodup_cons.mp hnd).2
      have hnot_y : y ∉ ys' := (List.nodup_cons.mp hnd).1
      have hlen_er : (zs.erase y).length < ys'.length := by
        have her : (zs.erase y).length = zs.length - 1 := List.length_erase_of_mem hy
        have hpos : zs.length ≥ 1 := by
          cases zs with
          | nil => cases hy
          | cons _ _ => simp
        simp only [List.length_cons] at hlt
        omega
      obtain ⟨v, hv_ys, hv_not⟩ := nodup_pigeonhole ys' (zs.erase y) hnd' hlen_er
      refine ⟨v, List.mem_cons_of_mem y hv_ys, ?_⟩
      intro hv_zs
      have hne : v ≠ y := fun h => hnot_y (h ▸ hv_ys)
      exact hv_not ((List.mem_erase_of_ne hne).mpr hv_zs)
    · exact ⟨y, List.mem_cons_self, hy⟩

theorem mexAux_not_mem (xs : List Nat) :
    ∀ (fuel cur : Nat), (∃ v : Nat, cur ≤ v ∧ v < cur + fuel ∧ v ∉ xs) → mexAux xs cur fuel ∉ xs
  | 0, _, ⟨_, h1, h2, _⟩ => by omega
  | fuel + 1, cur, ⟨v, hv1, hv2, hv_not⟩ => by
    unfold mexAux
    split
    · rename_i hcur
      have hne : v ≠ cur := fun h => hv_not (h ▸ hcur)
      exact mexAux_not_mem xs fuel (cur + 1) ⟨v, by omega, by omega, hv_not⟩
    · rename_i hcur
      exact hcur

theorem mex_not_mem (xs : List Nat) : mex xs ∉ xs := by
  unfold mex
  apply mexAux_not_mem
  have hnd : (List.range' 0 (xs.length + 1)).Nodup := List.nodup_range'
  have hlt : xs.length < (List.range' 0 (xs.length + 1)).length := by
    rw [List.length_range']; omega
  obtain ⟨v, hv_mem, hv_not⟩ := nodup_pigeonhole (List.range' 0 (xs.length + 1)) xs hnd hlt
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_range'.mp hv_mem
  exact ⟨v, by omega, by omega, hv_not⟩

theorem lt_mex_mem (xs : List Nat) {v : Nat} (hlt : v < mex xs) : v ∈ xs :=
  lt_mexAux_mem xs (xs.length + 1) 0 v (Nat.zero_le v) hlt

theorem eq_mex_of_spec {xs : List Nat} {g : Nat}
    (hnot : g ∉ xs) (hlt : ∀ v : Nat, v < g → v ∈ xs) : g = mex xs := by
  have hle1 : g ≤ mex xs := by
    by_cases h : g ≤ mex xs
    · exact h
    · exact False.elim (mex_not_mem xs (hlt (mex xs) (by omega)))
  have hle2 : mex xs ≤ g := by
    by_cases h : mex xs ≤ g
    · exact h
    · exact False.elim (hnot (lt_mex_mem xs (by omega)))
  omega

/-- Finite well-founded impartial game tree (canonical model of ALL finite impartial games). -/
inductive IGame : Type where
  | mk (moves : List IGame) : IGame

def IGame.moves : IGame → List IGame
  | .mk ms => ms

mutual
  def grundy : IGame → Nat
    | .mk ms => mex (grundyList ms)

  def grundyList : List IGame → List Nat
    | [] => []
    | g :: gs => grundy g :: grundyList gs
end

theorem grundyList_eq_map (ms : List IGame) : grundyList ms = ms.map grundy := by
  induction ms with
  | nil => rfl
  | cons g gs ih => simp [grundyList, ih]

theorem grundy_eq_mex (g : IGame) : grundy g = mex (g.moves.map grundy) := by
  cases g with
  | mk ms => simp [grundy, IGame.moves, grundyList_eq_map]

theorem sizeOf_mem_moves {g' : IGame} {ms : List IGame} (h : g' ∈ ms) :
    sizeOf g' < sizeOf (IGame.mk ms) := by
  have h1 : sizeOf g' < sizeOf ms := List.sizeOf_lt_of_mem h
  simp only [IGame.mk.sizeOf_spec]
  omega

def IGame.sum (g1 g2 : IGame) : IGame :=
  match g1, g2 with
  | .mk ms1, .mk ms2 =>
      .mk (ms1.attach.map (fun ⟨g1', h1⟩ =>
              have : sizeOf g1' < sizeOf (IGame.mk ms1) := sizeOf_mem_moves h1
              IGame.sum g1' (.mk ms2)) ++
           ms2.attach.map (fun ⟨g2', h2⟩ =>
              have : sizeOf g2' < sizeOf (IGame.mk ms2) := sizeOf_mem_moves h2
              IGame.sum (.mk ms1) g2'))
termination_by sizeOf g1 + sizeOf g2

theorem sum_mk_eq (ms1 ms2 : List IGame) :
    IGame.sum (.mk ms1) (.mk ms2) =
      .mk (ms1.attach.map (fun ⟨g1', _⟩ => IGame.sum g1' (.mk ms2)) ++
           ms2.attach.map (fun ⟨g2', _⟩ => IGame.sum (.mk ms1) g2')) := by
  conv => lhs; unfold IGame.sum

theorem mem_sum_moves_iff (g1 g2 h : IGame) :
    h ∈ (IGame.sum g1 g2).moves ↔
      (∃ g1' ∈ g1.moves, h = IGame.sum g1' g2) ∨
      (∃ g2' ∈ g2.moves, h = IGame.sum g1 g2') := by
  cases g1 with
  | mk ms1 =>
    cases g2 with
    | mk ms2 =>
      rw [sum_mk_eq]
      simp only [IGame.moves, List.mem_append, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro (⟨g1', h1, rfl⟩ | ⟨g2', h2, rfl⟩)
        · exact Or.inl ⟨g1', h1, rfl⟩
        · exact Or.inr ⟨g2', h2, rfl⟩
      · rintro (⟨g1', h1, rfl⟩ | ⟨g2', h2, rfl⟩)
        · exact Or.inl ⟨g1', h1, rfl⟩
        · exact Or.inr ⟨g2', h2, rfl⟩

/-- Universal Sprague-Grundy Disjunctive-Sum Theorem:
    For ALL finite well-founded impartial games g1, g2, grundy (g1 + g2) = grundy g1 ^^^ grundy g2. -/
theorem sprague_grundy_sum (g1 g2 : IGame) :
    grundy (IGame.sum g1 g2) = grundy g1 ^^^ grundy g2 := by
  have main : ∀ (N : Nat) (a b : IGame), sizeOf a + sizeOf b ≤ N →
      grundy (IGame.sum a b) = grundy a ^^^ grundy b := by
    intro N
    induction N with
    | zero =>
      intro a b hle
      cases a; simp at hle
    | succ N ih =>
      intro a b hle
      rw [grundy_eq_mex (IGame.sum a b)]
      symm
      apply eq_mex_of_spec
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨h, hh_mv, hh_eq⟩ := hmem
        rcases (mem_sum_moves_iff a b h).mp hh_mv with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
        · have hsz : sizeOf a' < sizeOf a := by cases a; exact sizeOf_mem_moves ha'
          have hih := ih a' b (by omega)
          rw [hih] at hh_eq
          have heq : grundy a' = grundy a := xor_cancel_right_nat _ _ _ hh_eq
          have hnot := mex_not_mem (a.moves.map grundy)
          rw [← grundy_eq_mex a] at hnot
          exact hnot (List.mem_map.mpr ⟨a', ha', heq⟩)
        · have hsz : sizeOf b' < sizeOf b := by cases b; exact sizeOf_mem_moves hb'
          have hih := ih a b' (by omega)
          rw [hih] at hh_eq
          have heq : grundy b' = grundy b := xor_cancel_left_nat _ _ _ hh_eq
          have hnot := mex_not_mem (b.moves.map grundy)
          rw [← grundy_eq_mex b] at hnot
          exact hnot (List.mem_map.mpr ⟨b', hb', heq⟩)
      · intro w hwlt
        let v := grundy a ^^^ grundy b
        let d := w ^^^ v
        have hdnz : d ≠ 0 := by
          intro h0
          have hweq := (xor_eq_zero_iff_eq w v).mp h0
          omega
        obtain ⟨k, hk, hhi⟩ := exists_highest_bit d hdnz
        have ⟨_, hvk⟩ := lt_msb_bits hwlt hk hhi
        have hv_xor : (grundy a ^^^ grundy b).testBit k = true := hvk
        rw [Nat.testBit_xor] at hv_xor
        cases hak : (grundy a).testBit k
        · rw [hak, Bool.false_xor] at hv_xor
          have hlt_b : (grundy b ^^^ d) < grundy b := xor_lt_of_msb hk hhi hv_xor
          have hlt_b' : (grundy b ^^^ d) < mex (b.moves.map grundy) := by
            rw [← grundy_eq_mex b]; exact hlt_b
          have hmem_b := lt_mex_mem (b.moves.map grundy) hlt_b'
          rw [List.mem_map] at hmem_b
          obtain ⟨b', hb', hgb'⟩ := hmem_b
          have hsz : sizeOf b' < sizeOf b := by cases b; exact sizeOf_mem_moves hb'
          have hih := ih a b' (by omega)
          rw [List.mem_map]
          refine ⟨IGame.sum a b', (mem_sum_moves_iff a b _).mpr (Or.inr ⟨b', hb', rfl⟩), ?_⟩
          rw [hih, hgb']
          change grundy a ^^^ (grundy b ^^^ (w ^^^ (grundy a ^^^ grundy b))) = w
          rw [Nat.xor_comm w (grundy a ^^^ grundy b)]
          rw [← Nat.xor_assoc (grundy a) (grundy b)]
          rw [← Nat.xor_assoc (grundy a ^^^ grundy b) (grundy a ^^^ grundy b) w]
          rw [Nat.xor_self, Nat.zero_xor]
        · have hlt_a : (grundy a ^^^ d) < grundy a := xor_lt_of_msb hk hhi hak
          have hlt_a' : (grundy a ^^^ d) < mex (a.moves.map grundy) := by
            rw [← grundy_eq_mex a]; exact hlt_a
          have hmem_a := lt_mex_mem (a.moves.map grundy) hlt_a'
          rw [List.mem_map] at hmem_a
          obtain ⟨a', ha', hga'⟩ := hmem_a
          have hsz : sizeOf a' < sizeOf a := by cases a; exact sizeOf_mem_moves ha'
          have hih := ih a' b (by omega)
          rw [List.mem_map]
          refine ⟨IGame.sum a' b, (mem_sum_moves_iff a b _).mpr (Or.inl ⟨a', ha', rfl⟩), ?_⟩
          rw [hih, hga']
          change (grundy a ^^^ (w ^^^ (grundy a ^^^ grundy b))) ^^^ grundy b = w
          rw [Nat.xor_comm (grundy a ^^^ (w ^^^ (grundy a ^^^ grundy b))) (grundy b)]
          rw [← Nat.xor_assoc (grundy b) (grundy a)]
          rw [Nat.xor_comm (grundy b) (grundy a)]
          rw [Nat.xor_comm w (grundy a ^^^ grundy b)]
          rw [← Nat.xor_assoc (grundy a ^^^ grundy b) (grundy a ^^^ grundy b) w]
          rw [Nat.xor_self, Nat.zero_xor]
  exact main (sizeOf g1 + sizeOf g2) g1 g2 (Nat.le_refl _)

theorem sprague_grundy_sum_comm (g1 g2 : IGame) :
    grundy (IGame.sum g1 g2) = grundy (IGame.sum g2 g1) := by
  rw [sprague_grundy_sum, sprague_grundy_sum, Nat.xor_comm]

theorem sprague_grundy_self_zero (g : IGame) :
    grundy (IGame.sum g g) = 0 := by
  rw [sprague_grundy_sum, Nat.xor_self]

/-- Inductive P/N position predicate for any finite impartial game. -/
def isP : IGame → Bool
  | .mk ms => isPList ms
where
  isPList : List IGame → Bool
  | [] => true
  | g :: gs => if isP g then false else isPList gs

theorem isP_iff_all_moves_not_isP (g : IGame) :
    isP g = true ↔ ∀ g' ∈ g.moves, isP g' = false := by
  cases g with
  | mk ms =>
    simp only [isP, IGame.moves]
    induction ms with
    | nil => simp [isP.isPList]
    | cons h t ih =>
      simp only [isP.isPList, List.mem_cons]
      cases hh : isP h
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · intro hall g' hg'
          rcases hg' with rfl | hgt
          · exact hh
          · exact hall g' hgt
        · intro hall g' hgt
          exact hall g' (Or.inr hgt)
      · simp only [↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        have hfalse := hall h (Or.inl rfl)
        rw [hh] at hfalse
        cases hfalse

/-- Universal equivalence: `isP g = true ↔ grundy g = 0`. -/
theorem isP_iff_grundy_zero (g : IGame) : isP g = true ↔ grundy g = 0 := by
  have main : ∀ (N : Nat) (x : IGame), sizeOf x ≤ N → (isP x = true ↔ grundy x = 0) := by
    intro N
    induction N with
    | zero => intro x hle; cases x; simp at hle
    | succ N ih =>
      intro x hle
      rw [isP_iff_all_moves_not_isP, grundy_eq_mex]
      constructor
      · intro hall
        symm
        apply eq_mex_of_spec
        · intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨g', hg', hgz⟩ := hmem
          have hsz : sizeOf g' < sizeOf x := by cases x; exact sizeOf_mem_moves hg'
          have hpg' : isP g' = true := (ih g' (by omega)).mpr hgz
          have hf := hall g' hg'
          rw [hpg'] at hf
          cases hf
        · intro v hv; omega
      · intro hz g' hg'
        have hsz : sizeOf g' < sizeOf x := by cases x; exact sizeOf_mem_moves hg'
        cases hp : isP g'
        · rfl
        · exfalso
          have hgz : grundy g' = 0 := (ih g' (by omega)).mp hp
          have hnot := mex_not_mem (x.moves.map grundy)
          rw [hz] at hnot
          exact hnot (List.mem_map.mpr ⟨g', hg', hgz⟩)
  exact main (sizeOf g) g (Nat.le_refl _)

/-- Nim heap of size n embedded as an `IGame`. -/
def nimHeap : Nat → IGame
  | 0 => .mk []
  | n + 1 => .mk (nimHeap n :: (nimHeap n).moves)

theorem mem_nimHeap_moves (n : Nat) :
    ∀ g' : IGame, g' ∈ (nimHeap n).moves ↔ ∃ k < n, g' = nimHeap k := by
  induction n with
  | zero =>
    intro g'
    simp [nimHeap, IGame.moves]
  | succ n ih =>
    intro g'
    have hstep : (nimHeap (n + 1)).moves = nimHeap n :: (nimHeap n).moves := rfl
    rw [hstep, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases heq : k = n
      · subst heq; exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, rfl⟩

/-- Every Nim heap of size n has Grundy value exactly n. -/
theorem grundy_nimHeap (n : Nat) : grundy (nimHeap n) = n := by
  refine strongNatInd (P := fun k => grundy (nimHeap k) = k) ?_ n
  intro k ih
  rw [grundy_eq_mex]
  symm
  apply eq_mex_of_spec
  · intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨g', hg', hge⟩ := hmem
    obtain ⟨m, hm, rfl⟩ := (mem_nimHeap_moves k g').mp hg'
    rw [ih m hm] at hge
    omega
  · intro v hv
    rw [List.mem_map]
    refine ⟨nimHeap v, (mem_nimHeap_moves k (nimHeap v)).mpr ⟨v, hv, rfl⟩, ih v hv⟩

theorem grundy_nimHeap_sum (a b : Nat) :
    grundy (IGame.sum (nimHeap a) (nimHeap b)) = a ^^^ b := by
  rw [sprague_grundy_sum, grundy_nimHeap, grundy_nimHeap]

/-! ## Section 4: Universal Golden-Ratio Beatty Partition Theorem (Zero Floats!) -/

/-- Exact irrationality of sqrt(5): for all p, q ∈ Nat with q > 0, p^2 ≠ 5 * q^2. -/
theorem sqrt5_irrational : ∀ (q p : Nat), q > 0 → p * p ≠ 5 * (q * q) := by
  intro q
  refine strongNatInd (P := fun q => ∀ p : Nat, q > 0 → p * p ≠ 5 * (q * q)) ?_ q
  intro q ih p hq heq
  have hp5 : p % 5 = 0 := by
    have hmod : (p * p) % 5 = 0 := by omega
    have hrem : (p % 5) * (p % 5) % 5 = 0 := by
      rw [← Nat.mul_mod]; exact hmod
    exact mod5_sq_zero (Nat.mod_lt p (by omega)) hrem
  let p' := p / 5
  have hp_eq : p = 5 * p' := by omega
  have hq_sq : q * q = 5 * (p' * p') := by
    rw [hp_eq, mul_sq_assoc 5 p'] at heq
    omega
  have hq5 : q % 5 = 0 := by
    have hmod : (q * q) % 5 = 0 := by omega
    have hrem : (q % 5) * (q % 5) % 5 = 0 := by
      rw [← Nat.mul_mod]; exact hmod
    exact mod5_sq_zero (Nat.mod_lt q (by omega)) hrem
  let q' := q / 5
  have hq_eq : q = 5 * q' := by omega
  have hq'_pos : q' > 0 := by omega
  have hq'_lt : q' < q := by omega
  have hrec : p' * p' = 5 * (q' * q') := by
    rw [hq_eq, mul_sq_assoc 5 q'] at hq_sq
    omega
  exact ih q' hq'_lt p' hq'_pos hrec

theorem sqrt5_strict_bounds (k : Nat) (hk : k ≥ 1) :
    Nat.sqrt (5 * k * k) * Nat.sqrt (5 * k * k) < 5 * k * k ∧
    5 * k * k < (Nat.sqrt (5 * k * k) + 1) * (Nat.sqrt (5 * k * k) + 1) := by
  have hle : Nat.sqrt (5 * k * k) * Nat.sqrt (5 * k * k) ≤ 5 * k * k := Nat.sqrt_le (5 * k * k)
  have hlt : 5 * k * k < (Nat.sqrt (5 * k * k) + 1) * (Nat.sqrt (5 * k * k) + 1) :=
    Nat.lt_succ_sqrt (5 * k * k)
  have hne : Nat.sqrt (5 * k * k) * Nat.sqrt (5 * k * k) ≠ 5 * k * k := by
    have h := sqrt5_irrational k (Nat.sqrt (5 * k * k)) (by omega)
    intro heq
    apply h
    rw [← Nat.mul_assoc]
    exact heq
  exact ⟨by omega, hlt⟩

/-- Zero-float exact integer predicate for `a = floor(n * phi)` where `phi = (1 + sqrt(5))/2`. -/
def IsFloorPhi (n a : Nat) : Prop :=
  (2 * a - n) * (2 * a - n) < 5 * n * n ∧ 5 * n * n < (2 * a - n + 2) * (2 * a - n + 2)

/-- Computable exact zero-float Beatty sequences for phi and phi^2. -/
def beattyA (n : Nat) : Nat := (n + Nat.sqrt (5 * n * n)) / 2
def beattyB (n : Nat) : Nat := beattyA n + n

theorem isFloorPhi_two_a_ge_n {n a : Nat} (hn : n ≥ 1) (h : IsFloorPhi n a) : n ≤ 2 * a := by
  by_cases hle : n ≤ 2 * a
  · exact hle
  · have hzero : 2 * a - n = 0 := by omega
    have hhi := h.2
    rw [hzero] at hhi
    have hnn : n * n ≥ 1 := Nat.mul_le_mul hn hn
    have h5 : 5 * n * n = 5 * (n * n) := Nat.mul_assoc 5 n n
    omega

theorem beattyA_spec (n : Nat) (hn : n ≥ 1) : IsFloorPhi n (beattyA n) := by
  have ⟨hlo, hhi⟩ := sqrt5_strict_bounds n hn
  let s := Nat.sqrt (5 * n * n)
  have hlo' : s * s < 5 * n * n := hlo
  have hhi' : 5 * n * n < (s + 1) * (s + 1) := hhi
  have hs_ge : n ≤ s := by
    apply le_sqrt_of_sq_le
    have h5 : 5 * n * n = 5 * (n * n) := Nat.mul_assoc 5 n n
    omega
  have h2a_le : 2 * beattyA n ≤ n + s := by simp only [beattyA]; omega
  have h2a_ge : n + s ≤ 2 * beattyA n + 1 := by simp only [beattyA]; omega
  have hd_le : 2 * beattyA n - n ≤ s := by omega
  have hd_ge : s + 1 ≤ 2 * beattyA n - n + 2 := by omega
  refine ⟨?_, ?_⟩
  · have hsq : (2 * beattyA n - n) * (2 * beattyA n - n) ≤ s * s := Nat.mul_le_mul hd_le hd_le
    omega
  · have hsq : (s + 1) * (s + 1) ≤ (2 * beattyA n - n + 2) * (2 * beattyA n - n + 2) :=
      Nat.mul_le_mul hd_ge hd_ge
    omega

theorem isFloorPhi_unique {n a1 a2 : Nat} (hn : n ≥ 1)
    (h1 : IsFloorPhi n a1) (h2 : IsFloorPhi n a2) : a1 = a2 := by
  have hg1 := isFloorPhi_two_a_ge_n hn h1
  have hg2 := isFloorPhi_two_a_ge_n hn h2
  cases Nat.lt_trichotomy a1 a2 with
  | inl hlt =>
    have hstep : 2 * a1 - n + 2 ≤ 2 * a2 - n := by omega
    have hsq := Nat.mul_le_mul hstep hstep
    have ha := h1.2
    have hb := h2.1
    omega
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt =>
      have hstep : 2 * a2 - n + 2 ≤ 2 * a1 - n := by omega
      have hsq := Nat.mul_le_mul hstep hstep
      have ha := h2.2
      have hb := h1.1
      omega

theorem isFloorPhi_iff {n a : Nat} (hn : n ≥ 1) : IsFloorPhi n a ↔ a = beattyA n := by
  constructor
  · intro h; exact isFloorPhi_unique hn h (beattyA_spec n hn)
  · intro h; subst h; exact beattyA_spec n hn

theorem beattyA_ge_n (n : Nat) : n ≤ beattyA n := by
  have hs_ge : n ≤ Nat.sqrt (5 * n * n) := by
    apply le_sqrt_of_sq_le
    have h5 : 5 * n * n = 5 * (n * n) := Nat.mul_assoc 5 n n
    omega
  simp only [beattyA]
  omega

theorem beattyA_pos {n : Nat} (hn : n ≥ 1) : beattyA n ≥ 1 :=
  Nat.le_trans hn (beattyA_ge_n n)

theorem beattyB_gt_beattyA {n : Nat} (hn : n ≥ 1) : beattyA n < beattyB n := by
  simp only [beattyB]; omega

/-- Exact integer counting functions for `{n ≥ 1 : beattyA n ≤ k}` and `{m ≥ 1 : beattyB m ≤ k}`. -/
def countA (k : Nat) : Nat := (Nat.sqrt (5 * (k + 1) * (k + 1)) - (k + 1)) / 2
def countB (k : Nat) : Nat := (3 * (k + 1) - Nat.sqrt (5 * (k + 1) * (k + 1)) - 1) / 2

theorem sqrt_5_eq_2 : Nat.sqrt 5 = 2 := by
  have h1 : 2 * 2 ≤ 5 := by decide
  have h2 : 5 < 3 * 3 := by decide
  have hle : 2 ≤ Nat.sqrt 5 := le_sqrt_of_sq_le h1
  have hlt : Nat.sqrt 5 < 3 := by
    cases Nat.lt_or_ge (Nat.sqrt 5) 3 with
    | inl h => exact h
    | inr hge =>
      have hsq : 3 * 3 ≤ Nat.sqrt 5 * Nat.sqrt 5 := Nat.mul_le_mul hge hge
      have hle2 : Nat.sqrt 5 * Nat.sqrt 5 ≤ 5 := Nat.sqrt_le 5
      omega
  omega

theorem countA_zero : countA 0 = 0 := by
  simp only [countA]
  have h5 : 5 * (0 + 1) * (0 + 1) = 5 := rfl
  rw [h5, sqrt_5_eq_2]

theorem countB_zero : countB 0 = 0 := by
  simp only [countB]
  have h5 : 5 * (0 + 1) * (0 + 1) = 5 := rfl
  rw [h5, sqrt_5_eq_2]

theorem sqrt5K_bounds_linear (K : Nat) (hK : K ≥ 1) :
    2 * K ≤ Nat.sqrt (5 * K * K) ∧ Nat.sqrt (5 * K * K) + 1 ≤ 3 * K := by
  have h5 : 5 * K * K = 5 * (K * K) := Nat.mul_assoc 5 K K
  have hlo : 2 * K ≤ Nat.sqrt (5 * K * K) := by
    apply le_sqrt_of_sq_le
    have h4 : (2 * K) * (2 * K) = 4 * (K * K) := mul_sq_assoc 2 K
    omega
  have hhi : Nat.sqrt (5 * K * K) + 1 ≤ 3 * K := by
    by_cases h : Nat.sqrt (5 * K * K) + 1 ≤ 3 * K
    · exact h
    · have hge : 3 * K ≤ Nat.sqrt (5 * K * K) := by omega
      have hsq : (3 * K) * (3 * K) ≤ Nat.sqrt (5 * K * K) * Nat.sqrt (5 * K * K) :=
        Nat.mul_le_mul hge hge
      have hle : Nat.sqrt (5 * K * K) * Nat.sqrt (5 * K * K) ≤ 5 * K * K := Nat.sqrt_le _
      have h9 : (3 * K) * (3 * K) = 9 * (K * K) := mul_sq_assoc 3 K
      have hKK : K * K ≥ 1 := Nat.mul_le_mul hK hK
      omega
  exact ⟨hlo, hhi⟩

/-- Exact counting sum identity: `countA k + countB k = k` for ALL `k : Nat`! -/
theorem countA_add_countB (k : Nat) : countA k + countB k = k := by
  have ⟨hlo, hhi⟩ := sqrt5K_bounds_linear (k + 1) (by omega)
  simp only [countA, countB]
  omega

/-- Clean Nat subtraction-square identity: `(X - Y)^2 + 2*X*Y = X^2 + Y^2` when `Y ≤ X`. -/
theorem sub_sq_add (X Y : Nat) (h : Y ≤ X) :
    (X - Y) * (X - Y) + 2 * (X * Y) = X * X + Y * Y := by
  have hsub : (X - Y) + Y = X := by omega
  have hexp : ((X - Y) + Y) * ((X - Y) + Y) = X * X := by rw [hsub]
  have hL : ((X - Y) + Y) * ((X - Y) + Y) =
      (X - Y) * (X - Y) + 2 * ((X - Y) * Y) + Y * Y := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm Y (X - Y)]
    omega
  have hM : (X - Y) * Y + Y * Y = X * Y := by
    rw [← Nat.add_mul, hsub]
  omega

/-- Algebraic helper for Beatty A inequality equivalence. -/
theorem beattyA_sq_equiv (K n : Nat) (hn_lt : n < 2 * K) :
    5 * n * n < (2 * K - n) * (2 * K - n) ↔ (2 * n + K) * (2 * n + K) < 5 * K * K := by
  have h1 := sub_sq_add (2 * K) n (by omega)
  have h2K : (2 * K) * (2 * K) = 4 * (K * K) := mul_sq_assoc 2 K
  have h2n : (2 * n) * (2 * n) = 4 * (n * n) := mul_sq_assoc 2 n
  have h2Kn : 2 * ((2 * K) * n) = 4 * (K * n) := by
    rw [Nat.mul_assoc 2 K n, ← Nat.mul_assoc 2 2 (K * n)]
  have hadd : (2 * n + K) * (2 * n + K) = 4 * (n * n) + 4 * (K * n) + K * K := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h2n]
    have ha : (2 * n) * K = 2 * (K * n) := by rw [Nat.mul_comm (2 * n) K, Nat.mul_left_comm]
    have hb : K * (2 * n) = 2 * (K * n) := by rw [Nat.mul_left_comm]
    omega
  have h5K : 5 * K * K = 5 * (K * K) := Nat.mul_assoc 5 K K
  have h5n : 5 * n * n = 5 * (n * n) := Nat.mul_assoc 5 n n
  omega

/-- Algebraic helper for Beatty B inequality equivalence. -/
theorem beattyB_sq_equiv (K m : Nat) (hm_lt : 3 * m < 2 * K) :
    5 * m * m < (2 * K - 3 * m) * (2 * K - 3 * m) ↔ 5 * K * K < (3 * K - 2 * m) * (3 * K - 2 * m) := by
  have h1 := sub_sq_add (2 * K) (3 * m) (by omega)
  have h2 := sub_sq_add (3 * K) (2 * m) (by omega)
  have h2K : (2 * K) * (2 * K) = 4 * (K * K) := mul_sq_assoc 2 K
  have h3K : (3 * K) * (3 * K) = 9 * (K * K) := mul_sq_assoc 3 K
  have h2m : (2 * m) * (2 * m) = 4 * (m * m) := mul_sq_assoc 2 m
  have h3m : (3 * m) * (3 * m) = 9 * (m * m) := mul_sq_assoc 3 m
  have h12a : 2 * ((2 * K) * (3 * m)) = 12 * (K * m) := by
    calc 2 * ((2 * K) * (3 * m)) = 2 * (2 * (K * (3 * m))) := by rw [Nat.mul_assoc 2 K (3 * m)]
      _ = 2 * (2 * (3 * (K * m))) := by rw [Nat.mul_left_comm K 3 m]
      _ = 12 * (K * m) := by omega
  have h12b : 2 * ((3 * K) * (2 * m)) = 12 * (K * m) := by
    calc 2 * ((3 * K) * (2 * m)) = 2 * (3 * (K * (2 * m))) := by rw [Nat.mul_assoc 3 K (2 * m)]
      _ = 2 * (3 * (2 * (K * m))) := by rw [Nat.mul_left_comm K 2 m]
      _ = 12 * (K * m) := by omega
  have h5K : 5 * K * K = 5 * (K * K) := Nat.mul_assoc 5 K K
  have h5m : 5 * m * m = 5 * (m * m) := Nat.mul_assoc 5 m m
  omega

/-- Exact square-comparison equivalence: `beattyA n ≤ k ↔ n ≤ countA k` for all `n ≥ 1`. -/
theorem beattyA_le_iff (n k : Nat) (hn : n ≥ 1) : beattyA n ≤ k ↔ n ≤ countA k := by
  have ⟨hs_lo, hs_hi⟩ := sqrt5_strict_bounds (k + 1) (by omega)
  have ⟨hs_2K, hs_3K⟩ := sqrt5K_bounds_linear (k + 1) (by omega)
  have hsp := beattyA_spec n hn
  have h2a_ge := isFloorPhi_two_a_ge_n hn hsp
  constructor
  · intro hle
    have h2 : 2 * beattyA n - n + 2 ≤ 2 * (k + 1) - n := by omega
    have hlt_n : n < 2 * (k + 1) := by omega
    have hsq := Nat.mul_le_mul h2 h2
    have hgt5 : 5 * n * n < (2 * (k + 1) - n) * (2 * (k + 1) - n) := Nat.lt_of_lt_of_le hsp.2 hsq
    have hkey : (2 * n + (k + 1)) * (2 * n + (k + 1)) < 5 * (k + 1) * (k + 1) :=
      (beattyA_sq_equiv (k + 1) n hlt_n).mp hgt5
    have hle_s : 2 * n + (k + 1) ≤ Nat.sqrt (5 * (k + 1) * (k + 1)) := by
      by_cases h : 2 * n + (k + 1) ≤ Nat.sqrt (5 * (k + 1) * (k + 1))
      · exact h
      · have hge : Nat.sqrt (5 * (k + 1) * (k + 1)) + 1 ≤ 2 * n + (k + 1) := by omega
        have hsq2 := Nat.mul_le_mul hge hge
        omega
    simp only [countA]
    omega
  · intro hle
    simp only [countA] at hle
    have h2nK : 2 * n + (k + 1) ≤ Nat.sqrt (5 * (k + 1) * (k + 1)) := by omega
    have hsq : (2 * n + (k + 1)) * (2 * n + (k + 1)) ≤
        Nat.sqrt (5 * (k + 1) * (k + 1)) * Nat.sqrt (5 * (k + 1) * (k + 1)) :=
      Nat.mul_le_mul h2nK h2nK
    have hkey : (2 * n + (k + 1)) * (2 * n + (k + 1)) < 5 * (k + 1) * (k + 1) :=
      Nat.lt_of_le_of_lt hsq hs_lo
    have hlt_n : n < 2 * (k + 1) := by omega
    have hgt5 : 5 * n * n < (2 * (k + 1) - n) * (2 * (k + 1) - n) :=
      (beattyA_sq_equiv (k + 1) n hlt_n).mpr hkey
    by_cases h : beattyA n ≤ k
    · exact h
    · have hge : 2 * (k + 1) - n ≤ 2 * beattyA n - n := by omega
      have hsq3 := Nat.mul_le_mul hge hge
      have hlo := hsp.1
      omega

/-- Exact square-comparison equivalence: `beattyB m ≤ k ↔ m ≤ countB k` for all `m ≥ 1`. -/
theorem beattyB_le_iff (m k : Nat) (hm : m ≥ 1) : beattyB m ≤ k ↔ m ≤ countB k := by
  have ⟨hs_lo, hs_hi⟩ := sqrt5_strict_bounds (k + 1) (by omega)
  have ⟨hs_2K, hs_3K⟩ := sqrt5K_bounds_linear (k + 1) (by omega)
  have hsp := beattyA_spec m hm
  have h2a_ge := isFloorPhi_two_a_ge_n hm hsp
  constructor
  · intro hle
    have ha_ge_m : m ≤ beattyA m := beattyA_ge_n m
    have h3m_lt_2K : 3 * m < 2 * (k + 1) := by simp only [beattyB] at hle; omega
    have h2 : 2 * beattyA m - m + 2 ≤ 2 * (k + 1) - 3 * m := by simp only [beattyB] at hle; omega
    have hsq := Nat.mul_le_mul h2 h2
    have hgt5 : 5 * m * m < (2 * (k + 1) - 3 * m) * (2 * (k + 1) - 3 * m) :=
      Nat.lt_of_lt_of_le hsp.2 hsq
    have hkey : 5 * (k + 1) * (k + 1) < (3 * (k + 1) - 2 * m) * (3 * (k + 1) - 2 * m) :=
      (beattyB_sq_equiv (k + 1) m h3m_lt_2K).mp hgt5
    have hge_s : Nat.sqrt (5 * (k + 1) * (k + 1)) + 1 ≤ 3 * (k + 1) - 2 * m := by
      by_cases h : Nat.sqrt (5 * (k + 1) * (k + 1)) + 1 ≤ 3 * (k + 1) - 2 * m
      · exact h
      · have hle_s : 3 * (k + 1) - 2 * m ≤ Nat.sqrt (5 * (k + 1) * (k + 1)) := by omega
        have hsq2 := Nat.mul_le_mul hle_s hle_s
        omega
    simp only [countB]
    omega
  · intro hle
    simp only [countB] at hle
    have hge_s : Nat.sqrt (5 * (k + 1) * (k + 1)) + 1 ≤ 3 * (k + 1) - 2 * m := by omega
    have hsq := Nat.mul_le_mul hge_s hge_s
    have hkey : 5 * (k + 1) * (k + 1) < (3 * (k + 1) - 2 * m) * (3 * (k + 1) - 2 * m) :=
      Nat.lt_of_lt_of_le hs_hi hsq
    have h3m_lt_2K : 3 * m < 2 * (k + 1) := by omega
    have hgt5 : 5 * m * m < (2 * (k + 1) - 3 * m) * (2 * (k + 1) - 3 * m) :=
      (beattyB_sq_equiv (k + 1) m h3m_lt_2K).mpr hkey
    by_cases h : beattyB m ≤ k
    · exact h
    · have hge : 2 * (k + 1) - 3 * m ≤ 2 * beattyA m - m := by simp only [beattyB] at h; omega
      have hsq3 := Nat.mul_le_mul hge hge
      have hlo := hsp.1
      omega

theorem countA_mono (k : Nat) : countA k ≤ countA (k + 1) := by
  by_cases hc : countA k = 0
  · omega
  · have hle : beattyA (countA k) ≤ k := (beattyA_le_iff (countA k) k (by omega)).mpr (Nat.le_refl _)
    exact (beattyA_le_iff (countA k) (k + 1) (by omega)).mp (by omega)

theorem countB_mono (k : Nat) : countB k ≤ countB (k + 1) := by
  by_cases hc : countB k = 0
  · omega
  · have hle : beattyB (countB k) ≤ k := (beattyB_le_iff (countB k) k (by omega)).mpr (Nat.le_refl _)
    exact (beattyB_le_iff (countB k) (k + 1) (by omega)).mp (by omega)

theorem beattyA_eq_iff {n k : Nat} (hn : n ≥ 1) (hk : k ≥ 1) :
    beattyA n = k ↔ countA (k - 1) < n ∧ n ≤ countA k := by
  constructor
  · intro heq
    have h1 : n ≤ countA k := (beattyA_le_iff n k hn).mp (by omega)
    have h2 : ¬ (n ≤ countA (k - 1)) := by
      intro hle
      have := (beattyA_le_iff n (k - 1) hn).mpr hle
      omega
    omega
  · intro ⟨hgt, hle⟩
    have h1 : beattyA n ≤ k := (beattyA_le_iff n k hn).mpr hle
    have h2 : ¬ (beattyA n ≤ k - 1) := by
      intro hle2
      have := (beattyA_le_iff n (k - 1) hn).mp hle2
      omega
    omega

theorem beattyB_eq_iff {m k : Nat} (hm : m ≥ 1) (hk : k ≥ 1) :
    beattyB m = k ↔ countB (k - 1) < m ∧ m ≤ countB k := by
  constructor
  · intro heq
    have h1 : m ≤ countB k := (beattyB_le_iff m k hm).mp (by omega)
    have h2 : ¬ (m ≤ countB (k - 1)) := by
      intro hle
      have := (beattyB_le_iff m (k - 1) hm).mpr hle
      omega
    omega
  · intro ⟨hgt, hle⟩
    have h1 : beattyB m ≤ k := (beattyB_le_iff m k hm).mpr hle
    have h2 : ¬ (beattyB m ≤ k - 1) := by
      intro hle2
      have := (beattyB_le_iff m (k - 1) hm).mp hle2
      omega
    omega

/-- Universal Golden-Ratio Beatty Disjointness: `beattyA n ≠ beattyB m` for ALL `n, m ≥ 1`! -/
theorem beatty_disjoint {n m : Nat} (hn : n ≥ 1) (hm : m ≥ 1) :
    beattyA n ≠ beattyB m := by
  intro heq
  let k := beattyA n
  have hk : k ≥ 1 := beattyA_pos hn
  have ⟨hA1, hA2⟩ := (beattyA_eq_iff hn hk).mp rfl
  have ⟨hB1, hB2⟩ := (beattyB_eq_iff hm hk).mp heq.symm
  have hsum1 := countA_add_countB (k - 1)
  have hsum2 := countA_add_countB k
  have hk' : k = (k - 1) + 1 := by omega
  have hmonoA : countA (k - 1) ≤ countA k := by rw [hk']; exact countA_mono (k - 1)
  have hmonoB : countB (k - 1) ≤ countB k := by rw [hk']; exact countB_mono (k - 1)
  omega

/-- Universal Golden-Ratio Beatty Completeness: EVERY integer `k ≥ 1` lies in `A ∪ B`! -/
theorem beatty_complete (k : Nat) (hk : k ≥ 1) :
    (∃ n : Nat, n ≥ 1 ∧ beattyA n = k) ∨ (∃ m : Nat, m ≥ 1 ∧ beattyB m = k) := by
  have hsum1 := countA_add_countB (k - 1)
  have hsum2 := countA_add_countB k
  have hk' : k = (k - 1) + 1 := by omega
  have hmonoA : countA (k - 1) ≤ countA k := by rw [hk']; exact countA_mono (k - 1)
  have hmonoB : countB (k - 1) ≤ countB k := by rw [hk']; exact countB_mono (k - 1)
  by_cases hA : countA (k - 1) < countA k
  · left
    refine ⟨countA k, by omega, ?_⟩
    exact (beattyA_eq_iff (by omega) hk).mpr ⟨hA, Nat.le_refl _⟩
  · right
    have hB : countB (k - 1) < countB k := by omega
    refine ⟨countB k, by omega, ?_⟩
    exact (beattyB_eq_iff (by omega) hk).mpr ⟨hB, Nat.le_refl _⟩

theorem beattyA_strict_mono {n1 n2 : Nat} (hn1 : n1 ≥ 1) (hlt : n1 < n2) :
    beattyA n1 < beattyA n2 := by
  cases Nat.lt_or_ge (beattyA n1) (beattyA n2) with
  | inl h => exact h
  | inr hle =>
    have h1 : n2 ≤ countA (beattyA n1) := (beattyA_le_iff n2 (beattyA n1) (by omega)).mp hle
    have h2 := (beattyA_eq_iff hn1 (beattyA_pos hn1)).mp rfl
    have hsum1 := countA_add_countB (beattyA n1 - 1)
    have hsum2 := countA_add_countB (beattyA n1)
    have hk' : beattyA n1 = (beattyA n1 - 1) + 1 := by have := beattyA_pos hn1; omega
    have hmonoB : countB (beattyA n1 - 1) ≤ countB (beattyA n1) := by
      rw [hk']; exact countB_mono (beattyA n1 - 1)
    omega

theorem beattyB_strict_mono {m1 m2 : Nat} (hm1 : m1 ≥ 1) (hlt : m1 < m2) :
    beattyB m1 < beattyB m2 := by
  have hA := beattyA_strict_mono hm1 hlt
  simp only [beattyB]
  omega

theorem beattyA_injective {n1 n2 : Nat} (hn1 : n1 ≥ 1) (hn2 : n2 ≥ 1)
    (heq : beattyA n1 = beattyA n2) : n1 = n2 := by
  cases Nat.lt_trichotomy n1 n2 with
  | inl h => have := beattyA_strict_mono hn1 h; omega
  | inr hge =>
    cases hge with
    | inl h => exact h
    | inr h => have := beattyA_strict_mono hn2 h; omega

theorem beattyB_injective {m1 m2 : Nat} (hm1 : m1 ≥ 1) (hm2 : m2 ≥ 1)
    (heq : beattyB m1 = beattyB m2) : m1 = m2 := by
  cases Nat.lt_trichotomy m1 m2 with
  | inl h => have := beattyB_strict_mono hm1 h; omega
  | inr hge =>
    cases hge with
    | inl h => exact h
    | inr h => have := beattyB_strict_mono hm2 h; omega

/-! ## Section 5: Universal Wythoff P-Position Characterization & Uniqueness -/

def WythoffMove (p q : Nat × Nat) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 < p.2) ∨
  (∃ d : Nat, d > 0 ∧ q.1 + d = p.1 ∧ q.2 + d = p.2)

def IsWythoffCold (p : Nat × Nat) : Prop :=
  (p.1 = 0 ∧ p.2 = 0) ∨
  (∃ n : Nat, n ≥ 1 ∧ ((p.1 = beattyA n ∧ p.2 = beattyB n) ∨
                       (p.1 = beattyB n ∧ p.2 = beattyA n)))

theorem wythoffCold_symm {x y : Nat} (h : IsWythoffCold (x, y)) : IsWythoffCold (y, x) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨n, hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨n, hn, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨n, hn, Or.inl ⟨rfl, rfl⟩⟩

theorem wythoffMove_symm {x1 y1 x2 y2 : Nat} (h : WythoffMove (x1, y1) (x2, y2)) :
    WythoffMove (y1, x1) (y2, x2) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨d, hd, h2, h1⟩)

theorem wythoffCold_unique_fst {x y1 y2 : Nat}
    (h1 : IsWythoffCold (x, y1)) (h2 : IsWythoffCold (x, y2)) : y1 = y2 := by
  rcases h1 with ⟨hx1, hy1⟩ | ⟨n1, hn1, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩
  · rcases h2 with ⟨_, hy2⟩ | ⟨n2, hn2, ⟨hx2, _⟩ | ⟨hx2, _⟩⟩
    · omega
    · have := beattyA_pos hn2; omega
    · have := beattyA_pos hn2; have := beattyB_gt_beattyA hn2; omega
  · rcases h2 with ⟨hx2, _⟩ | ⟨n2, hn2, ⟨hx2, hy2⟩ | ⟨hx2, _⟩⟩
    · have := beattyA_pos hn1; omega
    · have hn : n1 = n2 := beattyA_injective hn1 hn2 (by omega)
      subst hn; omega
    · exfalso; exact beatty_disjoint hn1 hn2 (by omega)
  · rcases h2 with ⟨hx2, _⟩ | ⟨n2, hn2, ⟨hx2, _⟩ | ⟨hx2, hy2⟩⟩
    · have := beattyA_pos hn1; have := beattyB_gt_beattyA hn1; omega
    · exfalso; exact beatty_disjoint hn2 hn1 (by omega)
    · have hn : n1 = n2 := beattyB_injective hn1 hn2 (by omega)
      subst hn; omega

theorem wythoffCold_unique_snd {x1 x2 y : Nat}
    (h1 : IsWythoffCold (x1, y)) (h2 : IsWythoffCold (x2, y)) : x1 = x2 :=
  wythoffCold_unique_fst (wythoffCold_symm h1) (wythoffCold_symm h2)

/-- Universal Wythoff Part 1: NO legal move connects two Wythoff cold positions. -/
theorem wythoff_cold_no_cold_move {p q : Nat × Nat}
    (hp : IsWythoffCold p) (hm : WythoffMove p q) : ¬ IsWythoffCold q := by
  intro hq
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩
  · have := wythoffCold_unique_snd (by cases p; cases q; simp_all : IsWythoffCold (p.1, p.2))
                                   (by cases p; cases q; simp_all : IsWythoffCold (q.1, p.2))
    omega
  · have := wythoffCold_unique_fst (by cases p; cases q; simp_all : IsWythoffCold (p.1, p.2))
                                   (by cases p; cases q; simp_all : IsWythoffCold (p.1, q.2))
    omega
  · rcases hp with ⟨hp1, hp2⟩ | ⟨n, hn, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩
    · omega
    · have hlt_p : p.1 < p.2 := by have := beattyB_gt_beattyA hn; omega
      have hlt_q : q.1 < q.2 := by omega
      rcases hq with ⟨hq1, hq2⟩ | ⟨m, hm, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩⟩
      · omega
      · have hdiff_p : p.2 - p.1 = n := by simp only [beattyB] at hp2; omega
        have hdiff_q : q.2 - q.1 = m := by simp only [beattyB] at hq2; omega
        have hnm : n = m := by omega
        subst hnm; omega
      · have := beattyB_gt_beattyA hm; omega
    · have hgt_p : p.2 < p.1 := by have := beattyB_gt_beattyA hn; omega
      have hgt_q : q.2 < q.1 := by omega
      rcases hq with ⟨hq1, hq2⟩ | ⟨m, hm, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩⟩
      · omega
      · have := beattyB_gt_beattyA hm; omega
      · have hdiff_p : p.1 - p.2 = n := by simp only [beattyB] at hp1; omega
        have hdiff_q : q.1 - q.2 = m := by simp only [beattyB] at hq1; omega
        have hnm : n = m := by omega
        subst hnm; omega

theorem wythoff_noncold_move_le {x y : Nat} (hle : x ≤ y) (hnc : ¬ IsWythoffCold (x, y)) :
    ∃ q : Nat × Nat, WythoffMove (x, y) q ∧ IsWythoffCold q := by
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y > 0 := by
      cases Nat.eq_zero_or_pos y with
      | inl h0 => exfalso; exact hnc (Or.inl ⟨rfl, h0⟩)
      | inr hp => exact hp
    exact ⟨(0, 0), Or.inr (Or.inl ⟨rfl, hy0⟩), Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hxy : x = y
    · subst hxy
      exact ⟨(0, 0), Or.inr (Or.inr ⟨x, by omega, by omega, by omega⟩), Or.inl ⟨rfl, rfl⟩⟩
    · have hlt : x < y := by omega
      rcases beatty_complete x (by omega) with ⟨n, hn, hax⟩ | ⟨m, hm, hbx⟩
      · by_cases hyb : beattyB n < y
        · exact ⟨(x, beattyB n), Or.inr (Or.inl ⟨rfl, hyb⟩),
                 Or.inr ⟨n, hn, Or.inl ⟨hax.symm, rfl⟩⟩⟩
        · have hne : y ≠ beattyB n := by
            intro heq
            exact hnc (Or.inr ⟨n, hn, Or.inl ⟨hax.symm, heq⟩⟩)
          have hylt : y < beattyB n := by omega
          let m := y - x
          have hm_pos : m ≥ 1 := by omega
          have hm_lt : m < n := by simp only [beattyB] at hylt; omega
          have ham_lt : beattyA m < x := by rw [← hax]; exact beattyA_strict_mono hm_pos hm_lt
          let d := x - beattyA m
          refine ⟨(beattyA m, beattyB m), Or.inr (Or.inr ⟨d, by omega, by omega, ?_⟩),
                  Or.inr ⟨m, hm_pos, Or.inl ⟨rfl, rfl⟩⟩⟩
          simp only [beattyB]; omega
      · have ham_lt : beattyA m < y := by
          have := beattyB_gt_beattyA hm; omega
        exact ⟨(x, beattyA m), Or.inr (Or.inl ⟨rfl, ham_lt⟩),
               Or.inr ⟨m, hm, Or.inr ⟨hbx.symm, rfl⟩⟩⟩

/-- Universal Wythoff Part 2: EVERY non-cold position has an explicit legal move to a cold position. -/
theorem wythoff_noncold_exists_cold_move (p : Nat × Nat) (hnc : ¬ IsWythoffCold p) :
    ∃ q : Nat × Nat, WythoffMove p q ∧ IsWythoffCold q := by
  rcases p with ⟨x, y⟩
  by_cases hle : x ≤ y
  · exact wythoff_noncold_move_le hle hnc
  · have hnc' : ¬ IsWythoffCold (y, x) := fun h => hnc (wythoffCold_symm h)
    obtain ⟨⟨qx, qy⟩, hm, hc⟩ := wythoff_noncold_move_le (by omega) hnc'
    exact ⟨(qy, qx), wythoffMove_symm hm, wythoffCold_symm hc⟩

/-- Universal Uniqueness of Wythoff's P-position Kernel:
    ANY predicate P satisfying the P/N game axioms on `Nat × Nat` equals `IsWythoffCold`. -/
theorem wythoff_p_kernel_unique (P : Nat × Nat → Prop)
    (hP_no : ∀ p q, P p → WythoffMove p q → ¬ P q)
    (hP_ex : ∀ p, ¬ P p → ∃ q, WythoffMove p q ∧ P q) :
    ∀ p : Nat × Nat, P p ↔ IsWythoffCold p := by
  have main : ∀ (S : Nat) (p : Nat × Nat), p.1 + p.2 ≤ S → (P p ↔ IsWythoffCold p) := by
    intro S
    induction S with
    | zero =>
      intro ⟨x, y⟩ hle
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy
      have hc0 : IsWythoffCold (0, 0) := Or.inl ⟨rfl, rfl⟩
      have hP0 : P (0, 0) := Classical.byContradiction fun hnp => by
        obtain ⟨q, hm, _⟩ := hP_ex (0, 0) hnp
        rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨d, hd, h1, _⟩ <;> omega
      exact ⟨fun _ => hc0, fun _ => hP0⟩
    | succ S ih =>
      intro p hle
      have hmv_lt : ∀ q, WythoffMove p q → q.1 + q.2 ≤ S := by
        intro q hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨d, hd, h1, h2⟩ <;> omega
      constructor
      · intro hPp
        exact Classical.byContradiction fun hnc => by
          obtain ⟨q, hm, hcq⟩ := wythoff_noncold_exists_cold_move p hnc
          have hPq : P q := (ih q (hmv_lt q hm)).mpr hcq
          exact hP_no p q hPp hm hPq
      · intro hcp
        exact Classical.byContradiction fun hnPp => by
          obtain ⟨q, hm, hPq⟩ := hP_ex p hnPp
          have hcq : IsWythoffCold q := (ih q (hmv_lt q hm)).mp hPq
          exact wythoff_cold_no_cold_move hcp hm hcq
  intro p
  exact main (p.1 + p.2) p (Nat.le_refl _)

/-! ## Section 6: Universal Subtraction-Game Periodicity (Structural Sliding Windows) -/

/-- Sliding-window recurrence for subtraction game `S = {1, 3, 4}` (window of last 4 Grundy values). -/
def sub134Win : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | 1 => (1, 0, 0, 0)
  | 2 => (0, 1, 0, 0)
  | 3 => (1, 0, 1, 0)
  | n + 4 =>
    let (g1, g2, g3, g4) := sub134Win (n + 3)
    (mex [g1, g3, g4], g1, g2, g3)

def sub134 (n : Nat) : Nat := (sub134Win n).1

theorem sub134Win_periodic_ge3 (k : Nat) : sub134Win (k + 3 + 7) = sub134Win (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (let (g1, g2, g3, g4) := sub134Win (k + 3 + 7); (mex [g1, g3, g4], g1, g2, g3)) =
           (let (g1, g2, g3, g4) := sub134Win (k + 3); (mex [g1, g3, g4], g1, g2, g3))
    rw [ih]

/-- Universal Periodicity of `S = {1, 3, 4}`: period 7 for ALL `n : Nat`! -/
theorem sub134_periodic_all (n : Nat) : sub134 (n + 7) = sub134 n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 => simp only [sub134, sub134Win_periodic_ge3]

/-- Sliding-window recurrence for `S = {1, 2, 5}` (window of last 5 Grundy values). -/
def sub125Win : Nat → Nat × Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0, 0)
  | 1 => (1, 0, 0, 0, 0)
  | 2 => (2, 1, 0, 0, 0)
  | 3 => (0, 2, 1, 0, 0)
  | 4 => (1, 0, 2, 1, 0)
  | n + 5 =>
    let (g1, g2, g3, g4, g5) := sub125Win (n + 4)
    (mex [g1, g2, g5], g1, g2, g3, g4)

def sub125 (n : Nat) : Nat := (sub125Win n).1

theorem sub125Win_periodic_ge4 (k : Nat) : sub125Win (k + 4 + 3) = sub125Win (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (let (g1, g2, g3, g4, g5) := sub125Win (k + 4 + 3); (mex [g1, g2, g5], g1, g2, g3, g4)) =
           (let (g1, g2, g3, g4, g5) := sub125Win (k + 4); (mex [g1, g2, g5], g1, g2, g3, g4))
    rw [ih]

/-- Universal Periodicity of `S = {1, 2, 5}`: true period 3 for ALL `n : Nat`! -/
theorem sub125_periodic_all (n : Nat) : sub125 (n + 3) = sub125 n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => simp only [sub125, sub125Win_periodic_ge4]

/-- Sliding-window recurrence for `S = {1, 4, 5}` (window of last 5 Grundy values). -/
def sub145Win : Nat → Nat × Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0, 0)
  | 1 => (1, 0, 0, 0, 0)
  | 2 => (0, 1, 0, 0, 0)
  | 3 => (1, 0, 1, 0, 0)
  | 4 => (2, 1, 0, 1, 0)
  | n + 5 =>
    let (g1, g2, g3, g4, g5) := sub145Win (n + 4)
    (mex [g1, g4, g5], g1, g2, g3, g4)

def sub145 (n : Nat) : Nat := (sub145Win n).1

theorem sub145Win_periodic_ge4 (k : Nat) : sub145Win (k + 4 + 8) = sub145Win (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (let (g1, g2, g3, g4, g5) := sub145Win (k + 4 + 8); (mex [g1, g4, g5], g1, g2, g3, g4)) =
           (let (g1, g2, g3, g4, g5) := sub145Win (k + 4); (mex [g1, g4, g5], g1, g2, g3, g4))
    rw [ih]

/-- Universal Periodicity of `S = {1, 4, 5}`: true period 8 for ALL `n : Nat`! -/
theorem sub145_periodic_all (n : Nat) : sub145 (n + 8) = sub145 n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => simp only [sub145, sub145Win_periodic_ge4]

/-- Sliding-window recurrence for `S = {1, 3, 6}` (window of last 6 Grundy values). -/
def sub136Win : Nat → Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0, 0, 0)
  | 1 => (1, 0, 0, 0, 0, 0)
  | 2 => (0, 1, 0, 0, 0, 0)
  | 3 => (1, 0, 1, 0, 0, 0)
  | 4 => (0, 1, 0, 1, 0, 0)
  | 5 => (1, 0, 1, 0, 1, 0)
  | n + 6 =>
    let (g1, g2, g3, g4, g5, g6) := sub136Win (n + 5)
    (mex [g1, g3, g6], g1, g2, g3, g4, g5)

def sub136 (n : Nat) : Nat := (sub136Win n).1

theorem sub136Win_periodic_ge5 (k : Nat) : sub136Win (k + 5 + 9) = sub136Win (k + 5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (let (g1, g2, g3, g4, g5, g6) := sub136Win (k + 5 + 9); (mex [g1, g3, g6], g1, g2, g3, g4, g5)) =
           (let (g1, g2, g3, g4, g5, g6) := sub136Win (k + 5); (mex [g1, g3, g6], g1, g2, g3, g4, g5))
    rw [ih]

/-- Universal Periodicity of `S = {1, 3, 6}`: true period 9 for ALL `n : Nat`! -/
theorem sub136_periodic_all (n : Nat) : sub136 (n + 9) = sub136 n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => simp only [sub136, sub136Win_periodic_ge5]

/-- Sliding-window recurrence for `S = {2, 4, 7}` (window of last 7 Grundy values). -/
def sub247Win : Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0, 0, 0, 0)
  | 1 => (0, 0, 0, 0, 0, 0, 0)
  | 2 => (1, 0, 0, 0, 0, 0, 0)
  | 3 => (1, 1, 0, 0, 0, 0, 0)
  | 4 => (2, 1, 1, 0, 0, 0, 0)
  | 5 => (2, 2, 1, 1, 0, 0, 0)
  | 6 => (0, 2, 2, 1, 1, 0, 0)
  | n + 7 =>
    let (g1, g2, g3, g4, g5, g6, g7) := sub247Win (n + 6)
    (mex [g2, g4, g7], g1, g2, g3, g4, g5, g6)

def sub247 (n : Nat) : Nat := (sub247Win n).1

theorem sub247Win_periodic_ge14 (k : Nat) : sub247Win (k + 14 + 3) = sub247Win (k + 14) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (let (g1, g2, g3, g4, g5, g6, g7) := sub247Win (k + 14 + 3); (mex [g2, g4, g7], g1, g2, g3, g4, g5, g6)) =
           (let (g1, g2, g3, g4, g5, g6, g7) := sub247Win (k + 14); (mex [g2, g4, g7], g1, g2, g3, g4, g5, g6))
    rw [ih]

/-- Universal Periodicity of `S = {2, 4, 7}`: true period 3 for ALL `n ≥ 8`! -/
theorem sub247_periodic_ge8 (n : Nat) (hn : n ≥ 8) : sub247 (n + 3) = sub247 n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | k + 14 => simp only [sub247, sub247Win_periodic_ge14]

/-! ## Section 7: Universal Guy-Smith Periodicity Theorem & Exact Octal-Game Certificates -/

/-- Abstract predicate expressing that `G : Nat → Nat` satisfies an octal-game mex recurrence
    of degree `≤ d` for all `n > d`: option values at `n` are determined by single-heap reductions
    `G (n - k)` and two-heap splits `G a ^^^ G b` (`a, b ≥ 1, a + b = n - k`) for `1 ≤ k ≤ d`. -/
def OctalOption (G : Nat → Nat) (d1 d2 d3 : Nat) (n v : Nat) : Prop :=
  (∃ k ∈ [1, 2, 3],
    let dig := if k == 1 then d1 else if k == 2 then d2 else d3
    k ≤ n ∧ (
      ((dig &&& 1) != 0 ∧ n - k = 0 ∧ v = 0) ∨
      ((dig &&& 2) != 0 ∧ n - k ≥ 1 ∧ v = G (n - k)) ∨
      ((dig &&& 4) != 0 ∧ ∃ a b : Nat, a ≥ 1 ∧ b ≥ 1 ∧ a + b = n - k ∧ v = G a ^^^ G b)))

def IsOctalMex (G : Nat → Nat) (d1 d2 d3 : Nat) : Prop :=
  ∀ n : Nat, (¬ OctalOption G d1 d2 d3 n (G n)) ∧ (∀ v < G n, OctalOption G d1 d2 d3 n v)

theorem octal_mex_unique {G : Nat → Nat} {d1 d2 d3 m n : Nat}
    (hG : IsOctalMex G d1 d2 d3)
    (heq : ∀ v : Nat, OctalOption G d1 d2 d3 m v ↔ OctalOption G d1 d2 d3 n v) :
    G m = G n := by
  have ⟨hm_not, hm_lt⟩ := hG m
  have ⟨hn_not, hn_lt⟩ := hG n
  cases Nat.lt_trichotomy (G m) (G n) with
  | inl hlt => exact False.elim (hm_not ((heq (G m)).mpr (hn_lt (G m) hlt)))
  | inr hge =>
    cases hge with
    | inl h => exact h
    | inr hgt => exact False.elim (hn_not ((heq (G n)).mp (hm_lt (G n) hgt)))

/-- Universal Guy-Smith Periodicity Theorem (Infinite Horizon!):
    If an octal game `0.d1 d2 d3` with `n0 ≥ 1, p ≥ 1` is periodic on `[n0, 2*n0 + p + 3)`,
    then `G (n + p) = G n` for ALL `n ≥ n0`! -/
theorem guy_smith_periodicity_deg3
    (G : Nat → Nat) (d1 d2 d3 n0 p : Nat) (hn0_pos : n0 ≥ 1) (hp : p ≥ 1)
    (hG : IsOctalMex G d1 d2 d3)
    (hwin : ∀ m : Nat, n0 ≤ m → m < 2 * n0 + p + 3 → G (m + p) = G m) :
    ∀ n : Nat, n ≥ n0 → G (n + p) = G n := by
  refine strongNatInd (P := fun n => n ≥ n0 → G (n + p) = G n) ?_
  intro n ih hn0
  by_cases hlt : n < 2 * n0 + p + 3
  · exact hwin n hn0 hlt
  · apply octal_mex_unique hG
    intro v
    constructor
    · rintro ⟨k, hk_mem, hk_le, hcase⟩
      have hk_range : 1 ≤ k ∧ k ≤ 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        omega
      refine ⟨k, hk_mem, by omega, ?_⟩
      rcases hcase with ⟨hd0, hzero, hv0⟩ | ⟨hd1, hpos, hv1⟩ | ⟨hd2, a, b, ha, hb, hab, hv2⟩
      · omega
      · right; left
        refine ⟨hd1, by omega, ?_⟩
        have hsub : n + p - k = (n - k) + p := by omega
        rw [hsub, ih (n - k) (by omega) (by omega)] at hv1
        exact hv1
      · right; right
        refine ⟨hd2, ?_⟩
        by_cases hle : a ≤ b
        · have hb_ge : b ≥ n0 + p := by omega
          refine ⟨a, b - p, ha, by omega, by omega, ?_⟩
          have hbp : (b - p) + p = b := by omega
          have hGb : G b = G (b - p) := by
            have h := ih (b - p) (by omega) (by omega)
            rwa [hbp] at h
          rw [hGb] at hv2; exact hv2
        · have ha_ge : a ≥ n0 + p := by omega
          refine ⟨a - p, b, by omega, hb, by omega, ?_⟩
          have hap : (a - p) + p = a := by omega
          have hGa : G a = G (a - p) := by
            have h := ih (a - p) (by omega) (by omega)
            rwa [hap] at h
          rw [hGa] at hv2; exact hv2
    · rintro ⟨k, hk_mem, hk_le, hcase⟩
      have hk_range : 1 ≤ k ∧ k ≤ 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
        omega
      refine ⟨k, hk_mem, by omega, ?_⟩
      rcases hcase with ⟨hd0, hzero, hv0⟩ | ⟨hd1, hpos, hv1⟩ | ⟨hd2, a, b, ha, hb, hab, hv2⟩
      · omega
      · right; left
        refine ⟨hd1, by omega, ?_⟩
        have hsub : n + p - k = (n - k) + p := by omega
        rw [hsub, ih (n - k) (by omega) (by omega)]
        exact hv1
      · right; right
        refine ⟨hd2, ?_⟩
        by_cases hle : a ≤ b
        · have hb_ge : b ≥ n0 := by omega
          refine ⟨a, b + p, ha, by omega, by omega, ?_⟩
          have hGb : G (b + p) = G b := ih b (by omega) hb_ge
          rw [hGb]; exact hv2
        · have ha_ge : a ≥ n0 := by omega
          refine ⟨a + p, b, by omega, hb, by omega, ?_⟩
          have hGa : G (a + p) = G a := ih a (by omega) ha_ge
          rw [hGa]; exact hv2

/-- 4-bit-packed O(1) lookup for octal-game Grundy witnesses (values 0..9 fit in 4 bits). -/
def getNibble (packed i : Nat) : Nat := (packed >>> (4 * i)) &&& 15

def bitMexAux (mask cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 => if (mask >>> cur) &&& 1 == 1 then bitMexAux mask (cur + 1) fuel else cur

def bitMex (mask : Nat) : Nat := bitMexAux mask 0 16

def splitMaskPacked (packed r : Nat) : Nat :=
  let rec loop (a lim mask : Nat) : Nat :=
    match lim with
    | 0 => mask
    | l + 1 =>
      let xv := getNibble packed a ^^^ getNibble packed (r - a)
      loop (a + 1) l (mask ||| (1 <<< xv))
  loop 1 (r / 2) 0

def octalMaskPacked (packed n k d : Nat) : Nat :=
  if d == 0 || n < k then 0
  else
    let r := n - k
    let m0 := if (d &&& 1) != 0 && r == 0 then 1 else 0
    let m1 := if (d &&& 2) != 0 && r ≥ 1 then (1 <<< getNibble packed r) else 0
    let m2 := if (d &&& 4) != 0 && r ≥ 2 then splitMaskPacked packed r else 0
    m0 ||| m1 ||| m2

def verifyOctalEntry (packed d1 d2 d3 n : Nat) : Bool :=
  if n == 0 then getNibble packed 0 == 0
  else
    let m := octalMaskPacked packed n 1 d1 ||| octalMaskPacked packed n 2 d2 ||| octalMaskPacked packed n 3 d3
    getNibble packed n == bitMex m

def verifyOctalRange (packed d1 d2 d3 lo cnt : Nat) : Bool :=
  match cnt with
  | 0 => true
  | c + 1 =>
    if verifyOctalEntry packed d1 d2 d3 lo then verifyOctalRange packed d1 d2 d3 (lo + 1) c else false

def checkPackedPeriod (packed n0 per cnt : Nat) : Bool :=
  match cnt with
  | 0 => true
  | c + 1 =>
    if getNibble packed n0 == getNibble packed (n0 + per)
    then checkPackedPeriod packed (n0 + 1) per c
    else false

/-- Exact 4-bit-packed Kayles (`0.77`) Grundy table for `n = 0..170`. -/
def kaylesPacked : Nat :=
  0x214728127418214728127418214728127418214728127418214728127418214728127418214728127418214728127418214768127418214724127418214728127413214768127458214764123417214624123413210

def kaylesG (n : Nat) : Nat := getNibble kaylesPacked n

/-- Exact 4-bit-packed Dawson's Chess (`0.137`) Grundy table for `n = 0..176`. -/
def dchessPacked : Nat :=
  0x130211847354011203110339554422330113021184735401120311033955442233011302118473540112031103395544223301130211847354011203110332554422330113021104725401120311033225042233011302110

def dchessG (n : Nat) : Nat := getNibble dchessPacked n

/-- Exact 4-bit-packed Dawson's Kayles (`0.07`) Grundy table for `n = 0..177`. -/
def dkaylesPacked : Nat :=
  0x1302118473540112031103395544223301130211847354011203110339554422330113021184735401120311033955442233011302118473540112031103325544223301130211047254011203110332250422330113021100

def dkaylesG (n : Nat) : Nat := getNibble dkaylesPacked n

/-- Kernel verification of Kayles (`0.77`) mex entries on complete Guy-Smith horizon `0..170`. -/
theorem kayles_mex_valid_0_85 : verifyOctalRange kaylesPacked 7 7 0 0 86 = true := by decide
theorem kayles_mex_valid_86_130 : verifyOctalRange kaylesPacked 7 7 0 86 45 = true := by decide
set_option maxRecDepth 4096 in
theorem kayles_mex_valid_131_170 : verifyOctalRange kaylesPacked 7 7 0 131 40 = true := by decide

/-- Exact Kayles (`0.77`) Guy-Smith periodicity on full horizon `[71..158]` (`2*71+12+3 = 157`). -/
theorem kayles_guy_smith_period_12 : checkPackedPeriod kaylesPacked 71 12 88 = true := by decide

theorem kayles_cycle_values :
    [kaylesG 71, kaylesG 72, kaylesG 73, kaylesG 74, kaylesG 75, kaylesG 76,
     kaylesG 77, kaylesG 78, kaylesG 79, kaylesG 80, kaylesG 81, kaylesG 82] =
    [7, 4, 1, 2, 8, 1, 4, 7, 2, 1, 8, 2] := by decide

/-- Kernel verification of Dawson's Chess (`0.137`) mex entries on complete horizon `0..176`. -/
theorem dchess_mex_valid_0_88 : verifyOctalRange dchessPacked 1 3 7 0 89 = true := by decide
theorem dchess_mex_valid_89_135 : verifyOctalRange dchessPacked 1 3 7 89 47 = true := by decide
set_option maxRecDepth 4096 in
theorem dchess_mex_valid_136_176 : verifyOctalRange dchessPacked 1 3 7 136 41 = true := by decide

/-- Exact Dawson's Chess (`0.137`) Guy-Smith periodicity on full horizon `[52..142]` (`2*52+34+3 = 141`). -/
theorem dchess_guy_smith_period_34 : checkPackedPeriod dchessPacked 52 34 91 = true := by decide

/-- Exact Dawson's Kayles (`0.07`) = exact 4-bit shift of Dawson's Chess (`0.137`) on `0..176`! -/
theorem dkayles_packed_eq_shift : dkaylesPacked = dchessPacked <<< 4 := by decide

theorem dkayles_mex_valid_0_88 : verifyOctalRange dkaylesPacked 0 7 0 0 89 = true := by decide
theorem dkayles_mex_valid_89_135 : verifyOctalRange dkaylesPacked 0 7 0 89 47 = true := by decide
theorem dkayles_mex_valid_136_156 : verifyOctalRange dkaylesPacked 0 7 0 136 21 = true := by decide
theorem dkayles_mex_valid_157_177 : verifyOctalRange dkaylesPacked 0 7 0 157 21 = true := by decide

/-- Exact Dawson's Kayles (`0.07`) Guy-Smith periodicity on full horizon `[53..143]` (`2*53+34+3 = 143`). -/
theorem dkayles_guy_smith_period_34 : checkPackedPeriod dkaylesPacked 53 34 91 = true := by decide

/-- Exact Beatty & Wythoff values proved via `isFloorPhi_iff` (zero floats, instant kernel proof!). -/
theorem beattyA_1_eq : beattyA 1 = 1 := ((isFloorPhi_iff (by omega)).mp ⟨by decide, by decide⟩).symm
theorem beattyA_2_eq : beattyA 2 = 3 := ((isFloorPhi_iff (by omega)).mp ⟨by decide, by decide⟩).symm
theorem beattyA_3_eq : beattyA 3 = 4 := ((isFloorPhi_iff (by omega)).mp ⟨by decide, by decide⟩).symm
theorem beattyA_4_eq : beattyA 4 = 6 := ((isFloorPhi_iff (by omega)).mp ⟨by decide, by decide⟩).symm
theorem beattyA_5_eq : beattyA 5 = 8 := ((isFloorPhi_iff (by omega)).mp ⟨by decide, by decide⟩).symm
theorem beattyA_18_eq : beattyA 18 = 29 := ((isFloorPhi_iff (by omega)).mp ⟨by decide, by decide⟩).symm
theorem beattyA_500_eq : beattyA 500 = 809 := ((isFloorPhi_iff (by omega)).mp ⟨by decide, by decide⟩).symm
theorem beattyB_500_eq : beattyB 500 = 1309 := by simp only [beattyB, beattyA_500_eq]

/-! ## Section 8: 18 Broken-Model Negative Control Theorems (`neg_ctrl_*`) -/

/-- NC1: From Nim P-position `[3, 5, 6]`, moving `6 → 5` yields nonzero nim-sum. -/
theorem neg_ctrl_nim_p_to_p_fails :
    nimSum [3, 5, 6] = 0 ∧ nimSum [3, 5, 5] ≠ 0 := by decide

/-- NC2: From Nim N-position `[3, 5, 7]`, wrong move `7 → 5` fails to reach nim-sum 0. -/
theorem neg_ctrl_nim_wrong_move_nonzero :
    nimSum [3, 5, 7] ≠ 0 ∧ nimSum [3, 5, 5] ≠ 0 := by decide

/-- NC3: Nim-sum is bitwise XOR, NOT ordinary addition (`nimSum [3, 5] ≠ 8`). -/
theorem neg_ctrl_nim_sum_not_addition :
    nimSum [3, 5] ≠ 3 + 5 := by decide

/-- NC4: Sprague-Grundy disjunctive sum is XOR, NOT addition (`grundy (3 + 5) ≠ 8`). -/
theorem neg_ctrl_sg_sum_not_addition :
    grundy (IGame.sum (nimHeap 3) (nimHeap 5)) ≠ 3 + 5 := by
  rw [grundy_nimHeap_sum]
  decide

/-- NC5: Copycat game `g + g` is NEVER an N-position (`isP (g + g) ≠ false`). -/
theorem neg_ctrl_sg_copycat_never_N (g : IGame) :
    isP (IGame.sum g g) ≠ false := by
  have hp : isP (IGame.sum g g) = true := (isP_iff_grundy_zero _).mpr (sprague_grundy_self_zero g)
  rw [hp]
  decide

/-- NC6: Wrong Beatty constant `alpha = 3/2, beta = 3` FAILS disjointness (collides at 3). -/
theorem neg_ctrl_beatty_ratio_3_2_collides :
    (2 * 3) / 2 = 1 * 3 := by decide

/-- NC7: Rational approximation `8/5 = 1.6` to `phi` FAILS `IsFloorPhi` at `n = 18` (`28 ≠ 29`). -/
theorem neg_ctrl_beatty_rational_8_5_fails :
    ¬ IsFloorPhi 18 ((18 * 8) / 5) := by
  intro h
  have hiff := (isFloorPhi_iff (n := 18) (a := (18 * 8) / 5) (by omega)).mp h
  rw [beattyA_18_eq] at hiff
  omega

/-- NC8: Off-by-one candidate `a = 2` fails `IsFloorPhi 1`. -/
theorem neg_ctrl_beatty_off_by_one_fails :
    ¬ IsFloorPhi 1 2 := by
  intro h
  have h1 := h.1
  omega

/-- NC9: Zero-overlap violation `beattyA n = beattyB m` is impossible for all `n, m ≥ 1`. -/
theorem neg_ctrl_beatty_overlap_impossible (n m : Nat) (hn : n ≥ 1) (hm : m ≥ 1) :
    ¬ (beattyA n = beattyB m) :=
  beatty_disjoint hn hm

/-- NC10: Wythoff `(2, 3)` is NOT a cold position (diagonal move reaches cold `(1, 2)`). -/
theorem neg_ctrl_wythoff_2_3_not_cold :
    ¬ IsWythoffCold (2, 3) := by
  have hb1 : beattyB 1 = 2 := by simp only [beattyB, beattyA_1_eq]
  have hc : IsWythoffCold (1, 2) := Or.inr ⟨1, by omega, Or.inl ⟨beattyA_1_eq.symm, hb1.symm⟩⟩
  have hm : WythoffMove (2, 3) (1, 2) := Or.inr (Or.inr ⟨1, by omega, by omega, by omega⟩)
  intro hc23
  exact wythoff_cold_no_cold_move hc23 hm hc

/-- NC11: Naive Nim-sum rule `(x ^^^ y = 0)` FAILS on Wythoff `(1, 1)`. -/
theorem neg_ctrl_wythoff_nim_rule_fails_1_1 :
    (1 ^^^ 1 = 0) ∧ ¬ IsWythoffCold (1, 1) := by
  refine ⟨by decide, ?_⟩
  have hc0 : IsWythoffCold (0, 0) := Or.inl ⟨rfl, rfl⟩
  have hm : WythoffMove (1, 1) (0, 0) := Or.inr (Or.inr ⟨1, by omega, by omega, by omega⟩)
  intro hc11
  exact wythoff_cold_no_cold_move hc11 hm hc0

/-- NC12: Kayles (`0.77`) preperiod `n = 70` VIOLATES period `12` (`G(70) = 6 ≠ 2 = G(82)`). -/
theorem neg_ctrl_kayles_preperiod_70_fails :
    kaylesG 70 ≠ kaylesG 82 := by decide

/-- NC13: Kayles (`0.77`) FAILS bogus period `6` at `n = 71` (`G(71) = 7 ≠ 4 = G(77)`). -/
theorem neg_ctrl_kayles_wrong_period_6_fails :
    kaylesG 71 ≠ kaylesG 77 := by decide

/-- NC14: Dawson's Chess (`0.137`) preperiod `n = 51` VIOLATES period `34` (`G(51) = 2 ≠ 9 = G(85)`). -/
theorem neg_ctrl_dchess_preperiod_51_fails :
    dchessG 51 ≠ dchessG 85 := by decide

/-- NC15: Dawson's Chess (`0.137`) FAILS bogus half-period `17` at `n = 52`. -/
theorem neg_ctrl_dchess_wrong_period_17_fails :
    dchessG 52 ≠ dchessG 69 := by decide

/-- NC16: Dawson's Kayles (`0.07`) preperiod `n = 52` VIOLATES period `34` (`G(52) = 2 ≠ 9 = G(86)`). -/
theorem neg_ctrl_dkayles_preperiod_52_fails :
    dkaylesG 52 ≠ dkaylesG 86 := by decide

/-- NC17: Subtraction game `S = {1, 2, 5}` FAILS claimed period `7` (true period is `3`). -/
theorem neg_ctrl_sub125_claimed_p7_fails :
    sub125 0 ≠ sub125 7 := by decide

/-- NC18: Subtraction game `S = {1, 4, 5}` FAILS claimed period `9` (true period is `8`) &
    `S = {2, 4, 7}` preperiod `n = 7` FAILS period `3`. -/
theorem neg_ctrl_sub145_p9_and_sub247_n7_fail :
    sub145 0 ≠ sub145 9 ∧ sub247 7 ≠ sub247 10 := by decide

end CombinatorialGameGrundyLaw
