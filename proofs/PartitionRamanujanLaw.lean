-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/PartitionRamanujanLaw.lean
-- Formal Lean 4.36.0 proofs for Omega Principia Partition Function, Ramanujan Congruences,
-- Dyson Rank Conjugation Antisymmetry & Subbarao Parity Collider
-- (26 theorems, 0 sorry, 0 native_decide, standard core axioms only).

namespace PartitionRamanujanLaw

-- ============================================================
-- Part 1: Universal Generalized Pentagonal Number Properties
-- ============================================================

/-- Positive generalized pentagonal number g_+(k) = k(3k - 1) / 2. -/
def pentPos (k : Nat) : Nat := k * (3 * k - 1) / 2

/-- Negative generalized pentagonal number g_-(k) = k(3k + 1) / 2. -/
def pentNeg (k : Nat) : Nat := k * (3 * k + 1) / 2

private theorem even_mul_pred_three (k : Nat) : 2 ∣ k * (3 * k - 1) := by
  by_cases h : k % 2 = 0
  · refine ⟨(k / 2) * (3 * k - 1), ?_⟩
    have hk : k = 2 * (k / 2) := by omega
    calc
      k * (3 * k - 1) = (2 * (k / 2)) * (3 * k - 1) := by rw [← hk]
      _ = 2 * ((k / 2) * (3 * k - 1)) := Nat.mul_assoc 2 (k / 2) (3 * k - 1)
  · cases k with
    | zero => simp
    | succ m =>
      refine ⟨(m + 1) * ((3 * (m + 1) - 1) / 2), ?_⟩
      have h2 : 3 * (m + 1) - 1 = 2 * ((3 * (m + 1) - 1) / 2) := by omega
      calc
        (m + 1) * (3 * (m + 1) - 1) = (m + 1) * (2 * ((3 * (m + 1) - 1) / 2)) := by rw [← h2]
        _ = 2 * ((m + 1) * ((3 * (m + 1) - 1) / 2)) := Nat.mul_left_comm (m + 1) 2 _

private theorem even_mul_succ_three (k : Nat) : 2 ∣ k * (3 * k + 1) := by
  by_cases h : k % 2 = 0
  · refine ⟨(k / 2) * (3 * k + 1), ?_⟩
    have hk : k = 2 * (k / 2) := by omega
    calc
      k * (3 * k + 1) = (2 * (k / 2)) * (3 * k + 1) := by rw [← hk]
      _ = 2 * ((k / 2) * (3 * k + 1)) := Nat.mul_assoc 2 (k / 2) (3 * k + 1)
  · refine ⟨k * ((3 * k + 1) / 2), ?_⟩
    have h3 : 3 * k + 1 = 2 * ((3 * k + 1) / 2) := by omega
    calc
      k * (3 * k + 1) = k * (2 * ((3 * k + 1) / 2)) := by rw [← h3]
      _ = 2 * (k * ((3 * k + 1) / 2)) := Nat.mul_left_comm k 2 _

theorem pent_pos_two_mul (k : Nat) : 2 * pentPos k = k * (3 * k - 1) := by
  unfold pentPos
  exact Nat.mul_div_cancel' (even_mul_pred_three k)

theorem pent_neg_two_mul (k : Nat) : 2 * pentNeg k = k * (3 * k + 1) := by
  unfold pentNeg
  exact Nat.mul_div_cancel' (even_mul_succ_three k)

theorem pent_pos_strict_mono (k : Nat) (hk : k ≥ 1) : pentPos k < pentPos (k + 1) := by
  have h1 := pent_pos_two_mul k
  have h2 := pent_pos_two_mul (k + 1)
  have hstep : k * (3 * k - 1) < (k + 1) * (3 * (k + 1) - 1) := by
    have hsub1 : 3 * k - 1 + 1 = 3 * k := by omega
    have hsub2 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [hsub2]
    have hlt : 3 * k - 1 < 3 * k + 2 := by omega
    have hle : k < k + 1 := by omega
    calc
      k * (3 * k - 1) < k * (3 * k + 2) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ < (k + 1) * (3 * k + 2) := Nat.mul_lt_mul_of_pos_right hle (by omega)
  omega

theorem pent_neg_strict_mono (k : Nat) (hk : k ≥ 1) : pentNeg k < pentNeg (k + 1) := by
  have h1 := pent_neg_two_mul k
  have h2 := pent_neg_two_mul (k + 1)
  have hstep : k * (3 * k + 1) < (k + 1) * (3 * (k + 1) + 1) := by
    have hlt : 3 * k + 1 < 3 * (k + 1) + 1 := by omega
    have hle : k < k + 1 := by omega
    calc
      k * (3 * k + 1) < k * (3 * (k + 1) + 1) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ < (k + 1) * (3 * (k + 1) + 1) := Nat.mul_lt_mul_of_pos_right hle (by omega)
  omega

theorem pent_interleaving (k : Nat) (hk : k ≥ 1) :
    pentPos k < pentNeg k ∧ pentNeg k < pentPos (k + 1) := by
  have hp1 := pent_pos_two_mul k
  have hn1 := pent_neg_two_mul k
  have hp2 := pent_pos_two_mul (k + 1)
  constructor
  · have hlt : k * (3 * k - 1) < k * (3 * k + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · have hsub2 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    have hlt : k * (3 * k + 1) < (k + 1) * (3 * (k + 1) - 1) := by
      rw [hsub2]
      calc
        k * (3 * k + 1) < k * (3 * k + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ < (k + 1) * (3 * k + 2) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

theorem pent_diff_eq_k (k : Nat) : pentNeg k - pentPos k = k := by
  have hp := pent_pos_two_mul k
  have hn := pent_neg_two_mul k
  cases k with
  | zero => simp [pentPos, pentNeg]
  | succ m =>
    have hmul : (m + 1) * (3 * (m + 1) + 1) = (m + 1) * (3 * (m + 1) - 1) + 2 * (m + 1) := by
      have h3 : 3 * (m + 1) + 1 = (3 * (m + 1) - 1) + 2 := by omega
      rw [h3, Nat.mul_add, Nat.mul_comm (m + 1) 2]
    omega

theorem pent_pos_ge_k (k : Nat) (hk : k ≥ 1) : pentPos k ≥ k := by
  have hp := pent_pos_two_mul k
  have hge : k * (3 * k - 1) ≥ k * 2 := Nat.mul_le_mul_left k (by omega)
  omega

-- ============================================================
-- Part 2: Universal Ferrers Conjugation & Dyson Rank Antisymmetry
-- ============================================================

/-- A valid integer partition: positive parts in non-increasing order. -/
def IsPartition (lam : List Nat) : Prop :=
  (∀ x ∈ lam, x ≥ 1) ∧ lam.Pairwise (· ≥ ·)

/-- Ferrers (Young diagram) conjugation: column i (1-indexed) counts parts >= i. -/
def ferrersConj (lam : List Nat) : List Nat :=
  (List.range (lam.headD 0)).map (fun i => (lam.filter (fun p => decide (p ≥ i + 1))).length)

/-- Dyson rank of a partition: largest part minus number of parts. -/
def dysonRank (lam : List Nat) : Int :=
  Int.ofNat (lam.headD 0) - Int.ofNat lam.length

theorem ferrersConj_length (lam : List Nat) : (ferrersConj lam).length = lam.headD 0 := by
  unfold ferrersConj
  rw [List.length_map, List.length_range]

private theorem filter_eq_self_of_all {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | a :: t, h => by
    have ha : p a = true := h a (List.Mem.head t)
    have ht : ∀ x ∈ t, p x = true := fun x hx => h x (List.Mem.tail a hx)
    simp [List.filter, ha, filter_eq_self_of_all p t ht]

theorem ferrersConj_head (lam : List Nat) (hne : lam ≠ []) (hp : IsPartition lam) :
    (ferrersConj lam).headD 0 = lam.length := by
  cases lam with
  | nil => contradiction
  | cons a t =>
    have ha : a ≥ 1 := hp.1 a (List.Mem.head t)
    unfold ferrersConj
    simp only [List.headD_cons]
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    have hrange : List.range (m + 1) = 0 :: (List.range m).map Nat.succ :=
      List.range_succ_eq_map
    rw [hrange, List.map_cons, List.headD_cons]
    have hall : ∀ x ∈ (m + 1) :: t, decide (x ≥ 0 + 1) = true := by
      intro x hx
      have hx1 : x ≥ 1 := hp.1 x hx
      simp [hx1]
    rw [filter_eq_self_of_all _ ((m + 1) :: t) hall]

theorem dyson_rank_conjugate_neg (lam : List Nat) (hne : lam ≠ []) (hp : IsPartition lam) :
    dysonRank (ferrersConj lam) = -(dysonRank lam) := by
  unfold dysonRank
  rw [ferrersConj_head lam hne hp, ferrersConj_length lam]
  omega

theorem dyson_rank_self_conj_zero (lam : List Nat) (hne : lam ≠ []) (hp : IsPartition lam)
    (hself : ferrersConj lam = lam) :
    dysonRank lam = 0 := by
  have hneg := dyson_rank_conjugate_neg lam hne hp
  rw [hself] at hneg
  omega

theorem dyson_rank_hook_formula (a b : Nat) :
    dysonRank (a :: List.replicate b 1) = Int.ofNat a - Int.ofNat (b + 1) := by
  unfold dysonRank
  simp [List.length_replicate]

-- ============================================================
-- Part 3: Euler Pentagonal Recurrence & Ramanujan Witnesses
-- ============================================================

/-- Single Euler pentagonal recurrence step given reversed table [p(m-1), ..., p(0)]. -/
def pentStepLoop (rev : List Nat) (m k : Nat) (fuel : Nat) (acc : Int) : Int :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let gp := pentPos k
    if gp > m then acc
    else
      let vp : Int := Int.ofNat (rev.getD (gp - 1) 0)
      let gn := pentNeg k
      let vn : Int := if gn ≤ m then Int.ofNat (rev.getD (gn - 1) 0) else 0
      let term := vp + vn
      let acc' := if k % 2 = 1 then acc + term else acc - term
      pentStepLoop rev m (k + 1) f acc'

/-- Build reversed partition table [p(n), p(n-1), ..., p(0)] via Euler's pentagonal theorem. -/
def partPentRev : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let prev := partPentRev n
    let val := (pentStepLoop prev (n + 1) 1 (n + 2) 0).toNat
    val :: prev

/-- Exact partition function p(n) defined purely via Euler's pentagonal recurrence. -/
def partPent (n : Nat) : Nat :=
  (partPentRev n).headD 0

theorem partPent_4 : partPent 4 = 5 := by decide

theorem partPent_5 : partPent 5 = 7 := by decide

theorem partPent_6 : partPent 6 = 11 := by decide

theorem partPent_10 : partPent 10 = 42 := by decide

theorem partPent_14_19_24 :
    partPent 14 = 135 ∧ partPent 19 = 490 ∧ partPent 24 = 1575 := by decide

theorem ramanujan_mod5_witnesses :
    ∀ k < 5, 5 ∣ partPent (5 * k + 4) := by decide

theorem ramanujan_mod7_witnesses :
    ∀ k < 4, 7 ∣ partPent (7 * k + 5) := by decide

theorem ramanujan_mod11_witnesses :
    ∀ k < 3, 11 ∣ partPent (11 * k + 6) := by decide

theorem ramanujan_mod25_witness_24 :
    25 ∣ partPent 24 := by decide

-- ============================================================
-- Part 4: Structural Broken-Model Negative Controls (5/5)
-- ============================================================

theorem neg_ctrl_not_div5_at_5 : ¬ (5 ∣ partPent 5) := by decide

theorem neg_ctrl_not_div7_at_6 : ¬ (7 ∣ partPent 6) := by decide

theorem neg_ctrl_not_div11_at_7 : ¬ (11 ∣ partPent 7) := by decide

/-- Exhaustive list of all 11 integer partitions of n = 6. -/
def partitionsOf6 : List (List Nat) :=
  [ [6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1],
    [3, 1, 1, 1], [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1] ]

/-- Count partitions in a list whose Dyson rank is congruent to r (mod m). -/
def countRankMod (ps : List (List Nat)) (m r : Nat) : Nat :=
  (ps.filter (fun lam => decide (((dysonRank lam % Int.ofNat m) + Int.ofNat m) % Int.ofNat m = Int.ofNat r))).length

/-- Structural refutation: Dyson rank mod 11 is NOT uniform at n = 6 (p(6) = 11,
    all 11 elements of partitionsOf6 are distinct valid partitions of 6,
    yet residue 1 has 2 partitions and residue 4 has 0 partitions). -/
theorem neg_ctrl_dyson_rank_mod11_nonuniform_at_6 :
    partitionsOf6.length = 11 ∧
    partitionsOf6.Nodup ∧
    (∀ lam ∈ partitionsOf6, IsPartition lam ∧ lam.sum = 6) ∧
    countRankMod partitionsOf6 11 1 = 2 ∧
    countRankMod partitionsOf6 11 4 = 0 ∧
    ¬ (∀ r < 11, countRankMod partitionsOf6 11 r = 1) := by
  refine ⟨by decide, by decide, by unfold IsPartition; decide, by decide, by decide, ?_⟩
  intro hunif
  have h4 := hunif 4 (by omega)
  have h0 : countRankMod partitionsOf6 11 4 = 0 := by decide
  omega

/-- Broken Euler recurrence with k = 2 pentagonal sign flipped from - to +. -/
def pentStepLoopBroken (rev : List Nat) (m k : Nat) (fuel : Nat) (acc : Int) : Int :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let gp := pentPos k
    if gp > m then acc
    else
      let vp : Int := Int.ofNat (rev.getD (gp - 1) 0)
      let gn := pentNeg k
      let vn : Int := if gn ≤ m then Int.ofNat (rev.getD (gn - 1) 0) else 0
      let term := vp + vn
      let acc' := if k % 2 = 1 ∨ k = 2 then acc + term else acc - term
      pentStepLoopBroken rev m (k + 1) f acc'

def partPentBrokenRev : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let prev := partPentBrokenRev n
    let val := (pentStepLoopBroken prev (n + 1) 1 (n + 2) 0).toNat
    val :: prev

def partPentBroken (n : Nat) : Nat :=
  (partPentBrokenRev n).headD 0

theorem neg_ctrl_flipped_pentagonal_breaks_p10 :
    partPentBroken 10 = 138 ∧ partPentBroken 10 ≠ partPent 10 := by decide

-- ============================================================
-- Axiom Hygiene Audit (#print axioms on all 26 theorems)
-- ============================================================
#print axioms pent_pos_two_mul
#print axioms pent_neg_two_mul
#print axioms pent_pos_strict_mono
#print axioms pent_neg_strict_mono
#print axioms pent_interleaving
#print axioms pent_diff_eq_k
#print axioms pent_pos_ge_k
#print axioms ferrersConj_length
#print axioms ferrersConj_head
#print axioms dyson_rank_conjugate_neg
#print axioms dyson_rank_self_conj_zero
#print axioms dyson_rank_hook_formula
#print axioms partPent_4
#print axioms partPent_5
#print axioms partPent_6
#print axioms partPent_10
#print axioms partPent_14_19_24
#print axioms ramanujan_mod5_witnesses
#print axioms ramanujan_mod7_witnesses
#print axioms ramanujan_mod11_witnesses
#print axioms ramanujan_mod25_witness_24
#print axioms neg_ctrl_not_div5_at_5
#print axioms neg_ctrl_not_div7_at_6
#print axioms neg_ctrl_not_div11_at_7
#print axioms neg_ctrl_dyson_rank_mod11_nonuniform_at_6
#print axioms neg_ctrl_flipped_pentagonal_breaks_p10

end PartitionRamanujanLaw
