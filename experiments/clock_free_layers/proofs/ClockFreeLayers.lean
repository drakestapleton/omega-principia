/-!
# Formal Finite-Model Safety & Identifiability Invariants for the 10-Layer Clock-Free Suite

Model-to-system link:
- Layer 1 model (`l1_step`, `l1_inv`): exact bit-for-bit transcription of the recovered and
  GB10-verified reversible rule `f_A = (sw0=0, a0=10, x0=15, sw1=0, a1=5, x1=9, gid=2, ord=0)`
  and its inverse `f_B_inv = (sw0=0, a0=6, x0=15, sw1=0, a1=11, x1=9, gid=2, ord=1)` from
  `experiments/clock_free_layers/frozen/layer_01_A_rules.tsv` and `layer_01_B_rules.tsv`.
- Layer 2 model (`countFifo6`, `countCyclic6`, `validM1`, `validM2`): exact 6-event FIFO poset
  (`A0<A1<A2`, `B0<B1<B2`, `A1<B1`), 4-cycle negative control (`A0->A1->B1->B2->A0`), and Step 5A
  unordered-mailbox matchings (`M1: A1->B1`, `M2: A3->B1`) from
  `experiments/clock_free_layers/public_obs/layer_02/`.
- Layer 5 model (`layer5_cristian_interval_sound`, `layer5_symmetric_bias_exact`): exact
  integer 4-timestamp clock exchange bounds `[b3 - a4, b2 - a1]` from
  `experiments/clock_free_layers/inference_src/infer_l05.om`.

Zero `sorry`, zero `native_decide`, standard core axioms only, plus 3 broken-model negative controls.
-/

set_option maxRecDepth 200000

namespace ClockFreeLayers

-- ============================================================
-- Layer 1: Bijectivity & Inverse Non-Identifiability on Fin 512
-- ============================================================

def l1_step_nat (s : Nat) : Nat :=
  let r0 := s % 16
  let r1 := (s / 16) % 16
  let m  := (s / 256) % 2
  let u0 := if m == 0 then (r0 + 10) % 16 else (r0 + 5) % 16
  let u1 := if m == 0 then Nat.xor r1 15 else Nat.xor r1 9
  let m1 := Nat.xor m (Nat.xor (u0 % 2) (u1 % 2))
  m1 * 256 + u1 * 16 + u0

def l1_inv_nat (s : Nat) : Nat :=
  let r0 := s % 16
  let r1 := (s / 16) % 16
  let m  := (s / 256) % 2
  let m1 := Nat.xor m (Nat.xor (r0 % 2) (r1 % 2))
  let u0 := if m1 == 0 then (r0 + 6) % 16 else (r0 + 11) % 16
  let u1 := if m1 == 0 then Nat.xor r1 15 else Nat.xor r1 9
  m1 * 256 + u1 * 16 + u0

def l1_step (s : Fin 512) : Fin 512 := ⟨l1_step_nat s.val % 512, Nat.mod_lt _ (by decide)⟩
def l1_inv  (s : Fin 512) : Fin 512 := ⟨l1_inv_nat s.val % 512, Nat.mod_lt _ (by decide)⟩

def checkAll512 (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && checkAll512 p n

theorem checkAll512_spec (p : Nat → Bool) :
    ∀ k, checkAll512 p k = true → ∀ i, i < k → p i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp [checkAll512] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact checkAll512_spec p n h.2 i hlt
    · exact h.1

theorem layer1_left_inv : ∀ s : Fin 512, l1_inv (l1_step s) = s := by
  have h : checkAll512 (fun n => decide (l1_inv_nat (l1_step_nat n % 512) % 512 = n)) 512 = true := by decide
  intro s
  have hs := checkAll512_spec _ 512 h s.val s.isLt
  apply Fin.ext
  exact of_decide_eq_true hs

theorem layer1_right_inv : ∀ s : Fin 512, l1_step (l1_inv s) = s := by
  have h : checkAll512 (fun n => decide (l1_step_nat (l1_inv_nat n % 512) % 512 = n)) 512 = true := by decide
  intro s
  have hs := checkAll512_spec _ 512 h s.val s.isLt
  apply Fin.ext
  exact of_decide_eq_true hs

theorem layer1_disjoint_everywhere : ∀ s : Fin 512, l1_step s ≠ l1_inv s := by
  have h : checkAll512 (fun n => decide (l1_step_nat n % 512 ≠ l1_inv_nat n % 512)) 512 = true := by decide
  intro s heq
  have hs := of_decide_eq_true (checkAll512_spec _ 512 h s.val s.isLt)
  exact hs (congrArg Fin.val heq)

-- Broken-model negative control 1: dropping mode bit collapses distinct states (non-bijective)
def l1_broken (s : Fin 512) : Fin 512 :=
  let r0 := s.val % 16
  let r1 := (s.val / 16) % 16
  let u0 := (r0 + 10) % 16
  let u1 := Nat.xor r1 15
  ⟨(u1 * 16 + u0) % 512, Nat.mod_lt _ (by decide)⟩

theorem neg_ctrl_layer1_nonbijective :
    ∃ a b : Fin 512, a ≠ b ∧ l1_broken a = l1_broken b := by
  refine ⟨⟨0, by decide⟩, ⟨256, by decide⟩, ?_, ?_⟩ <;> decide

-- ============================================================
-- Layer 2: 6-Event FIFO Linear Extensions & Unordered Mailbox
-- ============================================================

-- Events encoded as 0=A0, 1=A1, 2=A2, 3=B0, 4=B1, 5=B2.
-- Bitmask DP over remaining steps (fuel = 6 - popcount(done)) for exact legal-extension counting.
def bitSet (mask i : Nat) : Bool := (mask / (2 ^ i)) % 2 == 1

def fifoPreds : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => []
  | 4 => [3, 1]
  | 5 => [4]
  | _ => []

def cyclicPreds : Nat → List Nat
  | 0 => [5]
  | 1 => [0]
  | 2 => [1]
  | 3 => []
  | 4 => [3, 1]
  | 5 => [4]
  | _ => []

def enabled (preds : Nat → List Nat) (done i : Nat) : Bool :=
  !(bitSet done i) && (preds i).all (bitSet done)

def countExt (preds : Nat → List Nat) (filterFn : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, done =>
    ([0, 1, 2, 3, 4, 5].filter (fun i => enabled preds done i && filterFn done i)).foldl
      (fun acc i => acc + countExt preds filterFn fuel (done + 2 ^ i)) 0

theorem layer2_fifo_extensions_eq_10 :
    countExt fifoPreds (fun _ _ => true) 6 0 = 10 := by decide

-- Force B0 (3) before A0 (0): forbid picking 0 unless 3 is already done
theorem layer2_b0_before_a0_eq_3 :
    countExt fifoPreds (fun done i => if i == 0 then bitSet done 3 else true) 6 0 = 3 := by decide

-- Force A0 (0) before B0 (3): forbid picking 3 unless 0 is already done
theorem layer2_a0_before_b0_eq_7 :
    countExt fifoPreds (fun done i => if i == 3 then bitSet done 0 else true) 6 0 = 7 := by decide

-- Unordered mailbox (Step 5A): events 0=A0,1=A1(S1),2=A2,3=A3(S2),4=A4,5=B0,6=B1(R1),7=B2.
def posOf (l : List Nat) (x : Nat) : Nat := l.idxOf x

def validM1 (l : List Nat) : Bool :=
  (posOf l 0 < posOf l 1) && (posOf l 1 < posOf l 2) &&
  (posOf l 2 < posOf l 3) && (posOf l 3 < posOf l 4) &&
  (posOf l 5 < posOf l 6) && (posOf l 6 < posOf l 7) &&
  (posOf l 1 < posOf l 6)

def validM2 (l : List Nat) : Bool :=
  (posOf l 0 < posOf l 1) && (posOf l 1 < posOf l 2) &&
  (posOf l 2 < posOf l 3) && (posOf l 3 < posOf l 4) &&
  (posOf l 5 < posOf l 6) && (posOf l 6 < posOf l 7) &&
  (posOf l 3 < posOf l 6)

theorem layer2_unordered_mailbox_ambiguity :
    ∃ l1 l2 : List Nat,
      validM1 l1 = true ∧ posOf l1 6 < posOf l1 3 ∧
      validM2 l2 = true ∧ posOf l2 3 < posOf l2 6 ∧
      posOf l1 1 < posOf l1 6 ∧ posOf l2 1 < posOf l2 6 := by
  refine ⟨[0, 1, 5, 6, 7, 2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], ?_⟩
  decide

-- Broken-model negative control 2: cyclic trace (A0->A1->B1->B2->A0) admits 0 legal schedules
theorem neg_ctrl_layer2_cycle_zero_extensions :
    countExt cyclicPreds (fun _ _ => true) 6 0 = 0 := by decide

-- ============================================================
-- Layer 5: Cristian/Marzullo Interval Soundness & Symmetric Bias
-- ============================================================

theorem layer5_cristian_interval_sound
    (a1 b2 b3 a4 theta dout dret w : Int)
    (hdout : 0 ≤ dout) (hdret : 0 ≤ dret) (_hw : 0 ≤ w)
    (hb2 : b2 = a1 + dout + theta)
    (_hb3 : b3 = b2 + w)
    (ha4 : a4 = b3 - theta + dret) :
    b3 - a4 ≤ theta ∧ theta ≤ b2 - a1 := by
  omega

theorem layer5_symmetric_bias_exact
    (a1 b2 b3 a4 theta dout dret w : Int)
    (hb2 : b2 = a1 + dout + theta)
    (_hb3 : b3 = b2 + w)
    (ha4 : a4 = b3 - theta + dret) :
    (b2 - a1) + (b3 - a4) - 2 * theta = dout - dret := by
  omega

-- Broken-model negative control 3: symmetric-delay estimator misses true offset when dout != dret
theorem neg_ctrl_layer5_symmetric_fails_on_asymmetric :
    ∃ a1 b2 b3 a4 theta dout dret w : Int,
      0 ≤ dout ∧ 0 ≤ dret ∧ 0 ≤ w ∧
      b2 = a1 + dout + theta ∧ b3 = b2 + w ∧ a4 = b3 - theta + dret ∧
      ((b2 - a1) + (b3 - a4)) / 2 ≠ theta := by
  refine ⟨100, -432, -430, 228, -652, 120, 6, 2, ?_⟩
  omega

#print axioms layer1_left_inv
#print axioms layer1_right_inv
#print axioms layer1_disjoint_everywhere
#print axioms neg_ctrl_layer1_nonbijective
#print axioms layer2_fifo_extensions_eq_10
#print axioms layer2_b0_before_a0_eq_3
#print axioms layer2_a0_before_b0_eq_7
#print axioms layer2_unordered_mailbox_ambiguity
#print axioms neg_ctrl_layer2_cycle_zero_extensions
#print axioms layer5_cristian_interval_sound
#print axioms layer5_symmetric_bias_exact
#print axioms neg_ctrl_layer5_symmetric_fails_on_asymmetric

end ClockFreeLayers
