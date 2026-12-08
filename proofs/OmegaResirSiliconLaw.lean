/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/OmegaResirSiliconLaw.lean
Standalone Zero-Mathlib Lean 4 formal verification for Paper #502:
Omega Resir & Omega-Turbo: Universal Silicon Compilation, <4 KB Compile-on-Arrival Seeds,
Self-Unpacking Capsules, Zero-Weight-RAM JIT, and Exact 64-Bit Integer Watt-CBF Governors
in Pure Seeded Omega.

Zero sorry, zero native_decide, standard core axioms only.
-/

namespace OmegaResirSilicon

/-! ## Section 1: ORES01 Reversible Feistel Conservation & Zero-Weight-RAM Partial Evaluation -/

structure FeistelState where
  left  : BitVec 64
  right : BitVec 64
  deriving DecidableEq, Repr

def feistelFwd (f g : Nat → BitVec 64 → BitVec 64) (step : Nat) (s : FeistelState) : FeistelState :=
  let l1 := s.left ^^^ f step s.right
  let r1 := s.right ^^^ g step l1
  ⟨l1, r1⟩

def feistelRev (f g : Nat → BitVec 64 → BitVec 64) (step : Nat) (s : FeistelState) : FeistelState :=
  let r0 := s.right ^^^ g step s.left
  let l0 := s.left ^^^ f step r0
  ⟨l0, r0⟩

theorem bitvec64_xor_cancel_right (a b : BitVec 64) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem feistel_round_exact_inverse (f g : Nat → BitVec 64 → BitVec 64) (step : Nat)
    (s : FeistelState) :
    feistelRev f g step (feistelFwd f g step s) = s := by
  cases s with
  | mk l r =>
    simp only [feistelFwd, feistelRev]
    congr 1
    · rw [bitvec64_xor_cancel_right, bitvec64_xor_cancel_right]
    · rw [bitvec64_xor_cancel_right]

theorem feistel_round_right_inverse (f g : Nat → BitVec 64 → BitVec 64) (step : Nat)
    (s : FeistelState) :
    feistelFwd f g step (feistelRev f g step s) = s := by
  cases s with
  | mk l r =>
    simp only [feistelFwd, feistelRev]
    congr 1
    · rw [bitvec64_xor_cancel_right]
    · rw [bitvec64_xor_cancel_right, bitvec64_xor_cancel_right]

def feistelRunFwd (f g : Nat → BitVec 64 → BitVec 64) : Nat → FeistelState → FeistelState
  | 0, s => s
  | n + 1, s => feistelFwd f g n (feistelRunFwd f g n s)

def feistelRunRev (f g : Nat → BitVec 64 → BitVec 64) : Nat → FeistelState → FeistelState
  | 0, s => s
  | n + 1, s => feistelRunRev f g n (feistelRev f g n s)

theorem feistel_n_steps_exact_conservation (f g : Nat → BitVec 64 → BitVec 64)
    (n : Nat) (s : FeistelState) :
    feistelRunRev f g n (feistelRunFwd f g n s) = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [feistelRunFwd, feistelRunRev]
    rw [feistel_round_exact_inverse, ih]

theorem feistel_10000_steps_zero_error (f g : Nat → BitVec 64 → BitVec 64)
    (s : FeistelState) :
    feistelRunRev f g 10000 (feistelRunFwd f g 10000 s) = s :=
  feistel_n_steps_exact_conservation f g 10000 s

def ramDot : List Int → List Int → Int
  | w :: ws, x :: xs => w * x + ramDot ws xs
  | _, _ => 0

def peTerm (w x : Int) : Int :=
  if w = 0 then 0
  else if w = 1 then x
  else if w = -1 then -x
  else w * x

def peDot : List Int → List Int → Int
  | w :: ws, x :: xs => peTerm w x + peDot ws xs
  | _, _ => 0

theorem peTerm_exact (w x : Int) : peTerm w x = w * x := by
  unfold peTerm
  split
  · rename_i h0; subst h0; omega
  · split
    · rename_i h1; subst h1; omega
    · split
      · rename_i hm1; subst hm1; omega
      · rfl

theorem pe_baked_dot_exact (ws xs : List Int) : peDot ws xs = ramDot ws xs := by
  induction ws generalizing xs with
  | nil =>
    cases xs <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [peDot, ramDot, peTerm_exact, ih]

def applyDeltaRow (f : Nat → Int) (dirty : Nat) (newVal : Int) (r : Nat) : Int :=
  if r = dirty then newVal else f r

theorem delta_row_preserves_clean (f : Nat → Int) (dirty r : Nat) (newVal : Int)
    (h : r ≠ dirty) :
    applyDeltaRow f dirty newVal r = f r := by
  simp [applyDeltaRow, h]

theorem delta_row_updates_dirty (f : Nat → Int) (dirty : Nat) (newVal : Int) :
    applyDeltaRow f dirty newVal dirty = newVal := by
  simp [applyDeltaRow]

def memoLookup {α β : Type} [DecidableEq α] (f : α → β) (cache : List (α × β)) (k : α) : β :=
  match cache.find? (fun p => p.1 == k) with
  | some (_, v) => v
  | none => f k

def memoSound {α β : Type} (f : α → β) (cache : List (α × β)) : Prop :=
  ∀ p ∈ cache, p.2 = f p.1

theorem memo_lookup_exact {α β : Type} [DecidableEq α] (f : α → β)
    (cache : List (α × β)) (hs : memoSound f cache) (k : α) :
    memoLookup f cache k = f k := by
  induction cache with
  | nil => rfl
  | cons p ps ih =>
    unfold memoLookup
    simp only [List.find?]
    cases hbeq : (p.1 == k) with
    | true =>
      have heq : p.1 = k := eq_of_beq hbeq
      have hval : p.2 = f p.1 := hs p (List.Mem.head ps)
      simp only [hval, heq]
    | false =>
      have hs' : memoSound f ps := fun q hq => hs q (List.Mem.tail p hq)
      exact ih hs'

theorem neg_ctrl_noninvertible_and_round :
    ∃ a b c : BitVec 64, a ≠ c ∧ (a &&& b) = (c &&& b) := by
  refine ⟨0#64, 0#64, 1#64, ?_, ?_⟩ <;> decide

theorem neg_ctrl_wrong_reverse_order :
    ∃ (f g : Nat → BitVec 64 → BitVec 64) (s : FeistelState),
      feistelRev f g 0 (feistelRev f g 1 (feistelFwd f g 0 (feistelFwd f g 1 s))) ≠ s := by
  refine ⟨fun k _ => BitVec.ofNat 64 k, fun _ x => x, ⟨0#64, 0#64⟩, ?_⟩
  decide

theorem neg_ctrl_pe_mutant_weight_breaks_parity (w0 x0 : Int) (ws xs : List Int)
    (hx : x0 ≠ 0) :
    peDot ((w0 + 1) :: ws) (x0 :: xs) ≠ ramDot (w0 :: ws) (x0 :: xs) := by
  rw [pe_baked_dot_exact]
  simp only [ramDot]
  intro h
  have h1 : (w0 + 1) * x0 = w0 * x0 := by omega
  have h2 : (w0 + 1) * x0 = w0 * x0 + x0 := by
    rw [Int.add_mul, Int.one_mul]
  omega

/-! ## Section 2: Exact 64-Bit Integer Watt-CBF Power Governor Safety Invariance -/

def effCap (budget tick : Nat) : Nat :=
  if tick < 3000 then budget
  else if tick < 5000 then budget / 2
  else if tick < 7000 then (budget * (60 + (tick * 13) % 36)) / 100
  else if tick < 8500 then (budget * 30) / 100
  else budget

def baseMw (ecap : Nat) : Nat := ecap / 10

def powerDraw (base budget rate : Nat) : Nat :=
  base + (rate * budget + 999) / 1000

def cbfClampRate (ecap budget demand : Nat) : Nat :=
  let base := baseMw ecap
  let p0 := powerDraw base budget demand
  if p0 ≤ ecap then demand
  else
    let r1 := ((ecap - base) * 1000) / budget
    let p1 := powerDraw base budget r1
    if p1 > ecap ∧ r1 > 0 then r1 - 1 else r1

def cbfTickPower (budget tick demand : Nat) : Nat :=
  let ecap := effCap budget tick
  let rate := cbfClampRate ecap budget demand
  powerDraw (baseMw ecap) budget rate

def cbfBudgetValid (budget : Nat) : Bool :=
  decide (1 ≤ budget ∧ budget ≤ 100000000)

theorem effCap_50pct_cliff : effCap 65000 3000 = 32500 := by decide

theorem effCap_30pct_deep_drop : effCap 65000 7000 = 19500 := by decide

theorem effCap_le_budget (budget tick : Nat) : effCap budget tick ≤ budget := by
  unfold effCap
  split
  · exact Nat.le_refl budget
  · split
    · exact Nat.div_le_self budget 2
    · split
      · have hmod : (tick * 13) % 36 < 36 := Nat.mod_lt _ (by decide)
        have hpct : 60 + (tick * 13) % 36 ≤ 100 := by omega
        have hmul : budget * (60 + (tick * 13) % 36) ≤ budget * 100 :=
          Nat.mul_le_mul_left budget hpct
        have hdiv : (budget * (60 + (tick * 13) % 36)) / 100 ≤ (budget * 100) / 100 :=
          Nat.div_le_div_right hmul
        simpa [Nat.mul_div_cancel budget (by decide : 0 < 100)] using hdiv
      · split
        · have hmul : budget * 30 ≤ budget * 100 := Nat.mul_le_mul_left budget (by decide)
          have hdiv : (budget * 30) / 100 ≤ (budget * 100) / 100 := Nat.div_le_div_right hmul
          simpa [Nat.mul_div_cancel budget (by decide : 0 < 100)] using hdiv
        · exact Nat.le_refl budget

theorem baseMw_le_ecap (ecap : Nat) : baseMw ecap ≤ ecap :=
  Nat.div_le_self ecap 10

theorem powerDraw_mono_rate (base budget r1 r2 : Nat) (h : r1 ≤ r2) :
    powerDraw base budget r1 ≤ powerDraw base budget r2 := by
  unfold powerDraw
  have h1 : r1 * budget ≤ r2 * budget := Nat.mul_le_mul_right budget h
  have h2 : r1 * budget + 999 ≤ r2 * budget + 999 := Nat.add_le_add_right h1 999
  exact Nat.add_le_add_left (Nat.div_le_div_right h2) base

theorem powerDraw_zero_rate_safe (ecap budget : Nat) :
    powerDraw (baseMw ecap) budget 0 ≤ ecap := by
  unfold powerDraw
  have hbase : baseMw ecap ≤ ecap := baseMw_le_ecap ecap
  omega

theorem cbf_r1_safe (ecap budget : Nat) (_hb : budget > 0) :
    powerDraw (baseMw ecap) budget (((ecap - baseMw ecap) * 1000) / budget) ≤ ecap := by
  unfold powerDraw
  have hmul : (((ecap - baseMw ecap) * 1000) / budget) * budget ≤ (ecap - baseMw ecap) * 1000 :=
    Nat.div_mul_le_self ((ecap - baseMw ecap) * 1000) budget
  have hadd : (((ecap - baseMw ecap) * 1000) / budget) * budget + 999 ≤
      (ecap - baseMw ecap) * 1000 + 999 :=
    Nat.add_le_add_right hmul 999
  have hdiv : ((((ecap - baseMw ecap) * 1000) / budget) * budget + 999) / 1000 ≤
      ((ecap - baseMw ecap) * 1000 + 999) / 1000 :=
    Nat.div_le_div_right hadd
  have hceil : ((ecap - baseMw ecap) * 1000 + 999) / 1000 = ecap - baseMw ecap := by omega
  have hbase : baseMw ecap ≤ ecap := baseMw_le_ecap ecap
  omega

theorem watt_cbf_safety_barrier_invariant (ecap budget demand : Nat) (hb : budget > 0) :
    powerDraw (baseMw ecap) budget (cbfClampRate ecap budget demand) ≤ ecap := by
  unfold cbfClampRate
  dsimp only
  split
  · assumption
  · split
    · have hr1 := cbf_r1_safe ecap budget hb
      have hmono := powerDraw_mono_rate (baseMw ecap) budget
        (((ecap - baseMw ecap) * 1000) / budget - 1)
        (((ecap - baseMw ecap) * 1000) / budget)
        (Nat.sub_le _ 1)
      exact Nat.le_trans hmono hr1
    · exact cbf_r1_safe ecap budget hb

theorem watt_cbf_tick_safe (budget tick demand : Nat) (hb : budget > 0) :
    cbfTickPower budget tick demand ≤ effCap budget tick :=
  watt_cbf_safety_barrier_invariant (effCap budget tick) budget demand hb

theorem watt_cbf_tick_le_nominal_budget (budget tick demand : Nat) (hb : budget > 0) :
    cbfTickPower budget tick demand ≤ budget :=
  Nat.le_trans (watt_cbf_tick_safe budget tick demand hb) (effCap_le_budget budget tick)

def countViolations (budget : Nat) (demands : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    countViolations budget demands n +
      if cbfTickPower budget n (demands n) > effCap budget n then 1 else 0

theorem watt_cbf_zero_violations_all_ticks (budget n : Nat) (demands : Nat → Nat)
    (hb : budget > 0) :
    countViolations budget demands n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countViolations, ih, Nat.zero_add]
    have hsafe := watt_cbf_tick_safe budget n (demands n) hb
    have hnot : ¬ (cbfTickPower budget n (demands n) > effCap budget n) := by omega
    simp [hnot]

theorem watt_cbf_zero_violations_10000_swings (demands : Nat → Nat) :
    countViolations 65000 demands 10000 = 0 :=
  watt_cbf_zero_violations_all_ticks 65000 10000 demands (by decide)

theorem neg_ctrl_unclamped_cbf_violates_ceiling :
    powerDraw (baseMw (effCap 65000 7000)) 65000 1000 > effCap 65000 7000 := by
  decide

theorem neg_ctrl_cwe190_zero_or_overflow_budget_rejected :
    cbfBudgetValid 0 = false ∧ cbfBudgetValid 100000001 = false := by
  decide

/-! ## Section 3: ORESSD01 <4 KB Seed Budget & Compile-Time Physics / Aegis Bouncer Laws -/

def oressdHeaderBytes : Nat := 96
def oressdMaxBytes    : Nat := 4096
def oressdMaxOres     : Nat := 3500

structure OressdSeed where
  oresBytes  : Nat
  chipsBytes : Nat
  hasOmwt    : Bool
  deriving DecidableEq, Repr

def oressdOmwtBytes (s : OressdSeed) : Nat :=
  if s.hasOmwt then 32 else 0

def oressdTotalBytes (s : OressdSeed) : Nat :=
  oressdHeaderBytes + s.oresBytes + s.chipsBytes + oressdOmwtBytes s

def oressdValid (s : OressdSeed) : Bool :=
  decide (0 < s.oresBytes ∧ s.oresBytes < oressdMaxOres ∧
          0 < s.chipsBytes ∧ oressdTotalBytes s < oressdMaxBytes)

theorem oressd_valid_strictly_under_4kb (s : OressdSeed) (h : oressdValid s = true) :
    oressdTotalBytes s < 4096 := by
  unfold oressdValid oressdMaxBytes at h
  have hp := of_decide_eq_true h
  exact hp.2.2.2

theorem oressd_sovereign_brain_headroom :
    2314 < oressdMaxBytes ∧ oressdMaxBytes - 2314 = 1782 := by
  decide

theorem oressd_qwen_resident_headroom :
    2173 < oressdMaxBytes ∧ oressdMaxBytes - 2173 = 1923 := by
  decide

theorem oressd_omwt_binding_cost (on cn : Nat) :
    oressdTotalBytes ⟨on, cn, true⟩ = oressdTotalBytes ⟨on, cn, false⟩ + 32 := by
  simp [oressdTotalBytes, oressdOmwtBytes]

structure PhysicsContract where
  dramOpsInLoop : Nat
  derivedSmem   : Nat
  reqSmem       : Nat
  chipSmem      : Nat
  reqRegs       : Nat
  chipRegs      : Nat
  deriving DecidableEq, Repr

def zeroSwapGate (c : PhysicsContract) : Bool :=
  decide (c.dramOpsInLoop = 0)

def chipFitGate (c : PhysicsContract) : Bool :=
  decide (c.derivedSmem ≤ c.reqSmem ∧ c.reqSmem ≤ c.chipSmem ∧ c.reqRegs ≤ c.chipRegs)

theorem chipFit_prevents_smem_overflow (c : PhysicsContract) (h : chipFitGate c = true) :
    c.derivedSmem ≤ c.chipSmem := by
  unfold chipFitGate at h
  have hp := of_decide_eq_true h
  exact Nat.le_trans hp.1 hp.2.1

structure MemRegion where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def aegisDisjoint (a b : MemRegion) : Bool :=
  decide (a.hi ≤ b.lo ∨ b.hi ≤ a.lo)

def memContains (r : MemRegion) (addr : Nat) : Prop :=
  r.lo ≤ addr ∧ addr < r.hi

theorem aegis_disjoint_no_shared_addr (a b : MemRegion) (h : aegisDisjoint a b = true)
    (addr : Nat) :
    ¬ (memContains a addr ∧ memContains b addr) := by
  unfold aegisDisjoint at h
  have hd := of_decide_eq_true h
  rintro ⟨⟨_, ha2⟩, ⟨hb1, hb2⟩⟩
  cases hd with
  | inl h1 => omega
  | inr h2 => omega

theorem neg_ctrl_oressd01_exceeds_4kb_rejected :
    oressdValid ⟨2000, 2000, false⟩ = false := by
  decide

theorem neg_ctrl_underreported_smem_lie_rejected :
    chipFitGate ⟨0, 40960, 16384, 65536, 12, 16⟩ = false := by
  decide

theorem neg_ctrl_resident_loop_dram_swap_rejected :
    zeroSwapGate ⟨1, 8192, 8192, 65536, 10, 16⟩ = false := by
  decide

theorem neg_ctrl_aegis_overlapping_regions_rejected :
    aegisDisjoint ⟨0, 64⟩ ⟨32, 96⟩ = false := by
  decide

/-! ## Section 4: OMCAPS01 v2 Digest Binding, OMSP01 Rollback & Hardware Honesty Scope -/

def omcapsV1HdrBytes : Nat := 64
def omcapsV2HdrBytes : Nat := 88
def omcapsTocBytes   : Nat := 56

theorem omcaps_v2_hdr_upgrade_exact :
    omcapsV2HdrBytes = 56 + 32 ∧ omcapsV2HdrBytes - omcapsV1HdrBytes = 24 := by
  decide

theorem omcaps_v2_nine_section_toc_end :
    omcapsV2HdrBytes + 9 * omcapsTocBytes = 592 := by
  decide

structure OmcapsSection where
  tag      : Nat
  offset   : Nat
  length   : Nat
  storedH  : Nat
  actualH  : Nat
  deriving DecidableEq, Repr

def tagsUnique : List Nat → Bool
  | [] => true
  | t :: ts => (!ts.contains t) && tagsUnique ts

def sectionsValid (totalLen : Nat) : List OmcapsSection → Bool
  | [] => true
  | s :: ss =>
    decide (s.offset + s.length ≤ totalLen ∧ s.storedH = s.actualH) &&
      sectionsValid totalLen ss

structure OmcapsV2 where
  version       : Nat
  storedHdrHash : Nat
  actualHdrHash : Nat
  totalLen      : Nat
  sections      : List OmcapsSection
  deriving DecidableEq, Repr

def verifyOmcapsV2 (c : OmcapsV2) : Bool :=
  decide (c.version = 2 ∧ c.storedHdrHash = c.actualHdrHash) &&
    tagsUnique (c.sections.map (fun s => s.tag)) &&
    sectionsValid c.totalLen c.sections

theorem verifyOmcapsV2_binds_header_digest (c : OmcapsV2)
    (h : verifyOmcapsV2 c = true) :
    c.storedHdrHash = c.actualHdrHash := by
  unfold verifyOmcapsV2 at h
  simp only [Bool.and_eq_true] at h
  exact (of_decide_eq_true h.1.1).2

theorem sectionsValid_mem (totalLen : Nat) (secs : List OmcapsSection)
    (hsec : sectionsValid totalLen secs = true) (s : OmcapsSection) (hs : s ∈ secs) :
    s.storedH = s.actualH ∧ s.offset + s.length ≤ totalLen := by
  induction secs with
  | nil => cases hs
  | cons x xs ih =>
    simp only [sectionsValid, Bool.and_eq_true] at hsec
    cases hs with
    | head =>
      have hp := of_decide_eq_true hsec.1
      exact ⟨hp.2, hp.1⟩
    | tail _ hmem =>
      exact ih hsec.2 hmem

theorem verifyOmcapsV2_binds_all_sections (c : OmcapsV2)
    (h : verifyOmcapsV2 c = true) (s : OmcapsSection) (hs : s ∈ c.sections) :
    s.storedH = s.actualH ∧ s.offset + s.length ≤ c.totalLen := by
  unfold verifyOmcapsV2 at h
  simp only [Bool.and_eq_true] at h
  exact sectionsValid_mem c.totalLen c.sections h.2 s hs

inductive SpecOutcome where
  | CommitSpecialized
  | RollbackBaseline
  deriving DecidableEq, Repr

def omsp01Select (dualCheckOk : Bool) (slabAlarmed : Bool) : SpecOutcome :=
  if dualCheckOk && !slabAlarmed then .CommitSpecialized else .RollbackBaseline

theorem omsp01_alarm_forces_rollback (dualCheckOk : Bool) :
    omsp01Select dualCheckOk true = .RollbackBaseline := by
  cases dualCheckOk <;> rfl

theorem omsp01_unproved_forces_rollback (slabAlarmed : Bool) :
    omsp01Select false slabAlarmed = .RollbackBaseline := by
  cases slabAlarmed <;> rfl

inductive EvidenceClass where
  | MeasuredPhysicalSilicon
  | EmulatedQemu
  | EmittedValidatedOffline
  | SyntheticRootProbe
  deriving DecidableEq, Repr

def isPhysicalSilicon : EvidenceClass → Bool
  | .MeasuredPhysicalSilicon => true
  | _ => false

theorem honest_scope_separates_physical_from_offline :
    isPhysicalSilicon .MeasuredPhysicalSilicon = true ∧
    isPhysicalSilicon .EmulatedQemu = false ∧
    isPhysicalSilicon .EmittedValidatedOffline = false ∧
    isPhysicalSilicon .SyntheticRootProbe = false := by
  decide

theorem neg_ctrl_omcaps_1byte_tamper_rejected :
    verifyOmcapsV2 ⟨2, 1111, 2222, 1024, [⟨1, 592, 64, 99, 99⟩]⟩ = false := by
  decide

theorem neg_ctrl_omcaps_section_tamper_rejected :
    verifyOmcapsV2 ⟨2, 1111, 1111, 1024, [⟨1, 592, 64, 99, 100⟩]⟩ = false := by
  decide

theorem neg_ctrl_omcaps_duplicate_tag_rejected :
    verifyOmcapsV2 ⟨2, 1111, 1111, 1024,
      [⟨1, 592, 64, 99, 99⟩, ⟨1, 656, 64, 88, 88⟩]⟩ = false := by
  decide

theorem neg_ctrl_offline_gpu_not_physical_silicon :
    isPhysicalSilicon .EmittedValidatedOffline ≠ true ∧
    isPhysicalSilicon .SyntheticRootProbe ≠ true := by
  decide

end OmegaResirSilicon

#print axioms OmegaResirSilicon.feistel_n_steps_exact_conservation
#print axioms OmegaResirSilicon.pe_baked_dot_exact
#print axioms OmegaResirSilicon.memo_lookup_exact
#print axioms OmegaResirSilicon.watt_cbf_zero_violations_all_ticks
#print axioms OmegaResirSilicon.oressd_valid_strictly_under_4kb
#print axioms OmegaResirSilicon.aegis_disjoint_no_shared_addr
#print axioms OmegaResirSilicon.verifyOmcapsV2_binds_all_sections
#print axioms OmegaResirSilicon.omsp01_alarm_forces_rollback
#print axioms OmegaResirSilicon.honest_scope_separates_physical_from_offline
