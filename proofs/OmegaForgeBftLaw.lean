/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/OmegaForgeBftLaw.lean
Standalone Zero-Mathlib Lean 4.36.0 formal verification for Paper #499:
4-Strand Byzantine Fault-Tolerant Build Consensus and Hermetic execpure CI/CD
Grown from a 408-Byte Seed (omega-forge-ci + omega-mv).

Zero sorry, zero native_decide, standard core axioms only.
-/

namespace OmegaForgeBft

/-! ## Section 1: 4-Strand BFT Quorum Uniqueness & Fail-Closed Safety (N = 3f + 1 = 4) -/

def bftN (f : Nat) : Nat := 3 * f + 1
def bftQuorum (f : Nat) : Nat := 2 * f + 1

theorem bft4_params : bftN 1 = 4 ∧ bftQuorum 1 = 3 := ⟨rfl, rfl⟩

def indEq (a b : Nat) : Nat := if a = b then 1 else 0

def count4 (d0 d1 d2 d3 x : Nat) : Nat :=
  indEq d0 x + indEq d1 x + indEq d2 x + indEq d3 x

theorem indEq_le_one (a b : Nat) : indEq a b ≤ 1 := by
  unfold indEq
  split <;> omega

theorem indEq_disjoint_sum (s x y : Nat) (hxy : x ≠ y) :
    indEq s x + indEq s y ≤ 1 := by
  unfold indEq
  split <;> split
  · rename_i h1 h2
    exact False.elim (hxy (h1.symm.trans h2))
  · omega
  · omega
  · omega

theorem count4_le_four (d0 d1 d2 d3 x : Nat) :
    count4 d0 d1 d2 d3 x ≤ 4 := by
  unfold count4
  have h0 := indEq_le_one d0 x
  have h1 := indEq_le_one d1 x
  have h2 := indEq_le_one d2 x
  have h3 := indEq_le_one d3 x
  omega

theorem count4_disjoint_sum_le_four (d0 d1 d2 d3 x y : Nat) (hxy : x ≠ y) :
    count4 d0 d1 d2 d3 x + count4 d0 d1 d2 d3 y ≤ 4 := by
  unfold count4
  have h0 := indEq_disjoint_sum d0 x y hxy
  have h1 := indEq_disjoint_sum d1 x y hxy
  have h2 := indEq_disjoint_sum d2 x y hxy
  have h3 := indEq_disjoint_sum d3 x y hxy
  omega

theorem bft4_quorum_unique (d0 d1 d2 d3 x y : Nat)
    (hx : count4 d0 d1 d2 d3 x ≥ 3)
    (hy : count4 d0 d1 d2 d3 y ≥ 3) :
    x = y := by
  by_cases hxy : x = y
  · exact hxy
  · have hsum := count4_disjoint_sum_le_four d0 d1 d2 d3 x y hxy
    omega

theorem bft4_single_trojan_cannot_forge (d0 d1 d2 d3 honest forged : Nat)
    (hhonest : count4 d0 d1 d2 d3 honest ≥ 3)
    (hne : forged ≠ honest) :
    count4 d0 d1 d2 d3 forged ≤ 1 := by
  have hsum := count4_disjoint_sum_le_four d0 d1 d2 d3 honest forged (Ne.symm hne)
  omega

theorem bft4_single_trojan_cannot_reach_quorum (d0 d1 d2 d3 honest forged : Nat)
    (hhonest : count4 d0 d1 d2 d3 honest ≥ 3)
    (hne : forged ≠ honest) :
    ¬ (count4 d0 d1 d2 d3 forged ≥ 3) := by
  have hle := bft4_single_trojan_cannot_forge d0 d1 d2 d3 honest forged hhonest hne
  omega

inductive BftVerdict where
  | Quorum4 (digest : Nat)
  | Healed3 (digest : Nat) (quarantinedStrand : Nat)
  | NoQuorum
  deriving DecidableEq

def findOutlier4 (d0 d1 d2 _d3 w : Nat) : Nat :=
  if d0 ≠ w then 0
  else if d1 ≠ w then 1
  else if d2 ≠ w then 2
  else 3

def bft4Decide (d0 d1 d2 d3 : Nat) : BftVerdict :=
  if count4 d0 d1 d2 d3 d0 = 4 then
    .Quorum4 d0
  else if count4 d0 d1 d2 d3 d0 = 3 then
    .Healed3 d0 (findOutlier4 d0 d1 d2 d3 d0)
  else if count4 d0 d1 d2 d3 d1 = 3 then
    .Healed3 d1 (findOutlier4 d0 d1 d2 d3 d1)
  else
    .NoQuorum

def bftExitCode : BftVerdict → Nat
  | .Quorum4 _ => 0
  | .Healed3 _ _ => 0
  | .NoQuorum => 20

def bftShipped : BftVerdict → Bool
  | .Quorum4 _ => true
  | .Healed3 _ _ => true
  | .NoQuorum => false

theorem bft4_all_honest_quorum4 (h : Nat) :
    bft4Decide h h h h = .Quorum4 h := by
  unfold bft4Decide count4 indEq
  simp

theorem bft4_heals_strand3_trojan (h t : Nat) (hne : t ≠ h) :
    bft4Decide h h h t = .Healed3 h 3 := by
  unfold bft4Decide count4 indEq findOutlier4
  simp [hne]

theorem bft4_heals_strand0_trojan (h t : Nat) (hne : t ≠ h) :
    bft4Decide t h h h = .Healed3 h 0 := by
  have hne' : h ≠ t := Ne.symm hne
  unfold bft4Decide count4 indEq findOutlier4
  simp [hne, hne']

theorem bft4_heals_strand1_trojan (h t : Nat) (hne : t ≠ h) :
    bft4Decide h t h h = .Healed3 h 1 := by
  unfold bft4Decide count4 indEq findOutlier4
  simp [hne]

theorem bft4_heals_strand2_trojan (h t : Nat) (hne : t ≠ h) :
    bft4Decide h h t h = .Healed3 h 2 := by
  unfold bft4Decide count4 indEq findOutlier4
  simp [hne]

theorem bft4_no_quorum_halts_exit20 (d0 d1 d2 d3 : Nat)
    (h : bft4Decide d0 d1 d2 d3 = .NoQuorum) :
    bftExitCode (bft4Decide d0 d1 d2 d3) = 20 ∧
    bftShipped (bft4Decide d0 d1 d2 d3) = false := by
  rw [h]
  exact ⟨rfl, rfl⟩

theorem bft4_shipped_implies_count_ge_3 (d0 d1 d2 d3 : Nat) (w : Nat)
    (hship : bft4Decide d0 d1 d2 d3 = .Quorum4 w ∨
             ∃ q, bft4Decide d0 d1 d2 d3 = .Healed3 w q) :
    count4 d0 d1 d2 d3 w ≥ 3 := by
  unfold bft4Decide at hship
  split at hship
  · rename_i hc4
    rcases hship with hq | ⟨q, hh⟩
    · injection hq with hw; subst hw; omega
    · cases hh
  · split at hship
    · rename_i hc3
      rcases hship with hq | ⟨q, hh⟩
      · cases hq
      · injection hh with hw _; subst hw; omega
    · split at hship
      · rename_i hc31
        rcases hship with hq | ⟨q, hh⟩
        · cases hq
        · injection hh with hw _; subst hw; omega
      · rcases hship with hq | ⟨q, hh⟩
        · cases hq
        · cases hh

theorem bft4_fail_closed_when_max_count_le_2 (d0 d1 d2 d3 : Nat)
    (h0 : count4 d0 d1 d2 d3 d0 ≤ 2)
    (h1 : count4 d0 d1 d2 d3 d1 ≤ 2) :
    bft4Decide d0 d1 d2 d3 = .NoQuorum := by
  unfold bft4Decide
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

/-! ## Section 2: Diverse Double Compilation (DDC) 3-Way Fixpoint Soundness -/

structure DdcChain where
  compile : Nat → Nat → Nat
  om4Seed : Nat
  omcSrc : Nat
  pinnedOmc : Nat

def ddcStage1 (c : DdcChain) : Nat := c.compile c.om4Seed c.omcSrc
def ddcStage2 (c : DdcChain) : Nat := c.compile (ddcStage1 c) c.omcSrc

def ddcFixpoint3Way (c : DdcChain) : Prop :=
  ddcStage1 c = c.pinnedOmc ∧ ddcStage2 c = c.pinnedOmc

theorem ddc_fixpoint_implies_stage_eq (c : DdcChain) (h : ddcFixpoint3Way c) :
    ddcStage1 c = ddcStage2 c := by
  exact h.1.trans h.2.symm

theorem ddc_fixpoint_bft4_heals_trojan (c : DdcChain) (hfix : ddcFixpoint3Way c)
    (target trojanArt : Nat)
    (hne : trojanArt ≠ c.compile c.pinnedOmc target) :
    bft4Decide
      (c.compile c.pinnedOmc target)
      (c.compile (ddcStage1 c) target)
      (c.compile (ddcStage2 c) target)
      trojanArt
    = .Healed3 (c.compile c.pinnedOmc target) 3 := by
  rw [hfix.1, hfix.2]
  exact bft4_heals_strand3_trojan (c.compile c.pinnedOmc target) trojanArt hne

theorem ddc_fixpoint_all_honest_quorum4 (c : DdcChain) (hfix : ddcFixpoint3Way c)
    (target : Nat) :
    bft4Decide
      (c.compile c.pinnedOmc target)
      (c.compile (ddcStage1 c) target)
      (c.compile (ddcStage2 c) target)
      (c.compile c.pinnedOmc target)
    = .Quorum4 (c.compile c.pinnedOmc target) := by
  rw [hfix.1, hfix.2]
  exact bft4_all_honest_quorum4 (c.compile c.pinnedOmc target)

/-! ## Section 3: Hermetic execpure Kernel Sandbox Invariants (Landlock + seccomp + 7 prlimit64) -/

inductive Syscall where
  | Read0
  | Write1
  | Write2
  | ExitGroup
  | OpenAt
  | Socket
  | Fork
  | Clone
  | Brk
  | Mmap
  deriving DecidableEq

def execpureAllows : Syscall → Bool
  | .Read0 => true
  | .Write1 => true
  | .Write2 => true
  | .ExitGroup => true
  | _ => false

structure Rlimit7 where
  cpuSec : Nat
  fsizeBytes : Nat
  stackBytes : Nat
  coreBytes : Nat
  nproc : Nat
  nofile : Nat
  asBytes : Nat

def rlimitsValid (r : Rlimit7) : Bool :=
  decide (r.cpuSec ≤ 2) &&
  decide (r.fsizeBytes ≤ 1048576) &&
  decide (r.stackBytes ≤ 8388608) &&
  decide (r.coreBytes = 0) &&
  decide (r.nproc = 0) &&
  decide (r.nofile ≤ 4) &&
  decide (r.asBytes ≤ 134217728)

structure ExecpureProfile where
  landlockAbi3 : Bool
  noNewPrivs : Bool
  seccompStdio : Bool
  rlimits : Rlimit7
  syscalls : List Syscall

def execpureAdmit (p : ExecpureProfile) : Bool :=
  p.landlockAbi3 && p.noNewPrivs && p.seccompStdio &&
  rlimitsValid p.rlimits && p.syscalls.all execpureAllows

def defaultRlimit7 : Rlimit7 :=
  { cpuSec := 2
    fsizeBytes := 1048576
    stackBytes := 8388608
    coreBytes := 0
    nproc := 0
    nofile := 4
    asBytes := 134217728 }

def pureOmTestProfile : ExecpureProfile :=
  { landlockAbi3 := true
    noNewPrivs := true
    seccompStdio := true
    rlimits := defaultRlimit7
    syscalls := [.Read0, .Write1, .ExitGroup] }

theorem pure_om_test_admitted : execpureAdmit pureOmTestProfile = true := by decide

theorem execpure_admit_enforces_landlock_and_nnp (p : ExecpureProfile)
    (h : execpureAdmit p = true) :
    p.landlockAbi3 = true ∧ p.noNewPrivs = true ∧ p.seccompStdio = true := by
  simp [execpureAdmit] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

theorem execpure_admit_enforces_rlimits (p : ExecpureProfile)
    (h : execpureAdmit p = true) :
    p.rlimits.coreBytes = 0 ∧ p.rlimits.nproc = 0 ∧ p.rlimits.nofile ≤ 4 := by
  simp [execpureAdmit, rlimitsValid] at h
  exact ⟨h.1.2.1.1.1.2, h.1.2.1.1.2, h.1.2.1.2⟩

theorem execpure_admit_forbids_non_stdio (p : ExecpureProfile)
    (h : execpureAdmit p = true) (sc : Syscall) (hsc : sc ∈ p.syscalls) :
    execpureAllows sc = true := by
  simp [execpureAdmit] at h
  exact h.2 sc hsc

/-! ## Section 4: OMEGA-MEMO Content-Addressed Cache & Tamper-Evident Chain -/

structure MemoEntry where
  attSrcHash : Nat
  attCmpHash : Nat
  attArtHash : Nat
  storedChainHead : Nat

def memoVerifyCode (e : MemoEntry) (curSrc curCmp diskArt recomputedHead : Nat) : Nat :=
  if curSrc = e.attSrcHash ∧ curCmp = e.attCmpHash ∧
     diskArt = e.attArtHash ∧ recomputedHead = e.storedChainHead
  then 0
  else 21

theorem memo_verify_clean_returns_0 (e : MemoEntry) :
    memoVerifyCode e e.attSrcHash e.attCmpHash e.attArtHash e.storedChainHead = 0 := by
  unfold memoVerifyCode
  simp

theorem memo_verify_disk_tamper_returns_21 (e : MemoEntry) (badDisk : Nat)
    (hbad : badDisk ≠ e.attArtHash) :
    memoVerifyCode e e.attSrcHash e.attCmpHash badDisk e.storedChainHead = 21 := by
  unfold memoVerifyCode
  simp [hbad]

theorem memo_verify_chain_tamper_returns_21 (e : MemoEntry) (badHead : Nat)
    (hbad : badHead ≠ e.storedChainHead) :
    memoVerifyCode e e.attSrcHash e.attCmpHash e.attArtHash badHead = 21 := by
  unfold memoVerifyCode
  simp [hbad]

theorem memo_verify_compiler_drift_returns_21 (e : MemoEntry) (badCmp : Nat)
    (hbad : badCmp ≠ e.attCmpHash) :
    memoVerifyCode e e.attSrcHash badCmp e.attArtHash e.storedChainHead = 21 := by
  unfold memoVerifyCode
  simp [hbad]

/-! ## Section 5: Broken-Model Negative Controls (Non-Vacuity Refutations) -/

theorem neg_ctrl_quorum_2_allows_split_brain :
    count4 100 100 200 200 100 ≥ 2 ∧ count4 100 100 200 200 200 ≥ 2 ∧ (100 : Nat) ≠ 200 := by
  decide

theorem neg_ctrl_colluding_2v2_refused_by_bft4 (h t : Nat) (hne : h ≠ t) :
    bft4Decide h h t t = .NoQuorum ∧ bftExitCode (bft4Decide h h t t) = 20 := by
  have hne' : t ≠ h := Ne.symm hne
  have hd : bft4Decide h h t t = .NoQuorum := by
    unfold bft4Decide count4 indEq
    simp [hne']
  exact ⟨hd, by rw [hd]; rfl⟩

theorem neg_ctrl_divergent_2_1_1_refused_by_bft4 (h t1 t2 : Nat)
    (h1 : h ≠ t1) (h2 : h ≠ t2) :
    bft4Decide h h t1 t2 = .NoQuorum ∧ bftExitCode (bft4Decide h h t1 t2) = 20 := by
  have h1' : t1 ≠ h := Ne.symm h1
  have h2' : t2 ≠ h := Ne.symm h2
  have hd : bft4Decide h h t1 t2 = .NoQuorum := by
    unfold bft4Decide count4 indEq
    simp [h1', h2']
  exact ⟨hd, by rw [hd]; rfl⟩

def hostilePasswdProfile : ExecpureProfile :=
  { pureOmTestProfile with syscalls := [.OpenAt, .Read0, .Write1, .ExitGroup] }

theorem neg_ctrl_hostile_passwd_openat_blocked :
    execpureAdmit hostilePasswdProfile = false := by decide

def hostileNetProfile : ExecpureProfile :=
  { pureOmTestProfile with syscalls := [.Socket, .Write1, .ExitGroup] }

theorem neg_ctrl_hostile_net_socket_blocked :
    execpureAdmit hostileNetProfile = false := by decide

def hostileForkProfile : ExecpureProfile :=
  { pureOmTestProfile with syscalls := [.Fork, .Write1, .ExitGroup] }

theorem neg_ctrl_hostile_fork_blocked :
    execpureAdmit hostileForkProfile = false := by decide

def brokenNprocProfile : ExecpureProfile :=
  { pureOmTestProfile with rlimits := { defaultRlimit7 with nproc := 1 } }

theorem neg_ctrl_rlimit_nproc_nonzero_rejected :
    execpureAdmit brokenNprocProfile = false := by decide

def mtimeOnlyHit (srcMtime binMtime : Nat) : Bool := decide (srcMtime ≤ binMtime)

theorem neg_ctrl_mtime_cache_misses_disk_tamper :
    mtimeOnlyHit 10 20 = true ∧
    memoVerifyCode ⟨1, 2, 3, 4⟩ 1 2 999 4 = 21 := by decide

def singleStrandShip (art : Nat) : Nat := art

theorem neg_ctrl_single_strand_ships_trojan_while_bft4_heals :
    singleStrandShip 999 = 999 ∧
    bft4Decide 100 100 100 999 = .Healed3 100 3 := by decide

/-! ## Axiom Hygiene Audits (Standard Core Axioms Only) -/

#print axioms bft4_quorum_unique
#print axioms bft4_single_trojan_cannot_forge
#print axioms bft4_single_trojan_cannot_reach_quorum
#print axioms bft4_all_honest_quorum4
#print axioms bft4_heals_strand3_trojan
#print axioms bft4_no_quorum_halts_exit20
#print axioms bft4_shipped_implies_count_ge_3
#print axioms bft4_fail_closed_when_max_count_le_2
#print axioms ddc_fixpoint_implies_stage_eq
#print axioms ddc_fixpoint_bft4_heals_trojan
#print axioms ddc_fixpoint_all_honest_quorum4
#print axioms pure_om_test_admitted
#print axioms execpure_admit_enforces_landlock_and_nnp
#print axioms execpure_admit_enforces_rlimits
#print axioms execpure_admit_forbids_non_stdio
#print axioms memo_verify_clean_returns_0
#print axioms memo_verify_disk_tamper_returns_21
#print axioms memo_verify_chain_tamper_returns_21
#print axioms neg_ctrl_quorum_2_allows_split_brain
#print axioms neg_ctrl_colluding_2v2_refused_by_bft4
#print axioms neg_ctrl_divergent_2_1_1_refused_by_bft4
#print axioms neg_ctrl_hostile_passwd_openat_blocked
#print axioms neg_ctrl_hostile_net_socket_blocked
#print axioms neg_ctrl_hostile_fork_blocked
#print axioms neg_ctrl_rlimit_nproc_nonzero_rejected
#print axioms neg_ctrl_mtime_cache_misses_disk_tamper
#print axioms neg_ctrl_single_strand_ships_trojan_while_bft4_heals

end OmegaForgeBft
