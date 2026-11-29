/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/OmsciSoundness.lean -- Kernel-Verified Lean 4 Soundness Proofs for OMSC01
  Zero sorry, zero native_decide, strictly standard core axioms.
-/

namespace Omsci

/-- Goldilocks prime p = 2^64 - 2^32 + 1 -/
def GF_P : Nat := 18446744069414584321

/-- Normalized Goldilocks reduction for x < 2 * GF_P -/
def gfNorm (x : Nat) : Nat :=
  if x ≥ GF_P then x - GF_P else x

/-- Abstract stage frame mirroring OMSC01 64-byte binary layout -/
structure StageFrame where
  stageId     : Nat
  prevHash    : Nat
  droidRole   : Nat
  claims      : Nat
  evidence    : Nat
  negCtrls    : Nat
  witnessLo   : Nat
  leanThms    : Nat
  sorryCount  : Nat
  natDecCount : Nat
  axiomsOk    : Bool
  frameHash   : Nat
  deriving Repr, DecidableEq

/-- Abstract capsule state mirroring OMSC01 672-byte binary header + 10 frames -/
structure Capsule where
  magicOk      : Bool
  auditSealed  : Bool
  stageMask    : Nat
  redteamFrame : StageFrame
  auditFrame   : StageFrame
  publishFrame : StageFrame
  chainValid   : Bool
  deriving Repr

/-- Fail-closed OMSC01 verifier predicate (matches omsci_core.om & omsci_publish.om) -/
def verifyCapsule (c : Capsule) : Bool :=
  c.magicOk &&
  c.auditSealed &&
  (c.stageMask == 1023) &&
  c.chainValid &&
  (c.redteamFrame.stageId == 6) &&
  (c.redteamFrame.negCtrls ≥ 1) &&
  (c.redteamFrame.negCtrls ≥ c.redteamFrame.claims) &&
  (c.auditFrame.stageId == 8) &&
  (c.auditFrame.leanThms ≥ 1) &&
  (c.auditFrame.sorryCount == 0) &&
  (c.auditFrame.natDecCount == 0) &&
  c.auditFrame.axiomsOk &&
  (c.publishFrame.stageId == 9)

/-- Draft-first Zenodo DOI gatekeeper (matches omsci_zenodo.om) -/
def authorizeLiveDoi (c : Capsule) (explicitPublish : Bool) : Bool :=
  verifyCapsule c && explicitPublish

/-- Theorem 1: Monotonic stage progression -- verified capsules reach S9 only after S6 and S8 -/
theorem stage_order_strict_monotonic (c : Capsule) (h : verifyCapsule c = true) :
    c.redteamFrame.stageId < c.auditFrame.stageId ∧
    c.auditFrame.stageId < c.publishFrame.stageId ∧
    c.stageMask = 1023 := by
  unfold verifyCapsule at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hmask⟩, _⟩, hs6⟩, _⟩, _⟩, hs8⟩, _⟩, _⟩, _⟩, _⟩, hs9⟩ := h
  omega

/-- Theorem 2: Chain tamper resistance -- invalidating chainValid unconditionally rejects capsule -/
theorem tamper_breaks_chain (c : Capsule) (htamp : c.chainValid = false) :
    verifyCapsule c = false := by
  unfold verifyCapsule
  simp [htamp]

/-- Theorem 3: Mandatory adversarial red-teaming -- verified capsules have >= 1 refuted control per claim -/
theorem redteam_requires_neg_ctrl (c : Capsule) (h : verifyCapsule c = true) :
    c.redteamFrame.negCtrls ≥ 1 ∧ c.redteamFrame.negCtrls ≥ c.redteamFrame.claims := by
  unfold verifyCapsule at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hnc1⟩, hnc2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨hnc1, hnc2⟩

/-- Theorem 4: Strict Lean 4 hygiene -- verified capsules have >= 1 theorem, 0 sorry, 0 native_decide, std axioms -/
theorem audit_requires_clean_lean (c : Capsule) (h : verifyCapsule c = true) :
    c.auditFrame.leanThms ≥ 1 ∧
    c.auditFrame.sorryCount = 0 ∧
    c.auditFrame.natDecCount = 0 ∧
    c.auditFrame.axiomsOk = true := by
  unfold verifyCapsule at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hthms⟩, hsry⟩, hnd⟩, hax⟩, _⟩ := h
  exact ⟨hthms, hsry, hnd, hax⟩

/-- Theorem 5: Publish unlock requires S8 AUDIT seal -/
theorem publish_requires_audit_seal (c : Capsule) (hunsealed : c.auditSealed = false) :
    verifyCapsule c = false := by
  unfold verifyCapsule
  simp [hunsealed]

/-- Theorem 6: Draft-first DOI safety -- live DOI minting requires BOTH verified capsule AND explicit flag -/
theorem live_doi_requires_audit_and_explicit_flag (c : Capsule) (flag : Bool) :
    authorizeLiveDoi c flag = true ↔ (verifyCapsule c = true ∧ flag = true) := by
  unfold authorizeLiveDoi
  simp [Bool.and_eq_true]

/-- Theorem 7: Goldilocks field normalization invariant -/
theorem goldilocks_norm_lt_p (x : Nat) (hx : x < 2 * GF_P) :
    gfNorm x < GF_P := by
  unfold gfNorm
  split <;> omega

/- =========================================================================
   Broken-Model Negative Controls (proving each gate is load-bearing)
   ========================================================================= -/

/-- Broken verifier #1: omits S6 REDTEAM negative-control check -/
def brokenVerifyNoRedteam (c : Capsule) : Bool :=
  c.magicOk && c.auditSealed && (c.stageMask == 1023) && c.chainValid &&
  (c.auditFrame.stageId == 8) && (c.auditFrame.leanThms ≥ 1) &&
  (c.auditFrame.sorryCount == 0) && (c.auditFrame.natDecCount == 0) &&
  c.auditFrame.axiomsOk && (c.publishFrame.stageId == 9)

/-- Broken verifier #2: omits Lean 4 sorryCount == 0 check -/
def brokenVerifyAllowsSorry (c : Capsule) : Bool :=
  c.magicOk && c.auditSealed && (c.stageMask == 1023) && c.chainValid &&
  (c.redteamFrame.stageId == 6) && (c.redteamFrame.negCtrls ≥ 1) &&
  (c.redteamFrame.negCtrls ≥ c.redteamFrame.claims) &&
  (c.auditFrame.stageId == 8) && (c.auditFrame.leanThms ≥ 1) &&
  (c.auditFrame.natDecCount == 0) && c.auditFrame.axiomsOk &&
  (c.publishFrame.stageId == 9)

/-- Broken Zenodo gatekeeper #3: omits explicitPublish flag -/
def brokenAuthorizeLiveDoi (c : Capsule) (_explicitPublish : Bool) : Bool :=
  verifyCapsule c

/-- Theorem 8 (Negative Control): Broken verifier #1 admits a 0-control manuscript that verifyCapsule rejects -/
theorem neg_ctrl_broken_skip_redteam_admits_zero_controls :
    ∃ c : Capsule, brokenVerifyNoRedteam c = true ∧ verifyCapsule c = false := by
  refine ⟨{
    magicOk := true, auditSealed := true, stageMask := 1023, chainValid := true,
    redteamFrame := ⟨6, 1, 7, 5, 10, 0, 42, 0, 0, 0, true, 99⟩,
    auditFrame   := ⟨8, 2, 9, 5, 10, 0, 43, 10, 0, 0, true, 100⟩,
    publishFrame := ⟨9, 3, 10, 5, 10, 0, 44, 10, 0, 0, true, 101⟩
  }, by decide, by decide⟩

/-- Theorem 9 (Negative Control): Broken verifier #2 admits sorryCount = 1 that verifyCapsule rejects -/
theorem neg_ctrl_broken_lean_gate_admits_sorry :
    ∃ c : Capsule, brokenVerifyAllowsSorry c = true ∧ verifyCapsule c = false := by
  refine ⟨{
    magicOk := true, auditSealed := true, stageMask := 1023, chainValid := true,
    redteamFrame := ⟨6, 1, 7, 5, 10, 6, 42, 0, 0, 0, true, 99⟩,
    auditFrame   := ⟨8, 2, 9, 5, 10, 6, 43, 10, 1, 0, true, 100⟩,
    publishFrame := ⟨9, 3, 10, 5, 10, 6, 44, 10, 1, 0, true, 101⟩
  }, by decide, by decide⟩

/-- Theorem 10 (Negative Control): Broken Zenodo gatekeeper mints live DOI without explicit flag -/
theorem neg_ctrl_broken_live_doi_skips_flag :
    ∃ c : Capsule, brokenAuthorizeLiveDoi c false = true ∧ authorizeLiveDoi c false = false := by
  refine ⟨{
    magicOk := true, auditSealed := true, stageMask := 1023, chainValid := true,
    redteamFrame := ⟨6, 1, 7, 5, 10, 6, 42, 0, 0, 0, true, 99⟩,
    auditFrame   := ⟨8, 2, 9, 5, 10, 6, 43, 10, 0, 0, true, 100⟩,
    publishFrame := ⟨9, 3, 10, 5, 10, 6, 44, 10, 0, 0, true, 101⟩
  }, by decide, by decide⟩

#print axioms stage_order_strict_monotonic
#print axioms tamper_breaks_chain
#print axioms redteam_requires_neg_ctrl
#print axioms audit_requires_clean_lean
#print axioms publish_requires_audit_seal
#print axioms live_doi_requires_audit_and_explicit_flag
#print axioms goldilocks_norm_lt_p
#print axioms neg_ctrl_broken_skip_redteam_admits_zero_controls
#print axioms neg_ctrl_broken_lean_gate_admits_sorry
#print axioms neg_ctrl_broken_live_doi_skips_flag

end Omsci
