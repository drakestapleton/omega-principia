/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/HolonExternalAuditLaw.lean -- Formal Separation, Sensitivity & Red-Team Controls
  for the Independent OMSC01 External Audit of CIRISAI/CIRISHolon (HEAD 4e0f4b42).
  Kernel-checked under Lean 4.36.0 with 0 sorry, 0 native_decide, strictly standard core axioms.
-/

namespace HolonExternalAudit

/- =========================================================================
   1. FRAME-JOIN-1 Sensitivity & Convention Bounds (Exact Integer Arithmetic)
   ========================================================================= -/

/-- Exact 4th power of an integer (models (M_Pl / v)^4 scaling in FRAME-JOIN-1). -/
def pow4 (x : Nat) : Nat := x * x * x * x

/-- Theorem 1: Switching the electroweak VEV convention from v = 174 GeV (v_SM / sqrt 2)
    to v = 246 GeV (v_SM) changes 1/v^4 by a factor strictly between 3.99 and 4.00
    (3662155776 / 916636176 = 3.995211887...). -/
theorem v174_vs_v246_fourth_power_ratio :
    399 * pow4 174 < 100 * pow4 246 ∧ 100 * pow4 246 < 400 * pow4 174 := by
  decide

/-- Theorem 2: Primary ratio r = 1.929 (1929/1000) under v = 174 GeV maps strictly below
    the lower edge 0.500 (500/1000) of the preregistered [1/2, 2] band when evaluated
    at v = 246 GeV: 1929 * 174^4 < 500 * 246^4. -/
theorem v246_maps_primary_below_band :
    1929 * pow4 174 < 500 * pow4 246 := by
  decide

/-- Theorem 3: Across the reader range tan(beta) in [45, 55], the FRAME-JOIN-1 ratio
    swings from r = 0.802 (tan beta = 55) to r = 4.450 (tan beta = 45), a factor > 5.54,
    which strictly exceeds the entire width (factor 4) of the preregistered [1/2, 2] band. -/
theorem tanbeta_spread_exceeds_band_width :
    4450 > 4 * 802 ∧ 100 * 4450 > 554 * 802 := by
  decide

/-- Theorem 4: Switching relativistic degrees of freedom g* from MSSM (228.75 = 915/4)
    to Standard Model (106.75 = 427/4) multiplies N_pred by sqrt(915/427), whose square
    exceeds 2.14, pushing the primary r = 1.929 strictly above the upper band edge 2.0:
    1929^2 * 915 > 2000^2 * 427. -/
theorem gstar_sm_pushes_primary_above_band :
    915 * 100 > 214 * 427 ∧ 1929 * 1929 * 915 > 2000 * 2000 * 427 := by
  decide

/- =========================================================================
   2. Formal Contract vs. Unproved Floating-Point Physics Separation Model
   ========================================================================= -/

/-- Two-layer external audit record for a hybrid Lean 4 + floating-point Rust physics repo. -/
structure HybridRepoAudit where
  leanFiles           : Nat
  leanSorryCount      : Nat
  leanNativeDecide    : Nat
  leanCustomAxioms    : Nat
  leanProvesFactors   : Bool
  leanBridgeToPhysics : Bool
  floatLorentzMatch   : Bool
  agplQuarantineClean : Bool
  witnessParityOk     : Bool
  deriving Repr, DecidableEq

/-- Predicate: the Lean 4 algebraic contract layer is kernel-clean. -/
def leanContractClean (r : HybridRepoAudit) : Bool :=
  (r.leanFiles ≥ 1) &&
  (r.leanSorryCount == 0) &&
  (r.leanNativeDecide == 0) &&
  (r.leanCustomAxioms == 0) &&
  r.leanProvesFactors

/-- Predicate: physical cosmology / Lorentz claims are formally certified by Lean 4. -/
def physicsFormallyCertified (r : HybridRepoAudit) : Bool :=
  leanContractClean r && r.leanBridgeToPhysics && r.floatLorentzMatch

/-- Strict OMSC01 external audit gate predicate. -/
def externalAuditGatePass (r : HybridRepoAudit) : Bool :=
  leanContractClean r &&
  r.agplQuarantineClean &&
  r.witnessParityOk

/-- Theorem 5 (Separation Law): A clean Lean 4 abstract contract (`Factors v q`, budget,
    stabilizer, merge law) with no formal bridge to the floating-point physics layer
    does NOT formally certify the physics layer. -/
theorem clean_lean_contract_does_not_certify_unbridged_physics :
    ∃ r : HybridRepoAudit,
      leanContractClean r = true ∧ physicsFormallyCertified r = false := by
  refine ⟨⟨36, 0, 0, 0, true, false, false, true, true⟩, by decide, by decide⟩

/-- Theorem 6: Passing the OMSC01 external audit gate guarantees zero sorry,
    zero native_decide, zero custom axioms, AGPL quarantine hygiene, and witness parity. -/
theorem externalAuditGatePass_implies_hygiene (r : HybridRepoAudit)
    (h : externalAuditGatePass r = true) :
    r.leanSorryCount = 0 ∧
    r.leanNativeDecide = 0 ∧
    r.leanCustomAxioms = 0 ∧
    r.agplQuarantineClean = true ∧
    r.witnessParityOk = true := by
  unfold externalAuditGatePass leanContractClean at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hsry⟩, hnd⟩, hax⟩, _⟩, hagpl⟩, hwp⟩ := h
  exact ⟨hsry, hnd, hax, hagpl, hwp⟩

/- =========================================================================
   3. Broken-Model Negative Controls (axiom-free, proving every gate is load-bearing)
   ========================================================================= -/

/-- Broken audit #1: ignores leanSorryCount. -/
def brokenAuditIgnoresSorry (r : HybridRepoAudit) : Bool :=
  (r.leanFiles ≥ 1) && (r.leanNativeDecide == 0) && (r.leanCustomAxioms == 0) &&
  r.leanProvesFactors && r.agplQuarantineClean && r.witnessParityOk

/-- Broken audit #2: ignores AGPL quarantine hygiene. -/
def brokenAuditIgnoresAgpl (r : HybridRepoAudit) : Bool :=
  leanContractClean r && r.witnessParityOk

/-- Broken audit #3: conflates a clean Lean contract with formal certification of
    unbridged floating-point physics. -/
def brokenConflatesContractWithPhysics (r : HybridRepoAudit) : Bool :=
  leanContractClean r

/-- Broken band checker #4: ignores the 1/v^4 convention shift at v = 246 GeV. -/
def strictInHalfToTwoBand (num den : Nat) : Bool :=
  (den > 0) && (2 * num ≥ den) && (num ≤ 2 * den)

def brokenBandIgnoresLowerEdge (num den : Nat) : Bool :=
  (den > 0) && (num ≤ 2 * den)

/-- Theorem 7 (Negative Control 1): Broken audit #1 admits a repo with sorry = 1. -/
theorem neg_ctrl_broken_audit_admits_sorry :
    ∃ r : HybridRepoAudit,
      brokenAuditIgnoresSorry r = true ∧ externalAuditGatePass r = false := by
  refine ⟨⟨36, 1, 0, 0, true, false, false, true, true⟩, by decide, by decide⟩

/-- Theorem 8 (Negative Control 2): Broken audit #2 admits an AGPL quarantine violation. -/
theorem neg_ctrl_broken_audit_admits_agpl_leak :
    ∃ r : HybridRepoAudit,
      brokenAuditIgnoresAgpl r = true ∧ externalAuditGatePass r = false := by
  refine ⟨⟨36, 0, 0, 0, true, false, false, false, true⟩, by decide, by decide⟩

/-- Theorem 9 (Negative Control 3): Conflating Lean contract cleanliness with physics
    certification erroneously certifies unbridged float physics (e.g. LORENTZ-1/2 miss). -/
theorem neg_ctrl_broken_conflates_lean_and_float :
    ∃ r : HybridRepoAudit,
      brokenConflatesContractWithPhysics r = true ∧ physicsFormallyCertified r = false := by
  refine ⟨⟨36, 0, 0, 0, true, false, false, true, true⟩, by decide, by decide⟩

/-- Theorem 10 (Negative Control 4): A broken band checker ignoring the lower edge accepts
    the v = 246 GeV shifted ratio r = 0.483 (483/1000) that strict [1/2, 2] rejects. -/
theorem neg_ctrl_broken_band_accepts_v246 :
    brokenBandIgnoresLowerEdge 483 1000 = true ∧ strictInHalfToTwoBand 483 1000 = false := by
  decide

#print axioms v174_vs_v246_fourth_power_ratio
#print axioms v246_maps_primary_below_band
#print axioms tanbeta_spread_exceeds_band_width
#print axioms gstar_sm_pushes_primary_above_band
#print axioms clean_lean_contract_does_not_certify_unbridged_physics
#print axioms externalAuditGatePass_implies_hygiene
#print axioms neg_ctrl_broken_audit_admits_sorry
#print axioms neg_ctrl_broken_audit_admits_agpl_leak
#print axioms neg_ctrl_broken_conflates_lean_and_float
#print axioms neg_ctrl_broken_band_accepts_v246

end HolonExternalAudit
