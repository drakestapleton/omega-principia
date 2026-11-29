/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/CertifiedMtpHead.lean -- Kernel-Verified Lean 4 Soundness Proofs
  for Certified Vocabulary-Head Shortlists and Asymmetric Speculative Decoding.
  Zero sorry, zero native_decide, strictly standard core axioms.
-/

namespace CertifiedMtpHead

/- =========================================================================
   1. Certified Shortlist Soundness & Strict Exclusion of Losers
   ========================================================================= -/

/-- Certified shortlist membership predicate: token i survives iff its upper bound
    a_i + e_i is at least the reference token's lower bound aStar - eStar. -/
def inShortlist (ai ei aStar eStar : Int) : Bool :=
  decide (aStar - eStar ≤ ai + ei)

/-- Theorem 1: Soundness of the certified shortlist.
    Whenever |zStar - aStar| <= eStar (lower half: aStar - eStar <= zStar),
    |zi - ai| <= ei (upper half: zi <= ai + ei), and i ties or beats jStar
    (zStar <= zi, in particular when i is the exact argmax), token i is
    unconditionally retained in the certified shortlist C. -/
theorem certified_shortlist_sound
    (zi ai ei zStar aStar eStar : Int)
    (h_lo : aStar - eStar ≤ zStar)
    (h_hi : zi ≤ ai + ei)
    (h_win : zStar ≤ zi) :
    inShortlist ai ei aStar eStar = true := by
  unfold inShortlist
  simp
  omega

/-- Theorem 2: Strict exclusion of non-winners.
    Every token excluded from C is strictly suboptimal (zi < zStar <= max_k z_k). -/
theorem certified_shortlist_excludes_only_losers
    (zi ai ei zStar aStar eStar : Int)
    (h_lo : aStar - eStar ≤ zStar)
    (h_hi : zi ≤ ai + ei)
    (h_out : inShortlist ai ei aStar eStar = false) :
    zi < zStar := by
  unfold inShortlist at h_out
  simp at h_out
  omega

/- =========================================================================
   2. Broken-Model Negative Control 1: Uncertified Heuristic Top-1 Fails
   ========================================================================= -/

/-- Uncertified heuristic top-1 selector over two tokens: picks token 0 iff a0 >= a1. -/
def heuristicTop1 (a0 a1 : Int) : Nat :=
  if a0 ≥ a1 then 0 else 1

/-- Theorem 3 (Negative Control 1): On an explicit 2-token witness satisfying
    |z_i - a_i| <= e_i (z=[100,101], a=[102,99], e=[3,3]), heuristic top-1 selects
    token 0 (suboptimal, z0 < z1), whereas the certified shortlist retains BOTH
    tokens so exact rescoring uniquely recovers token 1. -/
theorem neg_ctrl_heuristic_top1_misses_exact_argmax :
    let z0 : Int := 100
    let z1 : Int := 101
    let a0 : Int := 102
    let a1 : Int := 99
    let e0 : Int := 3
    let e1 : Int := 3
    (a0 - e0 ≤ z0 ∧ z0 ≤ a0 + e0) ∧
    (a1 - e1 ≤ z1 ∧ z1 ≤ a1 + e1) ∧
    heuristicTop1 a0 a1 = 0 ∧
    z0 < z1 ∧
    inShortlist a0 e0 a0 e0 = true ∧
    inShortlist a1 e1 a0 e0 = true := by
  decide

/- =========================================================================
   3. Broken-Model Negative Control 2: Omitting Higham gamma_n Term Fails
   ========================================================================= -/

/-- Theorem 4 (Negative Control 2): When total error e_i = e_cs + e_fp includes
    Higham floating-point inner-product rounding e_fp, dropping e_fp produces a
    broken shortlist that excludes the true exact winner (z1 = 103 > z0 = 100),
    whereas the full bound retains token 1. -/
theorem neg_ctrl_omitting_higham_gamma_unsound :
    let z0 : Int := 100
    let z1 : Int := 103
    let a0 : Int := 102
    let a1 : Int := 98
    let e_cs0 : Int := 1
    let e_fp0 : Int := 1
    let e_cs1 : Int := 2
    let e_fp1 : Int := 3
    (a0 - (e_cs0 + e_fp0) ≤ z0 ∧ z0 ≤ a0 + (e_cs0 + e_fp0)) ∧
    (a1 - (e_cs1 + e_fp1) ≤ z1 ∧ z1 ≤ a1 + (e_cs1 + e_fp1)) ∧
    z0 < z1 ∧
    inShortlist a1 e_cs1 a0 e_cs0 = false ∧
    inShortlist a1 (e_cs1 + e_fp1) a0 (e_cs0 + e_fp0) = true := by
  decide

/- =========================================================================
   4. Monotonicity in Error Radius & Exact Higham Constant for D = 5120
   ========================================================================= -/

/-- Theorem 5: Monotone shortlist expansion under looser error bounds (b=8 -> b=4). -/
theorem shortlist_monotone_in_error
    (ai aStar e0 e0' eStar eStar' : Int)
    (he0 : e0 ≤ e0')
    (heS : eStar ≤ eStar')
    (h_in : inShortlist ai e0 aStar eStar = true) :
    inShortlist ai e0' aStar eStar' = true := by
  unfold inShortlist at *
  simp at *
  omega

/-- Theorem 6: Exact Higham constant gamma_5120 = (5120 * 2^-24) / (1 - 5120 * 2^-24)
    reduces exactly to 5/16379 and satisfies 5/16379 < 305270/10^9. -/
theorem higham_gamma_5120_bound :
    5120 * 16379 = 5 * (16777216 - 5120) ∧
    5 * 1000000000 < 305270 * 16379 := by
  decide

/- =========================================================================
   5. Asymmetric Speculative Verify Exactness & Negative Controls
   ========================================================================= -/

/-- Speculative greedy verify step: given draft tokens and exact target tokens,
    emits every matching draft prefix token plus the first exact target token
    at the mismatch (or bonus token if all drafts match). -/
def specVerify : List Nat → List Nat → List Nat
  | [], [] => []
  | [], t :: _ => [t]
  | _ :: _, [] => []
  | d :: ds, t :: ts =>
      if d == t then t :: specVerify ds ts else [t]

/-- Helper: specVerify always emits a prefix of the exact target sequence. -/
theorem specVerify_isPrefix (draft target : List Nat) :
    List.IsPrefix (specVerify draft target) target := by
  induction draft generalizing target with
  | nil =>
      cases target with
      | nil => exact ⟨[], rfl⟩
      | cons t ts => exact ⟨ts, rfl⟩
  | cons d ds ih =>
      cases target with
      | nil => exact ⟨[], rfl⟩
      | cons t ts =>
          unfold specVerify
          by_cases h : (d == t) = true
          · simp [h]
            exact ih ts
          · simp [h]

/-- Theorem 7: Speculative verify emits >= 1 token and is ALWAYS an exact prefix of
    the target greedy sequence, regardless of draft head quantization (e.g. int4-g128). -/
theorem speculative_verify_emits_exact_greedy_prefix
    (draft : List Nat) (t : Nat) (ts : List Nat) :
    1 ≤ (specVerify draft (t :: ts)).length ∧
    List.IsPrefix (specVerify draft (t :: ts)) (t :: ts) := by
  constructor
  · cases draft with
    | nil => simp [specVerify]
    | cons d ds =>
        unfold specVerify
        by_cases h : (d == t) = true
        · simp [h]
        · simp [h]
  · exact specVerify_isPrefix draft (t :: ts)

/-- Theorem 8 (Negative Control 3): Replacing certified exact target verification
    with an uncertified approximate verify head (e.g. raw int4 argmax mismatch)
    breaks exact target prefix preservation. -/
theorem neg_ctrl_uncertified_verify_corrupts_output :
    let draft : List Nat := [71093, 999]
    let exactTarget : List Nat := [71093, 66, 198]
    let brokenApproxVerify : List Nat := [71093, 999, 198]
    specVerify draft exactTarget = [71093, 66] ∧
    ¬ List.IsPrefix (specVerify draft brokenApproxVerify) exactTarget := by
  decide

/-- Asymmetric MTP input projection over 2D [embed, hidden] concatenation. -/
def mtpFc (w_e w_h e h : Int) : Int := w_e * e + w_h * h

/-- Theorem 9 (Negative Control 4): Swapping MTP concatenation [e, h] -> [h, e]
    breaks projection equivalence (mirroring the 0/278 swapped-concat control). -/
theorem neg_ctrl_swapped_concat_mismatch :
    mtpFc 1 0 5 0 ≠ mtpFc 1 0 0 5 := by
  decide

#print axioms certified_shortlist_sound
#print axioms certified_shortlist_excludes_only_losers
#print axioms neg_ctrl_heuristic_top1_misses_exact_argmax
#print axioms neg_ctrl_omitting_higham_gamma_unsound
#print axioms shortlist_monotone_in_error
#print axioms higham_gamma_5120_bound
#print axioms speculative_verify_emits_exact_greedy_prefix
#print axioms neg_ctrl_uncertified_verify_corrupts_output
#print axioms neg_ctrl_swapped_concat_mismatch

end CertifiedMtpHead
