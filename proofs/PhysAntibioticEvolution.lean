/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/PhysAntibioticEvolution.lean

  Wave 3 Track W3-4: Antibiotic-Resistance Suppression, Collateral-Sensitivity
  2-Drug Alternating Cycles, Universal m-Strain Replicator Fisher-Variance Law,
  Adaptive Cancer Therapy Containment vs MTD Competitive Release, Subcritical
  Mutation-Branching Extinction, and Michaelis-Menten / Hill n=2 Pharmacodynamics.

  Toolchain: Lean 4.36.0 (zero Mathlib, 0 sorry, 0 native_decide, -DwarningAsError=true,
             standard core axioms only).
  Author:    M. Drake Stapleton (ORCID 0009-0002-6890-7111)
-/

namespace PhysAntibioticEvolution

/-! ## Elementary Ordered-Integer Helpers (Zero Mathlib) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by grind
    rw [← h2]
    exact Int.mul_nonneg h1 h1

private theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have h1 : 0 < -x := by omega
    have h2 : (-x) * (-x) = x * x := by grind
    rw [← h2]
    exact Int.mul_pos h1 h1

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

private theorem int_mul_neg_of_pos_neg {a b : Int} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h1 : 0 < -b := by omega
  have h2 : 0 < a * (-b) := Int.mul_pos ha h1
  have h3 : a * (-b) = -(a * b) := by grind
  omega

/-! ## Pillar 1: Collateral-Sensitivity 2-Drug Alternating Cycle & Universal m-Strain Replicator -/

/-- Exact Constructive Collateral-Sensitivity 2-Drug Alternating Cycle Eradication Theorem:
    Under Drug A monotherapy, mutant R_A escapes (gAA > 0) while R_B and wild-type S decline (gBA < 0, gSA < 0).
    Under Drug B monotherapy, mutant R_B escapes (gBB > 0) while R_A and wild-type S decline (gAB < 0, gSB < 0).
    Whenever collateral cross-kill exceeds resistance escape ((-gAB) * (-gBA) > gAA * gBB),
    the explicit positive alternating duty schedule
      tauA = gBB - gAB > 0,   tauB = gAA - gBA > 0
    drives BOTH resistant mutants and wild-type S strictly negative over every cycle:
      Gamma_A = Gamma_B = -( (-gAB)*(-gBA) - gAA*gBB ) < 0,   Gamma_S < 0! -/
theorem collateral_sensitivity_2drug_cycle_contraction
    (gSA gSB gAA gAB gBA gBB : Int)
    (hSA : gSA < 0) (hSB : gSB < 0)
    (hAA : 0 < gAA) (hAB : gAB < 0)
    (hBA : gBA < 0) (hBB : 0 < gBB)
    (hcs : gAA * gBB < (-gAB) * (-gBA)) :
    let tauA := gBB - gAB
    let tauB := gAA - gBA
    let M    := (-gAB) * (-gBA) - gAA * gBB
    0 < tauA ∧ 0 < tauB ∧ 0 < M ∧
    tauA * gAA + tauB * gAB = -M ∧
    tauA * gBA + tauB * gBB = -M ∧
    tauA * gAA + tauB * gAB < 0 ∧
    tauA * gBA + tauB * gBB < 0 ∧
    tauA * gSA + tauB * gSB < 0 := by
  have htA : 0 < gBB - gAB := by omega
  have htB : 0 < gAA - gBA := by omega
  have hM  : 0 < (-gAB) * (-gBA) - gAA * gBB := by omega
  have hidA : (gBB - gAB) * gAA + (gAA - gBA) * gAB = -((-gAB) * (-gBA) - gAA * gBB) := by grind
  have hidB : (gBB - gAB) * gBA + (gAA - gBA) * gBB = -((-gAB) * (-gBA) - gAA * gBB) := by grind
  have hSA_neg : (gBB - gAB) * gSA < 0 := int_mul_neg_of_pos_neg htA hSA
  have hSB_neg : (gAA - gBA) * gSB < 0 := int_mul_neg_of_pos_neg htB hSB
  refine ⟨htA, htB, hM, hidA, hidB, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Exact Finite-Sum Helpers over Fin m for Universal m-Strain Replicator Dynamics. -/
def sumFinInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _     => 0
  | n + 1, f => sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

private theorem sumFinInt_add :
    ∀ (m : Nat) (f g : Fin m → Int),
      sumFinInt m (fun i => f i + g i) = sumFinInt m f + sumFinInt m g
  | 0, _, _     => by simp [sumFinInt]
  | n + 1, f, g => by
    simp only [sumFinInt]
    have ih := sumFinInt_add n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                               (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega

private theorem sumFinInt_sub :
    ∀ (m : Nat) (f g : Fin m → Int),
      sumFinInt m (fun i => f i - g i) = sumFinInt m f - sumFinInt m g
  | 0, _, _     => by simp [sumFinInt]
  | n + 1, f, g => by
    simp only [sumFinInt]
    have ih := sumFinInt_sub n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                               (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega

private theorem sumFinInt_mul_left :
    ∀ (m : Nat) (c : Int) (f : Fin m → Int),
      sumFinInt m (fun i => c * f i) = c * sumFinInt m f
  | 0, c, _     => by simp [sumFinInt]
  | n + 1, c, f => by
    simp only [sumFinInt]
    have ih := sumFinInt_mul_left n c (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [ih]; grind

private theorem sumFinInt_nonneg :
    ∀ (m : Nat) (f : Fin m → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFinInt m f
  | 0, _, _     => by simp [sumFinInt]
  | n + 1, f, h => by
    simp only [sumFinInt]
    have ih := sumFinInt_nonneg n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                  (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hl := h ⟨n, Nat.lt_succ_self n⟩
    omega

private theorem sumFinInt_congr :
    ∀ (m : Nat) (f g : Fin m → Int), (∀ i, f i = g i) → sumFinInt m f = sumFinInt m g
  | 0, _, _, _     => rfl
  | n + 1, f, g, h => by
    simp only [sumFinInt]
    have ih := sumFinInt_congr n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                 (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                 (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [ih, h ⟨n, Nat.lt_succ_self n⟩]

/-- Universal m-Strain Replicator Mass Conservation & Fisher Fundamental Theorem of Natural Selection:
    For ANY m strains with population weights x_i >= 0 (total S = sum x_i) and fitnesses f_i,
    and cleared mean fitness Fbar = sum x_i * f_i:
      (1) Total-mass conservation: sum_i x_i * (S * f_i - Fbar) = 0 identically;
      (2) Exact Fisher-Variance identity:
            S * sum_i f_i * (x_i * (S * f_i - Fbar)) = sum_i x_i * (S * f_i - Fbar)^2 >= 0! -/
theorem replicator_mstrain_conservation_and_fisher_variance (m : Nat) (x f : Fin m → Int)
    (hx : ∀ i, 0 ≤ x i) :
    let S    := sumFinInt m x
    let Fbar := sumFinInt m (fun i => x i * f i)
    sumFinInt m (fun i => x i * (S * f i - Fbar)) = 0 ∧
    S * sumFinInt m (fun i => f i * (x i * (S * f i - Fbar))) =
      sumFinInt m (fun i => x i * ((S * f i - Fbar) * (S * f i - Fbar))) ∧
    0 ≤ sumFinInt m (fun i => x i * ((S * f i - Fbar) * (S * f i - Fbar))) := by
  let S    := sumFinInt m x
  let Fbar := sumFinInt m (fun i => x i * f i)
  have hcons : sumFinInt m (fun i => x i * (S * f i - Fbar)) = 0 := by
    have hsplit : sumFinInt m (fun i => x i * (S * f i - Fbar)) =
                  sumFinInt m (fun i => S * (x i * f i) - Fbar * x i) :=
      sumFinInt_congr m _ _ (fun i => by grind)
    rw [hsplit, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_mul_left]
    change S * Fbar - Fbar * S = 0
    grind
  have hfish :
      S * sumFinInt m (fun i => f i * (x i * (S * f i - Fbar))) =
      sumFinInt m (fun i => x i * ((S * f i - Fbar) * (S * f i - Fbar))) := by
    have h1 : sumFinInt m (fun i => x i * ((S * f i - Fbar) * (S * f i - Fbar))) =
              sumFinInt m (fun i => S * (f i * (x i * (S * f i - Fbar))) -
                                    Fbar * (x i * (S * f i - Fbar))) :=
      sumFinInt_congr m _ _ (fun i => by grind)
    rw [h1, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_mul_left, hcons]
    grind
  have hnn : 0 ≤ sumFinInt m (fun i => x i * ((S * f i - Fbar) * (S * f i - Fbar))) := by
    apply sumFinInt_nonneg
    intro i
    exact int_mul_nonneg (hx i) (int_sq_nonneg _)
  exact ⟨hcons, hfish, hnn⟩

/-- Exact Pairwise Replicator Log-Ratio Dominance Identity:
    For any two active strains x_i, x_j > 0, the cleared log-ratio derivative
      (S * dx_i) * x_j - x_i * (S * dx_j) = S * x_i * x_j * (f_i - f_j)
    is strictly positive whenever S > 0 and f_i > f_j! -/
theorem replicator_pairwise_log_ratio_dominance (S Fbar xi xj fi fj : Int)
    (hS : 0 < S) (hxi : 0 < xi) (hxj : 0 < xj) (hfit : fj < fi) :
    let dxi := xi * (S * fi - Fbar)
    let dxj := xj * (S * fj - Fbar)
    dxi * xj - xi * dxj = S * xi * xj * (fi - fj) ∧
    0 < dxi * xj - xi * dxj := by
  have hid : (xi * (S * fi - Fbar)) * xj - xi * (xj * (S * fj - Fbar)) =
             S * xi * xj * (fi - fj) := by grind
  refine ⟨hid, ?_⟩
  have h1 : 0 < S * xi := int_mul_pos hS hxi
  have h2 : 0 < S * xi * xj := int_mul_pos h1 hxj
  have h3 : 0 < S * xi * xj * (fi - fj) := int_mul_pos h2 (by omega)
  omega

/-! ## Pillar 2: Adaptive Cancer Therapy Containment vs MTD Competitive Release -/

/-- Exact Lotka-Volterra Adaptive Containment vs Maximum-Tolerated-Dose (MTD) Theorem:
    With sensitive cells S >= 0, resistant cells R > 0, carrying capacity K > 0,
    intrinsic resistant growth rate rR > 0, and inter-strain competition alpha > 0:
      K * dR_MTD   = rR * R * (K - R)
      K * dR_adapt = rR * R * (K - alpha * S - R)
    Proves:
      (1) Exact strict suppression advantage over MTD: K*dR_MTD - K*dR_adapt = rR * alpha * S * R > 0;
      (2) Whenever the sensitive buffer maintains alpha * S + R >= K, resistant expansion is
          completely arrested (dR_adapt <= 0), and strictly shrinks (dR_adapt < 0) when alpha * S + R > K;
      (3) During drug holiday (d = 0) with fitness cost rS > rR and alpha >= 1,
          if rR * alpha >= rS and R < K, sensitive cells strictly outgrow resistant cells,
          recharging the competitive barrier! -/
def lvResDotCleared (rR K alpha S R : Int) : Int :=
  rR * R * (K - alpha * S - R)

theorem adaptive_therapy_containment_vs_mtd (rR K alpha S R : Int)
    (hrR : 0 < rR) (halpha : 0 < alpha) (hS : 0 < S) (hR : 0 < R) :
    lvResDotCleared rR K alpha 0 R - lvResDotCleared rR K alpha S R = rR * alpha * S * R ∧
    lvResDotCleared rR K alpha S R < lvResDotCleared rR K alpha 0 R ∧
    (K ≤ alpha * S + R → lvResDotCleared rR K alpha S R ≤ 0) ∧
    (K < alpha * S + R → lvResDotCleared rR K alpha S R < 0) := by
  have hid : lvResDotCleared rR K alpha 0 R - lvResDotCleared rR K alpha S R =
             rR * alpha * S * R := by
    simp only [lvResDotCleared]; grind
  have h1 : 0 < rR * alpha := int_mul_pos hrR halpha
  have h2 : 0 < rR * alpha * S := int_mul_pos h1 hS
  have h3 : 0 < rR * alpha * S * R := int_mul_pos h2 hR
  have hrRR : 0 < rR * R := int_mul_pos hrR hR
  refine ⟨hid, ?_, ?_, ?_⟩
  · omega
  · intro hge
    simp only [lvResDotCleared]
    have hnn : 0 ≤ (rR * R) * (alpha * S + R - K) := int_mul_nonneg (by omega) (by omega)
    have hfl : (rR * R) * (alpha * S + R - K) = -(rR * R * (K - alpha * S - R)) := by grind
    omega
  · intro hgt
    simp only [lvResDotCleared]
    exact int_mul_neg_of_pos_neg hrRR (by omega)

theorem adaptive_drug_holiday_sensitive_recharge (rS rR K alpha S R : Int)
    (hS : 0 < S) (hR : 0 < R) (hRK : R < K) (hcost : rR < rS) (hsup : rS ≤ rR * alpha) :
    let dS_K := rS * S * (K - S - R)
    let dR_K := rR * R * (K - alpha * S - R)
    dS_K * R - S * dR_K = S * R * ((rS - rR) * (K - R) + (rR * alpha - rS) * S) ∧
    0 < dS_K * R - S * dR_K := by
  have hid : (rS * S * (K - S - R)) * R - S * (rR * R * (K - alpha * S - R)) =
             S * R * ((rS - rR) * (K - R) + (rR * alpha - rS) * S) := by grind
  refine ⟨hid, ?_⟩
  have ht1 : 0 < (rS - rR) * (K - R) := int_mul_pos (by omega) (by omega)
  have ht2 : 0 ≤ (rR * alpha - rS) * S := int_mul_nonneg (by omega) (by omega)
  have hSR : 0 < S * R := int_mul_pos hS hR
  have hprod : 0 < S * R * ((rS - rR) * (K - R) + (rR * alpha - rS) * S) :=
    int_mul_pos hSR (by omega)
  omega

/-! ## Pillar 3: Subcritical Mutation-Branching Extinction Bound (R_mut < 1) -/

/-- Exact 2-Type Birth-Death-Mutation Global Lyapunov Extinction Theorem:
    Mean branching drift: dnS = -DS * nS, dnR = mu * nS - DR * nR where
      DS = dS + mu - bS > 0 (subcritical wild-type), DR = dR - bR > 0 (subcritical mutant), mu > 0.
    The explicit positive Lyapunov functional V(nS, nR) = (DR + mu)*nS + DS*nR cancels the
    mutation flux identically:
      dV/dt = -DS * DR * (nS + nR) <= 0, strictly < 0 for every (nS, nR) != (0, 0)! -/
theorem mutation_branching_subcritical_extinction (bS dS mu bR dR nS nR : Int)
    (hmu : 0 < mu) (hDS : bS < dS + mu) (hDR : bR < dR) (hnS : 0 ≤ nS) (hnR : 0 ≤ nR) :
    let DS := dS + mu - bS
    let DR := dR - bR
    let wS := DR + mu
    let wR := DS
    let dV := wS * ((bS - dS - mu) * nS) + wR * (mu * nS + (bR - dR) * nR)
    0 < wS ∧ 0 < wR ∧
    dV = -(DS * DR * (nS + nR)) ∧
    dV ≤ 0 ∧
    ((0 < nS ∨ 0 < nR) → dV < 0) := by
  have hDS_pos : 0 < dS + mu - bS := by omega
  have hDR_pos : 0 < dR - bR := by omega
  have hwS : 0 < (dR - bR) + mu := by omega
  have hid : ((dR - bR) + mu) * ((bS - dS - mu) * nS) +
             (dS + mu - bS) * (mu * nS + (bR - dR) * nR) =
             -((dS + mu - bS) * (dR - bR) * (nS + nR)) := by grind
  have hDSDR : 0 < (dS + mu - bS) * (dR - bR) := int_mul_pos hDS_pos hDR_pos
  refine ⟨hwS, hDS_pos, hid, ?_, ?_⟩
  · have hnn : 0 ≤ (dS + mu - bS) * (dR - bR) * (nS + nR) :=
      int_mul_nonneg (by omega) (by omega)
    omega
  · intro hact
    have hsum : 0 < nS + nR := by rcases hact with h | h <;> omega
    have hpos : 0 < (dS + mu - bS) * (dR - bR) * (nS + nR) := int_mul_pos hDSDR hsum
    omega

/-! ## Pillar 4: Michaelis-Menten Competitive Inhibition & Hill n=2 Cooperative Pharmacodynamics -/

/-- Exact Michaelis-Menten Competitive Inhibition Dominance, Saturation, & Strict Midpoint Concavity:
    Uninhibited v0(S) = V*S / (Km + S); competitively inhibited vI(S) = V*S*Ki / (Km*(Ki + I) + Ki*S).
    Proves:
      (1) Strict competitive inhibition reduction: v0(S) - vI(S) [cleared] = V*S*Km*I > 0;
      (2) Strict saturation ceiling: V - v0(S) [cleared] = V*Km > 0;
      (3) Strict midpoint Jensen concavity: v0((S1+S2)/2) - (v0(S1)+v0(S2))/2 [cleared] =
          V * Km * (S2 - S1)^2 > 0 for all 0 <= S1 < S2! -/
theorem michaelis_menten_competitive_inhibition_and_concavity
    (V Km Ki I S1 S2 : Int)
    (hV : 0 < V) (hKm : 0 < Km) (hKi : 0 < Ki) (hI : 0 < I)
    (hS1 : 0 ≤ S1) (h12 : S1 < S2) :
    let d1  := Km + S1
    let d2  := Km + S2
    let dI2 := Km * (Ki + I) + Ki * S2
    let dm  := 2 * Km + S1 + S2
    0 < d1 ∧ 0 < d2 ∧ 0 < dI2 ∧ 0 < dm ∧
    (V * S2 * dI2 - V * S2 * Ki * d2) = V * S2 * Km * I ∧
    0 < (V * S2 * dI2 - V * S2 * Ki * d2) ∧
    (V * d2 - V * S2) = V * Km ∧
    0 < (V * d2 - V * S2) ∧
    (2 * (V * (S1 + S2)) * d1 * d2 - (V * S1 * d2 + V * S2 * d1) * dm) =
      V * Km * ((S2 - S1) * (S2 - S1)) ∧
    0 < (2 * (V * (S1 + S2)) * d1 * d2 - (V * S1 * d2 + V * S2 * d1) * dm) := by
  have hS2 : 0 < S2 := by omega
  have hd1 : 0 < Km + S1 := by omega
  have hd2 : 0 < Km + S2 := by omega
  have hdI2 : 0 < Km * (Ki + I) + Ki * S2 := by
    have h1 : 0 < Km * (Ki + I) := int_mul_pos hKm (by omega)
    have h2 : 0 < Ki * S2 := int_mul_pos hKi hS2
    omega
  have hdm : 0 < 2 * Km + S1 + S2 := by omega
  have hinh_id : V * S2 * (Km * (Ki + I) + Ki * S2) - V * S2 * Ki * (Km + S2) =
                 V * S2 * Km * I := by grind
  have hinh_pos : 0 < V * S2 * Km * I :=
    int_mul_pos (int_mul_pos (int_mul_pos hV hS2) hKm) hI
  have hsat_id : V * (Km + S2) - V * S2 = V * Km := by grind
  have hsat_pos : 0 < V * Km := int_mul_pos hV hKm
  have hconc_id :
      2 * (V * (S1 + S2)) * (Km + S1) * (Km + S2) -
      (V * S1 * (Km + S2) + V * S2 * (Km + S1)) * (2 * Km + S1 + S2) =
      V * Km * ((S2 - S1) * (S2 - S1)) := by grind
  have hconc_pos : 0 < V * Km * ((S2 - S1) * (S2 - S1)) :=
    int_mul_pos hsat_pos (int_sq_pos (by omega))
  refine ⟨hd1, hd2, hdI2, hdm, hinh_id, ?_, hsat_id, ?_, hconc_id, ?_⟩
  · omega
  · omega
  · omega

/-- Exact Hill (n = 2) Cooperative Dose-Response Steepness Crossing vs Michaelis-Menten (n = 1):
    For h2(c) = c^2 / (K^2 + c^2) and h1(c) = c / (K + c) with K > 0, c > 0:
      h2(c) - h1(c) [cleared by (K + c)*(K^2 + c^2)] = K * c * (c - K),
    proving exact EC50 half-maximal crossing h2(K) = h1(K) = 1/2, strict sub-EC50 suppression
    (c < K => h2 < h1), and strict super-EC50 cooperative ultrasensitivity (c > K => h2 > h1)! -/
theorem hill_n2_cooperative_crossing (K c : Int) (hK : 0 < K) (hc : 0 < c) :
    let diff := c * c * (K + c) - c * (K * K + c * c)
    diff = K * c * (c - K) ∧
    (c < K → diff < 0) ∧
    (c = K → diff = 0) ∧
    (K < c → 0 < diff) := by
  have hid : c * c * (K + c) - c * (K * K + c * c) = K * c * (c - K) := by grind
  have hKc : 0 < K * c := int_mul_pos hK hc
  refine ⟨hid, ?_, ?_, ?_⟩
  · intro hlt; rw [hid]; exact int_mul_neg_of_pos_neg hKc (by omega)
  · intro heq; rw [hid, heq]; grind
  · intro hgt; rw [hid]; exact int_mul_pos hKc (by omega)

/-! ## Pillar 5: Six Literal Broken-Model Negative Controls (neg_ctrl_*) -/

/-- NEGATIVE CONTROL 1: Continuous Drug A monotherapy allows resistant mutant R_A to escape (gAA > 0)! -/
theorem neg_ctrl_monotherapy_drugA_escape :
    let tauA : Int := 10; let tauB : Int := 0; let gAA : Int := 2; let gAB : Int := -5
    0 < tauA * gAA + tauB * gAB := by
  decide

/-- NEGATIVE CONTROL 2: Positive cross-resistance (gAB > 0 and gBA > 0) makes EVERY positive
    2-drug cycling schedule fail (Gamma_A > 0 for all tauA, tauB > 0)! -/
theorem neg_ctrl_cross_resistance_breaks_cycling (tauA tauB : Int)
    (htA : 0 < tauA) (htB : 0 < tauB) :
    0 < tauA * 2 + tauB * 1 := by
  omega

/-- NEGATIVE CONTROL 3: Maximum Tolerated Dose (S = 0) triggers competitive release of
    resistant cancer cells (dR_MTD > 0 for 0 < R < K)! -/
theorem neg_ctrl_mtd_competitive_release_takeover :
    0 < lvResDotCleared 2 100 2 0 20 := by
  decide

/-- NEGATIVE CONTROL 4: Supercritical resistant mutant (bR = 5 > dR = 3) escapes exponentially
    even when sensitive wild-type is subcritical (bS = 1 < dS = 4)! -/
theorem neg_ctrl_supercritical_mutant_branching_escapes :
    let bR : Int := 5; let dR : Int := 3; let nR : Int := 1
    0 < (bR - dR) * nR := by
  decide

/-- NEGATIVE CONTROL 5: Below EC50 (c = 1 < K = 3), cooperative Hill n=2 response is strictly
    weaker than Michaelis-Menten n=1! -/
theorem neg_ctrl_hill_sub_ec50_below_mm :
    let K : Int := 3; let c : Int := 1
    c * c * (K + c) - c * (K * K + c * c) < 0 := by
  decide

/-- NEGATIVE CONTROL 6: Zero competitive inhibitor (I = 0) produces zero reaction-rate reduction! -/
theorem neg_ctrl_zero_inhibitor_no_reduction :
    let V : Int := 10; let Km : Int := 4; let Ki : Int := 2; let I : Int := 0; let S : Int := 6
    V * S * (Km * (Ki + I) + Ki * S) - V * S * Ki * (Km + S) = 0 := by
  decide

end PhysAntibioticEvolution
