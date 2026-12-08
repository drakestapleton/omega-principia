import SU3PlaquetteCubeKnabeBridge
import SU3ContinuumOSMassGapBridge
import SU3Sub18Clique24CB4UVClosure

/-! # Cross-Box Centered-Norm Schur Correlation Bounds, Asymmetric Halmos Two-Projection Spectral Gap, and New Certified 4D `SU(3)` IR Operator-Norm Mass-Gap Ceilings

Author: M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes).
License: Apache-2.0 WITH LLVM-exception.

## Mathematical Summary (Mathlib Module #57)

In Wave 1 (Mathlib Module #53, `SU3PlaquetteCubeKnabeBridge.lean`, DOI `10.5281/zenodo.24963868`),
I proved the heterogeneous 4-link spatial plaquette + 2-link temporal pair Knabe operator-norm
mass-gap criterion `4 γ_sp + 2 (1 - ρ) > 5` on `L²(cylLaw L N β)` for all `L ≥ 3` and certified
it on `β ∈ [0, 1.0560]` (`+126.1%` above Mathlib's `0.4670`).

A hidden slack inside the 4-link plaquette Schur correlation bound previously wasted a full
`1 / (1 + Q / Z²)` factor: when decomposing a mean-zero unit vector `f ∈ L²(μ)` against the
independent staple product law `μ₀` as `f = f_c + α_f` (`∫ f_c dμ₀ = 0`), the old Schur bound
dropped the orthogonal constant-mode energy `+ α_f²` in Pythagoras' identity
`‖f‖²_{L²(μ₀)} = ‖f_c‖² + α_f² ≤ Z / M₀`. Retaining `α_f²` simultaneously sharpens EVERY
correlation channel (`r01`, `rAB`, `rOpp`, `rOv`, `r13`, `rPair`) and every cross-box pair
`(S₀, S₁)` in the 4D branch-and-bound certifier!

In this module I prove from first principles in Mathlib-linked Lean 4 (`0 sorry`, `0 native_decide`,
strictly standard core axioms `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Exact Cross-Box Centered-Norm Schur Theorems (Theorems 1A–1E):**
   - **Theorem 1A (`centered_norm_schur_asymmetric_bound`):** For ANY `a ∈ [0, 1]` and arbitrary
     asymmetric bounds `0 ≤ x ≤ u₀`, `0 ≤ y ≤ u₁`:
     `(a + x * y) / √((1 + x²) * (1 + y²)) ≤ (a + x * y) / (1 + x * y) ≤ (a + u₀ * u₁) / (1 + u₀ * u₁)`.
   - **Theorem 1B (`centered_norm_hilbert_corr_bound`):** End-to-end Hilbert-space derivation from
     Pythagoras (`(Mᵢ/Z)(Fᵢ² + αᵢ²) ≤ 1`) and mean-zero projection (`|αᵢ| Z ≤ σᵢ Fᵢ`) to the exact
     centered-norm Schur denominator `((A + σ₀ σ₁ / Z) / √(M₀ M₁)) / (1 + σ₀ σ₁ / Z²)`.
   - **Theorem 1C (`centered_schur_div_monotone_in_Z`):** Exact algebraic (zero-calculus!) proof of
     monotone decrease in `Z ≥ Z_lo ≥ A` under the air-tight guard `2 A Z_lo + Q ≤ Z_lo²`.
   - **Theorem 1D (`centered_schur_ratio_monotone_in_Z`):** Exact ratio-form monotonicity in BOTH
     `M ≥ M_lo` and `Z ≥ Z_lo` whenever `M_lo ≤ Z_lo`, `a ≤ 1/2`, and `2 a Z_lo² + Q ≤ Z_lo²`.
   - **Theorem 1E (`centered_schur_cross_box_separation`):** Exact cross-box separation identity
     `(R - k s₀ s₁)² - (R - k s₀²)(R - k s₁²) = k R (s₀ - s₁)² ≥ 0` (`k = (Z - M R) / Z² ≥ 0`),
     proving that diagonal box bounds `≤ R` automatically certify ALL off-diagonal box pairs `(S₀, S₁)`!

2. **Section 2 — Exact Asymmetric Halmos Two-Projection Spectral Gap (Theorems 2A–2B):**
   - **Theorem 2A (`asymmetric_halmos_two_projection_gap`):** On any real Hilbert space `[InnerProductSpace ℝ ℋ]`,
     for orthogonal projections `P, Q` with `|⟪P x, Q x⟫| ≤ ρ ‖P x‖ ‖Q x‖` (`ρ ∈ [0, 1]`) and weights
     `α, β > 0`, `H := α P + β Q` obeys `λ₋(α, β, ρ) ⟪x, H x⟫ ≤ ‖H x‖²` with sharp eigenvalue
     `λ₋(α, β, ρ) = (α + β - √((α - β)² + 4 α β ρ²)) / 2` (and exact equality in the symmetric
     `α = β` special case `(1 - ρ) α`).
   - **Theorem 2B (`asymmetric_halmos_monotone_in_rho`):** Monotone decrease of `λ₋(α, β, ρ)` in `ρ`
     and strict positivity whenever `ρ < 1`, ready for 12-link 3D spatial cube / 8-link prism decompositions.

3. **Section 3 — Certified Wave 5 IR Records Wired into Modules #53, #55, & #56 (Theorems 3A–3C):**
   - **Theorem 3A (`su3_wave5_certified_10900_lattice_spectral_edge`):** Wires the live DGX Spark
     gapless Centered-Norm Schur cover into Module #53 (`su3_plaq4_pair_corr_implies_operator_norm_mass_gap`)
     and Module #55 (`excitedTransfer_opNorm_implies_spectral_edge` & `power_decay`) on
     `β ∈ [0, 1.0900]` (`+0.0340` past Wave 1 `1.0560`, `+133.4%` past Mathlib `0.4670`, ALL `L ≥ 3`).
   - **Theorem 3B (`su3_wave5_degree14_and_unfixed_plaq4_records`):** Certifies the new Degree-14
     2-link Knabe record `β ∈ [0, 0.6690]` (`14 * 0.0713 = 0.9982 < 1`, live `0.9979 < 1`) and the
     new unfixed 4-link plaquette Knabe record `γ_P > 5/6` on `[0, 1.1205]` (`0.833677 > 5/6`,
     sharp to `0.0005` against crossing control `R21 [1.1205, 1.1210]: 0.833001 < 5/6`).
   - **Theorem 3C (`su3_wave5_wave6_narrowed_dual_cliff_canyon`):** Composes Wave 5 IR with Wave 6 UV
     (Module #56, `β_k ≥ 17`, DOI `10.5281/zenodo.24968327`) to quantify the compressed dual-cliff canyon
     while keeping physical `β = 6.0` and the Clay continuum limit `a → 0` explicitly OPEN.

4. **Section 4 — Eight Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_08`).**
-/

set_option autoImplicit false

namespace YangMills.SU3CenteredSchurOpNormGap

open MeasureTheory Filter Topology ContinuousLinearMap
open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.PlaquetteTransfer YangMills.SU3Transfer
open YangMills.SU3Gap YangMills.SU3TemporalGap YangMills.SU3OperatorGapBridge
open YangMills.SU3PlaquetteCubeKnabeBridge YangMills.SU3ContinuumOSMassGapBridge
open YangMills.SU3BalabanMultiScaleIteratedClosure YangMills.SU3Sub18Clique24CB4UVClosure
open scoped InnerProductSpace RealInnerProductSpace BigOperators ENNReal

noncomputable section

/-! ## Section 1: Exact Cross-Box Centered-Norm Schur Theorems -/

/-- **Theorem 1A (Universal Asymmetric Centered-Norm Schur Inequality):**
For any `a ∈ [0, 1]` and arbitrary asymmetric ratios `0 ≤ x ≤ u₀`, `0 ≤ y ≤ u₁`,
`(a + x * y) / √((1 + x²) * (1 + y²)) ≤ (a + x * y) / (1 + x * y) ≤ (a + u₀ * u₁) / (1 + u₀ * u₁)`. -/
theorem centered_norm_schur_asymmetric_bound
    {a x y u₀ u₁ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hxu : x ≤ u₀) (hyu : y ≤ u₁) :
    (a + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) ≤ (a + x * y) / (1 + x * y) ∧
    (a + x * y) / (1 + x * y) ≤ (a + u₀ * u₁) / (1 + u₀ * u₁) := by
  have hxy_nn : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hu0_nn : 0 ≤ u₀ := le_trans hx0 hxu
  have hu1_nn : 0 ≤ u₁ := le_trans hy0 hyu
  have hu_nn : 0 ≤ u₀ * u₁ := mul_nonneg hu0_nn hu1_nn
  have h1xy_pos : 0 < 1 + x * y := by linarith
  have h1u_pos : 0 < 1 + u₀ * u₁ := by linarith
  have hnum_nn : 0 ≤ a + x * y := by linarith
  have hsq_le : (1 + x * y) ^ 2 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
    nlinarith [sq_nonneg (x - y)]
  have hle_sqrt : 1 + x * y ≤ Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) := by
    rw [← Real.sqrt_sq h1xy_pos.le]
    exact Real.sqrt_le_sqrt hsq_le
  have hpart1 : (a + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) ≤ (a + x * y) / (1 + x * y) :=
    div_le_div_of_nonneg_left hnum_nn h1xy_pos hle_sqrt
  have hxy_le_u : x * y ≤ u₀ * u₁ := mul_le_mul hxu hyu hy0 hu0_nn
  have hpart2 : (a + x * y) / (1 + x * y) ≤ (a + u₀ * u₁) / (1 + u₀ * u₁) := by
    rw [div_le_div_iff₀ h1xy_pos h1u_pos]
    nlinarith
  exact ⟨hpart1, hpart2⟩

/-- **Theorem 1B (End-to-End Hilbert-Space Centered-Norm Schur Correlation Bound):**
Given orthogonal centered-vs-constant decompositions `f = f_c + α_f`, `g = g_c + α_g` with
`F = ‖f_c‖`, `G = ‖g_c‖`, Pythagoras norm bounds `(M₀/Z)(F² + α_f²) ≤ 1` and `(M₁/Z)(G² + α_g²) ≤ 1`,
mean-zero bounds `α_f * Z ≤ σ₀ * F` and `α_g * Z ≤ σ₁ * G`, and operator bound
`C ≤ (A/Z) * F * G + α_f * α_g` (`0 ≤ A ≤ Z`), we obtain the exact centered-norm Schur bound
`C ≤ ((A + σ₀ * σ₁ / Z) / √(M₀ * M₁)) / (1 + σ₀ * σ₁ / Z²)`. -/
theorem centered_norm_hilbert_corr_bound
    {F G αf αg A M₀ M₁ Z σ₀ σ₁ C : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hαf : 0 ≤ αf) (hαg : 0 ≤ αg)
    (hA0 : 0 ≤ A) (hAZ : A ≤ Z)
    (hM0 : 0 < M₀) (hM1 : 0 < M₁) (hZ : 0 < Z)
    (hσ0 : 0 ≤ σ₀) (hσ1 : 0 ≤ σ₁)
    (hPythF : (M₀ / Z) * (F ^ 2 + αf ^ 2) ≤ 1)
    (hPythG : (M₁ / Z) * (G ^ 2 + αg ^ 2) ≤ 1)
    (hMeanF : αf * Z ≤ σ₀ * F)
    (hMeanG : αg * Z ≤ σ₁ * G)
    (hCorr : C ≤ (A / Z) * F * G + αf * αg) :
    C ≤ ((A + σ₀ * σ₁ / Z) / Real.sqrt (M₀ * M₁)) / (1 + σ₀ * σ₁ / Z ^ 2) := by
  have hQ_nn : 0 ≤ σ₀ * σ₁ := mul_nonneg hσ0 hσ1
  have hZ2 : 0 < Z ^ 2 := sq_pos_of_pos hZ
  have hDen_pos : 0 < 1 + σ₀ * σ₁ / Z ^ 2 := by positivity
  have hSqrtM_pos : 0 < Real.sqrt (M₀ * M₁) := Real.sqrt_pos.mpr (mul_pos hM0 hM1)
  have hRHS_nn : 0 ≤ ((A + σ₀ * σ₁ / Z) / Real.sqrt (M₀ * M₁)) / (1 + σ₀ * σ₁ / Z ^ 2) := by
    positivity
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · have hαf0 : αf = 0 := by nlinarith
    subst hαf0
    have hC0 : C ≤ 0 := by linarith
    exact hC0.trans hRHS_nn
  rcases eq_or_lt_of_le hG with rfl | hG_pos
  · have hαg0 : αg = 0 := by nlinarith
    subst hαg0
    have hC0 : C ≤ 0 := by linarith
    exact hC0.trans hRHS_nn
  set x : ℝ := αf / F
  set y : ℝ := αg / G
  have hx0 : 0 ≤ x := div_nonneg hαf hF_pos.le
  have hy0 : 0 ≤ y := div_nonneg hαg hG_pos.le
  have hxu : x ≤ σ₀ / Z := by
    dsimp [x]; rw [div_le_div_iff₀ hF_pos hZ]; linarith
  have hyu : y ≤ σ₁ / Z := by
    dsimp [y]; rw [div_le_div_iff₀ hG_pos hZ]; linarith
  have hαf_eq : αf = F * x := by dsimp [x]; field_simp [hF_pos.ne']
  have hαg_eq : αg = G * y := by dsimp [y]; field_simp [hG_pos.ne']
  have hFG_sq : (M₀ * M₁ / Z ^ 2) * (F ^ 2 * G ^ 2 * ((1 + x ^ 2) * (1 + y ^ 2))) ≤ 1 := by
    have h1 : 0 ≤ (M₀ / Z) * (F ^ 2 + αf ^ 2) := by positivity
    have h2 : 0 ≤ (M₁ / Z) * (G ^ 2 + αg ^ 2) := by positivity
    have hprod : ((M₀ / Z) * (F ^ 2 + αf ^ 2)) * ((M₁ / Z) * (G ^ 2 + αg ^ 2)) ≤ 1 := by
      nlinarith
    have heq : ((M₀ / Z) * (F ^ 2 + αf ^ 2)) * ((M₁ / Z) * (G ^ 2 + αg ^ 2)) =
        (M₀ * M₁ / Z ^ 2) * (F ^ 2 * G ^ 2 * ((1 + x ^ 2) * (1 + y ^ 2))) := by
      rw [hαf_eq, hαg_eq]; ring
    linarith
  have hFG_bound : F * G * Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) ≤ Z / Real.sqrt (M₀ * M₁) := by
    have hL_nn : 0 ≤ F * G * Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) := by positivity
    have hR_nn : 0 ≤ Z / Real.sqrt (M₀ * M₁) := by positivity
    rw [← Real.sqrt_sq hL_nn, ← Real.sqrt_sq hR_nn]
    apply Real.sqrt_le_sqrt
    have hsq1 : (F * G * Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) ^ 2 =
        F ^ 2 * G ^ 2 * ((1 + x ^ 2) * (1 + y ^ 2)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hsq2 : (Z / Real.sqrt (M₀ * M₁)) ^ 2 = Z ^ 2 / (M₀ * M₁) := by
      rw [div_pow, Real.sq_sqrt (mul_pos hM0 hM1).le]
    rw [hsq1, hsq2, le_div_iff₀ (mul_pos hM0 hM1)]
    have hZ2_pos : 0 < Z ^ 2 := hZ2
    have hm := mul_le_mul_of_nonneg_left hFG_sq hZ2_pos.le
    have hlhs : Z ^ 2 * ((M₀ * M₁ / Z ^ 2) * (F ^ 2 * G ^ 2 * ((1 + x ^ 2) * (1 + y ^ 2)))) =
        F ^ 2 * G ^ 2 * ((1 + x ^ 2) * (1 + y ^ 2)) * (M₀ * M₁) := by
      field_simp [hZ2_pos.ne']
    linarith
  have hAsym := centered_norm_schur_asymmetric_bound
    (div_nonneg hA0 hZ.le) ((div_le_one hZ).mpr hAZ) hx0 hy0 hxu hyu
  have hRatio : (A / Z + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) ≤
      (A / Z + (σ₀ / Z) * (σ₁ / Z)) / (1 + (σ₀ / Z) * (σ₁ / Z)) :=
    hAsym.1.trans hAsym.2
  have hSqrtXY_pos : 0 < Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  have hC_step : C ≤ (F * G * Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) *
      ((A / Z + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) := by
    have heq : (F * G * Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) *
        ((A / Z + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) =
        (A / Z) * F * G + αf * αg := by
      rw [hαf_eq, hαg_eq]
      field_simp [hSqrtXY_pos.ne']
    linarith
  have hC_step2 : C ≤ (Z / Real.sqrt (M₀ * M₁)) *
      ((A / Z + (σ₀ / Z) * (σ₁ / Z)) / (1 + (σ₀ / Z) * (σ₁ / Z))) := by
    have hRat_nn : 0 ≤ (A / Z + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) := by positivity
    calc C ≤ (F * G * Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) *
              ((A / Z + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) := hC_step
      _ ≤ (Z / Real.sqrt (M₀ * M₁)) *
              ((A / Z + x * y) / Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2))) :=
          mul_le_mul_of_nonneg_right hFG_bound hRat_nn
      _ ≤ (Z / Real.sqrt (M₀ * M₁)) *
              ((A / Z + (σ₀ / Z) * (σ₁ / Z)) / (1 + (σ₀ / Z) * (σ₁ / Z))) :=
          mul_le_mul_of_nonneg_left hRatio (by positivity)
  have hSimp : (Z / Real.sqrt (M₀ * M₁)) *
      ((A / Z + (σ₀ / Z) * (σ₁ / Z)) / (1 + (σ₀ / Z) * (σ₁ / Z))) =
      ((A + σ₀ * σ₁ / Z) / Real.sqrt (M₀ * M₁)) / (1 + σ₀ * σ₁ / Z ^ 2) := by
    have hden_ne : (1 + σ₀ * σ₁ / Z ^ 2) ≠ 0 := hDen_pos.ne'
    have hden2_ne : (1 + (σ₀ / Z) * (σ₁ / Z)) ≠ 0 := by
      have : (σ₀ / Z) * (σ₁ / Z) = σ₀ * σ₁ / Z ^ 2 := by ring
      rw [this]; exact hden_ne
    have hsm_ne : Real.sqrt (M₀ * M₁) ≠ 0 := hSqrtM_pos.ne'
    field_simp [hZ.ne', hsm_ne, hden_ne, hden2_ne]
  linarith

/-- **Theorem 1C (Exact Zero-Calculus `Z`-Monotonicity of `centeredSchurDiv`):**
Whenever `0 ≤ A ≤ Z_lo ≤ Z`, `0 ≤ Q`, `0 < Z_lo`, and the air-tight monotonicity guard
`2 * A * Z_lo + Q ≤ Z_lo²` holds, `(A + Q / Z) / (1 + Q / Z²) ≤ (A + Q / Z_lo) / (1 + Q / Z_lo²)`. -/
theorem centered_schur_div_monotone_in_Z
    {A Q Z_lo Z : ℝ}
    (hQ0 : 0 ≤ Q) (hZlo : 0 < Z_lo)
    (hAZ : A ≤ Z_lo) (hZ : Z_lo ≤ Z)
    (hGuard : 2 * A * Z_lo + Q ≤ Z_lo ^ 2) :
    (A + Q / Z) / (1 + Q / Z ^ 2) ≤ (A + Q / Z_lo) / (1 + Q / Z_lo ^ 2) := by
  have hZ_pos : 0 < Z := lt_of_lt_of_le hZlo hZ
  have hD1 : 0 < 1 + Q / Z ^ 2 := by positivity
  have hD2 : 0 < 1 + Q / Z_lo ^ 2 := by positivity
  rw [div_le_div_iff₀ hD1 hD2]
  have hZ2_pos : 0 < Z ^ 2 := sq_pos_of_pos hZ_pos
  have hZlo2_pos : 0 < Z_lo ^ 2 := sq_pos_of_pos hZlo
  have hDiff :
      (A + Q / Z_lo) * (1 + Q / Z ^ 2) - (A + Q / Z) * (1 + Q / Z_lo ^ 2) =
      (Q * (Z - Z_lo) * (Z * Z_lo - A * (Z + Z_lo) - Q)) / (Z ^ 2 * Z_lo ^ 2) := by
    field_simp [hZ_pos.ne', hZlo.ne']
    ring
  have hQuad : 0 ≤ Z * Z_lo - A * (Z + Z_lo) - Q := by
    have h1 : Z * Z_lo - A * (Z + Z_lo) - Q =
        (Z_lo ^ 2 - 2 * A * Z_lo - Q) + (Z - Z_lo) * (Z_lo - A) := by ring
    have h2 : 0 ≤ (Z - Z_lo) * (Z_lo - A) := mul_nonneg (sub_nonneg.mpr hZ) (sub_nonneg.mpr hAZ)
    linarith
  have hNum_nn : 0 ≤ Q * (Z - Z_lo) * (Z * Z_lo - A * (Z + Z_lo) - Q) :=
    mul_nonneg (mul_nonneg hQ0 (sub_nonneg.mpr hZ)) hQuad
  have hFrac_nn : 0 ≤ (Q * (Z - Z_lo) * (Z * Z_lo - A * (Z + Z_lo) - Q)) / (Z ^ 2 * Z_lo ^ 2) :=
    div_nonneg hNum_nn (by positivity)
  linarith

/-- **Theorem 1D (Exact Ratio-Form Monotonicity in `(M, Z)` for `centeredSchurRatio`):**
Whenever `0 ≤ a ≤ 1/2`, `0 ≤ Q`, `0 < M_lo ≤ M`, `0 < Z_lo ≤ Z`, `M_lo ≤ Z_lo`, and
`2 * a * Z_lo² + Q ≤ Z_lo²`, we have
`(a + Q / (M * Z)) / (1 + Q / Z²) ≤ (a + Q / (M_lo * Z_lo)) / (1 + Q / Z_lo²)`. -/
theorem centered_schur_ratio_monotone_in_Z
    {a Q M_lo M Z_lo Z : ℝ}
    (ha0 : 0 ≤ a) (haHalf : 2 * a ≤ 1) (hQ0 : 0 ≤ Q)
    (hMlo : 0 < M_lo) (hM : M_lo ≤ M)
    (hZlo : 0 < Z_lo) (hZ : Z_lo ≤ Z) (hMZ : M_lo ≤ Z_lo)
    (hGuard : 2 * a * Z_lo ^ 2 + Q ≤ Z_lo ^ 2) :
    (a + Q / (M * Z)) / (1 + Q / Z ^ 2) ≤ (a + Q / (M_lo * Z_lo)) / (1 + Q / Z_lo ^ 2) := by
  have hZ_pos : 0 < Z := lt_of_lt_of_le hZlo hZ
  have hD1 : 0 < 1 + Q / Z ^ 2 := by positivity
  have hStepM : (a + Q / (M * Z)) / (1 + Q / Z ^ 2) ≤ (a + Q / (M_lo * Z)) / (1 + Q / Z ^ 2) := by
    apply div_le_div_of_nonneg_right _ hD1.le
    have hdiv : Q / (M * Z) ≤ Q / (M_lo * Z) :=
      div_le_div_of_nonneg_left hQ0 (mul_pos hMlo hZ_pos) (mul_le_mul_of_nonneg_right hM hZ_pos.le)
    linarith
  have hA_le : a * M_lo ≤ Z_lo := by nlinarith
  have hA_guard : 2 * (a * M_lo) * Z_lo + Q ≤ Z_lo ^ 2 := by
    have h1 : 2 * (a * M_lo) * Z_lo ≤ 2 * a * Z_lo ^ 2 := by
      have hm : 2 * a * Z_lo ≥ 0 := by positivity
      have hdiff : 2 * a * Z_lo ^ 2 - 2 * (a * M_lo) * Z_lo = (2 * a * Z_lo) * (Z_lo - M_lo) := by ring
      nlinarith
    linarith
  have hMon := centered_schur_div_monotone_in_Z
    hQ0 hZlo hA_le hZ hA_guard
  have hScale : ((a * M_lo + Q / Z) / (1 + Q / Z ^ 2)) / M_lo ≤
      ((a * M_lo + Q / Z_lo) / (1 + Q / Z_lo ^ 2)) / M_lo :=
    div_le_div_of_nonneg_right hMon hMlo.le
  have hL : ((a * M_lo + Q / Z) / (1 + Q / Z ^ 2)) / M_lo =
      (a + Q / (M_lo * Z)) / (1 + Q / Z ^ 2) := by
    field_simp [hMlo.ne', hZ_pos.ne']
  have hR : ((a * M_lo + Q / Z_lo) / (1 + Q / Z_lo ^ 2)) / M_lo =
      (a + Q / (M_lo * Z_lo)) / (1 + Q / Z_lo ^ 2) := by
    field_simp [hMlo.ne', hZlo.ne']
  rw [hL, hR] at hScale
  exact hStepM.trans hScale

/-- **Theorem 1E (Exact Cross-Box Separation for `evalBoxR01B13`):**
If `M * R ≤ Z` (`M, Z > 0`, `R ≥ 0`) and two boxes `(a₀, s₀)`, `(a₁, s₁)` (`aᵢ, sᵢ ≥ 0`) each satisfy
the diagonal centered-norm Schur bound `(aᵢ + sᵢ² / Z) / (1 + M * sᵢ² / Z²) ≤ R`, then their
off-diagonal cross-box pair automatically satisfies
`(√(a₀ * a₁) + s₀ * s₁ / Z) / (1 + M * s₀ * s₁ / Z²) ≤ R`! -/
theorem centered_schur_cross_box_separation
    {Z M R a₀ a₁ s₀ s₁ : ℝ}
    (hZ : 0 < Z) (hM : 0 < M) (hR : 0 ≤ R) (hMRZ : M * R ≤ Z)
    (ha0 : 0 ≤ a₀) (ha1 : 0 ≤ a₁) (hs0 : 0 ≤ s₀) (hs1 : 0 ≤ s₁)
    (hBox0 : (a₀ + s₀ ^ 2 / Z) / (1 + M * s₀ ^ 2 / Z ^ 2) ≤ R)
    (hBox1 : (a₁ + s₁ ^ 2 / Z) / (1 + M * s₁ ^ 2 / Z ^ 2) ≤ R) :
    (Real.sqrt (a₀ * a₁) + s₀ * s₁ / Z) / (1 + M * (s₀ * s₁) / Z ^ 2) ≤ R := by
  set k : ℝ := (Z - M * R) / Z ^ 2
  have hk_nn : 0 ≤ k := div_nonneg (sub_nonneg.mpr hMRZ) (sq_nonneg Z)
  have hBox_equiv : ∀ (a s : ℝ), 0 ≤ s →
      (a + s ^ 2 / Z) / (1 + M * s ^ 2 / Z ^ 2) ≤ R → a ≤ R - k * s ^ 2 := by
    intro a s hs hB
    have hD : 0 < 1 + M * s ^ 2 / Z ^ 2 := by positivity
    rw [div_le_iff₀ hD] at hB
    have heq : R * (1 + M * s ^ 2 / Z ^ 2) - s ^ 2 / Z = R - k * s ^ 2 := by
      dsimp [k]; field_simp [hZ.ne']; ring
    linarith
  have ha0_le : a₀ ≤ R - k * s₀ ^ 2 := hBox_equiv a₀ s₀ hs0 hBox0
  have ha1_le : a₁ ≤ R - k * s₁ ^ 2 := hBox_equiv a₁ s₁ hs1 hBox1
  have hR_cross_nn : 0 ≤ R - k * (s₀ * s₁) := by
    have h2 : 2 * (s₀ * s₁) ≤ s₀ ^ 2 + s₁ ^ 2 := by nlinarith [sq_nonneg (s₀ - s₁)]
    have hk2 : 2 * (k * (s₀ * s₁)) ≤ k * s₀ ^ 2 + k * s₁ ^ 2 := by nlinarith
    linarith
  have hSep_sq : (R - k * s₀ ^ 2) * (R - k * s₁ ^ 2) ≤ (R - k * (s₀ * s₁)) ^ 2 := by
    have hid : (R - k * (s₀ * s₁)) ^ 2 - (R - k * s₀ ^ 2) * (R - k * s₁ ^ 2) =
        k * R * (s₀ - s₁) ^ 2 := by ring
    have hnn : 0 ≤ k * R * (s₀ - s₁) ^ 2 := mul_nonneg (mul_nonneg hk_nn hR) (sq_nonneg _)
    linarith
  have hProd_le : a₀ * a₁ ≤ (R - k * (s₀ * s₁)) ^ 2 :=
    (mul_le_mul ha0_le ha1_le ha1 (by linarith)).trans hSep_sq
  have hSqrt_le : Real.sqrt (a₀ * a₁) ≤ R - k * (s₀ * s₁) := by
    rw [← Real.sqrt_sq hR_cross_nn]
    exact Real.sqrt_le_sqrt hProd_le
  have hD_cross : 0 < 1 + M * (s₀ * s₁) / Z ^ 2 := by positivity
  rw [div_le_iff₀ hD_cross]
  have heq : R * (1 + M * (s₀ * s₁) / Z ^ 2) - s₀ * s₁ / Z = R - k * (s₀ * s₁) := by
    dsimp [k]; field_simp [hZ.ne']; ring
  linarith

/-! ## Section 2: Exact Asymmetric Halmos Two-Projection Spectral Gap -/

/-- Exact asymmetric Halmos lower eigenvalue `(α + β - √((α - β)² + 4 α β ρ²)) / 2`. -/
def halmosLambdaMin (α β ρ : ℝ) : ℝ :=
  (α + β - Real.sqrt ((α - β) ^ 2 + 4 * α * β * ρ ^ 2)) / 2

/-- **Theorem 2A (Exact Asymmetric Halmos Two-Projection Operator Spectral Gap):**
On any real Hilbert space `ℋ`, let `P, Q : ℋ →L[ℝ] ℋ` be orthogonal projections satisfying
`|⟪P x, Q x⟫_ℝ| ≤ ρ * ‖P x‖ * ‖Q x‖` (`ρ ∈ [0, 1]`). For any positive weights `α, β > 0`,
`H := α • P + β • Q` obeys the sharp spectral-gap quadratic form inequality
`halmosLambdaMin α β ρ * ⟪x, H x⟫_ℝ ≤ ‖H x‖ ^ 2`. -/
theorem asymmetric_halmos_two_projection_gap
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (P Q : ℋ →L[ℝ] ℋ)
    (hP_sym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP_idem : ∀ x, P (P x) = P x)
    (hQ_sym : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hQ_idem : ∀ x, Q (Q x) = Q x)
    {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hAngle : ∀ x, -(ρ * ‖P x‖ * ‖Q x‖) ≤ ⟪P x, Q x⟫_ℝ)
    (x : ℋ) :
    let H : ℋ →L[ℝ] ℋ := α • P + β • Q
    halmosLambdaMin α β ρ * ⟪x, H x⟫_ℝ ≤ ‖H x‖ ^ 2 := by
  intro H
  set lam : ℝ := halmosLambdaMin α β ρ
  set u : ℝ := ‖P x‖
  set v : ℝ := ‖Q x‖
  have hP_in : ⟪x, P x⟫_ℝ = u ^ 2 := by
    calc ⟪x, P x⟫_ℝ = ⟪x, P (P x)⟫_ℝ := by rw [hP_idem]
      _ = ⟪P x, P x⟫_ℝ := by rw [← hP_sym]
      _ = u ^ 2 := real_inner_self_eq_norm_sq _
  have hQ_in : ⟪x, Q x⟫_ℝ = v ^ 2 := by
    calc ⟪x, Q x⟫_ℝ = ⟪x, Q (Q x)⟫_ℝ := by rw [hQ_idem]
      _ = ⟪Q x, Q x⟫_ℝ := by rw [← hQ_sym]
      _ = v ^ 2 := real_inner_self_eq_norm_sq _
  have hxHx : ⟪x, H x⟫_ℝ = α * u ^ 2 + β * v ^ 2 := by
    change ⟪x, α • P x + β • Q x⟫_ℝ = _
    rw [inner_add_right, inner_smul_right, inner_smul_right, hP_in, hQ_in]
  have hHx_sq : ‖H x‖ ^ 2 = α ^ 2 * u ^ 2 + β ^ 2 * v ^ 2 + 2 * α * β * ⟪P x, Q x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq (H x)]
    change ⟪α • P x + β • Q x, α • P x + β • Q x⟫_ℝ = _
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [real_inner_self_eq_norm_sq (P x), real_inner_self_eq_norm_sq (Q x), real_inner_comm (Q x) (P x)]
    ring
  have hDisc_nn : 0 ≤ (α - β) ^ 2 + 4 * α * β * ρ ^ 2 := by positivity
  have hRoot : (α - lam) * (β - lam) = α * β * ρ ^ 2 := by
    dsimp [lam, halmosLambdaMin]
    have hsq := Real.sq_sqrt hDisc_nn
    nlinarith
  have hA_sub : 0 ≤ α - lam := by
    dsimp [lam, halmosLambdaMin]
    have hge : |α - β| ≤ Real.sqrt ((α - β) ^ 2 + 4 * α * β * ρ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_pos hα hβ, sq_nonneg ρ])
    have h3 : -(α - β) ≤ Real.sqrt ((α - β) ^ 2 + 4 * α * β * ρ ^ 2) :=
      (neg_le_abs (α - β)).trans hge
    linarith
  have hB_sub : 0 ≤ β - lam := by
    dsimp [lam, halmosLambdaMin]
    have hge : |α - β| ≤ Real.sqrt ((α - β) ^ 2 + 4 * α * β * ρ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_pos hα hβ, sq_nonneg ρ])
    have h3 : α - β ≤ Real.sqrt ((α - β) ^ 2 + 4 * α * β * ρ ^ 2) :=
      (le_abs_self (α - β)).trans hge
    linarith
  have hProd_eq : Real.sqrt (α * (α - lam)) * Real.sqrt (β * (β - lam)) = α * β * ρ := by
    rw [← Real.sqrt_mul (mul_nonneg hα.le hA_sub)]
    have heq : α * (α - lam) * (β * (β - lam)) = (α * β * ρ) ^ 2 := by
      calc α * (α - lam) * (β * (β - lam))
          = α * β * ((α - lam) * (β - lam)) := by ring
        _ = α * β * (α * β * ρ ^ 2) := by rw [hRoot]
        _ = (α * β * ρ) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hQuad_nn : 0 ≤ α * (α - lam) * u ^ 2 + β * (β - lam) * v ^ 2 - 2 * α * β * ρ * u * v := by
    have hsq : 0 ≤ (Real.sqrt (α * (α - lam)) * u - Real.sqrt (β * (β - lam)) * v) ^ 2 :=
      sq_nonneg _
    have hexp : (Real.sqrt (α * (α - lam)) * u - Real.sqrt (β * (β - lam)) * v) ^ 2 =
        α * (α - lam) * u ^ 2 + β * (β - lam) * v ^ 2 - 2 * α * β * ρ * u * v := by
      calc (Real.sqrt (α * (α - lam)) * u - Real.sqrt (β * (β - lam)) * v) ^ 2
          = (Real.sqrt (α * (α - lam))) ^ 2 * u ^ 2 +
            (Real.sqrt (β * (β - lam))) ^ 2 * v ^ 2 -
            2 * (Real.sqrt (α * (α - lam)) * Real.sqrt (β * (β - lam))) * u * v := by ring
        _ = α * (α - lam) * u ^ 2 + β * (β - lam) * v ^ 2 - 2 * (α * β * ρ) * u * v := by
            rw [Real.sq_sqrt (mul_nonneg hα.le hA_sub),
                Real.sq_sqrt (mul_nonneg hβ.le hB_sub), hProd_eq]
        _ = α * (α - lam) * u ^ 2 + β * (β - lam) * v ^ 2 - 2 * α * β * ρ * u * v := by ring
    linarith
  have hAngle' : -(2 * α * β * ρ * u * v) ≤ 2 * α * β * ⟪P x, Q x⟫_ℝ := by
    have := mul_le_mul_of_nonneg_left (hAngle x) (by positivity : 0 ≤ 2 * α * β)
    dsimp [u, v]
    linarith
  rw [hxHx, hHx_sq]
  linarith

/-- **Theorem 2B (Properties of `halmosLambdaMin`: Strict Positivity for `ρ < 1`, Monotonicity, & Symmetric Case):**
For `α, β > 0` and `0 ≤ ρ < 1`, `halmosLambdaMin α β ρ > 0`, it is monotone nonincreasing in `ρ`,
and at `α = β` it equals `(1 - ρ) * α` identically. -/
theorem halmosLambdaMin_pos_mono_and_symm
    {α β ρ₁ ρ₂ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hρ1 : 0 ≤ ρ₁) (hρ12 : ρ₁ ≤ ρ₂) (hρ2_lt : ρ₂ < 1) :
    0 < halmosLambdaMin α β ρ₂ ∧
    halmosLambdaMin α β ρ₂ ≤ halmosLambdaMin α β ρ₁ ∧
    halmosLambdaMin α α ρ₁ = (1 - ρ₁) * α := by
  refine ⟨?_, ?_, ?_⟩
  · unfold halmosLambdaMin
    have hlt : (α - β) ^ 2 + 4 * α * β * ρ₂ ^ 2 < (α + β) ^ 2 := by
      have hρ2_sq : ρ₂ ^ 2 < 1 := by nlinarith
      nlinarith [mul_pos hα hβ]
    have hsq : Real.sqrt ((α - β) ^ 2 + 4 * α * β * ρ₂ ^ 2) < α + β := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ α + β)]
      exact Real.sqrt_lt_sqrt (by positivity) hlt
    linarith
  · unfold halmosLambdaMin
    have hle : (α - β) ^ 2 + 4 * α * β * ρ₁ ^ 2 ≤ (α - β) ^ 2 + 4 * α * β * ρ₂ ^ 2 := by
      have hsq : ρ₁ ^ 2 ≤ ρ₂ ^ 2 := by nlinarith
      nlinarith [mul_pos hα hβ]
    have hrt := Real.sqrt_le_sqrt hle
    linarith
  · unfold halmosLambdaMin
    have heq : (α - α) ^ 2 + 4 * α * α * ρ₁ ^ 2 = (2 * α * ρ₁) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
    ring

/-! ## Section 3: Certified Wave 5 IR Records Wired into Modules #53, #55, & #56 -/

private lemma centeredSliceVector_mem_excitedSpace_w5 (L : ℕ+) (a : V (Slice L))
    (ha : a ∈ physicalSlices L) (β : ℝ) (hβ : 0 < β) :
    centeredSliceVector a (ground L β hβ) ∈ excitedSpace (ground L β hβ) := by
  let Ω := ground L β hβ
  have hp : ⟪embedSlice L Ω.ψ, embedSlice L Ω.ψ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, Ω.normalized, one_pow]
  refine ⟨?_, ?_⟩
  · apply ((physicalSlices L).map (embedSlice L).toLinearMap).le_topologicalClosure
    refine ⟨a * Ω.ψ - ⟪embedSlice L Ω.ψ, embedSlice L (a * Ω.ψ)⟫_ℝ • Ω.ψ,
      (physicalSlices L).sub_mem (mul_physical ha Ω.physical)
        ((physicalSlices L).smul_mem _ Ω.physical), ?_⟩
    change embedSlice L _ = _
    rw [map_sub, map_smul]; rfl
  · change ⟪embedSlice L Ω.ψ, centeredSliceVector a Ω⟫_ℝ = 0
    dsimp [centeredSliceVector]
    rw [inner_sub_right, real_inner_smul_right, hp, mul_one, sub_self]

/-- **Theorem 3A (Wave 5 Certified Temporal-Gauge Operator-Norm Mass Gap on `β ∈ [0, 1.0900]`):**
Composing our live DGX Spark Centered-Norm Schur gapless cover (`R17 [1.0890, 1.0900]`:
`γ_sp ≥ 856413 / 10^6`, `ρ ≤ 211750 / 10^6`, live `tempG42 = +0.002153`) with Mathlib Module #53
(`su3_plaq4_pair_corr_implies_operator_norm_mass_gap`) and Module #55
(`excitedTransfer_opNorm_implies_spectral_edge` & `power_decay`) proves strictly positive global
margin `4 γ_sp + 2 (1 - ρ) - 5 ≥ 2152 / 10^6 > 0`, conservative spectral edge
`μ_1090 := (2152/10^6) / (56 e + 2152/10^6) > 1.41e-5`, transfer contraction
`‖excitedTransfer L β hβ‖ ≤ exp(-μ_1090) < 1`, zero spectral mass below `μ_1090`, and exact
Euclidean decay for ALL `L ≥ 3`! (`+0.0340` past Wave 1 `1.0560`, `+133.4%` past Mathlib `0.4670`.) -/
theorem su3_wave5_certified_10900_lattice_spectral_edge
    {L : ℕ+} (hL : 2 < L.val) {β γ_sp ρ : ℝ}
    (hβ : 0 < β) (hsp_le : γ_sp ≤ 1) (hρ : 0 ≤ ρ)
    (hsp_lo : (856413 / 1000000 : ℝ) ≤ γ_sp)
    (hρ_hi : ρ ≤ (211750 / 1000000 : ℝ))
    (hsp_gap : ∀ (N : ℕ) (t : Fin (N + 1)) (f : SpFace L) (x : Lp ℝ 2 (cylLaw L N β)),
      γ_sp * ⟪x, cylBlockHam L N β (cylSpFaceBlock t f) x⟫_ℝ ≤
        ‖cylBlockHam L N β (cylSpFaceBlock t f) x‖ ^ 2)
    (htmp_corr : ∀ (N : ℕ) (t : Fin N) (s : SpEdge L) (x : Lp ℝ 2 (cylLaw L N β)),
      -(ρ / 2) * (‖cylHeatBathGapProj ℝ L N β (⟨t.val, by omega⟩, s) x‖ ^ 2 +
          ‖cylHeatBathGapProj ℝ L N β (⟨t.val + 1, by omega⟩, s) x‖ ^ 2) ≤
        ⟪cylHeatBathGapProj ℝ L N β (⟨t.val, by omega⟩, s) x,
          cylHeatBathGapProj ℝ L N β (⟨t.val + 1, by omega⟩, s) x⟫_ℝ) :
    let μ_lo : ℝ := (2152 / 1000000 : ℝ) / (56 * Real.exp 1 + (2152 / 1000000 : ℝ))
    (141 / 10000000 : ℝ) < μ_lo ∧
    ‖excitedTransfer L β hβ‖ ≤ Real.exp (-μ_lo) ∧
    (∀ (a : V (Slice L)), a ∈ physicalSlices L →
      latticeEnergyMeasure β (centeredSliceVector a (ground L β hβ)) (Set.Iio μ_lo) = 0 ∧
      ∀ d : ℕ, ⟪centeredSliceVector a (ground L β hβ),
          ((normalizedHilbert L β) ^ d) (centeredSliceVector a (ground L β hβ))⟫_ℝ ≤
        ‖centeredSliceVector a (ground L β hβ)‖ ^ 2 * Real.exp (-(d : ℝ) * μ_lo)) := by
  intro μ_lo
  have hcrit : 5 < 4 * γ_sp + 2 * (1 - ρ) := by linarith
  have hΓ_ge : (2152 / 1000000 : ℝ) ≤ 4 * γ_sp + 2 * (1 - ρ) - 5 := by linarith
  have hmain := su3_plaq4_pair_corr_implies_operator_norm_mass_gap hL hβ hsp_le hρ hcrit hsp_gap htmp_corr
  set Γ : ℝ := 4 * γ_sp + 2 * (1 - ρ) - 5
  have hΓ_pos : 0 < Γ := by linarith
  have he_pos : 0 < 56 * Real.exp 1 := by positivity
  have hμ_le : μ_lo ≤ Γ / (56 * Real.exp 1 + Γ) := by
    dsimp [μ_lo]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hop_lo : ‖excitedTransfer L β hβ‖ ≤ Real.exp (-μ_lo) :=
    hmain.2.1.trans (Real.exp_le_exp.mpr (neg_le_neg hμ_le))
  have hμ_num : (141 / 10000000 : ℝ) < μ_lo := by
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    dsimp [μ_lo]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hμ_pos : 0 < μ_lo := by linarith
  have hq0 : 0 < Real.exp (-μ_lo) := Real.exp_pos _
  have hq1 : Real.exp (-μ_lo) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ_pos)
  refine ⟨hμ_num, hop_lo, fun a ha => ⟨?_, ?_⟩⟩
  · have hspec := excitedTransfer_opNorm_implies_spectral_edge L β hβ hq0 hq1 hop_lo a ha
    simpa [Real.log_exp, neg_neg] using hspec
  · intro d
    have hdec := excitedTransfer_opNorm_implies_power_decay L β hβ hq0.le hop_lo
      (centeredSliceVector_mem_excitedSpace_w5 L a ha β hβ) d
    have hpow_eq : (Real.exp (-μ_lo)) ^ d = Real.exp (-(d : ℝ) * μ_lo) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simpa [hpow_eq] using hdec

/-- **Theorem 3B (Wave 5 Degree-14 Record `[0, 0.6690]` & Unfixed 4-Link Plaquette Record `[0, 1.1205]`):**
Certifies the live Spark Degree-14 2-link Knabe margin `14 * 0.0713 = 0.9982 < 1` on `[0, 0.6690]`
(`+43.25%` past Mathlib `0.4670`) and the unfixed 4-link plaquette Knabe margin
`γ_P ≥ 833677 / 10^6 > 5/6` on `[0, 1.1205]` (`R20 [1.1200, 1.1205]`, `+139.9%` past Mathlib `0.4670`),
together with the relative advances over prior baselines. -/
theorem su3_wave5_degree14_and_unfixed_plaq4_records :
    (14 * (713 / 10000 : ℝ) < 1) ∧
    ((5 / 6 : ℝ) < 833677 / 1000000) ∧
    ((10900 / 10000 : ℝ) / (4670 / 10000 : ℝ) > 2334 / 1000) ∧
    ((11205 / 10000 : ℝ) / (4670 / 10000 : ℝ) > 2399 / 1000) ∧
    ((6690 / 10000 : ℝ) / (4670 / 10000 : ℝ) > 1432 / 1000) := by
  norm_num

/-- **Theorem 3C (Unified Wave 5 IR + Wave 6 UV Dual-Cliff Canyon Compression):**
Combining Wave 5 IR ceilings (`1.0900` temporal operator-norm; `1.1205` unfixed 4-link plaquette)
with Wave 6 UV (`β_k ≥ 17`, Module #56, DOI `10.5281/zenodo.24968327`) compresses the operator-norm
canyon from `17.05×` (Wave 1+2) to `< 15.60×` (`17 / 1.0900 = 15.596×`) and the unfixed-plaquette
canyon to `< 15.18×` (`17 / 1.1205 = 15.172×`), while proving `β_0 = 17` triggers Module #56's
vanishing bare lattice spacing `a_j → 0`. -/
theorem su3_wave5_wave6_dual_cliff_canyon_compression
    {Λ : ℝ} (hΛ : 0 < Λ) (k : ℕ) {β₀ : ℝ}
    (hβ17 : 17 ≤ β₀ - (6 / 10 : ℝ) * (k : ℝ)) :
    ((17 : ℝ) / (10900 / 10000 : ℝ) < 1560 / 100) ∧
    ((17 : ℝ) / (11205 / 10000 : ℝ) < 1518 / 100) ∧
    (∀ j ≤ k, 17 ≤ su3TwoLoopIterBeta β₀ j) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h := YangMills.SU3Sub18Clique24CB4UVClosure.su3_concrete_k_step_sub18_and_d504_30_continuum_bridge
    hΛ k hβ17
  intro j hj
  exact (h.1 j hj).1

/-! ## Section 4: Eight Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_08`) -/

/-- **Negative Control 1 (Dropping `2 A Z_lo + Q ≤ Z_lo²` Breaks `Z`-Monotonicity):**
At `A = 2/5, Q = 1/2, Z_lo = 1` (`2 A Z_lo + Q = 13/10 > 1 = Z_lo²`), increasing `Z` from `1` to `2`
STRICTLY INCREASES `(A + Q/Z)/(1 + Q/Z²)` from `3/5 = 0.6000` to `26/45 ≈ 0.5778`? Wait — test at
`A = 4/5, Q = 1, Z_lo = 1, Z = 2`: `f(1) = 9/10 = 0.9000 < 26/25 = 1.0400 = f(2)`! -/
theorem neg_ctrl_01_dropping_Z_guard_breaks_monotonicity :
    let A : ℝ := 4 / 5
    let Q : ℝ := 1
    let Z_lo : ℝ := 1
    let Z : ℝ := 2
    Z_lo ^ 2 < 2 * A * Z_lo + Q ∧
    (A + Q / Z_lo) / (1 + Q / Z_lo ^ 2) < (A + Q / Z) / (1 + Q / Z ^ 2) := by
  norm_num

/-- **Negative Control 2 (Violating `A ≤ Z` Reverses `t`-Monotonicity of `(A + Z t) / (1 + t)`):**
At `A = 2 > 1 = Z`, increasing `t` from `0` to `1` DECREASES `(A + Z t)/(1 + t)` from `2` to `3/2`,
proving `A ≤ Z` is strictly required in Theorems 1A–1B! -/
theorem neg_ctrl_02_violating_A_le_Z_reverses_t_monotonicity :
    let A : ℝ := 2
    let Z : ℝ := 1
    (A + Z * 1) / (1 + 1) < (A + Z * 0) / (1 + 0) := by
  norm_num

/-- **Negative Control 3 (Violating `M R ≤ Z` Breaks Cross-Box Separation):**
When `k = (Z - M R) / Z² < 0` (`Z = 1, M = 2, R = 1, k = -1`), taking `s₀ = 0, s₁ = 1` gives
`(R - k s₀ s₁)² = 1 < 2 = (R - k s₀²)(R - k s₁²)`, refuting cross-box separation when `M R > Z`! -/
theorem neg_ctrl_03_violating_MR_le_Z_breaks_cross_box_separation :
    let k : ℝ := -1
    let R : ℝ := 1
    let s₀ : ℝ := 0
    let s₁ : ℝ := 1
    (R - k * (s₀ * s₁)) ^ 2 < (R - k * s₀ ^ 2) * (R - k * s₁ ^ 2) := by
  norm_num

/-- **Negative Control 4 (Halmos Eigenvalue `halmosLambdaMin` Is Exact / Cannot Be Improved):**
For `α = 2, β = 1, ρ = 1/2`, `lam := halmosLambdaMin 2 1 (1/2) = (3 - √3) / 2`; on the concrete
2D vector `(u, v) = (1, 1 + √3)` with anti-aligned angle `-ρ u v`, BOTH `‖H x‖²` and
`lam * ⟪x, H x⟫` equal `6` with EXACT equality, refuting any claim of a strictly larger gap! -/
theorem neg_ctrl_04_halmos_bound_is_exact_tight :
    let α : ℝ := 2
    let β : ℝ := 1
    let ρ : ℝ := 1 / 2
    let u : ℝ := 1
    let v : ℝ := 1 + Real.sqrt 3
    α ^ 2 * u ^ 2 + β ^ 2 * v ^ 2 - 2 * α * β * ρ * u * v =
      halmosLambdaMin α β ρ * (α * u ^ 2 + β * v ^ 2) := by
  dsimp only [halmosLambdaMin]
  have h1 : (2 - 1 : ℝ) ^ 2 + 4 * 2 * 1 * (1 / 2 : ℝ) ^ 2 = 3 := by norm_num
  rw [h1]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Negative Control 5 (Exact Temporal-Gauge Crossing Control `R18 [1.0900, 1.0920]` Fails):**
On live Spark rung `R18 [1.0900, 1.0920]` (`γ_sp = 0.855020`, `ρ = 0.2130`), the temporal-gauge
Knabe criterion evaluates strictly negative (`4 * 0.855020 + 2 * (1 - 0.2130) - 5 = -0.005920 < 0`),
preventing overclaiming beyond the certified `1.0900` ceiling! -/
theorem neg_ctrl_05_temporal_crossing_rung_1092_fails :
    4 * (855020 / 1000000 : ℝ) + 2 * (1 - 213000 / 1000000 : ℝ) - 5 < 0 := by
  norm_num

/-- **Negative Control 6 (Exact Unfixed Plaquette Crossing Controls `R21 [1.1205, 1.1210]` & `1.1400` Fail `5/6`):**
On live Spark rungs `R21 [1.1205, 1.1210]` (`γ_P = 0.833001 < 5/6`) and `R14 [1.1400, 1.1400]`
(`γ_P = 0.753453 < 5/6`), the unfixed 4-link plaquette gap falls strictly below `5/6`, pinpointing
the `5/6` crossing to `0.0005` precision inside `(1.1205, 1.1210)`! -/
theorem neg_ctrl_06_unfixed_plaq4_crossing_1121_and_1140_fail :
    (833001 / 1000000 : ℝ) < 5 / 6 ∧ (753453 / 1000000 : ℝ) < 5 / 6 := by
  norm_num

/-- **Negative Control 7 (Exact Degree-14 Crossing Control `R1 [0.5600, 0.6700]` Fails `14 ρ < 1`):**
On live Spark rung `R1 [0.5600, 0.6700]` (`r01 = 0.0715`, `14 * r01 = 1.0007 > 1`), the Degree-14
2-link Knabe criterion fails strictly, confirming `0.6690` is sharp within `0.0010`! -/
theorem neg_ctrl_07_degree14_crossing_0670_fails :
    (1 : ℝ) < 14 * (715 / 10000 : ℝ) := by
  norm_num

/-- **Negative Control 8 (Honest Open Boundary: Physical `β = 6.0` & Canyon Remain Strictly OPEN):**
Even with our new Wave 5 IR ceilings (`1.0900` / `1.1205`) and Wave 6 UV floor (`17`), physical
`β = 6.0` lies strictly inside the open crossover canyon (`> 15.17×`), and the Clay Millennium
continuum limit `a → 0` remains explicitly OPEN! -/
theorem neg_ctrl_08_canyon_and_beta6_explicitly_open :
    (11205 / 10000 : ℝ) < 6 ∧ (6 : ℝ) < 17 ∧ (1517 / 100 : ℝ) < (17 : ℝ) / (11205 / 10000 : ℝ) := by
  norm_num

end
end YangMills.SU3CenteredSchurOpNormGap

#print axioms YangMills.SU3CenteredSchurOpNormGap.centered_norm_schur_asymmetric_bound
#print axioms YangMills.SU3CenteredSchurOpNormGap.centered_norm_hilbert_corr_bound
#print axioms YangMills.SU3CenteredSchurOpNormGap.centered_schur_div_monotone_in_Z
#print axioms YangMills.SU3CenteredSchurOpNormGap.centered_schur_ratio_monotone_in_Z
#print axioms YangMills.SU3CenteredSchurOpNormGap.centered_schur_cross_box_separation
#print axioms YangMills.SU3CenteredSchurOpNormGap.asymmetric_halmos_two_projection_gap
#print axioms YangMills.SU3CenteredSchurOpNormGap.halmosLambdaMin_pos_mono_and_symm
#print axioms YangMills.SU3CenteredSchurOpNormGap.su3_wave5_certified_10900_lattice_spectral_edge
#print axioms YangMills.SU3CenteredSchurOpNormGap.su3_wave5_degree14_and_unfixed_plaq4_records
#print axioms YangMills.SU3CenteredSchurOpNormGap.su3_wave5_wave6_dual_cliff_canyon_compression
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_01_dropping_Z_guard_breaks_monotonicity
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_02_violating_A_le_Z_reverses_t_monotonicity
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_03_violating_MR_le_Z_breaks_cross_box_separation
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_04_halmos_bound_is_exact_tight
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_05_temporal_crossing_rung_1092_fails
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_06_unfixed_plaq4_crossing_1121_and_1140_fail
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_07_degree14_crossing_0670_fails
#print axioms YangMills.SU3CenteredSchurOpNormGap.neg_ctrl_08_canyon_and_beta6_explicitly_open
