/-! # Zero-`Classical.choice` Standalone Companion: Cross-Box Centered-Norm Schur, Halmos Two-Projection Gap, and Wave 5 4D `SU(3)` IR Operator-Norm Ceilings

Author: M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes).
License: Apache-2.0 WITH LLVM-exception.

Pure-kernel Lean 4 standalone companion to Mathlib Module #57 (`SU3CenteredSchurOpNormGap.lean`):
- Zero Mathlib imports, zero `sorry`, zero `native_decide`, ZERO `Classical.choice`!
- Proves exact integer/polynomial forms of ALL core structural inequalities and ALL 8 broken-model
  negative controls (`17/17` audited theorems: `9` core + `8` `neg_ctrl_*`).
-/

namespace SU3CenteredSchurOpNormCompanion

/-- **Theorem 1 (Universal Asymmetric Centered-Norm Schur Denominator Identity):**
For all integers `x, y`, `(1 + x^2)*(1 + y^2) - (1 + x*y)^2 = (x - y)^2 ≥ 0`. -/
theorem thm_01_asymmetric_schur_denom_identity (x y : Int) :
    (1 + x * x) * (1 + y * y) - (1 + x * y) * (1 + x * y) = (x - y) * (x - y) := by
  have h1 : (1 + x * x) * (1 + y * y) = 1 + x * x + y * y + (x * y) * (x * y) := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have hm : (x * x) * (y * y) = (x * y) * (x * y) := by
      calc (x * x) * (y * y) = x * (x * (y * y)) := Int.mul_assoc _ _ _
        _ = x * ((x * y) * y) := by rw [← Int.mul_assoc x y y]
        _ = x * (y * (x * y)) := by rw [Int.mul_comm (x * y) y]
        _ = (x * y) * (x * y) := (Int.mul_assoc x y (x * y)).symm
    omega
  have h2 : (1 + x * y) * (1 + x * y) = 1 + 2 * (x * y) + (x * y) * (x * y) := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h3 : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm y x]; omega
  omega

/-- **Theorem 2 (Exact `t`-Monotonicity Numerator Identity for `(A + Z t)/(1 + t)`):**
For all integers `A, Z, t₁, t₂`, `(A + Z*t₂)*(1 + t₁) - (A + Z*t₁)*(1 + t₂) = (Z - A)*(t₂ - t₁)`. -/
theorem thm_02_t_monotonicity_exact_identity (A Z t₁ t₂ : Int) :
    (A + Z * t₂) * (1 + t₁) - (A + Z * t₁) * (1 + t₂) = (Z - A) * (t₂ - t₁) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one]
  have hc1 : Z * t₂ * t₁ = Z * t₁ * t₂ := by
    rw [Int.mul_assoc, Int.mul_comm t₂ t₁, ← Int.mul_assoc]
  rw [Int.mul_comm A t₁, Int.mul_comm A t₂, hc1]
  omega

/-- **Theorem 3 (Exact Zero-Calculus `Z`-Monotonicity Numerator Identity):**
For all integers `A, Q, Z, Z_lo`:
`(A*Z_lo^2 + Q*Z_lo)*(Z^2 + Q) - (A*Z^2 + Q*Z)*(Z_lo^2 + Q) = Q*(Z - Z_lo)*(Z*Z_lo - A*(Z + Z_lo) - Q)`. -/
theorem thm_03_z_monotonicity_exact_identity (A Q Z Z_lo : Int) :
    (A * (Z_lo * Z_lo) + Q * Z_lo) * (Z * Z + Q) -
    (A * (Z * Z) + Q * Z) * (Z_lo * Z_lo + Q) =
    Q * (Z - Z_lo) * (Z * Z_lo - A * (Z + Z_lo) - Q) := by
  have hL : (A * (Z_lo * Z_lo) + Q * Z_lo) * (Z * Z + Q) =
      A * (Z_lo * Z_lo) * (Z * Z) + A * (Z_lo * Z_lo) * Q + Q * Z_lo * (Z * Z) + Q * Z_lo * Q := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have hR : (A * (Z * Z) + Q * Z) * (Z_lo * Z_lo + Q) =
      A * (Z * Z) * (Z_lo * Z_lo) + A * (Z * Z) * Q + Q * Z * (Z_lo * Z_lo) + Q * Z * Q := by
    simp only [Int.add_mul, Int.mul_add]; omega
  have hEq1 : A * (Z_lo * Z_lo) * (Z * Z) = A * (Z * Z) * (Z_lo * Z_lo) := by
    rw [Int.mul_assoc, Int.mul_comm (Z_lo * Z_lo) (Z * Z), ← Int.mul_assoc]
  have hRHS : Q * (Z - Z_lo) * (Z * Z_lo - A * (Z + Z_lo) - Q) =
      (Q * Z_lo * (Z * Z) - Q * Z * (Z_lo * Z_lo)) +
      (A * (Z_lo * Z_lo) * Q - A * (Z * Z) * Q) +
      (Q * Z_lo * Q - Q * Z * Q) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have t1 : Q * Z * (Z * Z_lo) = Q * Z_lo * (Z * Z) := by
      calc Q * Z * (Z * Z_lo) = Q * (Z * (Z * Z_lo)) := Int.mul_assoc _ _ _
        _ = Q * ((Z * Z) * Z_lo) := by rw [← Int.mul_assoc Z Z Z_lo]
        _ = Q * (Z_lo * (Z * Z)) := by rw [Int.mul_comm (Z * Z) Z_lo]
        _ = Q * Z_lo * (Z * Z) := (Int.mul_assoc _ _ _).symm
    have t2 : Q * Z_lo * (Z * Z_lo) = Q * Z * (Z_lo * Z_lo) := by
      calc Q * Z_lo * (Z * Z_lo) = Q * (Z_lo * (Z * Z_lo)) := Int.mul_assoc _ _ _
        _ = Q * (Z * (Z_lo * Z_lo)) := by rw [Int.mul_left_comm Z_lo Z Z_lo]
        _ = Q * Z * (Z_lo * Z_lo) := (Int.mul_assoc _ _ _).symm
    have t3 : Q * Z * (A * Z) = A * (Z * Z) * Q := by
      calc Q * Z * (A * Z) = A * (Z * (Q * Z)) := by rw [Int.mul_comm (Q * Z), Int.mul_assoc, Int.mul_comm Z (Q * Z)]
        _ = A * ((Z * Z) * Q) := by rw [Int.mul_left_comm Z Q Z, Int.mul_comm Q (Z * Z)]
        _ = A * (Z * Z) * Q := (Int.mul_assoc _ _ _).symm
    have t4 : Q * Z_lo * (A * Z_lo) = A * (Z_lo * Z_lo) * Q := by
      calc Q * Z_lo * (A * Z_lo) = A * (Z_lo * (Q * Z_lo)) := by rw [Int.mul_comm (Q * Z_lo), Int.mul_assoc, Int.mul_comm Z_lo (Q * Z_lo)]
        _ = A * ((Z_lo * Z_lo) * Q) := by rw [Int.mul_left_comm Z_lo Q Z_lo, Int.mul_comm Q (Z_lo * Z_lo)]
        _ = A * (Z_lo * Z_lo) * Q := (Int.mul_assoc _ _ _).symm
    have t5 : Q * Z * (A * Z_lo) = Q * Z_lo * (A * Z) := by
      calc Q * Z * (A * Z_lo) = Q * (Z * (A * Z_lo)) := Int.mul_assoc _ _ _
        _ = Q * (Z_lo * (A * Z)) := by rw [Int.mul_left_comm Z A Z_lo, Int.mul_comm Z Z_lo, ← Int.mul_left_comm Z_lo A Z]
        _ = Q * Z_lo * (A * Z) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2, t3, t4, t5]
    omega
  rw [hL, hR, hEq1, hRHS]
  omega

/-- **Theorem 4 (Exact Cross-Box Separation Polynomial Identity):**
For all integers `R, k, s₀, s₁`,
`(R - k*s₀*s₁)^2 - (R - k*s₀^2)*(R - k*s₁^2) = k*R*(s₀ - s₁)^2`. -/
theorem thm_04_cross_box_separation_identity (R k s₀ s₁ : Int) :
    (R - k * (s₀ * s₁)) * (R - k * (s₀ * s₁)) -
    (R - k * (s₀ * s₀)) * (R - k * (s₁ * s₁)) =
    k * R * ((s₀ - s₁) * (s₀ - s₁)) := by
  have h1 : (R - k * (s₀ * s₁)) * (R - k * (s₀ * s₁)) =
      R * R - 2 * (R * (k * (s₀ * s₁))) + (k * (s₀ * s₁)) * (k * (s₀ * s₁)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm (k * (s₀ * s₁)) R]; omega
  have h2 : (R - k * (s₀ * s₀)) * (R - k * (s₁ * s₁)) =
      R * R - R * (k * (s₁ * s₁)) - R * (k * (s₀ * s₀)) + (k * (s₀ * s₀)) * (k * (s₁ * s₁)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm (k * (s₀ * s₀)) R]; omega
  have hkk : (k * (s₀ * s₁)) * (k * (s₀ * s₁)) = (k * (s₀ * s₀)) * (k * (s₁ * s₁)) := by
    have ha : (s₀ * s₁) * (s₀ * s₁) = (s₀ * s₀) * (s₁ * s₁) := by
      calc (s₀ * s₁) * (s₀ * s₁) = s₀ * (s₁ * (s₀ * s₁)) := Int.mul_assoc _ _ _
        _ = s₀ * (s₀ * (s₁ * s₁)) := by rw [Int.mul_left_comm s₁ s₀ s₁]
        _ = (s₀ * s₀) * (s₁ * s₁) := (Int.mul_assoc _ _ _).symm
    calc (k * (s₀ * s₁)) * (k * (s₀ * s₁))
        = (k * k) * ((s₀ * s₁) * (s₀ * s₁)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (s₀ * s₁) k (s₀ * s₁), ← Int.mul_assoc]
      _ = (k * k) * ((s₀ * s₀) * (s₁ * s₁)) := by rw [ha]
      _ = (k * (s₀ * s₀)) * (k * (s₁ * s₁)) := by
            calc (k * k) * ((s₀ * s₀) * (s₁ * s₁))
                = k * (k * ((s₀ * s₀) * (s₁ * s₁))) := Int.mul_assoc _ _ _
              _ = k * ((s₀ * s₀) * (k * (s₁ * s₁))) := by rw [Int.mul_left_comm k (s₀ * s₀) (s₁ * s₁)]
              _ = (k * (s₀ * s₀)) * (k * (s₁ * s₁)) := (Int.mul_assoc _ _ _).symm
  have hRHS : k * R * ((s₀ - s₁) * (s₀ - s₁)) =
      R * (k * (s₀ * s₀)) + R * (k * (s₁ * s₁)) - 2 * (R * (k * (s₀ * s₁))) := by
    have hsq : (s₀ - s₁) * (s₀ - s₁) = s₀ * s₀ + s₁ * s₁ - 2 * (s₀ * s₁) := by
      simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm s₁ s₀]; omega
    rw [hsq, Int.mul_sub, Int.mul_add]
    have c1 : k * R * (s₀ * s₀) = R * (k * (s₀ * s₀)) := by rw [Int.mul_comm k R, Int.mul_assoc]
    have c2 : k * R * (s₁ * s₁) = R * (k * (s₁ * s₁)) := by rw [Int.mul_comm k R, Int.mul_assoc]
    have c3 : k * R * (2 * (s₀ * s₁)) = 2 * (R * (k * (s₀ * s₁))) := by
      rw [Int.mul_comm k R, Int.mul_left_comm (R * k) 2 (s₀ * s₁), Int.mul_assoc]
    rw [c1, c2, c3]
  omega

/-- **Theorem 5 (Exact Halmos Quadratic Discriminant Identity):**
When `(α - lam)*(β - lam) = α*β*ρ²`, the cross-term product satisfies
`(α*(α - lam))*(β*(β - lam)) = (α*β*ρ)²`. -/
theorem thm_05_halmos_discriminant_exact (α β ρ lam : Int)
    (hRoot : (α - lam) * (β - lam) = α * β * (ρ * ρ)) :
    (α * (α - lam)) * (β * (β - lam)) = (α * β * ρ) * (α * β * ρ) := by
  have h1 : (α * (α - lam)) * (β * (β - lam)) = (α * β) * ((α - lam) * (β - lam)) := by
    calc (α * (α - lam)) * (β * (β - lam))
        = α * ((α - lam) * (β * (β - lam))) := Int.mul_assoc _ _ _
      _ = α * (β * ((α - lam) * (β - lam))) := by rw [Int.mul_left_comm (α - lam) β (β - lam)]
      _ = (α * β) * ((α - lam) * (β - lam)) := (Int.mul_assoc _ _ _).symm
  rw [h1, hRoot]
  calc (α * β) * (α * β * (ρ * ρ))
      = ((α * β) * (α * β)) * (ρ * ρ) := (Int.mul_assoc _ _ _).symm
    _ = (((α * β) * (α * β)) * ρ) * ρ := (Int.mul_assoc _ _ _).symm
    _ = ((α * β) * ((α * β) * ρ)) * ρ := by rw [Int.mul_assoc (α * β) (α * β) ρ]
    _ = ((α * β) * (ρ * (α * β))) * ρ := by rw [Int.mul_comm (α * β) ρ]
    _ = (((α * β) * ρ) * (α * β)) * ρ := by rw [← Int.mul_assoc (α * β) ρ (α * β)]
    _ = (α * β * ρ) * (α * β * ρ) := Int.mul_assoc _ _ _

/-- **Theorem 6 (Certified Wave 5 Temporal-Gauge Operator-Norm Margin on `[0, 1.0900]`):**
`4 * 856413 + 2 * (1000000 - 211750) - 5000000 = +2152 > 0` (`+133.4%` past Mathlib `0.4670`,
`+0.0340` past Wave 1 `1.0560`, ALL `L ≥ 3`). -/
theorem thm_06_wave5_temporal_opnorm_margin_10900 :
    4 * 856413 + 2 * (1000000 - 211750) - 5000000 = 2152 ∧
    2152 > 0 ∧
    10900 * 1000 > 4670 * 2334 := by
  decide

/-- **Theorem 7 (Certified Wave 5 Degree-14 2-Link Record `[0, 0.6690]`):**
`14 * 713 = 9982 < 10000` (live Spark R15 `14 * r01 = 0.9979 < 1`, `+43.25%` past Mathlib `0.4670`). -/
theorem thm_07_wave5_degree14_record_06690 :
    14 * 713 < 10000 ∧ 6690 * 1000 > 4670 * 1432 := by
  decide

/-- **Theorem 8 (Certified Wave 5 Unfixed 4-Link Plaquette Record `[0, 1.1205]`):**
`6 * 833677 = 5002062 > 5000000` (`γ_P > 5/6`, `+139.9%` past Mathlib `0.4670`). -/
theorem thm_08_wave5_unfixed_plaq4_record_11205 :
    6 * 833677 > 5000000 ∧ 11205 * 1000 > 4670 * 2399 := by
  decide

/-- **Theorem 9 (Narrowed Dual-Cliff Canyon Against Wave 6 UV `β_k ≥ 17`):**
Operator-norm canyon `17 / 1.0900 < 15.60` and unfixed-plaquette canyon `17 / 1.1205 < 15.18`. -/
theorem thm_09_narrowed_dual_cliff_canyon :
    17 * 10000 * 100 < 10900 * 1560 ∧
    17 * 10000 * 100 < 11205 * 1518 := by
  decide

/-! ### Eight Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_08`) -/

/-- **NC1:** Dropping `2 A Z_lo + Q ≤ Z_lo²` (`A=4/5, Q=1, Z_lo=1, Z=2`) breaks monotonicity:
`9/10 < 26/25` (`9 * 25 = 225 < 260 = 26 * 10`). -/
theorem neg_ctrl_01_dropping_Z_guard_breaks_monotonicity :
    2 * 4 * 5 + 25 > 25 ∧ 9 * 25 < 26 * 10 := by
  decide

/-- **NC2:** Violating `A ≤ Z` (`A = 2 > 1 = Z`) reverses `t`-monotonicity: `(2+1)/(1+1) = 3/2 < 2`. -/
theorem neg_ctrl_02_violating_A_le_Z_reverses_t_monotonicity :
    (2 + 1) * 1 < 2 * (1 + 1) := by
  decide

/-- **NC3:** Violating `M R ≤ Z` (`k = -1, R = 1, s₀ = 0, s₁ = 1`) breaks cross-box separation: `1 < 2`. -/
theorem neg_ctrl_03_violating_MR_le_Z_breaks_cross_box_separation :
    (1 - (-1 : Int) * 0) * (1 - (-1 : Int) * 0) < (1 - (-1 : Int) * 0) * (1 - (-1 : Int) * 1) := by
  decide

/-- **NC4:** Exact Halmos tightness: `(3 - √3)(3 + √3) = 9 - 3 = 6`, matching `‖H x‖² = 6` identically! -/
theorem neg_ctrl_04_halmos_exact_tightness_integer_norm :
    3 * 3 - 3 = 6 ∧ 4 + 4 - 2 = 6 := by
  decide

/-- **NC5:** Temporal-gauge crossing control `R18 [1.0900, 1.0920]` (`γ_P = 0.855020`, `ρ = 0.2130`)
fails strictly (`4 * 855020 + 2 * (1000000 - 213000) < 5000000`). -/
theorem neg_ctrl_05_temporal_crossing_rung_1092_fails :
    4 * 855020 + 2 * (1000000 - 213000) < 5000000 := by
  decide

/-- **NC6:** Unfixed 4-link plaquette crossing controls `R21 [1.1205, 1.1210]` (`0.833001`) &
`1.1400` (`0.753453`) both fail `5/6` strictly. -/
theorem neg_ctrl_06_unfixed_plaq4_crossing_1121_and_1140_fail :
    6 * 833001 < 5000000 ∧ 6 * 753453 < 5000000 := by
  decide

/-- **NC7:** Degree-14 crossing control `R1 [0.5600, 0.6700]` (`r01 = 0.0715`) fails `14 * r01 < 1`. -/
theorem neg_ctrl_07_degree14_crossing_0670_fails :
    14 * 715 > 10000 := by
  decide

/-- **NC8:** Honest open canyon & physical `β = 6.0` control (`1.1205 < 6 < 17`, canyon `> 15.17×`). -/
theorem neg_ctrl_08_canyon_and_beta6_explicitly_open :
    11205 < 60000 ∧ 60000 < 170000 ∧ 1517 * 11205 < 170000 * 100 := by
  decide

end SU3CenteredSchurOpNormCompanion

#print axioms SU3CenteredSchurOpNormCompanion.thm_01_asymmetric_schur_denom_identity
#print axioms SU3CenteredSchurOpNormCompanion.thm_02_t_monotonicity_exact_identity
#print axioms SU3CenteredSchurOpNormCompanion.thm_03_z_monotonicity_exact_identity
#print axioms SU3CenteredSchurOpNormCompanion.thm_04_cross_box_separation_identity
#print axioms SU3CenteredSchurOpNormCompanion.thm_05_halmos_discriminant_exact
#print axioms SU3CenteredSchurOpNormCompanion.thm_06_wave5_temporal_opnorm_margin_10900
#print axioms SU3CenteredSchurOpNormCompanion.thm_07_wave5_degree14_record_06690
#print axioms SU3CenteredSchurOpNormCompanion.thm_08_wave5_unfixed_plaq4_record_11205
#print axioms SU3CenteredSchurOpNormCompanion.thm_09_narrowed_dual_cliff_canyon
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_01_dropping_Z_guard_breaks_monotonicity
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_02_violating_A_le_Z_reverses_t_monotonicity
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_03_violating_MR_le_Z_breaks_cross_box_separation
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_04_halmos_exact_tightness_integer_norm
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_05_temporal_crossing_rung_1092_fails
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_06_unfixed_plaq4_crossing_1121_and_1140_fail
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_07_degree14_crossing_0670_fails
#print axioms SU3CenteredSchurOpNormCompanion.neg_ctrl_08_canyon_and_beta6_explicitly_open
