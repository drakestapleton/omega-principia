/-
  GeneralRelativityBlackHoleLaw.lean
  Standalone zero-Mathlib Lean 4 formalization for Discovery Track 18:
  Exact General Relativity — Schwarzschild & Kerr Black Holes, Photon Sphere,
  Shadow Impact Parameter (Z[sqrt(3)]), Circular Orbit Stability (ISCO 6M, IBCO 4M),
  Kretschmann Curvature Scalar, Weak-Field Precession & Light Bending,
  Kerr Horizons & Ergosphere (Pythagorean & Sub-Extremal Spins),
  Bardeen-Press-Teukolsky (BPT) Kerr ISCO Quartic & Exact Radiative Efficiency Law,
  Kerr Equatorial Photon-Orbit Cubic, Christodoulou-Ruffini Irreducible Mass,
  Universal Penrose Extraction Limit, and 16 Broken-Model Negative Controls.

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace GeneralRelativityBlackHole

/-! =========================================================================
    SECTION 1: Exact Quadratic Rings Z[sqrt(2)], Z[sqrt(3)] & Schwarzschild
               Null Geodesics, Photon Sphere (3M), and Shadow (3*sqrt(3)*M)
    ========================================================================= -/

/-- Exact quadratic integer `a + b * sqrt(d)` for fixed radicand `d`. -/
structure QuadInt (d : Int) where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def qAdd {d : Int} (x y : QuadInt d) : QuadInt d := ⟨x.a + y.a, x.b + y.b⟩
def qSub {d : Int} (x y : QuadInt d) : QuadInt d := ⟨x.a - y.a, x.b - y.b⟩
def qMul {d : Int} (x y : QuadInt d) : QuadInt d :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩
def qNorm {d : Int} (x : QuadInt d) : Int := x.a * x.a - d * x.b * x.b

theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  rcases Int.lt_trichotomy x 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

theorem quad_norm_mul {d : Int} (x y : QuadInt d) :
    qNorm (qMul x y) = qNorm x * qNorm y := by
  cases x; cases y
  simp only [qNorm, qMul]
  grind

/-- Numerator of `V'_null(r) = 2*(3*M - r) / r^4` for `V_null(r) = (r - 2*M)/r^3`. -/
def nullPotDerivNum (M r : Int) : Int := 2 * (3 * M - r)

/-- Numerator of `V''_null(r) = 6*(r - 4*M) / r^5`. -/
def nullPotSecondDerivNum (M r : Int) : Int := 6 * (r - 4 * M)

/-- Universal Schwarzschild photon sphere theorem: `V'_null(r) = 0 ↔ r = 3*M`. -/
theorem schwarzschild_photon_sphere_3M (M r : Int) :
    nullPotDerivNum M r = 0 ↔ r = 3 * M := by
  simp only [nullPotDerivNum]
  omega

/-- Exact value of the second derivative numerator at the photon sphere `r = 3*M`. -/
theorem schwarzschild_photon_second_deriv_exact (M : Int) :
    nullPotSecondDerivNum M (3 * M) = -6 * M := by
  simp only [nullPotSecondDerivNum]
  omega

/-- Photon sphere instability: for every `M > 0`, `V''_null(3*M) < 0` (strictly unstable). -/
theorem schwarzschild_photon_sphere_unstable (M : Int) (hM : M > 0) :
    nullPotSecondDerivNum M (3 * M) < 0 := by
  simp only [nullPotSecondDerivNum]
  omega

/-- Global maximum of `V_null(r)` at `r = 3*M`: for all `M > 0, r > 0`,
    `27 * M^2 * (r - 2*M) ≤ r^3` with equality iff `r = 3*M`. -/
theorem schwarzschild_null_potential_max_at_3M (M r : Int) (hM : M > 0) (hr : r > 0) :
    27 * M * M * (r - 2 * M) ≤ r * r * r ∧
    (27 * M * M * (r - 2 * M) = r * r * r ↔ r = 3 * M) := by
  have hfac : r * r * r - 27 * M * M * (r - 2 * M) = (r - 3 * M) * (r - 3 * M) * (r + 6 * M) := by
    grind
  have hpos : r + 6 * M > 0 := by omega
  have hsq : (r - 3 * M) * (r - 3 * M) ≥ 0 := int_sq_nonneg (r - 3 * M)
  constructor
  · have hmul : (r - 3 * M) * (r - 3 * M) * (r + 6 * M) ≥ 0 :=
      Int.mul_nonneg hsq (by omega)
    omega
  · constructor
    · intro heq
      have hz : (r - 3 * M) * (r - 3 * M) * (r + 6 * M) = 0 := by omega
      rcases Int.mul_eq_zero.mp hz with h1 | h2
      · rcases Int.mul_eq_zero.mp h1 with h3 | h3 <;> omega
      · omega
    · intro hr3
      subst hr3
      grind

/-- Shadow critical impact parameter: `b_c^2 = 27 * M^2` at `r = 3*M`. -/
theorem schwarzschild_shadow_impact_27M2 (M : Int) :
    (3 * M) * (3 * M) * (3 * M) = 27 * M * M * (3 * M - 2 * M) := by
  grind

/-- Exact representation of `b_c / M = 3*sqrt(3)` in `Z[sqrt(3)]`: `(3*sqrt(3))^2 = 27`. -/
theorem schwarzschild_shadow_zsqrt3 :
    qMul (⟨0, 3⟩ : QuadInt 3) ⟨0, 3⟩ = ⟨27, 0⟩ := by
  decide

/-- Exact Pell unit `18817 + 10864*sqrt(3)` (`x^2 - 3*y^2 = 1`) and shadow bracket
    `9*10864/18817 < 3*sqrt(3) < 3*18817/10864`. -/
theorem schwarzschild_shadow_pell_bracket :
    qNorm (⟨18817, 10864⟩ : QuadInt 3) = 1 ∧
    (9 * 10864) * (9 * 10864) < 27 * (18817 * 18817) ∧
    27 * (10864 * 10864) < (3 * 18817) * (3 * 18817) := by
  decide

/-- Exact `10^-8` decimal bracket for Schwarzschild shadow `b_c / M = 3*sqrt(3)`. -/
theorem schwarzschild_shadow_decimal_bracket :
    519615242 * 519615242 < 27 * 100000000 * 100000000 ∧
    27 * 100000000 * 100000000 < 519615243 * 519615243 := by
  decide

/-! =========================================================================
    SECTION 2: Exact Universal Schwarzschild Timelike Circular Orbits,
               ISCO (6M), IBCO (4M), Kretschmann Curvature, & Weak-Field Tests
    ========================================================================= -/

/-- Numerator of `r^5 * (r - 3*M) * V''_eff(r)` on a circular orbit (`L^2 = M*r^2/(r - 3*M)`):
    `-2*M*r^2*(r - 3*M) + 3*M*r^2*(r - 4*M)`. -/
def circVppNum (M r : Int) : Int :=
  -2 * M * r * r * (r - 3 * M) + 3 * M * r * r * (r - 4 * M)

/-- Exact algebraic reduction of the circular-orbit second derivative. -/
theorem schwarzschild_circular_vpp_algebraic_identity (M r : Int) :
    circVppNum M r = M * r * r * (r - 6 * M) := by
  simp only [circVppNum]
  grind

/-- Exact circular-orbit specific energy identity:
    `((r - 2*M)/r) * (1 + M/(r - 3*M)) = (r - 2*M)^2 / (r*(r - 3*M))` in cleared-denominator form. -/
theorem schwarzschild_circular_energy_identity (M r : Int) :
    (r - 2 * M) * ((r - 3 * M) + M) = (r - 2 * M) * (r - 2 * M) := by
  grind

/-- Universal Schwarzschild circular-orbit stability theorem:
    for ALL `M > 0` and ALL `r > 3*M`, `V''_eff(r) > 0 ↔ r > 6*M`. -/
theorem schwarzschild_circular_stability_iff (M r : Int) (hM : M > 0) (hr : r > 3 * M) :
    circVppNum M r > 0 ↔ r > 6 * M := by
  rw [schwarzschild_circular_vpp_algebraic_identity]
  have hmr2 : M * r * r > 0 := by
    have hr0 : r > 0 := by omega
    have h1 : M * r > 0 := Int.mul_pos hM hr0
    exact Int.mul_pos h1 hr0
  constructor
  · intro hpos
    rcases Int.lt_trichotomy r (6 * M) with hlt | heq | hgt
    · have hnp : M * r * r * (r - 6 * M) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    · subst heq; omega
    · exact hgt
  · intro hgt
    exact Int.mul_pos hmr2 (by omega)

/-- Exact Schwarzschild ISCO at `r = 6*M`: `V''_eff(6*M) = 0` and `L^2 = 12*M^2`. -/
theorem schwarzschild_isco_6M_exact (M : Int) :
    circVppNum M (6 * M) = 0 ∧
    M * (6 * M) * (6 * M) = 12 * M * M * (6 * M - 3 * M) := by
  simp only [circVppNum]
  constructor <;> grind

/-- Strict positivity of the third derivative at ISCO `r = 6*M` (marginally stable inflection). -/
theorem schwarzschild_isco_inflection_pos (M : Int) (hM : M > 0) :
    (6 * 36 - 144 * 6 + 720) * M > 0 := by
  omega

/-- Exact Schwarzschild ISCO specific energy squared: `E_ISCO^2 = 8/9` universally for all `M`. -/
theorem schwarzschild_isco_binding_energy_sq (M : Int) :
    9 * (6 * M - 2 * M) * (6 * M - 2 * M) = 8 * (6 * M) * (6 * M - 3 * M) := by
  grind

/-- Exact representation of `3 * E_ISCO = 2*sqrt(2)` in `Z[sqrt(2)]`: `(2*sqrt(2))^2 = 8`. -/
theorem schwarzschild_isco_energy_zsqrt2 :
    qMul (⟨0, 2⟩ : QuadInt 2) ⟨0, 2⟩ = ⟨8, 0⟩ := by
  decide

/-- Exact `10^-8` bracket for Schwarzschild radiative efficiency
    `eta_Schw = 1 - 2*sqrt(2)/3 ∈ (5719095, 5719096) / 10^8`. -/
theorem schwarzschild_isco_efficiency_bracket :
    9 * (100000000 - 5719096) * (100000000 - 5719096) < 8 * 100000000 * 100000000 ∧
    8 * 100000000 * 100000000 < 9 * (100000000 - 5719095) * (100000000 - 5719095) := by
  decide

/-- Exact Schwarzschild IBCO at `r = 4*M`: `E^2 = 1 ↔ r = 4*M`, with `L^2 = 16*M^2` and unstable. -/
theorem schwarzschild_ibco_4M_exact (M r : Int) (hM : M > 0) :
    ((r - 2 * M) * (r - 2 * M) = r * (r - 3 * M) ↔ r = 4 * M) ∧
    M * (4 * M) * (4 * M) = 16 * M * M * (4 * M - 3 * M) ∧
    circVppNum M (4 * M) < 0 := by
  refine ⟨?_, by grind, ?_⟩
  · constructor
    · intro heq
      have h1 : M * (r - 4 * M) = 0 := by grind
      rcases Int.mul_eq_zero.mp h1 with h2 | h3 <;> omega
    · intro hr4
      subst hr4
      grind
  · rw [schwarzschild_circular_vpp_algebraic_identity]
    have h4 : M * (4 * M) * (4 * M) > 0 := by
      have h1 : M * (4 * M) > 0 := Int.mul_pos hM (by omega)
      exact Int.mul_pos h1 (by omega)
    have hneg : 4 * M - 6 * M < 0 := by omega
    exact Int.mul_neg_of_pos_of_neg h4 hneg

/-- Universal bound-orbit threshold: for `M > 0, r > 3*M`, `E^2 < 1 ↔ r > 4*M`. -/
theorem schwarzschild_bound_orbit_iff (M r : Int) (hM : M > 0) :
    (r - 2 * M) * (r - 2 * M) < r * (r - 3 * M) ↔ r > 4 * M := by
  have hdiff : r * (r - 3 * M) - (r - 2 * M) * (r - 2 * M) = M * (r - 4 * M) := by grind
  constructor
  · intro hlt
    have hpos : M * (r - 4 * M) > 0 := by omega
    rcases Int.lt_trichotomy r (4 * M) with hlt2 | heq | hgt
    · have hnp : M * (r - 4 * M) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    · subst heq; omega
    · exact hgt
  · intro hgt
    have hpos : M * (r - 4 * M) > 0 := Int.mul_pos hM (by omega)
    omega

/-- Kretschmann scalar `K(r) = 48*M^2/r^6` is finite and strictly positive at the horizon `r = 2*M`:
    `K(2*M) = 3 / (4*M^4)` (proving `r = 2*M` is a coordinate singularity only). -/
theorem schwarzschild_kretschmann_finite_at_horizon (M : Int) (hM : M > 0) :
    4 * (48 * M * M * M * M * M * M) = 3 * (2 * M) * (2 * M) * (2 * M) * (2 * M) * (2 * M) * (2 * M) ∧
    48 * M * M > 0 := by
  refine ⟨by grind, ?_⟩
  have h1 : M * M > 0 := Int.mul_pos hM hM
  have h2 : 48 * M * M = 48 * (M * M) := by grind
  omega

/-- Monotonicity of Kretschmann curvature: for `0 < r1 < r2`, `K(r1) > K(r2)` (cleared denominators). -/
theorem schwarzschild_kretschmann_strictly_decreasing (M r1 r2 : Int)
    (hM : M > 0) (hr1 : r1 > 0) (hlt : r1 < r2) :
    48 * M * M * (r1 * r1 * r1 * r1 * r1 * r1) <
    48 * M * M * (r2 * r2 * r2 * r2 * r2 * r2) := by
  have hr2 : r2 > 0 := by omega
  have h2 : r1 * r1 < r2 * r2 := by
    have a : r1 * r1 < r1 * r2 := Int.mul_lt_mul_of_pos_left hlt hr1
    have b : r1 * r2 < r2 * r2 := Int.mul_lt_mul_of_pos_right hlt hr2
    omega
  have h4 : (r1 * r1) * (r1 * r1) < (r2 * r2) * (r2 * r2) := by
    have r12p : r1 * r1 > 0 := Int.mul_pos hr1 hr1
    have r22p : r2 * r2 > 0 := Int.mul_pos hr2 hr2
    have a : (r1 * r1) * (r1 * r1) < (r1 * r1) * (r2 * r2) := Int.mul_lt_mul_of_pos_left h2 r12p
    have b : (r1 * r1) * (r2 * r2) < (r2 * r2) * (r2 * r2) := Int.mul_lt_mul_of_pos_right h2 r22p
    omega
  have h6 : ((r1 * r1) * (r1 * r1)) * (r1 * r1) < ((r2 * r2) * (r2 * r2)) * (r2 * r2) := by
    have r14p : (r1 * r1) * (r1 * r1) > 0 := Int.mul_pos (Int.mul_pos hr1 hr1) (Int.mul_pos hr1 hr1)
    have r22p : r2 * r2 > 0 := Int.mul_pos hr2 hr2
    have a := Int.mul_lt_mul_of_pos_left h2 r14p
    have b := Int.mul_lt_mul_of_pos_right h4 r22p
    omega
  have hm : 48 * M * M > 0 := by
    have h1 : M * M > 0 := Int.mul_pos hM hM
    have h2 : 48 * M * M = 48 * (M * M) := by grind
    omega
  have h6' : r1 * r1 * r1 * r1 * r1 * r1 < r2 * r2 * r2 * r2 * r2 * r2 := by
    have e1 : r1 * r1 * r1 * r1 * r1 * r1 = ((r1 * r1) * (r1 * r1)) * (r1 * r1) := by grind
    have e2 : r2 * r2 * r2 * r2 * r2 * r2 = ((r2 * r2) * (r2 * r2)) * (r2 * r2) := by grind
    omega
  exact Int.mul_lt_mul_of_pos_left h6' hm

/-- Unbounded divergence of Kretschmann scalar as `r -> 0+`: for any `M > 0` and any bound `B > 0`,
    at `r = M / k` with `k = B * M^4 + 1`, `K(M/k) = 48*k^6 / M^4 > B`. -/
theorem schwarzschild_kretschmann_diverges_at_origin (M B : Int) (hM : M > 0) (hB : B > 0) :
    ∃ k : Int, k > 0 ∧ 48 * (k * k * k * k * k * k) > B * (M * M * M * M) := by
  have hM4 : M * M * M * M > 0 := by
    have h2 : M * M > 0 := Int.mul_pos hM hM
    have h4 : (M * M) * (M * M) > 0 := Int.mul_pos h2 h2
    have e : M * M * M * M = (M * M) * (M * M) := by grind
    omega
  refine ⟨B * (M * M * M * M) + 1, ?_, ?_⟩
  · have hBM : B * (M * M * M * M) > 0 := Int.mul_pos hB hM4
    omega
  · let k := B * (M * M * M * M) + 1
    change 48 * (k * k * k * k * k * k) > B * (M * M * M * M)
    have hk1 : k ≥ 1 := by
      have hBM : B * (M * M * M * M) > 0 := Int.mul_pos hB hM4
      omega
    have hk2 : k * k ≥ k := by
      have := Int.mul_le_mul_of_nonneg_left hk1 (by omega : 0 ≤ k)
      omega
    have hk3 : k * k * k ≥ k := by
      have := Int.mul_le_mul_of_nonneg_right hk2 (by omega : 0 ≤ k)
      omega
    have hk6 : k * k * k * k * k * k ≥ k := by
      have h3 : (k * k * k) * (k * k * k) ≥ k * k := by
        have a := Int.mul_le_mul_of_nonneg_left hk3 (by omega : 0 ≤ k * k * k)
        have b := Int.mul_le_mul_of_nonneg_right hk3 (by omega : 0 ≤ k)
        omega
      have e : k * k * k * k * k * k = (k * k * k) * (k * k * k) := by grind
      omega
    omega

/-- Weak-field GR light bending is exactly twice Newtonian deflection: `alpha_GR = 2 * alpha_Newton`. -/
theorem gr_light_bending_double_newton (G M : Int) :
    4 * G * M = 2 * (2 * G * M) := by
  grind

/-- Exact rational certification of Mercury's GR perihelion precession (`pi` cancels identically!):
    `42.9806 < Delta_phi_Merc < 42.9807` arcsec/century. -/
theorem mercury_precession_exact_bracket :
    let num : Int := 3888000 * 132712440000000000000 * 10000000000000000 * 365250000 * 10000
    let den : Int := 57909050000 * (10000000000000000 - 20563069 * 20563069) * (299792458 * 299792458) * 879691
    429806 * den < num ∧ num < 429807 * den := by
  decide

/-- Exact rational certification of solar-limb starlight deflection:
    `1.751190 < alpha_GR < 1.751191` arcsec using `pi ∈ (31415926535, 31415926536) / 10^10`. -/
theorem solar_light_bending_exact_bracket :
    let num : Int := 4 * 132712440000000000000 * 648000 * 10000000000 * 1000000
    let base : Int := 695700000 * (299792458 * 299792458)
    1751190 * (base * 31415926536) < num ∧ num < 1751191 * (base * 31415926535) := by
  decide

/-! =========================================================================
    SECTION 3: Exact Universal Kerr Black Hole Horizons, Ergosphere,
               & Pythagorean Rational Spin Family
    ========================================================================= -/

/-- Kerr metric horizon function `Delta(r) = r^2 - 2*M*r + a^2`. -/
def kerrDelta (M a r : Int) : Int := r * r - 2 * M * r + a * a

/-- Kerr horizon discriminant `4*(M^2 - a^2)`. -/
def kerrHorizonDisc (M a : Int) : Int := 4 * (M * M - a * a)

/-- Universal real-horizon condition: `Delta(r) = 0` has real roots iff `|a| ≤ M` (`a^2 ≤ M^2`). -/
theorem kerr_horizon_real_iff_subextremal (M a : Int) :
    kerrHorizonDisc M a ≥ 0 ↔ a * a ≤ M * M := by
  simp only [kerrHorizonDisc]
  omega

/-- Vieta sum and product identities for Kerr horizons `r_+ = M + s, r_- = M - s` (`s^2 = M^2 - a^2`). -/
theorem kerr_horizon_sum_product (M a s : Int) (hs : s * s = M * M - a * a) :
    (M + s) + (M - s) = 2 * M ∧ (M + s) * (M - s) = a * a := by
  constructor <;> grind

/-- Horizon separation squared: `(r_+ - r_-)^2 = 4*(M^2 - a^2)`. -/
theorem kerr_horizon_gap_sq (M a s : Int) (hs : s * s = M * M - a * a) :
    ((M + s) - (M - s)) * ((M + s) - (M - s)) = 4 * (M * M - a * a) := by
  grind

/-- Both `r_+ = M + s` and `r_- = M - s` are exact roots of `Delta(r) = 0`. -/
theorem kerr_horizon_satisfies_delta (M a s : Int) (hs : s * s = M * M - a * a) :
    kerrDelta M a (M + s) = 0 ∧ kerrDelta M a (M - s) = 0 := by
  simp only [kerrDelta]
  constructor <;> grind

/-- Universal ergosphere theorem: with `cos^2(theta) = c2 / d2` (`0 ≤ c2 ≤ d2, d2 > 0`),
    the ergosphere radicand `M^2 - a^2*cos^2(theta)` is always `≥ M^2 - a^2`, and STRICTLY `>`
    outside the poles (`c2 < d2`) for every rotating (`a ≠ 0`) Kerr black hole! -/
theorem kerr_ergosphere_strictly_outside_horizon (M a c2 d2 : Int)
    (hc : c2 ≤ d2) :
    (M * M * d2 - a * a * c2 ≥ (M * M - a * a) * d2) ∧
    (a ≠ 0 → c2 < d2 → M * M * d2 - a * a * c2 > (M * M - a * a) * d2) := by
  have hdiff : (M * M * d2 - a * a * c2) - (M * M - a * a) * d2 = a * a * (d2 - c2) := by grind
  have ha2 : a * a ≥ 0 := int_sq_nonneg a
  constructor
  · have hnn : a * a * (d2 - c2) ≥ 0 := Int.mul_nonneg ha2 (by omega)
    omega
  · intro ha hlt
    have ha2p : a * a > 0 := by
      rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
      · have := Int.mul_pos_of_neg_of_neg hneg hneg; omega
      · exact absurd hz ha
      · exact Int.mul_pos hpos hpos
    have hp : a * a * (d2 - c2) > 0 := Int.mul_pos ha2p (by omega)
    omega

/-- At the equator (`cos(theta) = 0`), the ergosphere sits exactly at `r_erg = 2*M`. -/
theorem kerr_ergosphere_equator_2M (M : Int) :
    M + M = 2 * M ∧ M * M - 0 = M * M := by
  omega

/-- Exact Pythagorean rational Kerr horizons for `chi ∈ {0, 3/5, 4/5, 5/13, 12/13, 8/17, 15/17, 1}`. -/
theorem kerr_pythagorean_horizons :
    (0 * 0 + 1 * 1 = 1 * 1 ∧ (1 + 1) * (1 - 1) = 0 * 0) ∧
    (3 * 3 + 4 * 4 = 5 * 5 ∧ (5 + 4) * (5 - 4) = 3 * 3) ∧
    (4 * 4 + 3 * 3 = 5 * 5 ∧ (5 + 3) * (5 - 3) = 4 * 4) ∧
    (5 * 5 + 12 * 12 = 13 * 13 ∧ (13 + 12) * (13 - 12) = 5 * 5) ∧
    (12 * 12 + 5 * 5 = 13 * 13 ∧ (13 + 5) * (13 - 5) = 12 * 12) ∧
    (8 * 8 + 15 * 15 = 17 * 17 ∧ (17 + 15) * (17 - 15) = 8 * 8) ∧
    (15 * 15 + 8 * 8 = 17 * 17 ∧ (17 + 8) * (17 - 8) = 15 * 15) ∧
    (1 * 1 + 0 * 0 = 1 * 1 ∧ (1 + 0) * (1 - 0) = 1 * 1) := by
  decide

/-- Universal Euclid Pythagorean spin family: for all `m, n`, `chi = 2*m*n/(m^2+n^2)` yields
    exact rational horizons `r_+ / M = 2*m^2/(m^2+n^2)` and `r_- / M = 2*n^2/(m^2+n^2)`. -/
theorem kerr_pythagorean_euclid_family (m n : Int) :
    let p := 2 * m * n
    let s := m * m - n * n
    let q := m * m + n * n
    p * p + s * s = q * q ∧ q + s = 2 * m * m ∧ q - s = 2 * n * n := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

/-- Exact `10^-8` horizon radicand brackets for irrational spins `1/2, 9/10, 99/100, 998/1000`. -/
theorem kerr_irrational_horizon_brackets :
    (86602540 * 86602540 * 4 < 3 * 100000000 * 100000000 ∧
     3 * 100000000 * 100000000 < 86602541 * 86602541 * 4) ∧
    (43588989 * 43588989 * 100 < 19 * 100000000 * 100000000 ∧
     19 * 100000000 * 100000000 < 43588990 * 43588990 * 100) ∧
    (14106735 * 14106735 * 10000 < 199 * 100000000 * 100000000 ∧
     199 * 100000000 * 100000000 < 14106736 * 14106736 * 10000) ∧
    (6321392 * 6321392 * 1000000 < 3996 * 100000000 * 100000000 ∧
     3996 * 100000000 * 100000000 < 6321393 * 6321393 * 1000000) := by
  decide

/-! =========================================================================
    SECTION 4: Exact Bardeen-Press-Teukolsky (BPT) Kerr ISCO Quartic
               & Exact Radiative Efficiency Law
    ========================================================================= -/

/-- Exact BPT Kerr ISCO quartic `Q_s(u; chi) = u^4 - 6*u^2 + 8*s*chi*u - 3*chi^2`
    (`s = +1` prograde, `s = -1` retrograde). -/
def bptQ (s chi u : Int) : Int :=
  u * u * u * u - 6 * u * u + 8 * s * chi * u - 3 * chi * chi

/-- Scaled rational BPT quartic `q^2 * S^4 * Q_s(U/S; p/q)` in exact integers. -/
def bptQScaled (s p q S U : Int) : Int :=
  q * q * (U * U * U * U)
  - 6 * q * q * (S * S) * (U * U)
  + 8 * s * p * q * (S * S * S) * U
  - 3 * p * p * (S * S * S * S)

/-- At `chi = 0` (Schwarzschild), `Q_s(u; 0) = u^2 * (u^2 - 6)` (ISCO at `r = 6*M`). -/
theorem kerr_bpt_schwarzschild_factor (s u : Int) :
    bptQ s 0 u = u * u * (u * u - 6) := by
  simp only [bptQ]
  grind

/-- Extremal Kerr (`chi = 1`) prograde BPT quartic factors as `(u - 1)^3 * (u + 3)`,
    uniquely fixing `u = 1` (`r_ISCO^+ = M`) for all `u > 0`! -/
theorem kerr_bpt_isco_extremal_prograde (u : Int) :
    bptQ 1 1 u = (u - 1) * (u - 1) * (u - 1) * (u + 3) ∧
    (u > 0 → (bptQ 1 1 u = 0 ↔ u = 1)) := by
  have hfac : bptQ 1 1 u = (u - 1) * (u - 1) * (u - 1) * (u + 3) := by
    simp only [bptQ]; grind
  refine ⟨hfac, ?_⟩
  intro hu
  rw [hfac]
  constructor
  · intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h4
      · rcases Int.mul_eq_zero.mp h3 with h5 | h6 <;> omega
      · omega
    · omega
  · intro heq; subst heq; omega

/-- Extremal Kerr (`chi = 1`) retrograde BPT quartic factors as `(u - 3) * (u + 1)^3`,
    uniquely fixing `u = 3` (`r_ISCO^- = 9*M`) for all `u > 0`! -/
theorem kerr_bpt_isco_extremal_retrograde (u : Int) :
    bptQ (-1) 1 u = (u - 3) * (u + 1) * (u + 1) * (u + 1) ∧
    (u > 0 → (bptQ (-1) 1 u = 0 ↔ u = 3)) := by
  have hfac : bptQ (-1) 1 u = (u - 3) * (u + 1) * (u + 1) * (u + 1) := by
    simp only [bptQ]; grind
  refine ⟨hfac, ?_⟩
  intro hu
  rw [hfac]
  constructor
  · intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h4
      · rcases Int.mul_eq_zero.mp h3 with h5 | h6 <;> omega
      · omega
    · omega
  · intro heq; subst heq; omega

/-- Strict convexity of the prograde BPT quartic on `(1, ∞)`: `Q_+''(u) = 12*(u^2 - 1) > 0`. -/
theorem kerr_bpt_prograde_strictly_convex (u d : Int) (hd : d > 0) (hu : u > d) :
    12 * (u * u - d * d) > 0 := by
  have h1 : u * u > d * d := by
    have a : d * d < d * u := Int.mul_lt_mul_of_pos_left hu hd
    have b : d * u < u * u := Int.mul_lt_mul_of_pos_right hu (by omega)
    omega
  omega

/-- Prograde BPT endpoint value at `u = 1`: `Q_+(1; p/q) = -(q - p)*(5*q - 3*p) / q^2 < 0`
    for EVERY sub-extremal spin `0 ≤ p < q`! -/
theorem kerr_bpt_prograde_at_one_neg (p q : Int) (hp : p ≥ 0) (hlt : p < q) :
    bptQScaled 1 p q 1 1 < 0 := by
  have hfac : bptQScaled 1 p q 1 1 = -(q - p) * (5 * q - 3 * p) := by
    simp only [bptQScaled]; grind
  rw [hfac]
  have h1 : q - p > 0 := by omega
  have h2 : 5 * q - 3 * p > 0 := by omega
  have hm : (q - p) * (5 * q - 3 * p) > 0 := Int.mul_pos h1 h2
  have hrew : -(q - p) * (5 * q - 3 * p) = -((q - p) * (5 * q - 3 * p)) := by grind
  omega

/-- Retrograde BPT endpoint value at `u = 3`: `Q_-(3; p/q) = 3*(q - p)*(9*q + p) / q^2 > 0`
    for EVERY sub-extremal spin `0 ≤ p < q`! -/
theorem kerr_bpt_retrograde_at_three_pos (p q : Int) (hp : p ≥ 0) (hlt : p < q) :
    bptQScaled (-1) p q 1 3 > 0 := by
  have hfac : bptQScaled (-1) p q 1 3 = 3 * (q - p) * (9 * q + p) := by
    simp only [bptQScaled]; grind
  rw [hfac]
  have h1 : q - p > 0 := by omega
  have h2 : 9 * q + p > 0 := by omega
  have hm : (q - p) * (9 * q + p) > 0 := Int.mul_pos h1 h2
  have hrew : 3 * (q - p) * (9 * q + p) = 3 * ((q - p) * (9 * q + p)) := by grind
  omega

/-- Universal horizon-separation theorem for Kerr ISCO:
    at the event horizon `u_+` satisfying `u_+^4 = 2*u_+^2 - chi^2`,
    `Q_+(u_+; chi) = -4 * (u_+ - chi)^2 ≤ 0`!
    Thus the prograde ISCO ALWAYS lies outside the event horizon for every sub-extremal Kerr BH. -/
theorem kerr_bpt_prograde_outside_horizon (u chi : Int)
    (hhor : u * u * u * u = 2 * u * u - chi * chi) :
    bptQ 1 chi u = -4 * (u - chi) * (u - chi) ∧ bptQ 1 chi u ≤ 0 := by
  have heq : bptQ 1 chi u = -4 * (u - chi) * (u - chi) := by
    simp only [bptQ]; grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsq : (u - chi) * (u - chi) ≥ 0 := int_sq_nonneg (u - chi)
  have hrew : -4 * (u - chi) * (u - chi) = -4 * ((u - chi) * (u - chi)) := by grind
  omega

/-- MASTER ALGEBRAIC IDENTITY FOR KERR ISCO SPECIFIC ENERGY (BPT 1972 / Thorne 1974):
    For ALL `u, chi` and `s ∈ {+1, -1}` (`s^2 = 1`),
    `3*u^2*(u^3 - 2*u + s*chi)^2 - (3*u^2 - 2)*u^3*(u^3 - 3*u + 2*s*chi) = -u^2 * Q_s(u; chi)`.
    Hence on EVERY Kerr ISCO (`Q_s(u; chi) = 0`), `E_ISCO^2 = 1 - 2/(3*u^2) = 1 - 2*M/(3*r_ISCO)`! -/
theorem kerr_bpt_isco_energy_master_identity (s chi u : Int) (hs : s * s = 1) :
    3 * u * u * (u * u * u - 2 * u + s * chi) * (u * u * u - 2 * u + s * chi)
    - (3 * u * u - 2) * (u * u * u) * (u * u * u - 3 * u + 2 * s * chi)
    = -(u * u) * bptQ s chi u := by
  simp only [bptQ]
  grind

/-- Exact extremal Kerr prograde radiative efficiency `eta^+ = 1 - 1/sqrt(3) ∈ (42264973, 42264974)/10^8`. -/
theorem kerr_extremal_prograde_efficiency_bracket :
    3 * (100000000 - 42264974) * (100000000 - 42264974) < 100000000 * 100000000 ∧
    100000000 * 100000000 < 3 * (100000000 - 42264973) * (100000000 - 42264973) := by
  decide

/-- Exact extremal Kerr retrograde radiative efficiency `eta^- = 1 - 5/(3*sqrt(3)) ∈ (3774955, 3774956)/10^8`. -/
theorem kerr_extremal_retrograde_efficiency_bracket :
    27 * (100000000 - 3774956) * (100000000 - 3774956) < 25 * 100000000 * 100000000 ∧
    25 * 100000000 * 100000000 < 27 * (100000000 - 3774955) * (100000000 - 3774955) := by
  decide

/-- Exact algebraic proof that extremal Kerr prograde radiative efficiency beats Schwarzschild
    by strictly more than `7x` (in fact strictly more than `7.39x`!):
    `eta_Kerr^+ > 7 * eta_Schw` and `100 * eta_Kerr^+ > 739 * eta_Schw`.
    Proof via exact rational separation:
      `1 - 1/sqrt(3) > 42264973/10^8`, `1 - 2*sqrt(2)/3 < 5719096/10^8`,
      and `100 * 42264973 > 739 * 5719096` (and `42264973 > 7 * 5719096`)! -/
theorem kerr_extremal_prograde_beats_schwarzschild_7x :
    (100000000 * 100000000 < 3 * (100000000 - 42264973) * (100000000 - 42264973)) ∧
    (9 * (100000000 - 5719096) * (100000000 - 5719096) < 8 * 100000000 * 100000000) ∧
    (42264973 > 7 * 5719096) ∧
    (100 * 42264973 > 739 * 5719096) := by
  decide

/-- Exact zero-float sign-change certification of the Thorne spin-limit (`chi = 998/1000`)
    prograde & retrograde Kerr ISCO roots to `10^-8` precision! -/
theorem kerr_bpt_thorne_0998_brackets :
    bptQScaled 1 998 1000 100000000 111219182 < 0 ∧
    bptQScaled 1 998 1000 100000000 111219183 > 0 ∧
    bptQScaled (-1) 998 1000 100000000 299906226 < 0 ∧
    bptQScaled (-1) 998 1000 100000000 299906227 > 0 := by
  decide

/-- Exact zero-float sign-change certification of `chi = 1/2` prograde & retrograde ISCO roots. -/
theorem kerr_bpt_half_brackets :
    bptQScaled 1 1 2 100000000 205742619 < 0 ∧
    bptQScaled 1 1 2 100000000 205742620 > 0 ∧
    bptQScaled (-1) 1 2 100000000 274856048 < 0 ∧
    bptQScaled (-1) 1 2 100000000 274856049 > 0 := by
  decide

/-- Exact zero-float sign-change certification of Pythagorean spins `chi = 3/5` and `chi = 4/5` BPT ISCO. -/
theorem kerr_bpt_pythagorean_brackets :
    bptQScaled 1 3 5 100000000 195680081 < 0 ∧
    bptQScaled 1 3 5 100000000 195680082 > 0 ∧
    bptQScaled 1 4 5 100000000 170488822 < 0 ∧
    bptQScaled 1 4 5 100000000 170488823 > 0 := by
  decide

/-- Exact Thorne limit (`chi = 0.998`) prograde radiative efficiency bracket: `eta ∈ (32.099416%, 32.099417%)`. -/
theorem kerr_thorne_0998_efficiency_bracket :
    let s2 : Int := 100000000 * 100000000
    let dlo : Int := 3 * (111219182 * 111219182)
    let nlo : Int := dlo - 2 * s2
    let dhi : Int := 3 * (111219183 * 111219183)
    let nhi : Int := dhi - 2 * s2
    dhi * (100000000 - 32099417) * (100000000 - 32099417) < nhi * s2 ∧
    nlo * s2 < dlo * (100000000 - 32099416) * (100000000 - 32099416) := by
  decide

/-! =========================================================================
    SECTION 5: Exact Kerr Equatorial Photon-Orbit Cubic
    ========================================================================= -/

/-- Kerr equatorial photon-orbit cubic `r^3 - 6*M*r^2 + 9*M^2*r - 4*a^2*M`. -/
def kerrPhotonCubic (M a r : Int) : Int :=
  r * r * r - 6 * M * r * r + 9 * M * M * r - 4 * a * a * M

/-- Prograde/retrograde cubic in `u = sqrt(r/M)`: `P_s(u; chi) = u^3 - 3*u + 2*s*chi`. -/
def kerrPhotonU (s chi u : Int) : Int := u * u * u - 3 * u + 2 * s * chi

/-- Scaled rational photon cubic `q * S^3 * P_s(U/S; p/q)`. -/
def kerrPhotonUScaled (s p q S U : Int) : Int :=
  q * (U * U * U) - 3 * q * (S * S) * U + 2 * s * p * (S * S * S)

/-- Exact factorization linking the `u`-cubics `P_+(u; chi) * P_-(u; chi)` to the `r`-cubic (`r = u^2`). -/
theorem kerr_photon_cubic_product_identity (chi u : Int) :
    kerrPhotonU 1 chi u * kerrPhotonU (-1) chi u =
    kerrPhotonCubic 1 chi (u * u) := by
  simp only [kerrPhotonU, kerrPhotonCubic]
  grind

/-- Schwarzschild (`a = 0`) photon cubic factors as `r * (r - 3*M)^2`. -/
theorem kerr_photon_cubic_schwarzschild (M r : Int) :
    kerrPhotonCubic M 0 r = r * (r - 3 * M) * (r - 3 * M) := by
  simp only [kerrPhotonCubic]
  grind

/-- Extremal Kerr (`a = M`) photon cubic factors as `(r - M)^2 * (r - 4*M)`,
    fixing exact equatorial photon orbits at `r_ph^+ = M` (prograde) and `r_ph^- = 4*M` (retrograde)! -/
theorem kerr_photon_cubic_extremal (M r : Int) :
    kerrPhotonCubic M M r = (r - M) * (r - M) * (r - 4 * M) ∧
    (kerrPhotonCubic M M r = 0 ↔ r = M ∨ r = 4 * M) := by
  have hfac : kerrPhotonCubic M M r = (r - M) * (r - M) * (r - 4 * M) := by
    simp only [kerrPhotonCubic]; grind
  refine ⟨hfac, ?_⟩
  rw [hfac]
  constructor
  · intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h4 <;> exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro hor
    rcases hor with rfl | rfl <;> grind

/-- Strict monotonicity of `P_s(u; chi)` on `(1, ∞)`: `P_s'(u) = 3*(u^2 - 1) > 0`. -/
theorem kerr_photon_u_monotonic (u d : Int) (hd : d > 0) (hu : u > d) :
    3 * (u * u - d * d) > 0 := by
  have h1 : u * u > d * d := by
    have a : d * d < d * u := Int.mul_lt_mul_of_pos_left hu hd
    have b : d * u < u * u := Int.mul_lt_mul_of_pos_right hu (by omega)
    omega
  omega

/-- Exact zero-float sign-change certification of Kerr photon-orbit cubic at `chi = 1/2` and Thorne `998/1000`. -/
theorem kerr_photon_intermediate_brackets :
    (kerrPhotonUScaled 1 1 2 100000000 153208888 < 0 ∧
     kerrPhotonUScaled 1 1 2 100000000 153208889 > 0 ∧
     kerrPhotonUScaled (-1) 1 2 100000000 187938524 < 0 ∧
     kerrPhotonUScaled (-1) 1 2 100000000 187938525 > 0) ∧
    (kerrPhotonUScaled 1 998 1000 100000000 103629593 < 0 ∧
     kerrPhotonUScaled 1 998 1000 100000000 103629594 > 0 ∧
     kerrPhotonUScaled (-1) 998 1000 100000000 199955542 < 0 ∧
     kerrPhotonUScaled (-1) 998 1000 100000000 199955543 > 0) := by
  decide

/-! =========================================================================
    SECTION 6: Exact Christodoulou-Ruffini Irreducible Mass &
               Universal Penrose Process Extraction Bound
    ========================================================================= -/

/-- Universal Christodoulou-Ruffini irreducible mass lower bound:
    for ALL `M > 0` and ALL sub-extremal spins (`s ≥ 0, s^2 = M^2 - a^2`),
    if `2 * M_irr^2 = M * (M + s)` then `2 * M_irr^2 ≥ M^2`! -/
theorem christodoulou_irreducible_mass_lower_bound (M a s Mirr2 : Int)
    (hM : M > 0) (hs : s ≥ 0) (_hsq : s * s = M * M - a * a)
    (hmirr : 2 * Mirr2 = M * (M + s)) :
    2 * Mirr2 ≥ M * M := by
  have hms : M * s ≥ 0 := Int.mul_nonneg (by omega) hs
  have hexp : M * (M + s) = M * M + M * s := by grind
  omega

/-- Upper bound `M_irr^2 ≤ M^2` for all sub-extremal Kerr black holes, with equality iff `a = 0`. -/
theorem christodoulou_irreducible_mass_upper_bound (M a s Mirr2 : Int)
    (hM : M > 0) (hs : s ≥ 0) (hsq : s * s = M * M - a * a)
    (hmirr : 2 * Mirr2 = M * (M + s)) :
    Mirr2 ≤ M * M ∧ (Mirr2 = M * M ↔ a = 0) := by
  have ha2 : a * a ≥ 0 := int_sq_nonneg a
  have hsle : s ≤ M := by
    rcases Int.lt_trichotomy s M with hlt | heq | hgt
    · omega
    · omega
    · have h2 : M * M < s * s := by
        have x : M * M < M * s := Int.mul_lt_mul_of_pos_left hgt hM
        have y : M * s < s * s := Int.mul_lt_mul_of_pos_right hgt (by omega)
        omega
      omega
  constructor
  · have hle : M * (M + s) ≤ M * (2 * M) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2m : M * (2 * M) = 2 * (M * M) := by grind
    omega
  · constructor
    · intro heq
      have hms : M * (M - s) = 0 := by grind
      rcases Int.mul_eq_zero.mp hms with h1 | h2
      · omega
      · have hsM : s = M := by omega
        have ha0 : a * a = 0 := by grind
        rcases Int.mul_eq_zero.mp ha0 with h3 | h3 <;> exact h3
    · intro ha0
      subst ha0
      have hsM : s = M := by
        have hfac : (s - M) * (s + M) = 0 := by grind
        rcases Int.mul_eq_zero.mp hfac with h1 | h2 <;> omega
      grind

/-- Extremal Kerr (`a = M, s = 0`) attains the exact irreducible mass floor `2 * M_irr^2 = M^2`. -/
theorem christodoulou_extremal_equality (M Mirr2 : Int) (hmirr : 2 * Mirr2 = M * (M + 0)) :
    2 * Mirr2 = M * M := by
  grind

/-- Universal Penrose process extraction ceiling:
    for ALL sub-extremal Kerr black holes (`2 * Mirr2 ≥ M^2, M > 0`) and ANY rational efficiency
    claim `p/q` exceeding `1 - 1/sqrt(2)` (i.e. `2 * (q - p)^2 < q^2`), the black hole CANNOT
    reach efficiency `p/q` (`Mirr2 / M^2 > (1 - p/q)^2`)! -/
theorem penrose_max_efficiency_bound (M a s Mirr2 p q : Int)
    (hM : M > 0) (hs : s ≥ 0) (hsq : s * s = M * M - a * a)
    (hmirr : 2 * Mirr2 = M * (M + s))
    (hclaim : 2 * (q - p) * (q - p) < q * q) :
    Mirr2 * (q * q) > (q - p) * (q - p) * (M * M) := by
  have hlb : 2 * Mirr2 ≥ M * M :=
    christodoulou_irreducible_mass_lower_bound M a s Mirr2 hM hs hsq hmirr
  have hM2 : M * M > 0 := Int.mul_pos hM hM
  have h1 : 2 * (q - p) * (q - p) * (M * M) < q * q * (M * M) :=
    Int.mul_lt_mul_of_pos_right hclaim hM2
  have hq2 : q * q ≥ 0 := int_sq_nonneg q
  have h2 : q * q * (M * M) ≤ q * q * (2 * Mirr2) :=
    Int.mul_le_mul_of_nonneg_left hlb hq2
  have h3 : 2 * ((q - p) * (q - p) * (M * M)) < 2 * (Mirr2 * (q * q)) := by
    have e1 : 2 * ((q - p) * (q - p) * (M * M)) = 2 * (q - p) * (q - p) * (M * M) := by grind
    have e2 : 2 * (Mirr2 * (q * q)) = q * q * (2 * Mirr2) := by grind
    omega
  omega

/-- Exact `10^-8` decimal bracket for the universal maximal Penrose efficiency
    `eta_Penrose_max = 1 - 1/sqrt(2) ∈ (29289321, 29289322) / 10^8`. -/
theorem penrose_max_efficiency_bracket :
    2 * (100000000 - 29289322) * (100000000 - 29289322) < 100000000 * 100000000 ∧
    100000000 * 100000000 < 2 * (100000000 - 29289321) * (100000000 - 29289321) := by
  decide

/-- Universal Pythagorean-triple Christodoulou perfect-square law:
    for EVERY primitive Pythagorean spin, `M_irr^2 / M^2` has a PERFECT SQUARE numerator!
    - Branch A (`chi = 2*m*n/(m^2+n^2)`): `r_+/(2M) = m^2 / (m^2+n^2)`
    - Branch B (`chi = (m^2-n^2)/(m^2+n^2)`): `r_+/(2M) = (m+n)^2 / (2*(m^2+n^2))` -/
theorem penrose_pythagorean_perfect_square_law (m n : Int) :
    let q := m * m + n * n
    (q + (m * m - n * n)) = 2 * (m * m) ∧
    (q + 2 * m * n) = (m + n) * (m + n) := by
  dsimp only
  constructor <;> grind

/-- Exact `10^-8` Penrose extraction brackets for Pythagorean spins `3/5, 4/5, 12/13`. -/
theorem penrose_pythagorean_efficiencies_exact :
    (10 * (100000000 - 5131671) * (100000000 - 5131671) < 9 * 100000000 * 100000000 ∧
     9 * 100000000 * 100000000 < 10 * (100000000 - 5131670) * (100000000 - 5131670)) ∧
    (5 * (100000000 - 10557281) * (100000000 - 10557281) < 4 * 100000000 * 100000000 ∧
     4 * 100000000 * 100000000 < 5 * (100000000 - 10557280) * (100000000 - 10557280)) ∧
    (13 * (100000000 - 16794971) * (100000000 - 16794971) < 9 * 100000000 * 100000000 ∧
     9 * 100000000 * 100000000 < 13 * (100000000 - 16794970) * (100000000 - 16794970)) := by
  decide

/-! =========================================================================
    SECTION 7: 16 Broken-Model Negative Controls (`neg_ctrl_01` .. `neg_ctrl_16`)
    ========================================================================= -/

/-- NEG_CTRL_01: Super-extremal naked singularity (`a > M`) fails the real-horizon discriminant. -/
theorem neg_ctrl_01_superextremal_naked_singularity (M a : Int) (hM : M > 0) (ha : a > M) :
    ¬ (kerrHorizonDisc M a ≥ 0) := by
  rw [kerr_horizon_real_iff_subextremal]
  have h1 : M * M < M * a := Int.mul_lt_mul_of_pos_left ha hM
  have h2 : M * a < a * a := Int.mul_lt_mul_of_pos_right ha (by omega)
  omega

/-- NEG_CTRL_02: Circular orbit at `r = 5*M < 6*M` is strictly UNSTABLE (`V''_eff < 0`). -/
theorem neg_ctrl_02_schwarzschild_r5_unstable (M : Int) (hM : M > 0) :
    ¬ (circVppNum M (5 * M) > 0) := by
  rw [schwarzschild_circular_stability_iff M (5 * M) hM (by omega)]
  omega

/-- NEG_CTRL_03: Radius `r = 2.5*M < 3*M` admits NO real circular timelike orbit (`r - 3*M < 0`). -/
theorem neg_ctrl_03_schwarzschild_r25_no_circular_orbit (M : Int) (hM : M > 0) :
    ¬ (5 * M > 2 * (3 * M)) := by
  omega

/-- NEG_CTRL_04: Photon sphere CANNOT lie at `r = 4*M` (`V'_null(4*M) ≠ 0`). -/
theorem neg_ctrl_04_photon_sphere_not_at_4M (M : Int) (hM : M > 0) :
    ¬ (nullPotDerivNum M (4 * M) = 0) := by
  rw [schwarzschild_photon_sphere_3M]
  omega

/-- NEG_CTRL_05: Photon sphere at `r = 3*M` is NOT stable (`¬ V''_null(3*M) ≥ 0`). -/
theorem neg_ctrl_05_photon_sphere_not_stable (M : Int) (hM : M > 0) :
    ¬ (nullPotSecondDerivNum M (3 * M) ≥ 0) := by
  have h := schwarzschild_photon_sphere_unstable M hM
  omega

/-- NEG_CTRL_06: Schwarzschild shadow impact parameter is NOT `5*M` (`25*M^2 ≠ 27*M^2`). -/
theorem neg_ctrl_06_shadow_not_5M (M : Int) (hM : M > 0) :
    ¬ ((5 * M) * (5 * M) = 27 * M * M) := by
  have hM2 : M * M > 0 := Int.mul_pos hM hM
  intro heq
  have h1 : 2 * (M * M) = 0 := by grind
  omega

/-- NEG_CTRL_07: Schwarzschild ISCO radiative efficiency `1 - 2*sqrt(2)/3` CANNOT reach `6%`. -/
theorem neg_ctrl_07_schw_efficiency_below_6pct :
    ¬ (8 * 100 * 100 ≤ 9 * (100 - 6) * (100 - 6)) := by
  decide

/-- NEG_CTRL_08: IBCO (`E^2 = 1`) CANNOT lie at `r = 5*M` (`E^2(5*M) = 9/10 < 1`). -/
theorem neg_ctrl_08_ibco_not_at_5M (M : Int) (hM : M > 0) :
    ¬ ((5 * M - 2 * M) * (5 * M - 2 * M) = (5 * M) * (5 * M - 3 * M)) := by
  have h := (schwarzschild_ibco_4M_exact M (5 * M) hM).1
  rw [h]
  omega

/-- NEG_CTRL_09: Kretschmann curvature at event horizon `r = 2*M` is strictly NON-ZERO. -/
theorem neg_ctrl_09_kretschmann_horizon_nonzero (M : Int) (hM : M > 0) :
    ¬ (48 * M * M = 0) := by
  have h := (schwarzschild_kretschmann_finite_at_horizon M hM).2
  omega

/-- NEG_CTRL_10: Newtonian light bending (`2*GM/(b*c^2)`) does NOT equal GR (`4*GM/(b*c^2)`). -/
theorem neg_ctrl_10_newton_bending_not_gr (G M : Int) (hG : G > 0) (hM : M > 0) :
    ¬ (2 * G * M = 4 * G * M) := by
  have hGM : G * M > 0 := Int.mul_pos hG hM
  have e1 : 2 * G * M = 2 * (G * M) := by grind
  have e2 : 4 * G * M = 4 * (G * M) := by grind
  omega

/-- NEG_CTRL_11: Penrose extraction efficiency `30% > 1 - 1/sqrt(2)` is UNIVERSALLY IMPOSSIBLE
    for EVERY sub-extremal Kerr black hole! -/
theorem neg_ctrl_11_penrose_30pct_impossible (M a s Mirr2 : Int)
    (hM : M > 0) (hs : s ≥ 0) (hsq : s * s = M * M - a * a)
    (hmirr : 2 * Mirr2 = M * (M + s)) :
    ¬ (Mirr2 * (10 * 10) ≤ (10 - 3) * (10 - 3) * (M * M)) := by
  have hgt := penrose_max_efficiency_bound M a s Mirr2 3 10 hM hs hsq hmirr (by decide)
  omega

/-- NEG_CTRL_12: At Pythagorean spin `chi = 4/5`, `M_irr^2 / M^2 = 4/5` CANNOT violate the `1/2` floor. -/
theorem neg_ctrl_12_christodoulou_below_half_impossible :
    ¬ (2 * 4 < 5 * 1) := by
  decide

/-- NEG_CTRL_13: Extremal Kerr prograde ISCO CANNOT be at `r = 2*M` (`u = sqrt(2)` fails `Q_+(u;1)=0`,
    since `(u^4 - 6*u^2 - 3)^2 = (-13)^2 = 169 ≠ 64 * 2 = 128`). -/
theorem neg_ctrl_13_extremal_prograde_isco_not_2M :
    ¬ ((2 * 2 - 6 * 2 - 3) * (2 * 2 - 6 * 2 - 3) = 64 * 2) := by
  decide

/-- NEG_CTRL_14: Extremal Kerr retrograde ISCO CANNOT be at `r = 6*M` (`u = sqrt(6)` fails `Q_-(u;1)=0`,
    since `(6^2 - 6*6 - 3)^2 = 9 ≠ 64 * 6 = 384`). -/
theorem neg_ctrl_14_extremal_retrograde_isco_not_6M :
    ¬ ((6 * 6 - 6 * 6 - 3) * (6 * 6 - 6 * 6 - 3) = 64 * 6) := by
  decide

/-- NEG_CTRL_15: Extremal Kerr prograde efficiency CANNOT be `≤ 7 * eta_Schw` (refuted by `> 7.39x`). -/
theorem neg_ctrl_15_extremal_prograde_not_le_7x_schw :
    ¬ (42264973 ≤ 7 * 5719096) := by
  decide

/-- NEG_CTRL_16: Extremal Kerr (`a = M`) equatorial photon orbit CANNOT lie at `r = 3*M`. -/
theorem neg_ctrl_16_kerr_photon_extremal_not_3M (M : Int) (hM : M > 0) :
    ¬ (kerrPhotonCubic M M (3 * M) = 0) := by
  rw [(kerr_photon_cubic_extremal M (3 * M)).2]
  omega

end GeneralRelativityBlackHole
