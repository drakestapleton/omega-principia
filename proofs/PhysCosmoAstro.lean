-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/PhysCosmoAstro.lean
-- Formal Lean 4.36.0 proofs of exact frontier theorems in Relativistic Cosmology,
-- Dark Energy, Compact Stars (Buchdahl Limit & Schwarzschild ISCO/Photon Sphere),
-- and Peters-Mathews Gravitational-Wave Binary Inspiral (Wave 2 Track 8):
--   1. Exact FLRW Friedmann-Raychaudhuri-Bianchi Conservation Syzygy,
--      Dark-Energy Acceleration Criterion (w < -1/3), Exact de Sitter Fixed Point (w = -1),
--      Null Energy Condition (NEC) / Phantom Crossing, and Flat Deceleration Parameter.
--   2. Exact Relativistic Buchdahl Compactness Bound (2M/R < 8/9) from Schwarzschild
--      Constant-Density TOV Central Pressure Regularity, Monotone Interior Pressure,
--      and Exact Surface Redshift Bound (z_s < 2).
--   3. Exact Schwarzschild Effective Potential: Circular-Orbit ISCO Stability Theorem
--      (r > 6M stable, r = 6M inflection, 3M < r < 6M unstable, r <= 3M no circular orbits)
--      and Exact Global Photon-Sphere Peak Dominance r^3 - 27 M^2 r + 54 M^3 = (r-3M)^2(r+6M).
--   4. Exact Peters-Mathews Quadrupole Gravitational-Wave Symmetric Mass Ratio (eta <= 1/4),
--      Chirp-Mass Bound (64 M_c^5 <= M^5), Eccentricity Power Enhancement, and Exact
--      Orbital Inspiral + Positive Frequency Chirp (da/dt < 0, domega/dt > 0).
--   5. Six structural broken-model negative controls (`neg_ctrl_*`).
--
-- Zero Mathlib, 0 sorry, 0 native_decide, standard core axioms only.

namespace PhysCosmoAstro

/-! ## Section 0: Core Positivity Helpers (Zero Mathlib) -/

theorem sq_nonneg (a : Int) : a ^ 2 ≥ 0 := by
  have heq : a ^ 2 = a * a := by grind
  rw [heq]
  by_cases h : a ≥ 0
  · exact Int.mul_nonneg h h
  · have hn : -a ≥ 0 := by omega
    have hmul : (-a) * (-a) ≥ 0 := Int.mul_nonneg hn hn
    have hneg : (-a) * (-a) = a * a := by grind
    omega

theorem sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : a ^ 2 > 0 := by
  have heq : a ^ 2 = a * a := by grind
  rw [heq]
  by_cases h : a > 0
  · exact Int.mul_pos h h
  · have hn : -a > 0 := by omega
    have hmul : (-a) * (-a) > 0 := Int.mul_pos hn hn
    have hneg : (-a) * (-a) = a * a := by grind
    omega

/-! ## Section 1: Exact FLRW Friedmann-Raychaudhuri Cosmology & Dark-Energy Phases -/

/-- Exact cleared time-derivative of the Friedmann constraint `3 a_d^2 + 3 k - (c8 rho + Lam) a^2`. -/
def flrwFriedmannDot (a ad add rho rhod Lam c8 : Int) : Int :=
  6 * ad * add - c8 * rhod * a ^ 2 - 2 * (c8 * rho + Lam) * a * ad

/-- Exact cleared Raychaudhuri acceleration residual `6 a_dd + (c8 (rho + 3 p) - 2 Lam) a`. -/
def flrwRaychaudhuriRes (a add rho p Lam c8 : Int) : Int :=
  6 * add + (c8 * (rho + 3 * p) - 2 * Lam) * a

/-- Exact cleared covariant Bianchi conservation residual `a rho_d + 3 a_d (rho + p)`. -/
def flrwBianchiRes (a ad rho rhod p : Int) : Int :=
  a * rhod + 3 * ad * (rho + p)

/-- Universal Theorem 1 (Exact FLRW Friedmann-Raychaudhuri-Bianchi Syzygy):
    For ALL `(a, ad, add, rho, rhod, p, Lam, c8) ∈ ℤ⁸`,
      `flrwFriedmannDot - ad * flrwRaychaudhuriRes = -c8 * a * flrwBianchiRes`.
    Thus exact Raychaudhuri acceleration + exact Bianchi conservation identically preserve
    the Friedmann constraint! -/
theorem flrw_friedmann_raychaudhuri_bianchi_syzygy (a ad add rho rhod p Lam c8 : Int) :
    flrwFriedmannDot a ad add rho rhod Lam c8 - ad * flrwRaychaudhuriRes a add rho p Lam c8 =
      -(c8 * a * flrwBianchiRes a ad rho rhod p) := by
  unfold flrwFriedmannDot flrwRaychaudhuriRes flrwBianchiRes
  grind

/-- Universal Theorem 2 (Exact Dark-Energy Acceleration Phase Classification, `w < -1/3`):
    For a fluid with rational equation of state `D * p = W * rho` (`w = W / D`, `D > 0`),
    positive coupling `c8 > 0`, `a > 0`, `rho > 0`, and `Lam = 0` solving Raychaudhuri
    `6 * add + c8 * (rho + 3 * p) * a = 0`:
      (a) `6 * D * add = -(c8 * a * rho * (D + 3 * W))`,
      (b) Cosmic acceleration `add > 0` holds IF AND ONLY IF `3 * W + D < 0` (`w < -1/3`),
      (c) Strong-energy-condition fluids (`3 * W + D > 0`, e.g. dust `w=0`, radiation `w=1/3`)
          strictly decelerate (`add < 0`). -/
theorem flrw_dark_energy_acceleration_iff (a add rho p c8 W D : Int)
    (ha : a > 0) (hrho : rho > 0) (hc8 : c8 > 0) (hD : D > 0)
    (heos : D * p = W * rho)
    (hray : flrwRaychaudhuriRes a add rho p 0 c8 = 0) :
    6 * D * add = -(c8 * a * rho * (D + 3 * W)) ∧
    (add > 0 ↔ 3 * W + D < 0) ∧
    (3 * W + D > 0 → add < 0) := by
  unfold flrwRaychaudhuriRes at hray
  have h1 : 6 * D * add = -(c8 * a * rho * (D + 3 * W)) := by
    have hmul : D * (6 * add + (c8 * (rho + 3 * p) - 2 * 0) * a) = 0 := by rw [hray]; grind
    have hsub : D * (6 * add + c8 * rho * a) + 3 * c8 * a * (D * p) = 0 := by grind
    rw [heos] at hsub
    grind
  have hfac : c8 * a * rho > 0 := Int.mul_pos (Int.mul_pos hc8 ha) hrho
  have hiff : add > 0 ↔ 3 * W + D < 0 := by
    constructor
    · intro hpos
      have hlhs : 6 * D * add > 0 := Int.mul_pos (by omega : 6 * D > 0) hpos
      by_cases hlt : 3 * W + D < 0
      · exact hlt
      · have hge : D + 3 * W ≥ 0 := by omega
        have hnn : c8 * a * rho * (D + 3 * W) ≥ 0 := Int.mul_nonneg (by omega) hge
        omega
    · intro hlt
      have hrhs : -(c8 * a * rho * (D + 3 * W)) > 0 := by
        have hp := Int.mul_pos hfac (by omega : -(D + 3 * W) > 0)
        grind
      by_cases hpos : add > 0
      · exact hpos
      · have hle : 6 * D * add ≤ 0 := by
          have hm := Int.mul_nonneg (by omega : 6 * D ≥ 0) (by omega : -add ≥ 0)
          grind
        omega
  have hdec : 3 * W + D > 0 → add < 0 := by
    intro hgt
    have hrhs : -(c8 * a * rho * (D + 3 * W)) < 0 := by
      have hp := Int.mul_pos hfac (by omega : D + 3 * W > 0)
      grind
    by_cases hneg : add < 0
    · exact hneg
    · have hge : 6 * D * add ≥ 0 := Int.mul_nonneg (by omega : 6 * D ≥ 0) (by omega : add ≥ 0)
      omega
  exact ⟨h1, hiff, hdec⟩

/-- Universal Theorem 3 (Exact Flat FLRW Hubble-Rate Evolution, de Sitter Fixed Point & NEC):
    Combining flat Friedmann `3 * ad^2 = (c8 * rho + Lam) * a^2` with Raychaudhuri
    `6 * add + (c8 * (rho + 3 * p) - 2 * Lam) * a = 0` yields the exact cleared Hubble derivative
      `2 * (a * add - ad^2) = -(c8 * a^2 * (rho + p))`.
    Hence:
      (a) Exact de Sitter fixed point (`p = -rho`, `w = -1`): `a * add - ad^2 = 0` (`H_dot = 0`)
          and Bianchi conservation forces `a * rhod = 0` (constant vacuum energy density!),
      (b) Null Energy Condition (`rho + p >= 0`): `a * add - ad^2 <= 0` (`H_dot <= 0`),
      (c) Phantom NEC violation (`rho + p < 0`, `c8 > 0, a ≠ 0`): `a * add - ad^2 > 0` (`H_dot > 0`). -/
theorem flrw_hubble_dot_de_sitter_and_nec (a ad add rho rhod p Lam c8 : Int)
    (hfried : 3 * ad ^ 2 = (c8 * rho + Lam) * a ^ 2)
    (hray : flrwRaychaudhuriRes a add rho p Lam c8 = 0) :
    2 * (a * add - ad ^ 2) = -(c8 * a ^ 2 * (rho + p)) ∧
    (p = -rho → a * add - ad ^ 2 = 0 ∧ (flrwBianchiRes a ad rho rhod p = 0 → a * rhod = 0)) ∧
    (c8 > 0 → rho + p ≥ 0 → a * add - ad ^ 2 ≤ 0) ∧
    (c8 > 0 → a ≠ 0 → rho + p < 0 → a * add - ad ^ 2 > 0) := by
  unfold flrwRaychaudhuriRes flrwBianchiRes at *
  have hid : 2 * (a * add - ad ^ 2) = -(c8 * a ^ 2 * (rho + p)) := by
    have h3 : 6 * a * add = -(c8 * (rho + 3 * p) - 2 * Lam) * a ^ 2 := by grind
    grind
  refine ⟨hid, ?_, ?_, ?_⟩
  · intro hds
    have hz : a * add - ad ^ 2 = 0 := by rw [hds] at hid; grind
    refine ⟨hz, ?_⟩
    intro hbi
    rw [hds] at hbi
    grind
  · intro hc8 hnec
    have hnn : c8 * a ^ 2 * (rho + p) ≥ 0 :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg a)) hnec
    omega
  · intro hc8 ha hph
    have hp : c8 * a ^ 2 * (-(rho + p)) > 0 :=
      Int.mul_pos (Int.mul_pos hc8 (sq_pos_of_ne_zero ha)) (by omega)
    grind

/-- Universal Theorem 4 (Exact Flat FLRW Deceleration Parameter `2 q = 1 + 3 w`):
    For flat `Lam = 0` FLRW with `3 ad^2 = c8 rho a^2`, `6 add + c8 (rho + 3 p) a = 0`,
    and `D p = W rho`, the cleared deceleration numerator `-2 D a add` equals `(D + 3 W) ad^2`.
    Specializations: dust `W = 0 ⇒ q = 1/2`, radiation `3W = D ⇒ q = 1`, vacuum `W = -D ⇒ q = -1`. -/
theorem flrw_flat_deceleration_parameter (a ad add rho p c8 W D : Int)
    (hfried : 3 * ad ^ 2 = c8 * rho * a ^ 2)
    (hray : flrwRaychaudhuriRes a add rho p 0 c8 = 0)
    (heos : D * p = W * rho) :
    -(2 * D * a * add) = (D + 3 * W) * ad ^ 2 := by
  unfold flrwRaychaudhuriRes at hray
  have h1 : -(6 * D * a * add) = c8 * a ^ 2 * (D * rho + 3 * (D * p)) := by grind
  rw [heos] at h1
  have h2 : c8 * a ^ 2 * (D * rho + 3 * (W * rho)) = (D + 3 * W) * (c8 * rho * a ^ 2) := by grind
  rw [← hfried] at h2
  grind

/-! ## Section 2: Exact Relativistic Buchdahl Compactness Bound (`2M/R < 8/9`) & Redshift Ceiling -/

/-- Universal Theorem 5 (Exact Buchdahl Compactness Identity & Equivalence `2M/R < 8/9`):
    In Schwarzschild's exact constant-density relativistic interior solution of mass `M` and
    radius `R > 0`, let the surface metric root `y_R = sqrt(1 - 2M/R)` be represented as
    `y_R = sn / sd` (`sn > 0, sd > 0`) satisfying `sn^2 * R = sd^2 * (R - 2 M)`.
    (a) Exact factorization: `(3 sn - sd)(3 sn + sd) R = sd^2 (8 R - 18 M)`,
    (b) Regularity of central TOV pressure (`3 y_R - 1 > 0`, i.e. `3 sn > sd`) holds
        IF AND ONLY IF the Buchdahl compactness bound `9 * (2 M) < 8 * R` (`2M/R < 8/9`) holds,
    (c) Surface gravitational redshift `1 + z_s = sd / sn` is strictly bounded: `z_s < 2`
        (`sd < 3 sn`) iff `2M/R < 8/9`! -/
theorem buchdahl_compactness_factorization (M R sn sd : Int)
    (hroot : sn ^ 2 * R = sd ^ 2 * (R - 2 * M)) :
    (3 * sn - sd) * (3 * sn + sd) * R = sd ^ 2 * (8 * R - 18 * M) := by
  have hexp : (3 * sn - sd) * (3 * sn + sd) * R = 9 * (sn ^ 2 * R) - sd ^ 2 * R := by grind
  rw [hexp, hroot]
  grind

theorem buchdahl_regularity_and_redshift_iff (M R sn sd : Int)
    (hR : R > 0) (hsn : sn > 0) (hsd : sd > 0)
    (hroot : sn ^ 2 * R = sd ^ 2 * (R - 2 * M)) :
    (3 * sn > sd ↔ 9 * (2 * M) < 8 * R) ∧
    (sd - sn < 2 * sn ↔ 9 * (2 * M) < 8 * R) := by
  have hfac := buchdahl_compactness_factorization M R sn sd hroot
  have hsum : 3 * sn + sd > 0 := by omega
  have hsd2 : sd ^ 2 > 0 := sq_pos_of_ne_zero (by omega)
  have hiff : 3 * sn > sd ↔ 9 * (2 * M) < 8 * R := by
    constructor
    · intro h3
      have hlhs : (3 * sn - sd) * (3 * sn + sd) * R > 0 :=
        Int.mul_pos (Int.mul_pos (by omega : 3 * sn - sd > 0) hsum) hR
      by_cases hlt : 9 * (2 * M) < 8 * R
      · exact hlt
      · have hle : 8 * R - 18 * M ≤ 0 := by omega
        have hrhs : sd ^ 2 * (8 * R - 18 * M) ≤ 0 := by
          have hm := Int.mul_nonneg (by omega : sd ^ 2 ≥ 0) (by omega : -(8 * R - 18 * M) ≥ 0)
          grind
        omega
    · intro hlt
      have hrhs : sd ^ 2 * (8 * R - 18 * M) > 0 := Int.mul_pos hsd2 (by omega)
      by_cases h3 : 3 * sn > sd
      · exact h3
      · have hle : (3 * sn - sd) * (3 * sn + sd) * R ≤ 0 := by
          have hm := Int.mul_nonneg
            (Int.mul_nonneg (by omega : -(3 * sn - sd) ≥ 0) (by omega : 3 * sn + sd ≥ 0))
            (by omega : R ≥ 0)
          grind
        omega
  refine ⟨hiff, ?_⟩
  constructor <;> intro h <;> (have := hiff; omega)

/-- Universal Theorem 6 (Exact Buchdahl Interior TOV Pressure Positivity & Radial Monotonicity):
    For `p(y) = rho * (y - y_R) / (3 y_R - y)` with `y_R < y <= 1` and `3 y_R > 1`:
      (a) Exact cleared cross-difference:
          `(y1 - yR) * (3 * yR - y2) - (y2 - yR) * (3 * yR - y1) = 2 * yR * (y1 - y2)`,
      (b) Strictly positive interior pressure whenever `yR < y <= S` and `3 * yR > S` (scaling `1 = S > 0`),
      (c) Strictly decreasing pressure outward from center to surface (`y1 > y2 ⇒ p(y1) > p(y2)`). -/
theorem buchdahl_interior_pressure_pos_and_monotone (y1 y2 yR S : Int)
    (hyR : yR > 0) (hbuch : 3 * yR > S)
    (hy1 : yR < y1) (hy1S : y1 ≤ S) (hy2 : yR < y2) (hy2S : y2 ≤ S) :
    (y1 - yR) > 0 ∧ (3 * yR - y1) > 0 ∧
    (y2 - yR) > 0 ∧ (3 * yR - y2) > 0 ∧
    (y1 - yR) * (3 * yR - y2) - (y2 - yR) * (3 * yR - y1) = 2 * yR * (y1 - y2) ∧
    (y1 > y2 → (y1 - yR) * (3 * yR - y2) > (y2 - yR) * (3 * yR - y1)) := by
  have hid : (y1 - yR) * (3 * yR - y2) - (y2 - yR) * (3 * yR - y1) = 2 * yR * (y1 - y2) := by
    grind
  refine ⟨by omega, by omega, by omega, by omega, hid, ?_⟩
  intro hgt
  have hp : 2 * yR * (y1 - y2) > 0 := Int.mul_pos (by omega) (by omega)
  omega

/-! ## Section 3: Exact Schwarzschild Effective Potential — ISCO (`r = 6M`) & Photon Sphere (`r = 3M`) -/

/-- Cleared first derivative of Schwarzschild massive effective potential `r^4 V_eff'(r)`. -/
def schwV1 (M L2 r : Int) : Int := M * r ^ 2 - L2 * (r - 3 * M)

/-- Cleared second derivative of Schwarzschild massive effective potential `r^5 V_eff''(r)`. -/
def schwV2 (M L2 r : Int) : Int := -(2 * M * r ^ 2) + 3 * L2 * r - 12 * M * L2

/-- Universal Theorem 7 (Exact Schwarzschild Circular-Orbit ISCO Stability Theorem):
    (a) Exact universal algebraic identity for ALL `(M, L2, r) ∈ ℤ³`:
          `(r - 3 M) * schwV2 M L2 r + 3 * (r - 4 M) * schwV1 M L2 r = M * r^2 * (r - 6 M)`.
    (b) On ANY circular orbit (`schwV1 M L2 r = 0`, `M > 0`, `r > 3 M`):
          - `r > 6 M ⇒ schwV2 M L2 r > 0` (strictly STABLE circular orbits!),
          - `r = 6 M ⇒ schwV2 M L2 r = 0` (exact ISCO inflection point, `L^2 = 12 M^2`),
          - `3 M < r < 6 M ⇒ schwV2 M L2 r < 0` (strictly UNSTABLE plunging orbits!).
    (c) Inside or on the photon sphere (`0 < r <= 3 M`, `M > 0, L2 > 0`), `schwV1 M L2 r > 0`,
        proving NO circular timelike orbits exist at `r <= 3 M`! -/
theorem schwarzschild_isco_identity (M L2 r : Int) :
    (r - 3 * M) * schwV2 M L2 r + 3 * (r - 4 * M) * schwV1 M L2 r = M * r ^ 2 * (r - 6 * M) := by
  unfold schwV1 schwV2
  grind

theorem schwarzschild_circular_orbit_stability (M L2 r : Int)
    (hM : M > 0) (hr3 : r > 3 * M) (hcirc : schwV1 M L2 r = 0) :
    (r > 6 * M → schwV2 M L2 r > 0) ∧
    (r = 6 * M → schwV2 M L2 r = 0 ∧ L2 = 12 * M ^ 2) ∧
    (r < 6 * M → schwV2 M L2 r < 0) := by
  have hid := schwarzschild_isco_identity M L2 r
  rw [hcirc] at hid
  have hrel : (r - 3 * M) * schwV2 M L2 r = M * r ^ 2 * (r - 6 * M) := by omega
  have hr2 : r ^ 2 > 0 := sq_pos_of_ne_zero (by omega)
  have hMr2 : M * r ^ 2 > 0 := Int.mul_pos hM hr2
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    have hrhs : M * r ^ 2 * (r - 6 * M) > 0 := Int.mul_pos hMr2 (by omega)
    by_cases hp : schwV2 M L2 r > 0
    · exact hp
    · have hle : (r - 3 * M) * schwV2 M L2 r ≤ 0 := by
        have hm := Int.mul_nonneg (by omega : r - 3 * M ≥ 0) (by omega : -schwV2 M L2 r ≥ 0)
        grind
      omega
  · intro heq
    have hz : (r - 3 * M) * schwV2 M L2 r = 0 := by rw [heq] at hrel; grind
    have hv2 : schwV2 M L2 r = 0 := by
      rcases Int.mul_eq_zero.mp hz with h0 | h0
      · omega
      · exact h0
    unfold schwV1 at hcirc
    rw [heq] at hcirc
    have hL : 3 * M * (L2 - 12 * M ^ 2) = 0 := by grind
    have hL2 : L2 = 12 * M ^ 2 := by
      rcases Int.mul_eq_zero.mp hL with h0 | h0
      · omega
      · omega
    exact ⟨hv2, hL2⟩
  · intro hlt
    have hrhs : M * r ^ 2 * (r - 6 * M) < 0 := by
      have hp := Int.mul_pos hMr2 (by omega : 6 * M - r > 0)
      grind
    by_cases hn : schwV2 M L2 r < 0
    · exact hn
    · have hge : (r - 3 * M) * schwV2 M L2 r ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      omega

theorem schwarzschild_no_circular_orbit_inside_photon_sphere (M L2 r : Int)
    (hM : M > 0) (hL : L2 > 0) (hr : r > 0) (hr3 : r ≤ 3 * M) :
    schwV1 M L2 r > 0 := by
  unfold schwV1
  have h1 : M * r ^ 2 > 0 := Int.mul_pos hM (sq_pos_of_ne_zero (by omega))
  have h2 : L2 * (3 * M - r) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Universal Theorem 8 (Exact Schwarzschild Photon-Sphere Unstable Global Peak at `r = 3M`):
    For the null geodesic potential `W(r) = (r - 2M) / r^3`:
      (a) Cleared global peak excess: `r^3 - 27 M^2 r + 54 M^3 = (r - 3 M)^2 (r + 6 M)`,
      (b) Strictly positive for ALL `r > 0, M > 0` with `r ≠ 3 M`, proving `W(3M) = 1 / (27 M^2)`
          (critical black-hole shadow impact parameter `b_crit^2 = 27 M^2`) is the UNIQUE strict
          global maximum of the Schwarzschild photon barrier,
      (c) Second derivative numerator `6 r - 24 M` at `r = 3M` equals `-6 M < 0` (unstable peak!). -/
theorem schwarzschild_photon_sphere_global_peak (M r : Int)
    (hM : M > 0) (hr : r > 0) :
    r ^ 3 - 27 * M ^ 2 * r + 54 * M ^ 3 = (r - 3 * M) ^ 2 * (r + 6 * M) ∧
    (r ≠ 3 * M → r ^ 3 - 27 * M ^ 2 * r + 54 * M ^ 3 > 0) ∧
    (6 * (3 * M) - 24 * M = -(6 * M) ∧ -(6 * M) < 0) := by
  have hid : r ^ 3 - 27 * M ^ 2 * r + 54 * M ^ 3 = (r - 3 * M) ^ 2 * (r + 6 * M) := by grind
  refine ⟨hid, ?_, by omega, by omega⟩
  intro hne
  rw [hid]
  exact Int.mul_pos (sq_pos_of_ne_zero (by omega)) (by omega)

/-! ## Section 4: Exact Peters-Mathews Gravitational-Wave Chirp Mass & Binary Inspiral -/

/-- Universal Theorem 9 (Exact Symmetric Mass Ratio Bound `eta <= 1/4` with Equality iff `m1 = m2`):
    `(m1 + m2)^2 - 4 m1 m2 = (m1 - m2)^2 >= 0`, with equality iff `m1 = m2`. -/
theorem gw_symmetric_mass_ratio_bound (m1 m2 : Int) :
    (m1 + m2) ^ 2 - 4 * m1 * m2 = (m1 - m2) ^ 2 ∧
    4 * m1 * m2 ≤ (m1 + m2) ^ 2 ∧
    (4 * m1 * m2 = (m1 + m2) ^ 2 ↔ m1 = m2) := by
  have hid : (m1 + m2) ^ 2 - 4 * m1 * m2 = (m1 - m2) ^ 2 := by grind
  have hsq : (m1 - m2) ^ 2 ≥ 0 := sq_nonneg (m1 - m2)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    by_cases h : m1 = m2
    · exact h
    · have hp : (m1 - m2) ^ 2 > 0 := sq_pos_of_ne_zero (by omega)
      omega
  · intro heq; rw [heq]; grind

/-- Universal Theorem 10 (Exact Chirp-Mass Ceiling `64 M_c^5 <= M^5` with Equality iff `m1 = m2`):
    Since `M_c^5 = (m1 m2)^3 / M`, clearing `64 M` gives the exact SOS factorization:
      `M^6 - 64 (m1 m2)^3 = (m1 - m2)^2 (M^4 + 4 m1 m2 M^2 + 16 m1^2 m2^2) >= 0`,
    proving `64 (m1 m2)^3 <= (m1 + m2)^6` for all `m1, m2 > 0`, with equality iff `m1 = m2`! -/
theorem gw_chirp_mass_ceiling_exact (m1 m2 : Int) (hm1 : m1 > 0) (hm2 : m2 > 0) :
    (m1 + m2) ^ 6 - 64 * (m1 * m2) ^ 3 =
      (m1 - m2) ^ 2 * ((m1 + m2) ^ 4 + 4 * m1 * m2 * (m1 + m2) ^ 2 + 16 * (m1 * m2) ^ 2) ∧
    64 * (m1 * m2) ^ 3 ≤ (m1 + m2) ^ 6 ∧
    (64 * (m1 * m2) ^ 3 = (m1 + m2) ^ 6 ↔ m1 = m2) := by
  have hid : (m1 + m2) ^ 6 - 64 * (m1 * m2) ^ 3 =
      (m1 - m2) ^ 2 * ((m1 + m2) ^ 4 + 4 * m1 * m2 * (m1 + m2) ^ 2 + 16 * (m1 * m2) ^ 2) := by
    grind
  have hm12 : m1 * m2 > 0 := Int.mul_pos hm1 hm2
  have hM2 : (m1 + m2) ^ 2 > 0 := sq_pos_of_ne_zero (by omega)
  have hM4 : (m1 + m2) ^ 4 > 0 := by
    have heq : (m1 + m2) ^ 4 = (m1 + m2) ^ 2 * (m1 + m2) ^ 2 := by grind
    rw [heq]; exact Int.mul_pos hM2 hM2
  have hmid : 4 * m1 * m2 * (m1 + m2) ^ 2 > 0 := by
    have h4m : 4 * (m1 * m2) * (m1 + m2) ^ 2 > 0 := Int.mul_pos (by omega : 4 * (m1 * m2) > 0) hM2
    grind
  have hlast : 16 * (m1 * m2) ^ 2 > 0 := Int.mul_pos (by omega) (sq_pos_of_ne_zero (by omega))
  have hbrack : (m1 + m2) ^ 4 + 4 * m1 * m2 * (m1 + m2) ^ 2 + 16 * (m1 * m2) ^ 2 > 0 := by omega
  have hnn : (m1 + m2) ^ 6 - 64 * (m1 * m2) ^ 3 ≥ 0 := by
    rw [hid]; exact Int.mul_nonneg (sq_nonneg (m1 - m2)) (by omega)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    by_cases h : m1 = m2
    · exact h
    · have hp : (m1 - m2) ^ 2 *
          ((m1 + m2) ^ 4 + 4 * m1 * m2 * (m1 + m2) ^ 2 + 16 * (m1 * m2) ^ 2) > 0 :=
        Int.mul_pos (sq_pos_of_ne_zero (by omega)) hbrack
      omega
  · intro heq
    rw [heq]; grind

/-- Exact cleared Peters-Mathews eccentricity enhancement numerator `f_num(en, ed) = 96 ed^4 + 292 en^2 ed^2 + 37 en^4`. -/
def pmEccNum (en ed : Int) : Int := 96 * ed ^ 4 + 292 * en ^ 2 * ed ^ 2 + 37 * en ^ 4

/-- Universal Theorem 11 (Exact Peters-Mathews Eccentricity Enhancement & Inspiral Chirp):
    (a) For any nonzero eccentricity `en ≠ 0, ed > 0`, `pmEccNum en ed > 96 ed^4 > 0`
        (eccentric binaries ALWAYS radiate strictly more GW power than circular binaries!),
    (b) Positive GW power dissipation (`E_dot < 0`) via `2 a^2 E_dot = G m1 m2 a_dot` forces
        strict orbital inspiral `a_dot < 0`,
    (c) Kepler's third law differentiated (`2 w w_dot a + 3 w^2 a_dot = 0`) with `w > 0, a > 0, a_dot < 0`
        forces strict positive gravitational-wave frequency chirp `w_dot > 0`! -/
theorem gw_peters_mathews_eccentricity_and_chirp (en ed G m1 m2 a Edot adot w wdot : Int)
    (hed : ed > 0) (hen : en ≠ 0)
    (hG : G > 0) (hm1 : m1 > 0) (hm2 : m2 > 0) (ha : a > 0) (hw : w > 0)
    (hEdot : Edot < 0)
    (hEbal : 2 * a ^ 2 * Edot = G * m1 * m2 * adot)
    (hKep : 2 * w * wdot * a + 3 * w ^ 2 * adot = 0) :
    pmEccNum en ed > 96 * ed ^ 4 ∧
    adot < 0 ∧
    wdot > 0 := by
  unfold pmEccNum
  have hed2 : ed ^ 2 > 0 := sq_pos_of_ne_zero (by omega)
  have hen2 : en ^ 2 > 0 := sq_pos_of_ne_zero hen
  have hterm1 : 292 * en ^ 2 * ed ^ 2 > 0 := Int.mul_pos (Int.mul_pos (by omega) hen2) hed2
  have hterm2 : 37 * en ^ 4 > 0 := by
    have he4 : en ^ 4 = en ^ 2 * en ^ 2 := by grind
    rw [he4]; exact Int.mul_pos (by omega) (Int.mul_pos hen2 hen2)
  have hecc : 96 * ed ^ 4 + 292 * en ^ 2 * ed ^ 2 + 37 * en ^ 4 > 96 * ed ^ 4 := by omega
  have ha2 : a ^ 2 > 0 := sq_pos_of_ne_zero (by omega)
  have hlhsE : 2 * a ^ 2 * Edot < 0 := by
    have hp := Int.mul_pos (Int.mul_pos (by omega : (2 : Int) > 0) ha2) (by omega : -Edot > 0)
    grind
  have hGm : G * m1 * m2 > 0 := Int.mul_pos (Int.mul_pos hG hm1) hm2
  have hadot : adot < 0 := by
    by_cases h : adot < 0
    · exact h
    · have hge : G * m1 * m2 * adot ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      omega
  have hw2 : w ^ 2 > 0 := sq_pos_of_ne_zero (by omega)
  have h3wa : 3 * w ^ 2 * (-adot) > 0 := Int.mul_pos (Int.mul_pos (by omega) hw2) (by omega)
  have h2wa : 2 * w * a > 0 := Int.mul_pos (by omega) ha
  have hwdot : wdot > 0 := by
    by_cases h : wdot > 0
    · exact h
    · have hle : 2 * w * wdot * a ≤ 0 := by
        have hm := Int.mul_nonneg (by omega : 2 * w * a ≥ 0) (by omega : -wdot ≥ 0)
        grind
      have h3neg : 3 * w ^ 2 * adot < 0 := by grind
      omega
  exact ⟨hecc, hadot, hwdot⟩

/-! ## Section 5: Six Structural Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Negative Control 1: Pressureless dust (`w = 0`, `W = 0, D = 1`) strictly decelerates (`add < 0`),
    confirming dark energy (`w < -1/3`) is strictly required for cosmic acceleration! -/
theorem neg_ctrl_matter_dust_decelerates :
    -(1 * 1 * 1 * (1 + 3 * (0 : Int))) < 0 := by
  decide

/-- Negative Control 2: Phantom fluid (`w = -2`, `p = -2 rho`, `rho = 1, c8 = 1, a = 1`) violates
    the Null Energy Condition (`rho + p = -1 < 0`) and forces super-acceleration (`2 H_dot = +1 > 0`)! -/
theorem neg_ctrl_phantom_violates_nec_superaccelerates :
    let rho : Int := 1
    let p : Int := -2
    rho + p < 0 ∧ -((1 : Int) * 1 ^ 2 * (rho + p)) > 0 := by
  decide

/-- Negative Control 3: At the exact Buchdahl compactness limit `2M/R = 8/9` (`M = 4, R = 9, sn = 1, sd = 3`),
    the surface root satisfies `sn^2 R = sd^2 (R - 2M)` yet the TOV central-pressure denominator
    `3 sn - sd = 0` vanishes identically (central pressure diverges to infinity -> gravitational collapse)! -/
theorem neg_ctrl_buchdahl_limit_collapse_singularity :
    (1 : Int) ^ 2 * 9 = 3 ^ 2 * (9 - 2 * 4) ∧ 3 * (1 : Int) - 3 = 0 := by
  decide

/-- Negative Control 4: Inside the ISCO at `r = 5M` (`M = 2, r = 10, L2 = 50`: exact circular orbit
    `schwV1 2 50 10 = 0`), `schwV2 2 50 10 = -100 < 0` (strictly unstable plunging orbit!). -/
theorem neg_ctrl_sub_isco_orbit_unstable :
    schwV1 2 50 10 = 0 ∧ schwV2 2 50 10 < 0 := by
  decide

/-- Negative Control 5: An unequal-mass binary (`m1 = 3, m2 = 1`, `M = 4`) lies strictly below the
    equal-mass chirp-mass ceiling (`64 (m1 m2)^3 = 1728 < 4096 = M^6`)! -/
theorem neg_ctrl_unequal_mass_strictly_below_chirp_ceiling :
    64 * ((3 : Int) * 1) ^ 3 < (3 + 1) ^ 6 := by
  decide

/-- Negative Control 6: Breaking covariant Bianchi conservation (`a=1, ad=1, rho=2, rhod=1, p=0` ->
    `flrwBianchiRes = 7 ≠ 0`) creates a strictly non-zero Friedmann-Raychaudhuri evolution defect! -/
theorem neg_ctrl_broken_bianchi_breaks_friedmann_evolution :
    flrwBianchiRes 1 1 2 1 0 ≠ 0 ∧
    flrwFriedmannDot 1 1 (-1) 2 1 0 1 - 1 * flrwRaychaudhuriRes 1 (-1) 2 0 0 1 ≠ 0 := by
  decide

end PhysCosmoAstro
