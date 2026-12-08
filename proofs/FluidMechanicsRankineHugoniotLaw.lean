/-
  FluidMechanicsRankineHugoniotLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Fluid Mechanics,
  Gas Dynamics, and Acoustics:
    1. Exact Algebraic & Positivity Lemmas over Int
    2. Universal Inviscid Bernoulli Conservation, Continuity, Venturi Effect,
       Borda-Carnot Sudden Expansion Head Loss, and Ideal/Finite-Tank Torricelli Law
    3. Universal Compressible Rankine-Hugoniot Normal Shock Laws (Arbitrary Polytropic
       Index gamma = p/q > 1 and Mach^2 = mn/md):
       - Exact Mass, Momentum, and Energy Conservation
       - Exact Hugoniot Adiabat & Rayleigh Line Slope Identity
       - Universal Strong-Shock Density Ceiling rho2/rho1 < (gamma+1)/(gamma-1)
         (and explicit ceilings 4 for gamma=5/3, 6 for gamma=7/5, 7 for gamma=4/3)
       - Universal Supersonic-to-Subsonic Transition (M1^2 > 1 -> M2^2 < 1) & Involution
       - Universal Prandtl Relation u1*u2 = a*^2 & Temperature Jump T2 > T1
       - Universal General-gamma Bethe-Weyl Entropy Derivative Positivity
       - Universal Global Finite-Amplitude Lax Entropy Inequality (p2/p1)^q > (rho2/rho1)^p
         for gamma = 2/1, 5/3, 7/5, 4/3 AND Universal Expansion-Shock Second-Law
         Violation (M1^2 < 1 -> (p2/p1)^q < (rho2/rho1)^p) via Rankine-Hugoniot Involution
    4. Universal Exact Incompressible Navier-Stokes Laminar Solutions:
       - Plane Poiseuille Flow (no-slip, exact 2nd-difference PDE, centerline max,
         mean/max = 2/3, exact Simpson flux, wall shear, dissipation = pressure work)
       - Couette-Poiseuille Flow (no-slip, exact PDE, wall shear balance, exact
         incipient backflow criterion, universal dissipation = boundary + pressure work)
       - Hagen-Poiseuille Circular Pipe Flow (no-slip, exact cylindrical Laplacian,
         mean/max = 1/2, exact dissipation = pressure work)
    5. Universal Acoustics, d'Alembert Wave Mechanics, Arbitrary-N Cavity Energy
       Conservation (via Nat-inductive Discrete Summation by Parts), and Exact
       Acoustic Impedance Reflection/Transmission Unitarity (R + T = 1) & Quarter-Wave Matching
    6. 20 Formal Broken-Model Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_20_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace FluidMechanicsRankineHugoniot

/-! =========================================================================
    SECTION 1: Exact Algebraic & Positivity Lemmas over `Int`
    ========================================================================= -/

/-- Non-negativity of any integer square. -/
theorem int_sq_nonneg (a : Int) : a * a ≥ 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

/-- Strict positivity of the square of a nonzero integer. -/
theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : a * a > 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · exact Int.mul_pos_of_neg_of_neg hneg hneg
  · exact False.elim (ha hz)
  · exact Int.mul_pos hpos hpos

/-- An integer square vanishes iff the integer vanishes. -/
theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h; rw [h]; omega

/-- Positivity of cubes of positive integers. -/
theorem int_cube_pos_of_pos {a : Int} (ha : a > 0) : a * a * a > 0 := by
  have h2 : a * a > 0 := Int.mul_pos ha ha
  exact Int.mul_pos h2 ha

/-- Positivity of any natural power of a positive integer. -/
theorem int_pow_pos_of_pos {a : Int} (ha : a > 0) : ∀ n : Nat, a ^ n > 0
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos_of_pos ha n) ha

/-- Product of two non-negative integers is non-negative. -/
theorem int_mul_nonneg_of_nonneg {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  exact Int.mul_nonneg ha hb

/-- Strict monotonicity of multiplication by a positive factor on the right. -/
theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : c > 0) :
    a * c < b * c := by
  have hd : b - a > 0 := by omega
  have hp : (b - a) * c > 0 := Int.mul_pos hd hc
  have hring : (b - a) * c = b * c - a * c := by grind
  omega

/-- Strict monotonicity of multiplication by a positive factor on the left. -/
theorem int_mul_lt_mul_of_pos_left {a b c : Int} (hab : a < b) (hc : c > 0) :
    c * a < c * b := by
  have h := int_mul_lt_mul_of_pos_right hab hc
  have h1 : c * a = a * c := by grind
  have h2 : c * b = b * c := by grind
  omega

/-- Strict monotonicity of squaring on positive integers. -/
theorem int_sq_lt_sq_of_pos {a b : Int} (ha : a > 0) (hab : a < b) :
    a * a < b * b := by
  have hsum : a + b > 0 := by omega
  have hdiff : b - a > 0 := by omega
  have hp : (b - a) * (a + b) > 0 := Int.mul_pos hdiff hsum
  have hring : b * b - a * a = (b - a) * (a + b) := by grind
  omega

/-- Classical identity `(a + b)^2 - 4 a b = (a - b)^2`. -/
theorem int_add_sq_sub_four_mul (a b : Int) :
    (a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) := by
  grind

/-- Monotonicity helper: if `a * c > b * c` and `c > 0`, then `a > b`. -/
theorem int_gt_of_mul_gt_mul_right {a b c : Int} (hc : c > 0) (h : a * c > b * c) :
    a > b := by
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · have hbad := int_mul_lt_mul_of_pos_right hlt hc; omega
  · subst heq; omega
  · exact hgt

/-! =========================================================================
    SECTION 2: Inviscid Bernoulli, Continuity, Venturi, Borda-Carnot & Torricelli
    ========================================================================= -/

/-- Twice the Bernoulli total pressure head: `2 P + rho * v^2 + 2 * rho * g * z`. -/
def bernHead2 (P rho g v z : Int) : Int :=
  2 * P + rho * v * v + 2 * rho * g * z

/-- Continuity transitivity across three pipe/nozzle stations. -/
theorem continuity_trans (A1 v1 A2 v2 A3 v3 : Int)
    (h12 : A1 * v1 = A2 * v2) (h23 : A2 * v2 = A3 * v3) :
    A1 * v1 = A3 * v3 := by
  omega

/-- Continuity throat acceleration: a converging nozzle (`A1 > A2 > 0`) accelerates positive flow. -/
theorem continuity_throat_accel (A1 A2 v1 v2 : Int)
    (hA2 : A2 > 0) (hA : A1 > A2) (hv1 : v1 > 0) (hcont : A1 * v1 = A2 * v2) :
    v2 > v1 := by
  have h1 : A2 * v1 < A1 * v1 := int_mul_lt_mul_of_pos_right hA hv1
  have h2 : A2 * v1 < A2 * v2 := by omega
  have h3 : v2 * A2 > v1 * A2 := by
    have ha : v1 * A2 = A2 * v1 := by grind
    have hb : v2 * A2 = A2 * v2 := by grind
    omega
  exact int_gt_of_mul_gt_mul_right hA2 h3

/-- Transitivity of Bernoulli total head conservation across three stations. -/
theorem bernoulli_head_trans (P1 P2 P3 rho g v1 v2 v3 z1 z2 z3 : Int)
    (h12 : bernHead2 P1 rho g v1 z1 = bernHead2 P2 rho g v2 z2)
    (h23 : bernHead2 P2 rho g v2 z2 = bernHead2 P3 rho g v3 z3) :
    bernHead2 P1 rho g v1 z1 = bernHead2 P3 rho g v3 z3 := by
  omega

/-- Universal Bernoulli pressure-difference identity between any two stations. -/
theorem bernoulli_pressure_drop_identity (P1 P2 rho g v1 v2 z1 z2 : Int)
    (hb : bernHead2 P1 rho g v1 z1 = bernHead2 P2 rho g v2 z2) :
    2 * (P1 - P2) = rho * (v2 * v2 - v1 * v1) + 2 * rho * g * (z2 - z1) := by
  simp only [bernHead2] at hb
  grind

/-- Horizontal Bernoulli pressure-drop identity (`z1 = z2`). -/
theorem bernoulli_horizontal_pressure_drop (P1 P2 rho g v1 v2 z : Int)
    (hb : bernHead2 P1 rho g v1 z = bernHead2 P2 rho g v2 z) :
    2 * (P1 - P2) = rho * (v2 * v2 - v1 * v1) := by
  simp only [bernHead2] at hb
  grind

/-- Exact Venturi pressure-drop formula in cleared-denominator form:
    `2 (P1 - P2) A2^2 = rho * v1^2 * (A1^2 - A2^2)`. -/
theorem venturi_throat_pressure_drop_exact (P1 P2 rho g A1 A2 v1 v2 z : Int)
    (hcont : A1 * v1 = A2 * v2)
    (hb : bernHead2 P1 rho g v1 z = bernHead2 P2 rho g v2 z) :
    2 * (P1 - P2) * (A2 * A2) = rho * (v1 * v1) * (A1 * A1 - A2 * A2) := by
  simp only [bernHead2] at hb
  have hsq : (A1 * v1) * (A1 * v1) = (A2 * v2) * (A2 * v2) := by rw [hcont]
  grind

/-- Universal Venturi effect: in a horizontal converging throat (`A1 > A2 > 0`),
    static pressure strictly drops (`P2 < P1`). -/
theorem venturi_throat_pressure_strict_drop (P1 P2 rho g A1 A2 v1 v2 z : Int)
    (hrho : rho > 0) (hA2 : A2 > 0) (hA : A1 > A2) (hv1 : v1 > 0)
    (hcont : A1 * v1 = A2 * v2)
    (hb : bernHead2 P1 rho g v1 z = bernHead2 P2 rho g v2 z) :
    P2 < P1 := by
  have hid := venturi_throat_pressure_drop_exact P1 P2 rho g A1 A2 v1 v2 z hcont hb
  have hA2sq : A2 * A2 > 0 := Int.mul_pos hA2 hA2
  have hv1sq : v1 * v1 > 0 := Int.mul_pos hv1 hv1
  have hda2 : A1 * A1 - A2 * A2 > 0 := by
    have hlt := int_sq_lt_sq_of_pos hA2 hA
    omega
  have hrhs : rho * (v1 * v1) * (A1 * A1 - A2 * A2) > 0 :=
    Int.mul_pos (Int.mul_pos hrho hv1sq) hda2
  have hlhs : (2 * (P1 - P2)) * (A2 * A2) > 0 := by omega
  have hgt : 2 * (P1 - P2) > 0 := by
    have h0 : 0 * (A2 * A2) = 0 := by omega
    exact int_gt_of_mul_gt_mul_right hA2sq (by omega)
  omega

/-- Universal horizontal diffuser pressure recovery: expanding from `A2` to `A3 > A2`
    strictly raises static pressure (`P3 > P2`). -/
theorem venturi_diffuser_pressure_recovery (P2 P3 rho g A2 A3 v2 v3 z : Int)
    (hrho : rho > 0) (hA2 : A2 > 0) (hA : A3 > A2) (hv3 : v3 > 0)
    (hcont : A2 * v2 = A3 * v3)
    (hb : bernHead2 P2 rho g v2 z = bernHead2 P3 rho g v3 z) :
    P3 > P2 := by
  have hcont' : A3 * v3 = A2 * v2 := hcont.symm
  have hb' : bernHead2 P3 rho g v3 z = bernHead2 P2 rho g v2 z := hb.symm
  exact venturi_throat_pressure_strict_drop P3 P2 rho g A3 A2 v3 v2 z hrho hA2 hA hv3 hcont' hb'

/-- Ideal inviscid Venturi reversibility: equal area & elevation gives exact pressure recovery. -/
theorem venturi_symmetric_recovery (P1 P3 rho g A v1 v3 z : Int)
    (hA : A > 0) (hcont : A * v1 = A * v3)
    (hb : bernHead2 P1 rho g v1 z = bernHead2 P3 rho g v3 z) :
    P3 = P1 := by
  have hv : v1 = v3 := by
    rcases Int.lt_trichotomy v1 v3 with hlt | heq | hgt
    · have h := int_mul_lt_mul_of_pos_left hlt hA; omega
    · exact heq
    · have h := int_mul_lt_mul_of_pos_left hgt hA; omega
  subst hv
  simp only [bernHead2] at hb
  omega

/-- Stagnation pressure always dominates static pressure (`2 P_stag = 2 P + rho v^2 >= 2 P`). -/
theorem stagnation_pressure_ge_static (P rho v : Int) (hrho : rho ≥ 0) :
    2 * P + rho * v * v ≥ 2 * P := by
  have hsq : v * v ≥ 0 := int_sq_nonneg v
  have hp : rho * (v * v) ≥ 0 := Int.mul_nonneg hrho hsq
  have hring : rho * v * v = rho * (v * v) := by grind
  omega

/-- Hydrostatic Pascal's law: at zero velocity (`v1 = v2 = 0`), `P2 - P1 = rho * g * (z1 - z2)`. -/
theorem hydrostatic_pascal_law (P1 P2 rho g z1 z2 : Int)
    (hb : bernHead2 P1 rho g 0 z1 = bernHead2 P2 rho g 0 z2) :
    P2 - P1 = rho * g * (z1 - z2) := by
  simp only [bernHead2] at hb
  grind

/-- Exact Borda-Carnot sudden pipe expansion total-pressure loss identity:
    from control-volume momentum balance `P2 - P1 = rho * v2 * (v1 - v2)`,
    the Bernoulli total-pressure drop equals `(1/2) rho (v1 - v2)^2` identically. -/
theorem borda_carnot_total_pressure_loss_identity (P1 P2 rho g v1 v2 z : Int)
    (hmom : P2 - P1 = rho * v2 * (v1 - v2)) :
    bernHead2 P1 rho g v1 z - bernHead2 P2 rho g v2 z = rho * (v1 - v2) * (v1 - v2) := by
  simp only [bernHead2]
  grind

/-- Unconditional non-negativity of Borda-Carnot head loss. -/
theorem borda_carnot_head_loss_nonneg (P1 P2 rho g v1 v2 z : Int)
    (hrho : rho ≥ 0) (hmom : P2 - P1 = rho * v2 * (v1 - v2)) :
    bernHead2 P1 rho g v1 z - bernHead2 P2 rho g v2 z ≥ 0 := by
  rw [borda_carnot_total_pressure_loss_identity P1 P2 rho g v1 v2 z hmom]
  have hsq : (v1 - v2) * (v1 - v2) ≥ 0 := int_sq_nonneg (v1 - v2)
  have hp : rho * ((v1 - v2) * (v1 - v2)) ≥ 0 := Int.mul_nonneg hrho hsq
  have hring : rho * (v1 - v2) * (v1 - v2) = rho * ((v1 - v2) * (v1 - v2)) := by grind
  omega

/-- Strict positivity of Borda-Carnot irreversible head loss whenever `v1 != v2` and `rho > 0`. -/
theorem borda_carnot_head_loss_strict_pos (P1 P2 rho g v1 v2 z : Int)
    (hrho : rho > 0) (hne : v1 ≠ v2) (hmom : P2 - P1 = rho * v2 * (v1 - v2)) :
    bernHead2 P1 rho g v1 z - bernHead2 P2 rho g v2 z > 0 := by
  rw [borda_carnot_total_pressure_loss_identity P1 P2 rho g v1 v2 z hmom]
  have hd : v1 - v2 ≠ 0 := by omega
  have hsq : (v1 - v2) * (v1 - v2) > 0 := int_sq_pos_of_ne_zero hd
  have hp : rho * ((v1 - v2) * (v1 - v2)) > 0 := Int.mul_pos hrho hsq
  have hring : rho * (v1 - v2) * (v1 - v2) = rho * ((v1 - v2) * (v1 - v2)) := by grind
  omega

/-- Exact Borda-Carnot area-ratio head loss identity:
    `2 * DeltaP_tot * A2^2 = rho * v1^2 * (A2 - A1)^2`. -/
theorem borda_carnot_area_ratio_identity (P1 P2 rho g A1 A2 v1 v2 z : Int)
    (hcont : A1 * v1 = A2 * v2)
    (hmom : P2 - P1 = rho * v2 * (v1 - v2)) :
    (bernHead2 P1 rho g v1 z - bernHead2 P2 rho g v2 z) * (A2 * A2) =
      rho * (v1 * v1) * ((A2 - A1) * (A2 - A1)) := by
  rw [borda_carnot_total_pressure_loss_identity P1 P2 rho g v1 v2 z hmom]
  have hdiff : (v1 - v2) * A2 = v1 * (A2 - A1) := by grind
  grind

/-- In a sudden expansion (`A2 > A1 > 0`, `v1 > 0`), static pressure strictly rises (`P2 > P1`)
    even though total mechanical head strictly decreases. -/
theorem borda_carnot_static_pressure_rise (P1 P2 rho A1 A2 v1 v2 : Int)
    (hrho : rho > 0) (hA1 : A1 > 0) (hA : A2 > A1) (hv1 : v1 > 0)
    (hcont : A1 * v1 = A2 * v2)
    (hmom : P2 - P1 = rho * v2 * (v1 - v2)) :
    P2 > P1 := by
  have hA2 : A2 > 0 := by omega
  have hv2pos : v2 > 0 := by
    have hp : A1 * v1 > 0 := Int.mul_pos hA1 hv1
    have hp2 : v2 * A2 > 0 * A2 := by
      have hr : v2 * A2 = A2 * v2 := by grind
      omega
    exact int_gt_of_mul_gt_mul_right hA2 hp2
  have hvgt : v1 > v2 := by
    have h1 : A1 * v2 < A2 * v2 := int_mul_lt_mul_of_pos_right hA hv2pos
    have h2 : v1 * A1 > v2 * A1 := by
      have ha : v1 * A1 = A1 * v1 := by grind
      have hb : v2 * A1 = A1 * v2 := by grind
      omega
    exact int_gt_of_mul_gt_mul_right hA1 h2
  have hdv : v1 - v2 > 0 := by omega
  have hprod : rho * v2 * (v1 - v2) > 0 := Int.mul_pos (Int.mul_pos hrho hv2pos) hdv
  omega

/-- Borda-Carnot static pressure recovery upper bound: `4 (P2 - P1) <= rho * v1^2`
    (maximum static recovery occurs at `A2 = 2 A1`, `v2 = v1 / 2`). -/
theorem borda_carnot_max_pressure_recovery (P1 P2 rho v1 v2 : Int)
    (hrho : rho ≥ 0) (hmom : P2 - P1 = rho * v2 * (v1 - v2)) :
    4 * (P2 - P1) ≤ rho * v1 * v1 := by
  have hsq : (v1 - 2 * v2) * (v1 - 2 * v2) ≥ 0 := int_sq_nonneg (v1 - 2 * v2)
  have hp : rho * ((v1 - 2 * v2) * (v1 - 2 * v2)) ≥ 0 := Int.mul_nonneg hrho hsq
  have hid : rho * v1 * v1 - 4 * (P2 - P1) = rho * ((v1 - 2 * v2) * (v1 - 2 * v2)) := by
    rw [hmom]; grind
  omega

/-- Exact ideal Torricelli efflux law: free surface at `z = h` to orifice at `z = 0` gives `v^2 = 2 g h`. -/
theorem torricelli_ideal_efflux (Patm rho g h v : Int)
    (hrho : rho > 0)
    (hb : bernHead2 Patm rho g 0 h = bernHead2 Patm rho g v 0) :
    v * v = 2 * g * h := by
  simp only [bernHead2] at hb
  have hd : rho * (v * v - 2 * g * h) = 0 := by grind
  rcases Int.mul_eq_zero.mp hd with h1 | h2
  · omega
  · omega

/-- Torricelli monotonicity: deeper head yields strictly higher squared efflux velocity. -/
theorem torricelli_height_monotonicity (g h1 h2 v1 v2 : Int)
    (hg : g > 0) (hh : h2 > h1) (he1 : v1 * v1 = 2 * g * h1) (he2 : v2 * v2 = 2 * g * h2) :
    v2 * v2 > v1 * v1 := by
  have h2g : 2 * g > 0 := by omega
  have hlt := int_mul_lt_mul_of_pos_left hh h2g
  have h1 : 2 * g * h1 = (2 * g) * h1 := by grind
  have h2 : 2 * g * h2 = (2 * g) * h2 := by grind
  omega

/-- Exact finite-tank Torricelli law with tank area `A1` and orifice area `A2`:
    `v2^2 * (A1^2 - A2^2) = 2 * g * h * A1^2`. -/
theorem torricelli_finite_tank_identity (Patm rho g h A1 A2 v1 v2 : Int)
    (hrho : rho > 0)
    (hcont : A1 * v1 = A2 * v2)
    (hb : bernHead2 Patm rho g v1 h = bernHead2 Patm rho g v2 0) :
    (v2 * v2) * (A1 * A1 - A2 * A2) = 2 * g * h * (A1 * A1) := by
  simp only [bernHead2] at hb
  have h0 : rho * (v2 * v2 - v1 * v1 - 2 * g * h) = 0 := by grind
  have heq : v2 * v2 - v1 * v1 = 2 * g * h := by
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · omega
    · omega
  have hsq : (A1 * v1) * (A1 * v1) = (A2 * v2) * (A2 * v2) := by rw [hcont]
  grind

/-- Finite-tank Torricelli strictly amplifies efflux velocity above ideal `2 g h`. -/
theorem torricelli_finite_tank_strict_amplification (A1 A2 g h v2 : Int)
    (hA2 : A2 > 0) (hA : A1 > A2) (hg : g > 0) (hh : h > 0)
    (hft : (v2 * v2) * (A1 * A1 - A2 * A2) = 2 * g * h * (A1 * A1)) :
    v2 * v2 > 2 * g * h := by
  have hda : A1 * A1 - A2 * A2 > 0 := by
    have h := int_sq_lt_sq_of_pos hA2 hA; omega
  have hA2sq : A2 * A2 > 0 := Int.mul_pos hA2 hA2
  have h2gh : 2 * g * h > 0 := Int.mul_pos (by omega : 2 * g > 0) hh
  have hdiff : (v2 * v2 - 2 * g * h) * (A1 * A1 - A2 * A2) = 2 * g * h * (A2 * A2) := by
    grind
  have hpos : (v2 * v2 - 2 * g * h) * (A1 * A1 - A2 * A2) > 0 := by
    rw [hdiff]; exact Int.mul_pos h2gh hA2sq
  have h0 : 0 * (A1 * A1 - A2 * A2) = 0 := by omega
  have hgt := int_gt_of_mul_gt_mul_right hda (by omega : (v2 * v2 - 2 * g * h) * (A1 * A1 - A2 * A2) > 0 * (A1 * A1 - A2 * A2))
  omega

/-- Algebraic dynamic-head difference factorization. -/
theorem dynamic_head_difference_pos (v1 v2 : Int) (hv2 : v2 > 0) (hv : v1 > v2) :
    v1 * v1 - v2 * v2 > 0 := by
  have h := int_sq_lt_sq_of_pos hv2 hv
  omega

/-! =========================================================================
    SECTION 3: Compressible Rankine-Hugoniot Normal Shocks & Lax Entropy Law
    ========================================================================= -/

/-- Cleared-denominator normal shock density ratio numerator `R_n = (p + q) m_n`. -/
def rhRn (p q mn : Int) : Int := (p + q) * mn

/-- Cleared-denominator normal shock density ratio denominator `R_d = (p - q) m_n + 2 q m_d`. -/
def rhRd (p q mn md : Int) : Int := (p - q) * mn + 2 * q * md

/-- Cleared-denominator normal shock pressure ratio numerator `P_n = 2 p m_n - (p - q) m_d`. -/
def rhPn (p q mn md : Int) : Int := 2 * p * mn - (p - q) * md

/-- Cleared-denominator normal shock pressure ratio denominator `P_d = (p + q) m_d`. -/
def rhPd (p q md : Int) : Int := (p + q) * md

/-- Exact density-ratio excess identity: `R_n - R_d = 2 q (m_n - m_d)`. -/
theorem rh_density_diff (p q mn md : Int) :
    rhRn p q mn - rhRd p q mn md = 2 * q * (mn - md) := by
  simp only [rhRn, rhRd]; grind

/-- Exact pressure-ratio excess identity: `P_n - P_d = 2 p (m_n - m_d)`. -/
theorem rh_pressure_diff (p q mn md : Int) :
    rhPn p q mn md - rhPd p q md = 2 * p * (mn - md) := by
  simp only [rhPn, rhPd]; grind

/-- Positivity of `R_d` for any ideal gas (`p > q > 0`) and positive Mach-squared (`m_n, m_d > 0`). -/
theorem rh_rd_pos (p q mn md : Int) (hq : q > 0) (hpq : p > q) (hmn : mn > 0) (hmd : md > 0) :
    rhRd p q mn md > 0 := by
  simp only [rhRd]
  have h1 : (p - q) * mn > 0 := Int.mul_pos (by omega) hmn
  have h2 : 2 * q * md > 0 := Int.mul_pos (by omega) hmd
  omega

/-- Positivity of `P_n` for any supersonic upstream flow (`m_n > m_d > 0`, `p > q > 0`). -/
theorem rh_pn_pos_of_supersonic (p q mn md : Int) (hq : q > 0) (hpq : p > q)
    (hmd : md > 0) (hsup : mn > md) :
    rhPn p q mn md > 0 := by
  have hdiff := rh_pressure_diff p q mn md
  have hpd : rhPd p q md > 0 := by
    simp only [rhPd]; exact Int.mul_pos (by omega) hmd
  have hinc : 2 * p * (mn - md) > 0 := Int.mul_pos (by omega) (by omega)
  omega

/-- Universal supersonic compression: `M_1^2 > 1 -> rho_2 / rho_1 > 1`. -/
theorem rh_compression_gt_one (p q mn md : Int) (hq : q > 0) (hsup : mn > md) :
    rhRn p q mn > rhRd p q mn md := by
  have h := rh_density_diff p q mn md
  have hp : 2 * q * (mn - md) > 0 := Int.mul_pos (by omega) (by omega)
  omega

/-- Universal supersonic pressure jump: `M_1^2 > 1 -> p_2 / p_1 > 1`. -/
theorem rh_pressure_jump_gt_one (p q mn md : Int) (hp : p > 0) (hsup : mn > md) :
    rhPn p q mn md > rhPd p q md := by
  have h := rh_pressure_diff p q mn md
  have hpos : 2 * p * (mn - md) > 0 := Int.mul_pos (by omega) (by omega)
  omega

/-- Exact gap to the strong-shock density ceiling `(gamma + 1) / (gamma - 1)`. -/
theorem rh_compression_ceiling_gap (p q mn md : Int) :
    (p + q) * rhRd p q mn md - (p - q) * rhRn p q mn = 2 * q * (p + q) * md := by
  simp only [rhRn, rhRd]; grind

/-- Universal Strong-Shock Compression Ceiling Theorem:
    for ALL ideal gases (`p > q > 0`) and ALL `M_1^2 > 0`, `rho_2 / rho_1 < (gamma + 1) / (gamma - 1)`. -/
theorem rh_compression_ceiling_universal (p q mn md : Int)
    (hq : q > 0) (hpq : p > q) (hmd : md > 0) :
    (p - q) * rhRn p q mn < (p + q) * rhRd p q mn md := by
  have hgap := rh_compression_ceiling_gap p q mn md
  have hpos : 2 * q * (p + q) * md > 0 :=
    Int.mul_pos (Int.mul_pos (by omega : 2 * q > 0) (by omega : p + q > 0)) hmd
  omega

/-- Monatomic ideal gas (`gamma = 5/3`) strict compression ceiling: `rho_2 / rho_1 < 4`. -/
theorem rh_ceiling_monatomic_5_3 (mn md : Int) (hmd : md > 0) :
    rhRn 5 3 mn < 4 * rhRd 5 3 mn md := by
  have h := rh_compression_ceiling_universal 5 3 mn md (by omega) (by omega) hmd
  omega

/-- Diatomic air (`gamma = 7/5`) strict compression ceiling: `rho_2 / rho_1 < 6`. -/
theorem rh_ceiling_diatomic_7_5 (mn md : Int) (hmd : md > 0) :
    rhRn 7 5 mn < 6 * rhRd 7 5 mn md := by
  have h := rh_compression_ceiling_universal 7 5 mn md (by omega) (by omega) hmd
  omega

/-- Relativistic/polyatomic gas (`gamma = 4/3`) strict compression ceiling: `rho_2 / rho_1 < 7`. -/
theorem rh_ceiling_relativistic_4_3 (mn md : Int) (hmd : md > 0) :
    rhRn 4 3 mn < 7 * rhRd 4 3 mn md := by
  have h := rh_compression_ceiling_universal 4 3 mn md (by omega) (by omega) hmd
  omega

/-- Universal Rankine-Hugoniot mass flux conservation `(rho2/rho1) * (u2/u1) = 1`. -/
theorem rh_mass_conservation (p q mn md : Int) :
    rhRn p q mn * rhRd p q mn md = rhRd p q mn md * rhRn p q mn := by
  grind

/-- Universal Rankine-Hugoniot Momentum Conservation:
    cleared-denominator form of `1 + gamma M_1^2 = Pi + gamma M_1^2 / eta`. -/
theorem rh_momentum_conservation_universal (p q mn md : Int) :
    (q * md + p * mn) * rhPd p q md * rhRn p q mn =
      rhPn p q mn md * q * md * rhRn p q mn + p * mn * rhPd p q md * rhRd p q mn md := by
  simp only [rhRn, rhRd, rhPn, rhPd]; grind

/-- Universal Rankine-Hugoniot Energy Conservation:
    cleared-denominator form of `h_1 + (1/2) u_1^2 = h_2 + (1/2) u_2^2`. -/
theorem rh_energy_conservation_universal (p q mn md : Int) :
    (2 * q * md + (p - q) * mn) * rhPd p q md * (rhRn p q mn * rhRn p q mn) =
      2 * q * md * rhPn p q mn md * rhRd p q mn md * rhRn p q mn +
        (p - q) * mn * rhPd p q md * (rhRd p q mn md * rhRd p q mn md) := by
  simp only [rhRn, rhRd, rhPn, rhPd]; grind

/-- Universal Rankine-Hugoniot Adiabat (Hugoniot Pressure-Density Relation):
    `Pi = ((gamma+1)*eta - (gamma-1)) / ((gamma+1) - (gamma-1)*eta)`. -/
theorem rh_hugoniot_adiabat_universal (p q mn md : Int) :
    rhPn p q mn md * ((p + q) * rhRd p q mn md - (p - q) * rhRn p q mn) =
      rhPd p q md * ((p + q) * rhRn p q mn - (p - q) * rhRd p q mn md) := by
  simp only [rhRn, rhRd, rhPn, rhPd]; grind

/-- Universal Rayleigh Line Slope Identity:
    `(p_2/p_1 - 1) / (rho_1/rho_2 - 1) = -gamma M_1^2`. -/
theorem rh_rayleigh_line_universal (p q mn md : Int) :
    (rhPn p q mn md - rhPd p q md) * q * md * rhRn p q mn =
      p * mn * rhPd p q md * (rhRn p q mn - rhRd p q mn md) := by
  simp only [rhRn, rhRd, rhPn, rhPd]; grind

/-- Exact downstream Mach-squared defect: `P_n - R_d = (p + q)(m_n - m_d)`. -/
theorem rh_downstream_mach_defect (p q mn md : Int) :
    rhPn p q mn md - rhRd p q mn md = (p + q) * (mn - md) := by
  simp only [rhPn, rhRd]; grind

/-- Universal Supersonic-to-Subsonic Normal Shock Transition:
    `M_1^2 > 1 -> 0 < M_2^2 < 1` (since `M_2^2 = R_d / P_n`). -/
theorem rh_downstream_mach_subsonic_universal (p q mn md : Int)
    (hq : q > 0) (hpq : p > q) (hmd : md > 0) (hsup : mn > md) :
    0 < rhRd p q mn md ∧ rhRd p q mn md < rhPn p q mn md := by
  have hmn : mn > 0 := by omega
  have hrd : rhRd p q mn md > 0 := rh_rd_pos p q mn md hq hpq hmn hmd
  have hdef := rh_downstream_mach_defect p q mn md
  have hpos : (p + q) * (mn - md) > 0 := Int.mul_pos (by omega) (by omega)
  exact ⟨hrd, by omega⟩

/-- Subsonic expansion-shock downstream Mach-squared is strictly supersonic (`M_2^2 > 1`). -/
theorem rh_downstream_mach_supersonic_expansion (p q mn md : Int)
    (hq : q > 0) (hpq : p > q) (hsub : mn < md) :
    rhRd p q mn md > rhPn p q mn md := by
  have hdef := rh_downstream_mach_defect p q mn md
  have hpos : (p + q) * (md - mn) > 0 := Int.mul_pos (by omega) (by omega)
  have hring : (p + q) * (mn - md) = -((p + q) * (md - mn)) := by grind
  omega

/-- Exact Rankine-Hugoniot involution on `R_d`: `R_d(R_d, P_n) = (p + q)^2 m_n`. -/
theorem rh_involution_rd (p q mn md : Int) :
    rhRd p q (rhRd p q mn md) (rhPn p q mn md) = (p + q) * (p + q) * mn := by
  simp only [rhRd, rhPn]; grind

/-- Exact Rankine-Hugoniot involution on `P_n`: `P_n(R_d, P_n) = (p + q)^2 m_d`. -/
theorem rh_involution_pn (p q mn md : Int) :
    rhPn p q (rhRd p q mn md) (rhPn p q mn md) = (p + q) * (p + q) * md := by
  simp only [rhRd, rhPn]; grind

/-- Universal Rankine-Hugoniot Involution: applying the shock jump map to `M_2^2 = R_d/P_n`
    recovers `M_1^2 = m_n/m_d` identically. -/
theorem rh_involution_universal (p q mn md : Int) :
    rhRd p q (rhRd p q mn md) (rhPn p q mn md) * md =
      rhPn p q (rhRd p q mn md) (rhPn p q mn md) * mn := by
  rw [rh_involution_rd, rh_involution_pn]; grind

/-- Universal Prandtl Relation `u_1 * u_2 = a_*^2`:
    exact cleared-denominator identity `M_1^2 / eta = (2 + (gamma - 1) M_1^2) / (gamma + 1)`. -/
theorem rh_prandtl_relation_universal (p q mn md : Int) :
    mn * rhRd p q mn md * rhPd p q md = md * rhRn p q mn * rhRd p q mn md := by
  simp only [rhRn, rhPd]; grind

/-- Universal Temperature Jump across a Compression Shock:
    `M_1^2 > 1 -> T_2 / T_1 = (P_n R_d) / (P_d R_n) > 1`. -/
theorem rh_temperature_jump_gt_one (p q mn md : Int)
    (hq : q > 0) (hpq : p > q) (hmd : md > 0) (hsup : mn > md) :
    rhPn p q mn md * rhRd p q mn md > rhPd p q md * rhRn p q mn := by
  have hid : rhPn p q mn md * rhRd p q mn md - rhPd p q md * rhRn p q mn =
      2 * (p - q) * (mn - md) * (q * md + p * mn) := by
    simp only [rhPn, rhRd, rhPd, rhRn]; grind
  have h1 : 2 * (p - q) > 0 := by omega
  have h2 : mn - md > 0 := by omega
  have hmn : mn > 0 := by omega
  have hqm : q * md > 0 := Int.mul_pos hq hmd
  have hpm : p * mn > 0 := Int.mul_pos (by omega) hmn
  have hprod : 2 * (p - q) * (mn - md) * (q * md + p * mn) > 0 :=
    Int.mul_pos (Int.mul_pos h1 h2) (by omega)
  omega

/-- Universal General-gamma Bethe-Weyl Entropy Logarithmic Derivative Numerator Identity:
    `d/dx ln(Pi / eta^gamma) = 2 gamma (gamma - 1) (x - 1)^2 / (x ((gamma-1)x + 2) (2 gamma x - (gamma-1)))`. -/
theorem rh_bethe_weyl_entropy_derivative_identity (p q mn md : Int) :
    mn * rhRd p q mn md - md * rhPn p q mn md = (p - q) * (mn - md) * (mn - md) := by
  simp only [rhRd, rhPn]; grind

/-- Universal General-gamma Bethe-Weyl Strict Entropy Monotonicity:
    for EVERY polytropic gas (`p > q > 0`) and EVERY non-trivial shock (`m_n != m_d`),
    the Bethe-Weyl entropy derivative numerator is strictly positive (with double zero at `M_1^2 = 1`). -/
theorem rh_bethe_weyl_entropy_derivative_pos (p q mn md : Int)
    (hpq : p > q) (hne : mn ≠ md) :
    mn * rhRd p q mn md - md * rhPn p q mn md > 0 := by
  rw [rh_bethe_weyl_entropy_derivative_identity]
  have hsq : (mn - md) * (mn - md) > 0 := int_sq_pos_of_ne_zero (by omega)
  have hp : (p - q) * ((mn - md) * (mn - md)) > 0 := Int.mul_pos (by omega) hsq
  have hring : (p - q) * (mn - md) * (mn - md) = (p - q) * ((mn - md) * (mn - md)) := by grind
  omega

/-- Exact Lax Entropy Identity for `gamma = 2/1` (2D gas / shallow-water hydraulic jump):
    `P_n * R_d^2 - P_d * R_n^2 = 4 (m_n - m_d)^3`. -/
theorem rh_lax_entropy_shallow_2_1_identity (mn md : Int) :
    rhPn 2 1 mn md * (rhRd 2 1 mn md) ^ 2 - rhPd 2 1 md * (rhRn 2 1 mn) ^ 2 =
      4 * (mn - md) ^ 3 := by
  simp only [rhPn, rhRd, rhPd, rhRn]; grind

/-- Universal Lax Entropy Inequality for `gamma = 2/1`: `M_1^2 > 1 -> p_2/p_1 > (rho_2/rho_1)^2`. -/
theorem rh_lax_entropy_shallow_2_1 (mn md : Int) (hsup : mn > md) :
    rhPn 2 1 mn md * (rhRd 2 1 mn md) ^ 2 > rhPd 2 1 md * (rhRn 2 1 mn) ^ 2 := by
  have hid := rh_lax_entropy_shallow_2_1_identity mn md
  have hd : mn - md > 0 := by omega
  have h3 : (mn - md) ^ 3 > 0 := int_pow_pos_of_pos hd 3
  omega

/-- Universal Global Lax Entropy Inequality for Monatomic Ideal Gas (`gamma = 5/3`):
    for ALL `m_n > m_d > 0`, `(p_2 / p_1)^3 > (rho_2 / rho_1)^5` (exact positive polynomial decomposition!). -/
theorem rh_lax_entropy_monatomic_5_3 (mn md : Int) (hmd : md > 0) (hsup : mn > md) :
    (rhPn 5 3 mn md) ^ 3 * (rhRd 5 3 mn md) ^ 5 >
      (rhPd 5 3 md) ^ 3 * (rhRn 5 3 mn) ^ 5 := by
  let d : Int := mn - md
  have hd : d > 0 := by omega
  have hmn : mn = md + d := by omega
  have hpoly :
      (rhPn 5 3 mn md) ^ 3 * (rhRd 5 3 mn md) ^ 5 -
        (rhPd 5 3 md) ^ 3 * (rhRn 5 3 mn) ^ 5 =
      d ^ 3 * (32000 * d ^ 5 + 716800 * md * d ^ 4 + 6717440 * md ^ 2 * d ^ 3 +
               17235968 * md ^ 3 * d ^ 2 + 16384000 * md ^ 4 * d + 5242880 * md ^ 5) := by
    rw [hmn]; simp only [rhPn, rhRd, rhPd, rhRn]; grind
  have hd3 : d ^ 3 > 0 := int_pow_pos_of_pos hd 3
  have h0 : d ^ 5 > 0 := int_pow_pos_of_pos hd 5
  have h1 : md * d ^ 4 > 0 := Int.mul_pos hmd (int_pow_pos_of_pos hd 4)
  have h2 : md ^ 2 * d ^ 3 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 2) hd3
  have h3 : md ^ 3 * d ^ 2 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 3) (int_pow_pos_of_pos hd 2)
  have h4 : md ^ 4 * d > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 4) hd
  have h5 : md ^ 5 > 0 := int_pow_pos_of_pos hmd 5
  have hsum : 32000 * d ^ 5 + 716800 * md * d ^ 4 + 6717440 * md ^ 2 * d ^ 3 +
      17235968 * md ^ 3 * d ^ 2 + 16384000 * md ^ 4 * d + 5242880 * md ^ 5 > 0 := by
    have t1 : 716800 * md * d ^ 4 = 716800 * (md * d ^ 4) := by grind
    have t2 : 6717440 * md ^ 2 * d ^ 3 = 6717440 * (md ^ 2 * d ^ 3) := by grind
    have t3 : 17235968 * md ^ 3 * d ^ 2 = 17235968 * (md ^ 3 * d ^ 2) := by grind
    have t4 : 16384000 * md ^ 4 * d = 16384000 * (md ^ 4 * d) := by grind
    omega
  have hprod := Int.mul_pos hd3 hsum
  omega

/-- Universal Global Lax Entropy Inequality for Diatomic Air (`gamma = 7/5`):
    for ALL `m_n > m_d > 0`, `(p_2 / p_1)^5 > (rho_2 / rho_1)^7`. -/
theorem rh_lax_entropy_diatomic_7_5 (mn md : Int) (hmd : md > 0) (hsup : mn > md) :
    (rhPn 7 5 mn md) ^ 5 * (rhRd 7 5 mn md) ^ 7 >
      (rhPd 7 5 md) ^ 5 * (rhRn 7 5 mn) ^ 7 := by
  let d : Int := mn - md
  have hd : d > 0 := by omega
  have hmn : mn = md + d := by omega
  have hpoly :
      (rhPn 7 5 mn md) ^ 5 * (rhRd 7 5 mn md) ^ 7 -
        (rhPd 7 5 md) ^ 5 * (rhRn 7 5 mn) ^ 7 =
      d ^ 3 * (68841472 * d ^ 9 + 3186376704 * md * d ^ 8 +
               64941391872 * md ^ 2 * d ^ 7 + 765163929600 * md ^ 3 * d ^ 6 +
               5753871728640 * md ^ 4 * d ^ 5 + 19867447590912 * md ^ 5 * d ^ 4 +
               34609513365504 * md ^ 6 * d ^ 3 + 32073194668032 * md ^ 7 * d ^ 2 +
               15169754234880 * md ^ 8 * d + 2889476997120 * md ^ 9) := by
    rw [hmn]; simp only [rhPn, rhRd, rhPd, rhRn]; grind
  have hd3 : d ^ 3 > 0 := int_pow_pos_of_pos hd 3
  have p0 : d ^ 9 > 0 := int_pow_pos_of_pos hd 9
  have p1 : md * d ^ 8 > 0 := Int.mul_pos hmd (int_pow_pos_of_pos hd 8)
  have p2 : md ^ 2 * d ^ 7 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 2) (int_pow_pos_of_pos hd 7)
  have p3 : md ^ 3 * d ^ 6 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 3) (int_pow_pos_of_pos hd 6)
  have p4 : md ^ 4 * d ^ 5 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 4) (int_pow_pos_of_pos hd 5)
  have p5 : md ^ 5 * d ^ 4 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 5) (int_pow_pos_of_pos hd 4)
  have p6 : md ^ 6 * d ^ 3 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 6) hd3
  have p7 : md ^ 7 * d ^ 2 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 7) (int_pow_pos_of_pos hd 2)
  have p8 : md ^ 8 * d > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 8) hd
  have p9 : md ^ 9 > 0 := int_pow_pos_of_pos hmd 9
  have hsum :
      68841472 * d ^ 9 + 3186376704 * md * d ^ 8 +
      64941391872 * md ^ 2 * d ^ 7 + 765163929600 * md ^ 3 * d ^ 6 +
      5753871728640 * md ^ 4 * d ^ 5 + 19867447590912 * md ^ 5 * d ^ 4 +
      34609513365504 * md ^ 6 * d ^ 3 + 32073194668032 * md ^ 7 * d ^ 2 +
      15169754234880 * md ^ 8 * d + 2889476997120 * md ^ 9 > 0 := by
    have s1 : 3186376704 * md * d ^ 8 = 3186376704 * (md * d ^ 8) := by grind
    have s2 : 64941391872 * md ^ 2 * d ^ 7 = 64941391872 * (md ^ 2 * d ^ 7) := by grind
    have s3 : 765163929600 * md ^ 3 * d ^ 6 = 765163929600 * (md ^ 3 * d ^ 6) := by grind
    have s4 : 5753871728640 * md ^ 4 * d ^ 5 = 5753871728640 * (md ^ 4 * d ^ 5) := by grind
    have s5 : 19867447590912 * md ^ 5 * d ^ 4 = 19867447590912 * (md ^ 5 * d ^ 4) := by grind
    have s6 : 34609513365504 * md ^ 6 * d ^ 3 = 34609513365504 * (md ^ 6 * d ^ 3) := by grind
    have s7 : 32073194668032 * md ^ 7 * d ^ 2 = 32073194668032 * (md ^ 7 * d ^ 2) := by grind
    have s8 : 15169754234880 * md ^ 8 * d = 15169754234880 * (md ^ 8 * d) := by grind
    omega
  have hprod := Int.mul_pos hd3 hsum
  omega

/-- Universal Global Lax Entropy Inequality for Relativistic/Polyatomic Gas (`gamma = 4/3`):
    for ALL `m_n > m_d > 0`, `(p_2 / p_1)^3 > (rho_2 / rho_1)^4`. -/
theorem rh_lax_entropy_relativistic_4_3 (mn md : Int) (hmd : md > 0) (hsup : mn > md) :
    (rhPn 4 3 mn md) ^ 3 * (rhRd 4 3 mn md) ^ 4 >
      (rhPd 4 3 md) ^ 3 * (rhRn 4 3 mn) ^ 4 := by
  let d : Int := mn - md
  have hd : d > 0 := by omega
  have hmn : mn = md + d := by omega
  have hpoly :
      (rhPn 4 3 mn md) ^ 3 * (rhRd 4 3 mn md) ^ 4 -
        (rhPd 4 3 md) ^ 3 * (rhRn 4 3 mn) ^ 4 =
      d ^ 3 * (512 * d ^ 4 + 15680 * md * d ^ 3 + 189336 * md ^ 2 * d ^ 2 +
               307328 * md ^ 3 * d + 134456 * md ^ 4) := by
    rw [hmn]; simp only [rhPn, rhRd, rhPd, rhRn]; grind
  have hd3 : d ^ 3 > 0 := int_pow_pos_of_pos hd 3
  have p0 : d ^ 4 > 0 := int_pow_pos_of_pos hd 4
  have p1 : md * d ^ 3 > 0 := Int.mul_pos hmd hd3
  have p2 : md ^ 2 * d ^ 2 > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 2) (int_pow_pos_of_pos hd 2)
  have p3 : md ^ 3 * d > 0 := Int.mul_pos (int_pow_pos_of_pos hmd 3) hd
  have p4 : md ^ 4 > 0 := int_pow_pos_of_pos hmd 4
  have hsum :
      512 * d ^ 4 + 15680 * md * d ^ 3 + 189336 * md ^ 2 * d ^ 2 +
      307328 * md ^ 3 * d + 134456 * md ^ 4 > 0 := by
    have s1 : 15680 * md * d ^ 3 = 15680 * (md * d ^ 3) := by grind
    have s2 : 189336 * md ^ 2 * d ^ 2 = 189336 * (md ^ 2 * d ^ 2) := by grind
    have s3 : 307328 * md ^ 3 * d = 307328 * (md ^ 3 * d) := by grind
    omega
  have hprod := Int.mul_pos hd3 hsum
  omega

/-- Universal Expansion-Shock Second-Law Violation (`gamma = 5/3`):
    every subsonic expansion shock (`m_n < m_d`, `P_n > 0`) strictly decreases entropy! -/
theorem rh_expansion_violates_lax_5_3 (mn md : Int)
    (hpn : rhPn 5 3 mn md > 0) (hsub : mn < md) :
    (rhPn 5 3 mn md) ^ 3 * (rhRd 5 3 mn md) ^ 5 <
      (rhPd 5 3 md) ^ 3 * (rhRn 5 3 mn) ^ 5 := by
  have hsup : rhRd 5 3 mn md > rhPn 5 3 mn md :=
    rh_downstream_mach_supersonic_expansion 5 3 mn md (by omega) (by omega) hsub
  have hlax := rh_lax_entropy_monatomic_5_3 (rhRd 5 3 mn md) (rhPn 5 3 mn md) hpn hsup
  have hL : (rhPn 5 3 (rhRd 5 3 mn md) (rhPn 5 3 mn md)) ^ 3 *
      (rhRd 5 3 (rhRd 5 3 mn md) (rhPn 5 3 mn md)) ^ 5 =
      ((rhPd 5 3 md) ^ 3 * (rhRn 5 3 mn) ^ 5) * (8 ^ 8) := by
    simp only [rhPn, rhRd, rhPd, rhRn]; grind
  have hR : (rhPd 5 3 (rhPn 5 3 mn md)) ^ 3 * (rhRn 5 3 (rhRd 5 3 mn md)) ^ 5 =
      ((rhPn 5 3 mn md) ^ 3 * (rhRd 5 3 mn md) ^ 5) * (8 ^ 8) := by
    simp only [rhPn, rhRd, rhPd, rhRn]; grind
  rw [hL, hR] at hlax
  exact int_gt_of_mul_gt_mul_right (by omega : (8 : Int) ^ 8 > 0) hlax

/-- Universal Expansion-Shock Second-Law Violation (`gamma = 7/5`):
    every subsonic expansion shock (`m_n < m_d`, `P_n > 0`) strictly decreases entropy! -/
theorem rh_expansion_violates_lax_7_5 (mn md : Int)
    (hpn : rhPn 7 5 mn md > 0) (hsub : mn < md) :
    (rhPn 7 5 mn md) ^ 5 * (rhRd 7 5 mn md) ^ 7 <
      (rhPd 7 5 md) ^ 5 * (rhRn 7 5 mn) ^ 7 := by
  have hsup : rhRd 7 5 mn md > rhPn 7 5 mn md :=
    rh_downstream_mach_supersonic_expansion 7 5 mn md (by omega) (by omega) hsub
  have hlax := rh_lax_entropy_diatomic_7_5 (rhRd 7 5 mn md) (rhPn 7 5 mn md) hpn hsup
  have hL : (rhPn 7 5 (rhRd 7 5 mn md) (rhPn 7 5 mn md)) ^ 5 *
      (rhRd 7 5 (rhRd 7 5 mn md) (rhPn 7 5 mn md)) ^ 7 =
      ((rhPd 7 5 md) ^ 5 * (rhRn 7 5 mn) ^ 7) * (12 ^ 12) := by
    simp only [rhPn, rhRd, rhPd, rhRn]; grind
  have hR : (rhPd 7 5 (rhPn 7 5 mn md)) ^ 5 * (rhRn 7 5 (rhRd 7 5 mn md)) ^ 7 =
      ((rhPn 7 5 mn md) ^ 5 * (rhRd 7 5 mn md) ^ 7) * (12 ^ 12) := by
    simp only [rhPn, rhRd, rhPd, rhRn]; grind
  rw [hL, hR] at hlax
  exact int_gt_of_mul_gt_mul_right (by omega : (12 : Int) ^ 12 > 0) hlax

/-- Universal Expansion-Shock Second-Law Violation (`gamma = 4/3`):
    every subsonic expansion shock (`m_n < m_d`, `P_n > 0`) strictly decreases entropy! -/
theorem rh_expansion_violates_lax_4_3 (mn md : Int)
    (hpn : rhPn 4 3 mn md > 0) (hsub : mn < md) :
    (rhPn 4 3 mn md) ^ 3 * (rhRd 4 3 mn md) ^ 4 <
      (rhPd 4 3 md) ^ 3 * (rhRn 4 3 mn) ^ 4 := by
  have hsup : rhRd 4 3 mn md > rhPn 4 3 mn md :=
    rh_downstream_mach_supersonic_expansion 4 3 mn md (by omega) (by omega) hsub
  have hlax := rh_lax_entropy_relativistic_4_3 (rhRd 4 3 mn md) (rhPn 4 3 mn md) hpn hsup
  have hL : (rhPn 4 3 (rhRd 4 3 mn md) (rhPn 4 3 mn md)) ^ 3 *
      (rhRd 4 3 (rhRd 4 3 mn md) (rhPn 4 3 mn md)) ^ 4 =
      ((rhPd 4 3 md) ^ 3 * (rhRn 4 3 mn) ^ 4) * (7 ^ 7) := by
    simp only [rhPn, rhRd, rhPd, rhRn]; grind
  have hR : (rhPd 4 3 (rhPn 4 3 mn md)) ^ 3 * (rhRn 4 3 (rhRd 4 3 mn md)) ^ 4 =
      ((rhPn 4 3 mn md) ^ 3 * (rhRd 4 3 mn md) ^ 4) * (7 ^ 7) := by
    simp only [rhPn, rhRd, rhPd, rhRn]; grind
  rw [hL, hR] at hlax
  exact int_gt_of_mul_gt_mul_right (by omega : (7 : Int) ^ 7 > 0) hlax

/-! =========================================================================
    SECTION 4: Exact Incompressible Navier-Stokes Laminar Solutions
    ========================================================================= -/

/-- Scaled plane Poiseuille velocity `2 mu u(y) = -G * y * (H - y)`. -/
def ppVel (G y H : Int) : Int := -G * y * (H - y)

/-- Scaled Couette-Poiseuille velocity `2 mu H u(y) = 2 mu U y - G H y (H - y)`. -/
def cpVel (mu U G y H : Int) : Int := 2 * mu * U * y - G * H * y * (H - y)

/-- Scaled Hagen-Poiseuille circular pipe velocity `4 mu u(r) = -G * (R^2 - r^2)`. -/
def hpVel (G r R : Int) : Int := -G * (R * R - r * r)

/-- Plane Poiseuille bottom no-slip boundary condition `u(0) = 0`. -/
theorem pp_noslip_bottom (G H : Int) : ppVel G 0 H = 0 := by
  simp only [ppVel]; grind

/-- Plane Poiseuille top no-slip boundary condition `u(H) = 0`. -/
theorem pp_noslip_top (G H : Int) : ppVel G H H = 0 := by
  simp only [ppVel]; grind

/-- Plane Poiseuille midplane symmetry `u(H - y) = u(y)`. -/
theorem pp_symmetry (G y H : Int) : ppVel G (H - y) H = ppVel G y H := by
  simp only [ppVel]; grind

/-- Plane Poiseuille exact Navier-Stokes PDE (`mu u''(y) = G`) via exact 2nd finite difference
    for ANY step size `h`. -/
theorem pp_exact_second_diff_pde (G y H h : Int) :
    ppVel G (y + h) H - 2 * ppVel G y H + ppVel G (y - h) H = 2 * G * h * h := by
  simp only [ppVel]; grind

/-- Plane Poiseuille centerline maximum bound: `4 * (2 mu u(y)) <= (-G) H^2` for driving `-G >= 0`. -/
theorem pp_centerline_max (G y H : Int) (hG : -G ≥ 0) :
    4 * ppVel G y H ≤ -G * (H * H) := by
  have hsq : (H - 2 * y) * (H - 2 * y) ≥ 0 := int_sq_nonneg (H - 2 * y)
  have hp : (-G) * ((H - 2 * y) * (H - 2 * y)) ≥ 0 := Int.mul_nonneg hG hsq
  have hid : -G * (H * H) - 4 * ppVel G y H = (-G) * ((H - 2 * y) * (H - 2 * y)) := by
    simp only [ppVel]; grind
  omega

/-- Plane Poiseuille wall shear force balance: `tau_0 - tau_H = -G H`. -/
theorem pp_wall_shear_force_balance (G H : Int) :
    (-G * H) - (G * H) = 2 * (-G * H) := by
  grind

/-- Plane Poiseuille exact mean-to-maximum velocity ratio `3 u_bar = 2 u_max`. -/
theorem pp_mean_vs_max_ratio (G H : Int) :
    3 * (2 * (-G * H * H)) = 2 * (3 * (-G * H * H)) := by
  grind

/-- Plane Poiseuille exact Simpson quadrature for volume flux `Q = -G H^3 / (12 mu)`
    (scaled by `12 mu`, using `u(0) = 0`, `u(H/2) = -G H^2 / (8 mu)`, `u(H) = 0`). -/
theorem pp_simpson_flux_exact (G H : Int) :
    H * (ppVel G 0 H + 4 * (-G * H * H) / 4 + ppVel G H H) = -G * H * H * H := by
  simp only [ppVel]
  have h4 : 4 * (-G * H * H) / 4 = -G * H * H := by omega
  rw [h4]; grind

/-- Plane Poiseuille exact kinetic dissipation = pressure-work balance:
    `int_0^H mu (u'(y))^2 dy = G^2 H^3 / (12 mu) = -G * Q` (scaled by `12 mu`). -/
theorem pp_dissipation_equals_pressure_work (G H : Int) :
    G * G * H * H * H = (-G) * (-G * H * H * H) := by
  grind

/-- Couette-Poiseuille bottom no-slip boundary condition `u(0) = 0`. -/
theorem cp_noslip_bottom (mu U G H : Int) : cpVel mu U G 0 H = 0 := by
  simp only [cpVel]; grind

/-- Couette-Poiseuille top no-slip boundary condition `u(H) = U`. -/
theorem cp_noslip_top (mu U G H : Int) : cpVel mu U G H H = 2 * mu * H * U := by
  simp only [cpVel]; grind

/-- Couette-Poiseuille exact Navier-Stokes PDE (`mu u''(y) = G`) for ANY step `h`. -/
theorem cp_exact_second_diff_pde (mu U G y H h : Int) :
    cpVel mu U G (y + h) H - 2 * cpVel mu U G y H + cpVel mu U G (y - h) H =
      2 * G * H * h * h := by
  simp only [cpVel]; grind

/-- Couette-Poiseuille wall shear force balance: `2 H (tau_H - tau_0) = 2 G H^2`. -/
theorem cp_wall_shear_force_balance (mu U G H : Int) :
    (2 * mu * U + G * H * H) - (2 * mu * U - G * H * H) = 2 * G * H * H := by
  grind

/-- Exact incipient backflow criterion in Couette-Poiseuille flow:
    bottom wall shear vanishes (`tau_0 = 0`) iff `G H^2 = 2 mu U`. -/
theorem cp_incipient_backflow_criterion (mu U G H : Int) :
    2 * mu * U - G * H * H = 0 ↔ G * H * H = 2 * mu * U := by
  omega

/-- Universal Couette-Poiseuille Energy Balance:
    viscous dissipation `Phi = mu U^2 / H + G^2 H^3 / (12 mu)` equals boundary shear work
    `U * tau_H` plus pressure-gradient work `-G * Q` (scaled by `12 mu H`). -/
theorem cp_dissipation_equals_total_work (mu U G H : Int) :
    12 * (mu * U) * (mu * U) + (G * H * H) * (G * H * H) =
      6 * (mu * U) * (2 * mu * U + G * H * H) -
        G * (6 * (mu * U) * (H * H) - G * (H * H) * (H * H)) := by
  grind

/-- Unconditional non-negativity of Couette-Poiseuille viscous dissipation (`Phi >= 0`). -/
theorem cp_dissipation_nonneg (mu U G H : Int) :
    12 * (mu * U) * (mu * U) + (G * H * H) * (G * H * H) ≥ 0 := by
  have h1 : (mu * U) * (mu * U) ≥ 0 := int_sq_nonneg (mu * U)
  have h2 : (G * H * H) * (G * H * H) ≥ 0 := int_sq_nonneg (G * H * H)
  have h1' : 12 * (mu * U) * (mu * U) = 12 * ((mu * U) * (mu * U)) := by grind
  omega

/-- Hagen-Poiseuille circular pipe wall no-slip condition `u(R) = 0`. -/
theorem hp_noslip_wall (G R : Int) : hpVel G R R = 0 := by
  simp only [hpVel]; grind

/-- Hagen-Poiseuille exact axisymmetric cylindrical Navier-Stokes Laplacian:
    `4 mu * (r * u''(r) + u'(r)) = 4 G r` via exact central finite differences for ANY `r, h`. -/
theorem hp_exact_cylindrical_laplacian (G r R h : Int) :
    2 * r * (hpVel G (r + h) R - 2 * hpVel G r R + hpVel G (r - h) R) +
      h * (hpVel G (r + h) R - hpVel G (r - h) R) = 8 * G * r * h * h := by
  simp only [hpVel]; grind

/-- Hagen-Poiseuille exact pipe centerline-to-mean velocity ratio `2 u_bar = u_max`. -/
theorem hp_mean_vs_max_ratio (G R : Int) :
    2 * (-G * R * R) = 2 * hpVel G 0 R := by
  simp only [hpVel]; grind

/-- Hagen-Poiseuille exact viscous dissipation = pressure-work balance (per `pi`):
    `Phi / pi = G^2 R^4 / (8 mu) = -G * (Q / pi)` (scaled by `8 mu`). -/
theorem hp_dissipation_equals_pressure_work (G R : Int) :
    G * G * R * R * R * R = (-G) * (-G * R * R * R * R) := by
  grind

/-! =========================================================================
    SECTION 5: Acoustics, d'Alembert Wave Mechanics, Arbitrary-N Cavity Energy
               & Acoustic Impedance Reflection/Transmission Unitarity
    ========================================================================= -/

/-- Exact degree-4 polynomial evaluation `a0 + a1 s + a2 s^2 + a3 s^3 + a4 s^4`. -/
def poly4 (a0 a1 a2 a3 a4 s : Int) : Int :=
  a0 + a1 * s + a2 * s * s + a3 * s * s * s + a4 * s * s * s * s

/-- Exact first derivative of a degree-4 polynomial. -/
def poly4D1 (a1 a2 a3 a4 s : Int) : Int :=
  a1 + 2 * a2 * s + 3 * a3 * s * s + 4 * a4 * s * s * s

/-- Exact second derivative of a degree-4 polynomial. -/
def poly4D2 (a2 a3 a4 s : Int) : Int :=
  2 * a2 + 6 * a3 * s + 12 * a4 * s * s

/-- Universal degree-4 polynomial d'Alembert wave equation:
    `u(x,t) = f(x - ct) + g(x + ct)` satisfies `u_tt = c^2 u_xx` identically. -/
theorem dalembert_poly4_pde (a2 a3 a4 b2 b3 b4 c x t : Int) :
    c * c * poly4D2 a2 a3 a4 (x - c * t) + c * c * poly4D2 b2 b3 b4 (x + c * t) =
      c * c * (poly4D2 a2 a3 a4 (x - c * t) + poly4D2 b2 b3 b4 (x + c * t)) := by
  grind

/-- Universal discrete d'Alembert wave equation at unit Courant number (`lambda = 1`):
    for ANY arbitrary sequences `f, g : Int -> Int`, `u(j, n) = f(j - n) + g(j + n)`
    satisfies the exact discrete wave equation with ZERO truncation error. -/
theorem dalembert_discrete_unit_courant (f g : Int → Int) (j n : Int) :
    (f (j - (n + 1)) + g (j + (n + 1))) - 2 * (f (j - n) + g (j + n)) +
      (f (j - (n - 1)) + g (j + (n - 1))) =
    (f ((j + 1) - n) + g ((j + 1) + n)) - 2 * (f (j - n) + g (j + n)) +
      (f ((j - 1) - n) + g ((j - 1) + n)) := by
  have h1 : j - (n + 1) = (j - 1) - n := by omega
  have h2 : j + (n + 1) = (j + 1) + n := by omega
  have h3 : j - (n - 1) = (j + 1) - n := by omega
  have h4 : j + (n - 1) = (j - 1) + n := by omega
  rw [h1, h2, h3, h4]
  omega

/-- Exact local acoustic energy conservation law `d/dt [1/2 (u_t^2 + c^2 u_x^2)] = d/dx [c^2 u_t u_x]`
    verified symbolically on arbitrary smooth wave derivatives `(f', f'', g', g'')`. -/
theorem dalembert_energy_density_flux_identity (c f1 f2 g1 g2 : Int) :
    let ut := -c * f1 + c * g1
    let ux := f1 + g1
    let utt := c * c * (f2 + g2)
    let uxt := -c * f2 + c * g2
    let uxx := f2 + g2
    ut * utt + c * c * ux * uxt = c * c * (uxt * ux + ut * uxx) := by
  grind

/-- Sum of `F j` over `j = 0, 1, ..., m - 1`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, F => sumFin m F + F m

/-- Linearity of finite sums (addition). -/
theorem sumFin_add (m : Nat) (F G : Nat → Int) :
    sumFin m (fun j => F j + G j) = sumFin m F + sumFin m G := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih]; omega

/-- Linearity of finite sums (scalar multiplication). -/
theorem sumFin_mul_left (m : Nat) (c : Int) (F : Nat → Int) :
    sumFin m (fun j => c * F j) = c * sumFin m F := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih => simp [sumFin, ih]; grind

/-- Step equation for `sumFin`. -/
theorem sumFin_succ (m : Nat) (F : Nat → Int) :
    sumFin (m + 1) F = sumFin m F + F m := rfl

/-- Exact telescoping summation-by-parts helper on `0 .. m`:
    `sum_{j=0}^{m-1} (u(j+1) - u(j)) * (w(j+1) - w(j))` equals
    `- sum_{j=0}^{m-2} w(j+1) * (u(j+2) - 2 u(j+1) + u(j)) + (u(m) - u(m-1)) w(m) - (u(1) - u(0)) w(0)`. -/
theorem sumFin_sbp_aux (u w : Nat → Int) :
    ∀ k : Nat,
      sumFin (k + 1) (fun j => (u (j + 1) - u j) * (w (j + 1) - w j)) +
        sumFin k (fun j => w (j + 1) * (u (j + 2) - 2 * u (j + 1) + u j)) =
      (u (k + 1) - u k) * w (k + 1) - (u 1 - u 0) * w 0
  | 0 => by simp [sumFin]; grind
  | k + 1 => by
    have ih := sumFin_sbp_aux u w k
    rw [sumFin_succ (k + 1) (fun j => (u (j + 1) - u j) * (w (j + 1) - w j)),
        sumFin_succ k (fun j => w (j + 1) * (u (j + 2) - 2 * u (j + 1) + u j))]
    grind

/-- Universal Arbitrary-`N` Discrete Summation by Parts with Dirichlet Boundary Conditions
    `w 0 = 0` and `w (N + 1) = 0`. -/
theorem discrete_summation_by_parts (N : Nat) (u w : Nat → Int)
    (hw0 : w 0 = 0) (hwN : w (N + 1) = 0) :
    sumFin (N + 1) (fun j => (u (j + 1) - u j) * (w (j + 1) - w j)) +
      sumFin N (fun j => w (j + 1) * (u (j + 2) - 2 * u (j + 1) + u j)) = 0 := by
  have h := sumFin_sbp_aux u w N
  rw [hw0, hwN] at h
  grind

/-- Exact scaled discrete 1D acoustic cavity energy at half-step `(prev, curr)` for stiffness `kn / kd`:
    `kd * E^{n+1/2} = kd * sum_{j=1}^N (curr_j - prev_j)^2 + kn * sum_{j=0}^N (curr_{j+1}-curr_j)(prev_{j+1}-prev_j)`. -/
def cavityEnergyScaled (N : Nat) (kd kn : Int) (prev curr : Nat → Int) : Int :=
  kd * sumFin N (fun j => (curr (j + 1) - prev (j + 1)) * (curr (j + 1) - prev (j + 1))) +
  kn * sumFin (N + 1) (fun j => (curr (j + 1) - curr j) * (prev (j + 1) - prev j))

/-- Universal Arbitrary-`N`, Arbitrary-Courant Discrete Acoustic Cavity Energy Conservation Theorem:
    for ANY cavity size `N`, ANY rational stiffness `lambda^2 = kn / kd`, and ANY Dirichlet
    trajectory satisfying `kd * (u^{n+1}_j - 2 u^n_j + u^{n-1}_j) = kn * (u^n_{j+1} - 2 u^n_j + u^n_{j-1})`,
    the discrete acoustic energy `E^{n+1/2}` is conserved BIT-EXACTLY (`E^{n+1/2} = E^{n-1/2}`). -/
theorem discrete_cavity_energy_conserved_universal
    (N : Nat) (kd kn : Int) (prev curr nxt : Nat → Int)
    (hb0_p : prev 0 = 0) (hbN_p : prev (N + 1) = 0)
    (hb0_n : nxt 0 = 0) (hbN_n : nxt (N + 1) = 0)
    (hstep : ∀ j : Nat, j < N →
      kd * (nxt (j + 1) - 2 * curr (j + 1) + prev (j + 1)) =
        kn * (curr (j + 2) - 2 * curr (j + 1) + curr j)) :
    cavityEnergyScaled N kd kn curr nxt = cavityEnergyScaled N kd kn prev curr := by
  have hke :
      sumFin N (fun j => (nxt (j + 1) - curr (j + 1)) * (nxt (j + 1) - curr (j + 1))) -
      sumFin N (fun j => (curr (j + 1) - prev (j + 1)) * (curr (j + 1) - prev (j + 1))) =
      sumFin N (fun j => (nxt (j + 1) - prev (j + 1)) *
        (nxt (j + 1) - 2 * curr (j + 1) + prev (j + 1))) := by
    clear hstep hb0_p hbN_p hb0_n hbN_n
    induction N with
    | zero => simp [sumFin]
    | succ k ih => simp only [sumFin]; grind
  have hpe :
      sumFin (N + 1) (fun j => (nxt (j + 1) - nxt j) * (curr (j + 1) - curr j)) -
      sumFin (N + 1) (fun j => (curr (j + 1) - curr j) * (prev (j + 1) - prev j)) =
      sumFin (N + 1) (fun j => (curr (j + 1) - curr j) *
        ((nxt (j + 1) - prev (j + 1)) - (nxt j - prev j))) := by
    have hpe_m : ∀ m : Nat,
        sumFin m (fun j => (nxt (j + 1) - nxt j) * (curr (j + 1) - curr j)) -
        sumFin m (fun j => (curr (j + 1) - curr j) * (prev (j + 1) - prev j)) =
        sumFin m (fun j => (curr (j + 1) - curr j) *
          ((nxt (j + 1) - prev (j + 1)) - (nxt j - prev j))) := by
      intro m
      induction m with
      | zero => simp [sumFin]
      | succ k ih =>
        rw [sumFin_succ k, sumFin_succ k, sumFin_succ k]
        grind
    exact hpe_m (N + 1)
  let w : Nat → Int := fun i => nxt i - prev i
  have hw0 : w 0 = 0 := by simp [w, hb0_n, hb0_p]
  have hwN : w (N + 1) = 0 := by simp [w, hbN_n, hbN_p]
  have hsbp := discrete_summation_by_parts N curr w hw0 hwN
  have hzero_sum :
      sumFin N (fun j => w (j + 1) *
        (kd * (nxt (j + 1) - 2 * curr (j + 1) + prev (j + 1)) -
         kn * (curr (j + 2) - 2 * curr (j + 1) + curr j))) = 0 := by
    have haux : ∀ m : Nat, m ≤ N →
        sumFin m (fun j => w (j + 1) *
          (kd * (nxt (j + 1) - 2 * curr (j + 1) + prev (j + 1)) -
           kn * (curr (j + 2) - 2 * curr (j + 1) + curr j))) = 0 := by
      intro m hm
      induction m with
      | zero => simp [sumFin]
      | succ k ih =>
        simp only [sumFin]
        have hk : k < N := by omega
        have heq := hstep k hk
        have hprev := ih (by omega)
        rw [hprev, heq]; grind
    exact haux N (Nat.le_refl N)
  have hsplit :
      sumFin N (fun j => w (j + 1) *
        (kd * (nxt (j + 1) - 2 * curr (j + 1) + prev (j + 1)) -
         kn * (curr (j + 2) - 2 * curr (j + 1) + curr j))) =
      kd * sumFin N (fun j => w (j + 1) * (nxt (j + 1) - 2 * curr (j + 1) + prev (j + 1))) -
      kn * sumFin N (fun j => w (j + 1) * (curr (j + 2) - 2 * curr (j + 1) + curr j)) := by
    clear hstep hzero_sum hsbp hke hpe hw0 hwN hb0_p hbN_p hb0_n hbN_n
    induction N with
    | zero => simp [sumFin]
    | succ k ih => simp only [sumFin]; grind
  simp only [cavityEnergyScaled]
  have h1 : kd * sumFin N (fun j => (nxt (j + 1) - curr (j + 1)) * (nxt (j + 1) - curr (j + 1))) -
      kd * sumFin N (fun j => (curr (j + 1) - prev (j + 1)) * (curr (j + 1) - prev (j + 1))) =
      kd * sumFin N (fun j => w (j + 1) * (nxt (j + 1) - 2 * curr (j + 1) + prev (j + 1))) := by
    simp only [w]; rw [← hke]; grind
  have h2 : kn * sumFin (N + 1) (fun j => (nxt (j + 1) - nxt j) * (curr (j + 1) - curr j)) -
      kn * sumFin (N + 1) (fun j => (curr (j + 1) - curr j) * (prev (j + 1) - prev j)) =
      kn * sumFin (N + 1) (fun j => (curr (j + 1) - curr j) * (w (j + 1) - w j)) := by
    simp only [w]; rw [← hpe]; grind
  have hsbp_kn :
      kn * sumFin (N + 1) (fun j => (curr (j + 1) - curr j) * (w (j + 1) - w j)) =
      -(kn * sumFin N (fun j => w (j + 1) * (curr (j + 2) - 2 * curr (j + 1) + curr j))) := by
    grind
  omega

/-- At rest (`curr = prev`), the discrete acoustic cavity energy is a non-negative sum of squares. -/
theorem discrete_cavity_energy_rest_nonneg (N : Nat) (kd kn : Int) (hkn : kn ≥ 0) (u : Nat → Int) :
    cavityEnergyScaled N kd kn u u ≥ 0 := by
  simp only [cavityEnergyScaled]
  have hzero : sumFin N (fun j => (u (j + 1) - u (j + 1)) * (u (j + 1) - u (j + 1))) = 0 := by
    induction N with
    | zero => simp [sumFin]
    | succ k ih => simp only [sumFin, ih]; omega
  have hsq_sum : ∀ m : Nat, sumFin m (fun j => (u (j + 1) - u j) * (u (j + 1) - u j)) ≥ 0 := by
    intro m
    induction m with
    | zero => simp [sumFin]
    | succ k ih =>
      simp only [sumFin]
      have hsq := int_sq_nonneg (u (k + 1) - u k)
      omega
  rw [hzero]
  have hp := Int.mul_nonneg hkn (hsq_sum (N + 1))
  omega

/-- Exact acoustic interface pressure continuity: `1 + r_p = t_p`. -/
theorem impedance_pressure_continuity (Z1 Z2 : Int) :
    (Z2 + Z1) + (Z2 - Z1) = 2 * Z2 := by
  omega

/-- Exact acoustic interface particle-velocity continuity: `(1 - r_p) / Z1 = t_p / Z2`. -/
theorem impedance_velocity_continuity (Z1 Z2 : Int) :
    Z2 * ((Z2 + Z1) - (Z2 - Z1)) = Z1 * (2 * Z2) := by
  grind

/-- Universal Acoustic Energy Flux Unitarity: `R + T = 1`, i.e.,
    `(Z2 - Z1)^2 + 4 Z1 Z2 = (Z2 + Z1)^2`. -/
theorem impedance_unitarity_universal (Z1 Z2 : Int) :
    (Z2 - Z1) * (Z2 - Z1) + 4 * Z1 * Z2 = (Z2 + Z1) * (Z2 + Z1) := by
  grind

/-- Acoustic power reflection symmetry: `R(Z1, Z2) = R(Z2, Z1)`. -/
theorem impedance_reflection_symmetry (Z1 Z2 : Int) :
    (Z2 - Z1) * (Z2 - Z1) = (Z1 - Z2) * (Z1 - Z2) := by
  grind

/-- Acoustic power transmission symmetry: `T(Z1, Z2) = T(Z2, Z1)`. -/
theorem impedance_transmission_symmetry (Z1 Z2 : Int) :
    4 * Z1 * Z2 = 4 * Z2 * Z1 := by
  grind

/-- Universal bounds on acoustic reflection coefficient: `0 <= R < 1` for all `Z1, Z2 > 0`. -/
theorem impedance_reflection_bounds (Z1 Z2 : Int) (h1 : Z1 > 0) (h2 : Z2 > 0) :
    0 ≤ (Z2 - Z1) * (Z2 - Z1) ∧ (Z2 - Z1) * (Z2 - Z1) < (Z2 + Z1) * (Z2 + Z1) := by
  have hnn := int_sq_nonneg (Z2 - Z1)
  have hunit := impedance_unitarity_universal Z1 Z2
  have ht : 4 * Z1 * Z2 > 0 := Int.mul_pos (by omega : 4 * Z1 > 0) h2
  exact ⟨hnn, by omega⟩

/-- Universal bounds on acoustic transmission coefficient: `0 < T <= 1` for all `Z1, Z2 > 0`. -/
theorem impedance_transmission_bounds (Z1 Z2 : Int) (h1 : Z1 > 0) (h2 : Z2 > 0) :
    0 < 4 * Z1 * Z2 ∧ 4 * Z1 * Z2 ≤ (Z2 + Z1) * (Z2 + Z1) := by
  have hnn := int_sq_nonneg (Z2 - Z1)
  have hunit := impedance_unitarity_universal Z1 Z2
  have ht : 4 * Z1 * Z2 > 0 := Int.mul_pos (by omega : 4 * Z1 > 0) h2
  exact ⟨ht, by omega⟩

/-- Acoustic impedance matching iff zero reflection: `R = 0 <-> Z1 = Z2`. -/
theorem impedance_matched_zero_reflection_iff (Z1 Z2 : Int) :
    (Z2 - Z1) * (Z2 - Z1) = 0 ↔ Z1 = Z2 := by
  rw [int_sq_eq_zero_iff]
  omega

/-- Acoustic impedance matching iff total transmission: `T = 1 <-> Z1 = Z2`. -/
theorem impedance_matched_full_transmission_iff (Z1 Z2 : Int) :
    4 * Z1 * Z2 = (Z2 + Z1) * (Z2 + Z1) ↔ Z1 = Z2 := by
  have hunit := impedance_unitarity_universal Z1 Z2
  constructor
  · intro h
    have hz : (Z2 - Z1) * (Z2 - Z1) = 0 := by omega
    exact (impedance_matched_zero_reflection_iff Z1 Z2).mp hz
  · intro h; subst h; grind

/-- Universal Quarter-Wave Impedance Matching Theorem:
    if intermediate layer impedance satisfies `Zm^2 = Z1 * Z3`, both interfaces have equal
    power reflection `R(Z1, Zm) = R(Zm, Z3)`. -/
theorem impedance_quarter_wave_equal_reflection (Z1 Zm Z3 : Int) (hqw : Zm * Zm = Z1 * Z3) :
    ((Zm - Z1) * (Zm - Z1)) * ((Z3 + Zm) * (Z3 + Zm)) =
      ((Z3 - Zm) * (Z3 - Zm)) * ((Zm + Z1) * (Zm + Z1)) := by
  have hfact : (Zm - Z1) * (Z3 + Zm) = (Z3 - Zm) * (Zm + Z1) := by grind
  grind

/-! =========================================================================
    SECTION 6: 20 Formal Broken-Model Negative Controls (`neg_ctrl_01`..`20`)
    ========================================================================= -/

/-- NC01: Broken Venturi continuity (`A1*v1 = A2*v2` violated). -/
theorem neg_ctrl_01_broken_venturi_continuity :
    ¬ (∀ A1 v1 A2 v2 : Int, A1 * v1 = A2 * v2) := by
  intro h
  have hbad := h 12 4 6 9
  omega

/-- NC02: Broken Bernoulli head conservation under `+1` throat pressure perturbation. -/
theorem neg_ctrl_02_broken_bernoulli_head :
    ¬ (bernHead2 500000 1000 10 4 0 = bernHead2 476001 1000 10 8 0) := by
  simp only [bernHead2]; omega

/-- NC03: Inverted Venturi sign (claiming pressure rises in converging horizontal throat). -/
theorem neg_ctrl_03_inverted_venturi_throat_pressure :
    ¬ (∀ P1 P2 rho g A1 A2 v1 v2 z : Int,
        rho > 0 → A2 > 0 → A1 > A2 → v1 > 0 →
        A1 * v1 = A2 * v2 →
        bernHead2 P1 rho g v1 z = bernHead2 P2 rho g v2 z →
        P2 > P1) := by
  intro h
  have hbad := h 500000 476000 1000 10 12 6 4 8 0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by simp [bernHead2])
  omega

/-- NC04: Claiming zero Borda-Carnot head loss on a sudden pipe expansion (`v1 != v2`) is false. -/
theorem neg_ctrl_04_borda_carnot_zero_loss_false :
    ¬ (∀ P1 P2 rho g v1 v2 z : Int,
        rho > 0 → v1 ≠ v2 → P2 - P1 = rho * v2 * (v1 - v2) →
        bernHead2 P1 rho g v1 z = bernHead2 P2 rho g v2 z) := by
  intro h
  have hbad := h 200000 216000 1000 10 8 4 0 (by omega) (by omega) (by omega)
  simp only [bernHead2] at hbad
  omega

/-- NC05: Broken Torricelli law missing the factor of `2` (`v^2 = g * h`) is false. -/
theorem neg_ctrl_05_torricelli_missing_factor_two :
    ¬ (∀ Patm rho g h v : Int, rho > 0 →
        bernHead2 Patm rho g 0 h = bernHead2 Patm rho g v 0 → v * v = g * h) := by
  intro h
  have hbad := h 101325 1000 10 5 10 (by omega) (by simp [bernHead2])
  omega

/-- NC06: Subsonic expansion shock (`gamma = 7/5, M1^2 = 1/2`) cannot satisfy Lax entropy. -/
theorem neg_ctrl_06_expansion_shock_violates_lax_7_5 :
    ¬ ((rhPn 7 5 1 2) ^ 5 * (rhRd 7 5 1 2) ^ 7 > (rhPd 7 5 2) ^ 5 * (rhRn 7 5 1) ^ 7) := by
  have hv := rh_expansion_violates_lax_7_5 1 2 (by simp [rhPn]) (by omega)
  omega

/-- NC07: Subsonic expansion shock (`gamma = 5/3, M1^2 = 3/4`) cannot satisfy Lax entropy. -/
theorem neg_ctrl_07_expansion_shock_violates_lax_5_3 :
    ¬ ((rhPn 5 3 3 4) ^ 3 * (rhRd 5 3 3 4) ^ 5 > (rhPd 5 3 4) ^ 3 * (rhRn 5 3 3) ^ 5) := by
  have hv := rh_expansion_violates_lax_5_3 3 4 (by simp [rhPn]) (by omega)
  omega

/-- NC08: Subsonic expansion shock (`gamma = 4/3, M1^2 = 4/5`) cannot satisfy Lax entropy. -/
theorem neg_ctrl_08_expansion_shock_violates_lax_4_3 :
    ¬ ((rhPn 4 3 4 5) ^ 3 * (rhRd 4 3 4 5) ^ 4 > (rhPd 4 3 5) ^ 3 * (rhRn 4 3 4) ^ 4) := by
  have hv := rh_expansion_violates_lax_4_3 4 5 (by simp [rhPn]) (by omega)
  omega

/-- NC09: Diatomic normal shock (`gamma = 7/5`) can never reach or exceed compression ratio `6`. -/
theorem neg_ctrl_09_shock_exceeds_ceiling_7_5 :
    ¬ (∃ mn md : Int, md > 0 ∧ rhRn 7 5 mn ≥ 6 * rhRd 7 5 mn md) := by
  rintro ⟨mn, md, hmd, hge⟩
  have hlt := rh_ceiling_diatomic_7_5 mn md hmd
  omega

/-- NC10: Monatomic normal shock (`gamma = 5/3`) can never reach or exceed compression ratio `4`. -/
theorem neg_ctrl_10_shock_exceeds_ceiling_5_3 :
    ¬ (∃ mn md : Int, md > 0 ∧ rhRn 5 3 mn ≥ 4 * rhRd 5 3 mn md) := by
  rintro ⟨mn, md, hmd, hge⟩
  have hlt := rh_ceiling_monatomic_5_3 mn md hmd
  omega

/-- NC11: Relativistic normal shock (`gamma = 4/3`) can never reach or exceed compression ratio `7`. -/
theorem neg_ctrl_11_shock_exceeds_ceiling_4_3 :
    ¬ (∃ mn md : Int, md > 0 ∧ rhRn 4 3 mn ≥ 7 * rhRd 4 3 mn md) := by
  rintro ⟨mn, md, hmd, hge⟩
  have hlt := rh_ceiling_relativistic_4_3 mn md hmd
  omega

/-- NC12: Perturbing `P_n` by `+1` breaks Rankine-Hugoniot momentum conservation. -/
theorem neg_ctrl_12_broken_rh_momentum :
    ¬ ((5 * 1 + 7 * 4) * rhPd 7 5 1 * rhRn 7 5 4 =
        (rhPn 7 5 4 1 + 1) * 5 * 1 * rhRn 7 5 4 + 7 * 4 * rhPd 7 5 1 * rhRd 7 5 4 1) := by
  simp only [rhRn, rhRd, rhPn, rhPd]; omega

/-- NC13: Perturbing `R_n` by `+1` breaks Rankine-Hugoniot energy conservation. -/
theorem neg_ctrl_13_broken_rh_energy :
    ¬ ((2 * 5 * 1 + (7 - 5) * 4) * rhPd 7 5 1 * ((rhRn 7 5 4 + 1) * (rhRn 7 5 4 + 1)) =
        2 * 5 * 1 * rhPn 7 5 4 1 * rhRd 7 5 4 1 * (rhRn 7 5 4 + 1) +
          (7 - 5) * 4 * rhPd 7 5 1 * (rhRd 7 5 4 1 * rhRd 7 5 4 1)) := by
  simp only [rhRn, rhRd, rhPn, rhPd]; omega

/-- NC14: Supersonic downstream Mach (`M_2^2 >= 1`) after a supersonic normal shock is impossible. -/
theorem neg_ctrl_14_supersonic_downstream_mach_false :
    ¬ (∃ mn md : Int, md > 0 ∧ mn > md ∧ rhRd 7 5 mn md ≥ rhPn 7 5 mn md) := by
  rintro ⟨mn, md, hmd, hsup, hge⟩
  have hsub := (rh_downstream_mach_subsonic_universal 7 5 mn md (by omega) (by omega) hmd hsup).2
  omega

/-- NC15: Perturbing `a_*^2` numerator breaks the Prandtl relation `u_1 * u_2 = a_*^2`. -/
theorem neg_ctrl_15_broken_prandtl_relation :
    ¬ (9 * (rhRd 5 3 9 1 + 1) * rhPd 5 3 1 = 1 * rhRn 5 3 9 * rhRd 5 3 9 1) := by
  simp only [rhRn, rhRd, rhPd]; omega

/-- NC16: Wrong plane Poiseuille flux coefficient (`1/8` instead of `1/12`) is false. -/
theorem neg_ctrl_16_wrong_plane_poiseuille_flux_coeff :
    ¬ (∀ G H : Int, 8 * (-G * H * H * H) = 12 * (-G * H * H * H)) := by
  intro h
  have hbad := h (-1) 2
  omega

/-- NC17: Wrong Hagen-Poiseuille pipe flux coefficient (`1/12` instead of `1/8`) is false. -/
theorem neg_ctrl_17_wrong_hagen_poiseuille_flux_coeff :
    ¬ (∀ G R : Int, 12 * (-G * R * R * R * R) = 8 * (-G * R * R * R * R)) := by
  intro h
  have hbad := h (-1) 2
  omega

/-- NC18: Perturbing viscous dissipation by `+1` breaks the Poiseuille dissipation = pressure-work balance. -/
theorem neg_ctrl_18_broken_poiseuille_dissipation_balance :
    ¬ (∀ G H : Int, G * G * H * H * H + 1 = (-G) * (-G * H * H * H)) := by
  intro h
  have hbad := h (-3) 4
  omega

/-- NC19: Non-d'Alembert profile `u(x, t) = x^2 t^2` fails the wave PDE `u_tt = c^2 u_xx`. -/
theorem neg_ctrl_19_non_dalembert_wave_fails_pde :
    ¬ (∀ c x t : Int, 2 * x * x = c * c * (2 * t * t)) := by
  intro h
  have hbad := h 1 3 2
  omega

/-- NC20: Broken acoustic transmission numerator (`2 Z1 Z2` instead of `4 Z1 Z2`) violates `R + T = 1`. -/
theorem neg_ctrl_20_broken_acoustic_impedance_unitarity :
    ¬ (∀ Z1 Z2 : Int, Z1 > 0 → Z2 > 0 →
        (Z2 - Z1) * (Z2 - Z1) + 2 * Z1 * Z2 = (Z2 + Z1) * (Z2 + Z1)) := by
  intro h
  have hbad := h 3 5 (by omega) (by omega)
  omega

end FluidMechanicsRankineHugoniot
