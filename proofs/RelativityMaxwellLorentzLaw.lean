/-
  RelativityMaxwellLorentzLaw.lean
  Standalone zero-Mathlib Lean 4 formalization for Discovery Track 24:
  Exact Electromagnetism & Special Relativity:
    1. Universal Speed-of-Light Barrier & Relativistic Velocity-Addition Group Law over Q
    2. Universal 4x4 Lorentz Group SO+(1,3): Metric Preservation, Group & Orthochronous
       Closure, Exact 4x4 Determinant, Collinear Boosts, Thomas-Wigner Non-Commutativity,
       Universal Pythagorean Wigner Angle Identity & Exact 3/5-4/5 Polar Decomposition
    3. Universal Twin Paradox, Two-Leg Turnaround, Minkowski Reverse Cauchy-Schwarz &
       Minkowski Reversed Triangle Inequality
    4. Universal Covariant Maxwell Field Tensor F^{mu nu} & Canonical Stress-Energy T^{mu nu}:
       Invariance of I1 = B^2 - E^2 and I2 = -E.B under x/y/z boosts & rotations,
       Symmetry, Weak Energy Condition, 4D Conformal Tracelessness (and d != 4 Obstruction),
       Dominant Energy Condition Master Identity (E^2+B^2)^2 - 4|E x B|^2 = I1^2 + 4 I2^2 >= 0,
       Null Plane-Wave Saturation iff I1 = I2 = 0, Pure-E & Pure-B Frame Elimination
    5. Universal Relativistic Kinematics & Thresholds:
       Mandelstam Sum Rule s+t+u = sum m_i^2, Bevatron Antiproton Threshold (E_lab = 7m, K_lab = 6m),
       Electron Pair-Production Threshold (4m fixed-target vs 2m CM),
       Universal Compton Scattering Mass-Shell & Wavelength Shift Formula
    6. 16 Broken-Model Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_16_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace RelativityMaxwellLorentz

/-! =========================================================================
    SECTION 1: Exact Rationals, Speed-of-Light Barrier & Velocity Addition
    ========================================================================= -/

/-- Elementary non-negativity of integer squares. -/
theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  rcases Int.lt_trichotomy x 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

/-- Constructive order dichotomy `a < b ∨ b ≤ a` on `Int`. -/
theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a := by
  rcases Int.lt_trichotomy a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

/-- An integer square vanishes iff the integer vanishes. -/
theorem int_sq_eq_zero_iff (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h; rw [h]; omega

/-- Right cancellation for nonzero integer multiplication. -/
theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hz : (a - b) * c = 0 := by grind
  rcases Int.mul_eq_zero.mp hz with h1 | h2
  · omega
  · exact False.elim (hc h2)

/-- Non-negativity of a sum of two squares; zero iff both vanish. -/
theorem sum_two_sq_eq_zero_iff (a b : Int) :
    a * a + b * b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha := int_sq_nonneg a
    have hb := int_sq_nonneg b
    have ha0 : a * a = 0 := by omega
    have hb0 : b * b = 0 := by omega
    exact ⟨(int_sq_eq_zero_iff a).mp ha0, (int_sq_eq_zero_iff b).mp hb0⟩
  · rintro ⟨rfl, rfl⟩; omega

/-- Exact rational number represented as `num / den` with strictly positive denominator. -/
structure QRat where
  num : Int
  den : Int
  hden : den > 0

def qEq (x y : QRat) : Prop := x.num * y.den = y.num * x.den
def qLt (x y : QRat) : Prop := x.num * y.den < y.num * x.den
def qLe (x y : QRat) : Prop := x.num * y.den ≤ y.num * x.den

def qZero : QRat := ⟨0, 1, by omega⟩
def qOne : QRat := ⟨1, 1, by omega⟩
def qNegOne : QRat := ⟨-1, 1, by omega⟩
def qNeg (x : QRat) : QRat := ⟨-x.num, x.den, x.hden⟩
def qAdd (x y : QRat) : QRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.hden y.hden⟩

/-- Predicate that a rational velocity is strictly subluminal: `-1 < u < 1`. -/
def Subluminal (u : QRat) : Prop := -u.den < u.num ∧ u.num < u.den

theorem qEq_refl (x : QRat) : qEq x x := rfl

theorem qEq_symm {x y : QRat} (h : qEq x y) : qEq y x := h.symm

theorem qEq_trans {x y z : QRat} (hxy : qEq x y) (hyz : qEq y z) : qEq x z := by
  have hy : y.den ≠ 0 := by have := y.hden; omega
  have h1 : x.num * z.den * y.den = z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = (x.num * y.den) * z.den := by grind
      _ = (y.num * x.den) * z.den := by rw [hxy]
      _ = (y.num * z.den) * x.den := by grind
      _ = (z.num * y.den) * x.den := by rw [hyz]
      _ = z.num * x.den * y.den := by grind
  exact int_mul_right_cancel hy h1

/-- Denominator positivity for relativistic velocity addition `1 + u*v > 0` for all `u, v ∈ (-1, 1)`. -/
theorem velAdd_den_pos {u v : QRat} (hu : Subluminal u) (hv : Subluminal v) :
    u.den * v.den + u.num * v.num > 0 := by
  rcases hu with ⟨hu1, hu2⟩
  rcases hv with ⟨hv1, hv2⟩
  have h1 : (u.den - u.num) * (v.den - v.num) > 0 :=
    Int.mul_pos (by omega) (by omega)
  have h2 : (u.den + u.num) * (v.den + v.num) > 0 :=
    Int.mul_pos (by omega) (by omega)
  have hsum : (u.den - u.num) * (v.den - v.num) + (u.den + u.num) * (v.den + v.num) =
      2 * (u.den * v.den + u.num * v.num) := by grind
  omega

/-- Relativistic velocity addition `(u + v) / (1 + u * v)` for subluminal rational velocities. -/
def velAdd (u v : QRat) (hu : Subluminal u) (hv : Subluminal v) : QRat :=
  ⟨u.num * v.den + v.num * u.den,
   u.den * v.den + u.num * v.num,
   velAdd_den_pos hu hv⟩

/-- Universal speed-of-light upper barrier: for ALL `u, v ∈ (-1, 1)` over `Q`, `velAdd u v < 1`. -/
theorem lorentz_vel_add_lt_one (u v : QRat) (hu : Subluminal u) (hv : Subluminal v) :
    qLt (velAdd u v hu hv) qOne := by
  rcases hu with ⟨hu1, hu2⟩
  rcases hv with ⟨hv1, hv2⟩
  simp only [qLt, velAdd, qOne]
  have h : (u.den - u.num) * (v.den - v.num) > 0 :=
    Int.mul_pos (by omega) (by omega)
  have hid : (u.den * v.den + u.num * v.num) - (u.num * v.den + v.num * u.den) =
      (u.den - u.num) * (v.den - v.num) := by grind
  omega

/-- Universal speed-of-light lower barrier: for ALL `u, v ∈ (-1, 1)` over `Q`, `-1 < velAdd u v`. -/
theorem lorentz_vel_add_gt_neg_one (u v : QRat) (hu : Subluminal u) (hv : Subluminal v) :
    qLt qNegOne (velAdd u v hu hv) := by
  rcases hu with ⟨hu1, hu2⟩
  rcases hv with ⟨hv1, hv2⟩
  simp only [qLt, velAdd, qNegOne]
  have h : (u.den + u.num) * (v.den + v.num) > 0 :=
    Int.mul_pos (by omega) (by omega)
  have hid : (u.den * v.den + u.num * v.num) + (u.num * v.den + v.num * u.den) =
      (u.den + u.num) * (v.den + v.num) := by grind
  omega

/-- Closure of the open interval `(-1, 1)` under relativistic velocity addition. -/
theorem lorentz_vel_add_subluminal (u v : QRat) (hu : Subluminal u) (hv : Subluminal v) :
    Subluminal (velAdd u v hu hv) := by
  have hhi := lorentz_vel_add_lt_one u v hu hv
  have hlo := lorentz_vel_add_gt_neg_one u v hu hv
  simp only [qLt, qOne, qNegOne, velAdd] at hhi hlo
  simp only [Subluminal, velAdd]
  constructor <;> omega

/-- Commutativity of collinear relativistic velocity addition. -/
theorem lorentz_vel_add_comm (u v : QRat) (hu : Subluminal u) (hv : Subluminal v) :
    qEq (velAdd u v hu hv) (velAdd v u hv hu) := by
  simp only [qEq, velAdd]
  grind

/-- Identity element `0` for relativistic velocity addition. -/
theorem lorentz_vel_add_zero (u : QRat) (hu : Subluminal u) :
    qEq (velAdd u qZero hu (by simp [Subluminal, qZero])) u := by
  simp only [qEq, velAdd, qZero]
  grind

/-- Inverse element `-u` for relativistic velocity addition. -/
theorem lorentz_vel_add_inv (u : QRat) (hu : Subluminal u) :
    qEq (velAdd u (qNeg u) hu ⟨by have := hu.2; simp [qNeg]; omega,
                               by have := hu.1; simp [qNeg]; omega⟩) qZero := by
  simp only [qEq, velAdd, qNeg, qZero]
  grind

/-- Universal associativity of collinear relativistic velocity addition for ALL `u, v, w ∈ (-1, 1)`. -/
theorem lorentz_vel_add_assoc (u v w : QRat)
    (hu : Subluminal u) (hv : Subluminal v) (hw : Subluminal w) :
    qEq (velAdd (velAdd u v hu hv) w (lorentz_vel_add_subluminal u v hu hv) hw)
        (velAdd u (velAdd v w hv hw) hu (lorentz_vel_add_subluminal v w hv hw)) := by
  simp only [qEq, velAdd]
  grind

/-- Universal fixed point `c = 1`: adding any subluminal velocity `v ∈ (-1, 1)` to light speed yields `c = 1`. -/
theorem lorentz_vel_add_fixed_point_c (v : QRat) (hv : Subluminal v) :
    (1 * v.den + v.num * 1) = (1 * v.den + 1 * v.num) ∧ (1 * v.den + 1 * v.num > 0) := by
  rcases hv with ⟨hv1, hv2⟩
  constructor <;> omega

/-- Universal fixed point `-c = -1`: adding any subluminal velocity `v ∈ (-1, 1)` to `-c` yields `-c`. -/
theorem lorentz_vel_add_fixed_point_neg_c (v : QRat) (hv : Subluminal v) :
    ((-1) * v.den + v.num * 1) = -(1 * v.den + (-1) * v.num) ∧ (1 * v.den + (-1) * v.num > 0) := by
  rcases hv with ⟨hv1, hv2⟩
  constructor <;> omega

/-- For positive subluminal velocities, relativistic sum is strictly less than Galilean sum. -/
theorem lorentz_vel_add_lt_galilean (u v : QRat)
    (hu : Subluminal u) (hv : Subluminal v) (hup : u.num > 0) (hvp : v.num > 0) :
    qLt (velAdd u v hu hv) (qAdd u v) := by
  simp only [qLt, velAdd, qAdd]
  have h1 : u.num * v.den + v.num * u.den > 0 := by
    have a := Int.mul_pos hup v.hden
    have b := Int.mul_pos hvp u.hden
    omega
  have h2 : u.num * v.num > 0 := Int.mul_pos hup hvp
  have h3 : (u.num * v.den + v.num * u.den) * (u.num * v.num) > 0 := Int.mul_pos h1 h2
  have hid : (u.num * v.den + v.num * u.den) * (u.den * v.den + u.num * v.num) -
      (u.num * v.den + v.num * u.den) * (u.den * v.den) =
      (u.num * v.den + v.num * u.den) * (u.num * v.num) := by grind
  omega

/-- All 10 Pythagorean boost triples satisfy `p^2 + r^2 = q^2` and `0 < p < q, 0 < r`. -/
theorem pythagorean_boost_10_valid :
    let triples : List (Int × Int × Int) :=
      [(3,4,5), (4,3,5), (5,12,13), (12,5,13), (8,15,17),
       (15,8,17), (7,24,25), (24,7,25), (20,21,29), (21,20,29)]
    triples.all (fun (p, r, q) =>
      decide (p * p + r * r = q * q ∧ 0 < p ∧ p < q ∧ 0 < r)) = true := by
  decide

/-! =========================================================================
    SECTION 2: Universal 4x4 Lorentz Group SO+(1,3) & Thomas-Wigner
    ========================================================================= -/

/-- Exact 4-element spacetime coordinate index `{0, 1, 2, 3}`. -/
inductive Idx4
  | i0 | i1 | i2 | i3
  deriving DecidableEq, Repr

open Idx4

/-- Exact 4x4 integer matrix indexed by `Idx4`. -/
abbrev Mat4 := Idx4 → Idx4 → Int

def matMul (A B : Mat4) : Mat4 := fun i j =>
  A i i0 * B i0 j + A i i1 * B i1 j + A i i2 * B i2 j + A i i3 * B i3 j

def matT (A : Mat4) : Mat4 := fun i j => A j i

def matScale (s : Int) (A : Mat4) : Mat4 := fun i j => s * A i j

def etaDiag : Idx4 → Int
  | i0 => 1
  | i1 => -1
  | i2 => -1
  | i3 => -1

def etaMat : Mat4 := fun i j => if i = j then etaDiag i else 0

/-- Exact 3x3 determinant helper. -/
def det3 (a b c d e f g h k : Int) : Int :=
  a * (e * k - f * h) - b * (d * k - f * g) + c * (d * h - e * g)

/-- Exact 4x4 Laplace-expansion determinant along row 0. -/
def det4 (M : Mat4) : Int :=
  M i0 i0 * det3 (M i1 i1) (M i1 i2) (M i1 i3) (M i2 i1) (M i2 i2) (M i2 i3) (M i3 i1) (M i3 i2) (M i3 i3)
- M i0 i1 * det3 (M i1 i0) (M i1 i2) (M i1 i3) (M i2 i0) (M i2 i2) (M i2 i3) (M i3 i0) (M i3 i2) (M i3 i3)
+ M i0 i2 * det3 (M i1 i0) (M i1 i1) (M i1 i3) (M i2 i0) (M i2 i1) (M i2 i3) (M i3 i0) (M i3 i1) (M i3 i3)
- M i0 i3 * det3 (M i1 i0) (M i1 i1) (M i1 i2) (M i2 i0) (M i2 i1) (M i2 i2) (M i3 i0) (M i3 i1) (M i3 i2)

/-- Pure Lorentz x-boost matrix scaled by `r` (`gamma = q/r, beta*gamma = p/r`). -/
def scaledBoostX (p r q : Int) : Mat4
  | i0, i0 => q
  | i0, i1 => -p
  | i1, i0 => -p
  | i1, i1 => q
  | i2, i2 => r
  | i3, i3 => r
  | _, _ => 0

def scaledBoostY (p r q : Int) : Mat4
  | i0, i0 => q
  | i0, i2 => -p
  | i1, i1 => r
  | i2, i0 => -p
  | i2, i2 => q
  | i3, i3 => r
  | _, _ => 0

def scaledBoostZ (p r q : Int) : Mat4
  | i0, i0 => q
  | i0, i3 => -p
  | i1, i1 => r
  | i2, i2 => r
  | i3, i0 => -p
  | i3, i3 => q
  | _, _ => 0

def boostX (g bg : Int) : Mat4 := scaledBoostX bg 1 g
def boostY (g bg : Int) : Mat4 := scaledBoostY bg 1 g
def boostZ (g bg : Int) : Mat4 := scaledBoostZ bg 1 g

/-- Spatial z-rotation `Rz(theta)` scaled by `d` with `c^2 + s^2 = d^2`. -/
def scaledRotZ (c s d : Int) : Mat4
  | i0, i0 => d
  | i1, i1 => c
  | i1, i2 => -s
  | i2, i1 => s
  | i2, i2 => c
  | i3, i3 => d
  | _, _ => 0

/-- Lorentz metric preservation predicate `M^T eta M = eta`. -/
def PreservesEta (M : Mat4) : Prop :=
  matMul (matT M) (matMul etaMat M) = etaMat

/-- Scaled Lorentz metric preservation predicate `M^T eta M = r^2 * eta`. -/
def PreservesEtaScaled (M : Mat4) (r : Int) : Prop :=
  matMul (matT M) (matMul etaMat M) = matScale (r * r) etaMat

theorem matMul_assoc (A B C : Mat4) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  grind

theorem matT_mul (A B : Mat4) :
    matT (matMul A B) = matMul (matT B) (matT A) := by
  funext i j
  simp only [matT, matMul]
  grind

theorem matScale_mul_left (s : Int) (A B : Mat4) :
    matMul (matScale s A) B = matScale s (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  grind

theorem matScale_mul_right (s : Int) (A B : Mat4) :
    matMul A (matScale s B) = matScale s (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  grind

/-- Universal scaled x-boost preserves Minkowski metric `M^T eta M = r^2 * eta`. -/
theorem lorentz_scaled_boost_x_preserves_eta (p r q : Int) (h : q * q - p * p = r * r) :
    PreservesEtaScaled (scaledBoostX p r q) r := by
  funext i j
  cases i <;> cases j <;>
    simp [matMul, matT, matScale, etaMat, etaDiag, scaledBoostX] <;> grind

/-- Universal scaled y-boost preserves Minkowski metric `M^T eta M = r^2 * eta`. -/
theorem lorentz_scaled_boost_y_preserves_eta (p r q : Int) (h : q * q - p * p = r * r) :
    PreservesEtaScaled (scaledBoostY p r q) r := by
  funext i j
  cases i <;> cases j <;>
    simp [matMul, matT, matScale, etaMat, etaDiag, scaledBoostY] <;> grind

/-- Universal scaled z-boost preserves Minkowski metric `M^T eta M = r^2 * eta`. -/
theorem lorentz_scaled_boost_z_preserves_eta (p r q : Int) (h : q * q - p * p = r * r) :
    PreservesEtaScaled (scaledBoostZ p r q) r := by
  funext i j
  cases i <;> cases j <;>
    simp [matMul, matT, matScale, etaMat, etaDiag, scaledBoostZ] <;> grind

/-- Universal unscaled x-boost preserves Minkowski metric `Lambda^T eta Lambda = eta`. -/
theorem lorentz_boost_x_preserves_eta (g bg : Int) (h : g * g - bg * bg = 1) :
    PreservesEta (boostX g bg) := by
  have hs := lorentz_scaled_boost_x_preserves_eta bg 1 g (by omega)
  funext i j
  have hij := congrArg (fun M => M i j) hs
  simp only [boostX, matScale] at hij ⊢
  omega

/-- Universal unscaled y-boost preserves Minkowski metric `Lambda^T eta Lambda = eta`. -/
theorem lorentz_boost_y_preserves_eta (g bg : Int) (h : g * g - bg * bg = 1) :
    PreservesEta (boostY g bg) := by
  have hs := lorentz_scaled_boost_y_preserves_eta bg 1 g (by omega)
  funext i j
  have hij := congrArg (fun M => M i j) hs
  simp only [boostY, matScale] at hij ⊢
  omega

/-- Universal unscaled z-boost preserves Minkowski metric `Lambda^T eta Lambda = eta`. -/
theorem lorentz_boost_z_preserves_eta (g bg : Int) (h : g * g - bg * bg = 1) :
    PreservesEta (boostZ g bg) := by
  have hs := lorentz_scaled_boost_z_preserves_eta bg 1 g (by omega)
  funext i j
  have hij := congrArg (fun M => M i j) hs
  simp only [boostZ, matScale] at hij ⊢
  omega

/-- Universal spatial z-rotation preserves Minkowski metric `Rz^T eta Rz = d^2 * eta`. -/
theorem lorentz_scaled_rot_z_preserves_eta (c s d : Int) (h : c * c + s * s = d * d) :
    PreservesEtaScaled (scaledRotZ c s d) d := by
  funext i j
  cases i <;> cases j <;>
    simp [matMul, matT, matScale, etaMat, etaDiag, scaledRotZ] <;> grind

/-- Universal Lorentz group closure under matrix multiplication: `O(1,3)` is closed. -/
theorem lorentz_group_mul_closed (A B : Mat4)
    (hA : PreservesEta A) (hB : PreservesEta B) :
    PreservesEta (matMul A B) := by
  unfold PreservesEta at hA hB ⊢
  calc matMul (matT (matMul A B)) (matMul etaMat (matMul A B))
      = matMul (matMul (matT B) (matT A)) (matMul (matMul etaMat A) B) := by
        rw [matT_mul, ← matMul_assoc etaMat A B]
    _ = matMul (matT B) (matMul (matT A) (matMul (matMul etaMat A) B)) := by
        rw [matMul_assoc]
    _ = matMul (matT B) (matMul (matMul (matT A) (matMul etaMat A)) B) := by
        rw [← matMul_assoc (matT A) (matMul etaMat A) B]
    _ = matMul (matT B) (matMul etaMat B) := by rw [hA]
    _ = etaMat := hB

/-- Universal scaled Lorentz group closure: `(A * B)^T eta (A * B) = (rA * rB)^2 * eta`. -/
theorem lorentz_scaled_mul_closed (A B : Mat4) (rA rB : Int)
    (hA : PreservesEtaScaled A rA) (hB : PreservesEtaScaled B rB) :
    PreservesEtaScaled (matMul A B) (rA * rB) := by
  unfold PreservesEtaScaled at hA hB ⊢
  calc matMul (matT (matMul A B)) (matMul etaMat (matMul A B))
      = matMul (matT B) (matMul (matMul (matT A) (matMul etaMat A)) B) := by
        rw [matT_mul, ← matMul_assoc etaMat A B, matMul_assoc, ← matMul_assoc (matT A)]
    _ = matMul (matT B) (matMul (matScale (rA * rA) etaMat) B) := by rw [hA]
    _ = matScale (rA * rA) (matMul (matT B) (matMul etaMat B)) := by
        rw [matScale_mul_left, matScale_mul_right]
    _ = matScale (rA * rA) (matScale (rB * rB) etaMat) := by rw [hB]
    _ = matScale (rA * rB * (rA * rB)) etaMat := by
        funext i j; simp only [matScale]; grind

/-- 3D Cauchy-Schwarz inequality over `Int`: `(a1*b1 + a2*b2 + a3*b3)^2 <= (a1^2+a2^2+a3^2)(b1^2+b2^2+b3^2)`. -/
theorem cauchy_schwarz_3d (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
    (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have h1 := int_sq_nonneg (a1 * b2 - a2 * b1)
  have h2 := int_sq_nonneg (a1 * b3 - a3 * b1)
  have h3 := int_sq_nonneg (a2 * b3 - a3 * b2)
  have hid : (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) -
      (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) =
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) +
      (a1 * b3 - a3 * b1) * (a1 * b3 - a3 * b1) +
      (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) := by grind
  omega

/-- Universal orthochronous closure: the `(0,0)` entry of a product of two future-directed
    timelike Lorentz matrices is strictly positive. -/
theorem lorentz_orthochronous_mul_closed (A B : Mat4)
    (hA0 : A i0 i0 > 0) (hB0 : B i0 i0 > 0)
    (hArow : A i0 i0 * A i0 i0 - (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3) > 0)
    (hBcol : B i0 i0 * B i0 i0 - (B i1 i0 * B i1 i0 + B i2 i0 * B i2 i0 + B i3 i0 * B i3 i0) > 0) :
    matMul A B i0 i0 > 0 := by
  simp only [matMul]
  let s := A i0 i1 * B i1 i0 + A i0 i2 * B i2 i0 + A i0 i3 * B i3 i0
  have hcs := cauchy_schwarz_3d (A i0 i1) (A i0 i2) (A i0 i3) (B i1 i0) (B i2 i0) (B i3 i0)
  have hAsq : A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3 ≥ 0 := by
    have := int_sq_nonneg (A i0 i1); have := int_sq_nonneg (A i0 i2); have := int_sq_nonneg (A i0 i3); omega
  have hlt1 : (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3) *
      (B i1 i0 * B i1 i0 + B i2 i0 * B i2 i0 + B i3 i0 * B i3 i0) <
      (A i0 i0 * A i0 i0) * (B i0 i0 * B i0 i0) := by
    have p1 : (A i0 i0 * A i0 i0 - (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3)) *
        (B i0 i0 * B i0 i0) > 0 := Int.mul_pos hArow (Int.mul_pos hB0 hB0)
    have p2 : (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3) *
        (B i0 i0 * B i0 i0 - (B i1 i0 * B i1 i0 + B i2 i0 * B i2 i0 + B i3 i0 * B i3 i0)) ≥ 0 :=
      Int.mul_nonneg hAsq (by omega)
    have hid : (A i0 i0 * A i0 i0) * (B i0 i0 * B i0 i0) -
        (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3) *
        (B i1 i0 * B i1 i0 + B i2 i0 * B i2 i0 + B i3 i0 * B i3 i0) =
        (A i0 i0 * A i0 i0 - (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3)) * (B i0 i0 * B i0 i0) +
        (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3) *
        (B i0 i0 * B i0 i0 - (B i1 i0 * B i1 i0 + B i2 i0 * B i2 i0 + B i3 i0 * B i3 i0)) := by grind
    omega
  have hs2 : s * s < (A i0 i0 * B i0 i0) * (A i0 i0 * B i0 i0) := by
    have hcs' : s * s ≤ (A i0 i1 * A i0 i1 + A i0 i2 * A i0 i2 + A i0 i3 * A i0 i3) *
        (B i1 i0 * B i1 i0 + B i2 i0 * B i2 i0 + B i3 i0 * B i3 i0) := hcs
    have : (A i0 i0 * A i0 i0) * (B i0 i0 * B i0 i0) = (A i0 i0 * B i0 i0) * (A i0 i0 * B i0 i0) := by grind
    omega
  have hab : A i0 i0 * B i0 i0 > 0 := Int.mul_pos hA0 hB0
  rcases int_lt_or_ge 0 (A i0 i0 * B i0 i0 + s) with hpos | hle
  · dsimp only [s] at hpos; omega
  · have hsq_ge : s * s ≥ (A i0 i0 * B i0 i0) * (A i0 i0 * B i0 i0) := by
      have hdiff : (-s - A i0 i0 * B i0 i0) * (-s + A i0 i0 * B i0 i0) ≥ 0 :=
        Int.mul_nonneg (by omega) (by omega)
      have hid : s * s - (A i0 i0 * B i0 i0) * (A i0 i0 * B i0 i0) =
          (-s - A i0 i0 * B i0 i0) * (-s + A i0 i0 * B i0 i0) := by grind
      omega
    omega

/-- Universal exact 4x4 determinant of a scaled x-boost: `det4(scaledBoostX p r q) = r^4`. -/
theorem lorentz_scaled_boost_x_det_r4 (p r q : Int) (h : q * q - p * p = r * r) :
    det4 (scaledBoostX p r q) = r * r * r * r := by
  simp only [det4, det3, scaledBoostX]
  grind

/-- Universal exact 4x4 determinant of unscaled x-boost: `det4(boostX g bg) = 1`. -/
theorem lorentz_boost_x_det_one (g bg : Int) (h : g * g - bg * bg = 1) :
    det4 (boostX g bg) = 1 := by
  have hd := lorentz_scaled_boost_x_det_r4 bg 1 g (by omega)
  simp only [boostX] at hd ⊢
  omega

/-- Universal exact 4x4 determinant of unscaled y-boost: `det4(boostY g bg) = 1`. -/
theorem lorentz_boost_y_det_one (g bg : Int) (h : g * g - bg * bg = 1) :
    det4 (boostY g bg) = 1 := by
  simp only [det4, det3, boostY, scaledBoostY]
  grind

/-- Universal exact 4x4 determinant of unscaled z-boost: `det4(boostZ g bg) = 1`. -/
theorem lorentz_boost_z_det_one (g bg : Int) (h : g * g - bg * bg = 1) :
    det4 (boostZ g bg) = 1 := by
  simp only [det4, det3, boostZ, scaledBoostZ]
  grind

/-- Universal exact 4x4 determinant of spatial z-rotation: `det4(scaledRotZ c s d) = d^4`. -/
theorem lorentz_scaled_rot_z_det_d4 (c s d : Int) (h : c * c + s * s = d * d) :
    det4 (scaledRotZ c s d) = d * d * d * d := by
  simp only [det4, det3, scaledRotZ]
  grind

/-- Universal collinear x-boost composition matches exact relativistic velocity addition. -/
theorem collinear_boost_x_composition (p1 r1 q1 p2 r2 q2 : Int) :
    matMul (scaledBoostX p1 r1 q1) (scaledBoostX p2 r2 q2) =
    scaledBoostX (p1 * q2 + p2 * q1) (r1 * r2) (q1 * q2 + p1 * p2) := by
  funext i j
  cases i <;> cases j <;> simp [matMul, scaledBoostX] <;> grind

/-- Universal Thomas-Wigner non-commutativity: any two non-zero orthogonal boosts fail to commute. -/
theorem thomas_wigner_noncommutativity_universal (p1 r1 q1 p2 r2 q2 : Int)
    (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0) :
    matMul (scaledBoostX p1 r1 q1) (scaledBoostY p2 r2 q2) ≠
    matMul (scaledBoostY p2 r2 q2) (scaledBoostX p1 r1 q1) := by
  intro heq
  have h12 := congrArg (fun M => M i1 i2) heq
  simp only [matMul, scaledBoostX, scaledBoostY] at h12
  have hmul : p1 * p2 = 0 := by grind
  rcases Int.mul_eq_zero.mp hmul with h1 | h2
  · exact hp1 h1
  · exact hp2 h2

/-- Concrete Thomas-Wigner non-commutativity for `(beta_x = 3/5, beta_y = 4/5)`. -/
theorem thomas_wigner_noncommutativity_3_5_4_5 :
    matMul (scaledBoostX 3 4 5) (scaledBoostY 4 3 5) ≠
    matMul (scaledBoostY 4 3 5) (scaledBoostX 3 4 5) :=
  thomas_wigner_noncommutativity_universal 3 4 5 4 3 5 (by omega) (by omega)

/-- Universal Pythagorean Wigner Rotation Identity: every orthogonal pair of Pythagorean boosts
    `(p1, r1, q1)` and `(p2, r2, q2)` generates an exact rational Wigner rotation triple
    `(cos theta_W, sin theta_W) = ((q1*r2 + q2*r1) / (r1*r2 + q1*q2), (p1*p2) / (r1*r2 + q1*q2))`. -/
theorem thomas_wigner_pythagorean_angle_universal (p1 r1 q1 p2 r2 q2 : Int)
    (h1 : p1 * p1 + r1 * r1 = q1 * q1) (h2 : p2 * p2 + r2 * r2 = q2 * q2) :
    (q1 * r2 + q2 * r1) * (q1 * r2 + q2 * r1) + (p1 * p2) * (p1 * p2) =
    (r1 * r2 + q1 * q2) * (r1 * r2 + q1 * q2) := by
  grind

/-- Pure composite boost matrix `444 * B(v)` for `v = (9/25, 4/5, 0), gamma = 25/12`. -/
def wignerBoost35_45 : Mat4
  | i0, i0 => 925
  | i0, i1 => -333
  | i0, i2 => -740
  | i1, i0 => -333
  | i1, i1 => 525
  | i1, i2 => 180
  | i2, i0 => -740
  | i2, i1 => 180
  | i2, i2 => 844
  | i3, i3 => 444
  | _, _ => 0

/-- Exact 4x4 Thomas-Wigner polar decomposition for `(3/5, 4/5)`:
    `Rz(-theta_W) * B(v) = Boost_x(3/5) * Boost_y(4/5)` with `cos(theta_W) = 35/37, sin(theta_W) = 12/37`. -/
theorem thomas_wigner_polar_decomp_3_5_4_5 :
    matMul (scaledRotZ 35 (-12) 37) wignerBoost35_45 =
    matScale 1369 (matMul (scaledBoostX 3 4 5) (scaledBoostY 4 3 5)) := by
  funext i j
  cases i <;> cases j <;>
    simp [matMul, matScale, scaledRotZ, wignerBoost35_45, scaledBoostX, scaledBoostY]

/-! =========================================================================
    SECTION 3: Universal Twin Paradox & Minkowski Reversed Triangle Inequality
    ========================================================================= -/

/-- Exact 4-vector in `Z^{1,3}` with mostly-minus metric `(+,-,-,-)`. -/
structure Vec4 where
  t : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def vAdd (u v : Vec4) : Vec4 := ⟨u.t + v.t, u.x + v.x, u.y + v.y, u.z + v.z⟩
def vSub (u v : Vec4) : Vec4 := ⟨u.t - v.t, u.x - v.x, u.y - v.y, u.z - v.z⟩
def minkDot (u v : Vec4) : Int := u.t * v.t - u.x * v.x - u.y * v.y - u.z * v.z
def minkSq (u : Vec4) : Int := minkDot u u

/-- Strict inequality of squared proper time for any nonzero subluminal motion. -/
theorem minkowski_proper_time_sq_lt_coord_sq (T v c : Int)
    (hT : T > 0) (hv_nz : v ≠ 0) (hv_lt : -c < v ∧ v < c) :
    T * T * (c * c - v * v) < T * T * (c * c) ∧ T * T * (c * c - v * v) > 0 := by
  have hT2 : T * T > 0 := Int.mul_pos hT hT
  have hv2 : v * v > 0 := by
    rcases Int.lt_trichotomy v 0 with hneg | hz | hpos
    · exact Int.mul_pos_of_neg_of_neg hneg hneg
    · exact False.elim (hv_nz hz)
    · exact Int.mul_pos hpos hpos
  have hc2v2 : c * c - v * v > 0 := by
    have h := Int.mul_pos (show c - v > 0 by omega) (show c + v > 0 by omega)
    have hid : c * c - v * v = (c - v) * (c + v) := by grind
    omega
  constructor
  · have hmul : T * T * (v * v) > 0 := Int.mul_pos hT2 hv2
    have hid : T * T * (c * c) - T * T * (c * c - v * v) = T * T * (v * v) := by grind
    omega
  · exact Int.mul_pos hT2 hc2v2

/-- Universal Twin Paradox Theorem: for ALL `T > 0`, `c > 0`, `0 < |v| < c`, any proper time `tau`
    satisfying `c^2 * tau^2 = T^2 * (c^2 - v^2)` is strictly less than stay-at-home time `T`. -/
theorem minkowski_twin_paradox_universal (T v c tau : Int)
    (hT : T > 0) (hc : c > 0) (hv_nz : v ≠ 0) (hv_lt : -c < v ∧ v < c)
    (htau_law : c * c * (tau * tau) = T * T * (c * c - v * v)) :
    tau < T := by
  have hlt := (minkowski_proper_time_sq_lt_coord_sq T v c hT hv_nz hv_lt).1
  have hsq : c * c * (tau * tau) < c * c * (T * T) := by
    have : T * T * (c * c) = c * c * (T * T) := by grind
    omega
  rcases int_lt_or_ge tau T with hlt' | hge
  · exact hlt'
  · have hdiff : (tau - T) * (tau + T) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have htau2 : tau * tau ≥ T * T := by
      have : tau * tau - T * T = (tau - T) * (tau + T) := by grind
      omega
    have hc2 : c * c > 0 := Int.mul_pos hc hc
    have hmul : c * c * (tau * tau - T * T) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hid : c * c * (tau * tau) - c * c * (T * T) = c * c * (tau * tau - T * T) := by grind
    omega

/-- Universal Two-Leg Asymmetric Twin Paradox Theorem: any piecewise-inertial outbound + inbound
    traveler with nonzero subluminal speeds `v1, v2` ages strictly less than the stay-at-home twin. -/
theorem minkowski_twin_paradox_two_leg_universal
    (T1 T2 v1 v2 c tau1 tau2 : Int)
    (hT1 : T1 > 0) (hT2 : T2 > 0) (hc : c > 0)
    (hv1_nz : v1 ≠ 0) (hv1_lt : -c < v1 ∧ v1 < c)
    (hv2_nz : v2 ≠ 0) (hv2_lt : -c < v2 ∧ v2 < c)
    (hlaw1 : c * c * (tau1 * tau1) = T1 * T1 * (c * c - v1 * v1))
    (hlaw2 : c * c * (tau2 * tau2) = T2 * T2 * (c * c - v2 * v2)) :
    tau1 + tau2 < T1 + T2 := by
  have h1 := minkowski_twin_paradox_universal T1 v1 c tau1 hT1 hc hv1_nz hv1_lt hlaw1
  have h2 := minkowski_twin_paradox_universal T2 v2 c tau2 hT2 hc hv2_nz hv2_lt hlaw2
  omega

/-- Universal Minkowski Reverse Cauchy-Schwarz Inequality:
    for ALL future-directed timelike 4-vectors `u, v ∈ Z^{1,3}`,
    `minkDot u v > 0` and `(minkDot u v)^2 >= minkSq u * minkSq v`. -/
theorem minkowski_reverse_cauchy_schwarz_universal (u v : Vec4)
    (hu0 : u.t > 0) (hv0 : v.t > 0)
    (hu : minkSq u > 0) (hv : minkSq v > 0) :
    minkDot u v > 0 ∧ minkDot u v * minkDot u v ≥ minkSq u * minkSq v := by
  have hu2 : u.x * u.x + u.y * u.y + u.z * u.z ≥ 0 := by
    have := int_sq_nonneg u.x; have := int_sq_nonneg u.y; have := int_sq_nonneg u.z; omega
  have hv2 : v.x * v.x + v.y * v.y + v.z * v.z ≥ 0 := by
    have := int_sq_nonneg v.x; have := int_sq_nonneg v.y; have := int_sq_nonneg v.z; omega
  have hcs := cauchy_schwarz_3d u.x u.y u.z v.x v.y v.z
  let sp := u.x * v.x + u.y * v.y + u.z * v.z
  let su := u.x * u.x + u.y * u.y + u.z * u.z
  let sv := v.x * v.x + v.y * v.y + v.z * v.z
  have hcs' : sp * sp ≤ su * sv := hcs
  have hdot_pos : minkDot u v > 0 := by
    simp only [minkDot]
    have hu_t : u.t * u.t > su := by simp only [minkSq, minkDot] at hu; omega
    have hv_t : v.t * v.t > sv := by simp only [minkSq, minkDot] at hv; omega
    have hlt : su * sv < (u.t * u.t) * (v.t * v.t) := by
      have p1 : (u.t * u.t - su) * (v.t * v.t) > 0 := Int.mul_pos (by omega) (Int.mul_pos hv0 hv0)
      have p2 : su * (v.t * v.t - sv) ≥ 0 := Int.mul_nonneg hu2 (by omega)
      have hid : (u.t * u.t) * (v.t * v.t) - su * sv =
          (u.t * u.t - su) * (v.t * v.t) + su * (v.t * v.t - sv) := by grind
      omega
    have hsp2 : sp * sp < (u.t * v.t) * (u.t * v.t) := by
      have : (u.t * u.t) * (v.t * v.t) = (u.t * v.t) * (u.t * v.t) := by grind
      omega
    have hutvt : u.t * v.t > 0 := Int.mul_pos hu0 hv0
    rcases int_lt_or_ge sp (u.t * v.t) with hlt' | hge
    · omega
    · have hsq : sp * sp ≥ (u.t * v.t) * (u.t * v.t) := by
        have hd : (sp - u.t * v.t) * (sp + u.t * v.t) ≥ 0 :=
          Int.mul_nonneg (by omega) (by omega)
        have hid : sp * sp - (u.t * v.t) * (u.t * v.t) = (sp - u.t * v.t) * (sp + u.t * v.t) := by grind
        omega
      omega
  constructor
  · exact hdot_pos
  · by_cases hsu0 : su = 0
    · have hx0 : u.x = 0 := by
        have hx := int_sq_nonneg u.x; have hy := int_sq_nonneg u.y; have hz := int_sq_nonneg u.z
        exact (int_sq_eq_zero_iff u.x).mp (by omega)
      have hy0 : u.y = 0 := by
        have hx := int_sq_nonneg u.x; have hy := int_sq_nonneg u.y; have hz := int_sq_nonneg u.z
        exact (int_sq_eq_zero_iff u.y).mp (by omega)
      have hz0 : u.z = 0 := by
        have hx := int_sq_nonneg u.x; have hy := int_sq_nonneg u.y; have hz := int_sq_nonneg u.z
        exact (int_sq_eq_zero_iff u.z).mp (by omega)
      have hterm : u.t * u.t * sv ≥ 0 := Int.mul_nonneg (int_sq_nonneg u.t) hv2
      have hid : minkDot u v * minkDot u v - minkSq u * minkSq v = u.t * u.t * sv := by
        simp only [minkDot, minkSq, sv]; rw [hx0, hy0, hz0]; grind
      omega
    · have hsu_pos : su > 0 := by omega
      have hterm1 := int_sq_nonneg (su * v.t - u.t * sp)
      have hterm2 : minkSq u * (su * sv - sp * sp) ≥ 0 :=
        Int.mul_nonneg (by omega) (by omega)
      have hid : su * (minkDot u v * minkDot u v - minkSq u * minkSq v) =
          (su * v.t - u.t * sp) * (su * v.t - u.t * sp) + minkSq u * (su * sv - sp * sp) := by
        simp only [minkDot, minkSq, su, sv, sp]
        grind
      rcases int_lt_or_ge (minkDot u v * minkDot u v - minkSq u * minkSq v) 0 with hneg | hge
      · have hpos_neg := Int.mul_pos hsu_pos (show -(minkDot u v * minkDot u v - minkSq u * minkSq v) > 0 by omega)
        have : su * (-(minkDot u v * minkDot u v - minkSq u * minkSq v)) =
            -(su * (minkDot u v * minkDot u v - minkSq u * minkSq v)) := by grind
        omega
      · omega

/-- Universal Minkowski Reversed Triangle Inequality:
    for ALL future-directed timelike 4-vectors `u, v` and proper lengths `tu, tv, tuv >= 0`
    with `tu^2 = u^2`, `tv^2 = v^2`, `tuv^2 = (u+v)^2`, we have `tuv >= tu + tv`. -/
theorem minkowski_reversed_triangle_inequality (u v : Vec4) (tu tv tuv : Int)
    (hu0 : u.t > 0) (hv0 : v.t > 0)
    (hu : minkSq u > 0) (hv : minkSq v > 0)
    (htu_nn : tu ≥ 0) (htv_nn : tv ≥ 0) (htuv_nn : tuv ≥ 0)
    (htu : tu * tu = minkSq u) (htv : tv * tv = minkSq v)
    (htuv : tuv * tuv = minkSq (vAdd u v)) :
    tuv ≥ tu + tv := by
  have hrcs := minkowski_reverse_cauchy_schwarz_universal u v hu0 hv0 hu hv
  have hdot_ge : minkDot u v ≥ tu * tv := by
    have hsq : minkDot u v * minkDot u v ≥ (tu * tv) * (tu * tv) := by
      have : (tu * tv) * (tu * tv) = (tu * tu) * (tv * tv) := by grind
      rw [this, htu, htv]
      exact hrcs.2
    rcases int_lt_or_ge (minkDot u v) (tu * tv) with hlt | hge
    · have hdiff : (tu * tv - minkDot u v) * (tu * tv + minkDot u v) > 0 :=
        Int.mul_pos (by omega) (by have := Int.mul_nonneg htu_nn htv_nn; have := hrcs.1; omega)
      have hid : (tu * tv) * (tu * tv) - minkDot u v * minkDot u v =
          (tu * tv - minkDot u v) * (tu * tv + minkDot u v) := by grind
      omega
    · exact hge
  have hadd_sq : minkSq (vAdd u v) = minkSq u + minkSq v + 2 * minkDot u v := by
    simp only [minkSq, minkDot, vAdd]; grind
  have htuv2 : tuv * tuv ≥ (tu + tv) * (tu + tv) := by
    have : (tu + tv) * (tu + tv) = tu * tu + tv * tv + 2 * (tu * tv) := by grind
    omega
  rcases int_lt_or_ge tuv (tu + tv) with hlt | hge
  · have hdiff : ((tu + tv) - tuv) * ((tu + tv) + tuv) > 0 :=
      Int.mul_pos (by omega) (by omega)
    have hid : (tu + tv) * (tu + tv) - tuv * tuv = ((tu + tv) - tuv) * ((tu + tv) + tuv) := by grind
    omega
  · exact hge

/-- Concrete Pythagorean turnaround twin ratios across all 10 triples: `2*r < 2*q`. -/
theorem pythagorean_twin_ratios_10 :
    let triples : List (Int × Int × Int) :=
      [(3,4,5), (4,3,5), (5,12,13), (12,5,13), (8,15,17),
       (15,8,17), (7,24,25), (24,7,25), (20,21,29), (21,20,29)]
    triples.all (fun (p, r, q) =>
      decide (q * q - p * p = r * r ∧ 2 * r < 2 * q)) = true := by
  decide

/-! =========================================================================
    SECTION 4: Universal Covariant Maxwell Field Tensor & Stress-Energy Tensor
    ========================================================================= -/

/-- Exact 3-vector `(x, y, z)` for electric and magnetic fields. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def dot3 (a b : Vec3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def normSq3 (a : Vec3) : Int := dot3 a a
def cross3 (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- First Maxwell Lorentz invariant `I1 = B^2 - E^2`. -/
def maxwellI1 (E B : Vec3) : Int := normSq3 B - normSq3 E

/-- Second Maxwell Lorentz invariant `I2 = -E . B`. -/
def maxwellI2 (E B : Vec3) : Int := -dot3 E B

/-- Contravariant Maxwell field tensor `F^{mu nu}` in `(+,-,-,-)` signature. -/
def maxwellF (E B : Vec3) : Mat4
  | i0, i1 => -E.x
  | i0, i2 => -E.y
  | i0, i3 => -E.z
  | i1, i0 => E.x
  | i1, i2 => -B.z
  | i1, i3 => B.y
  | i2, i0 => E.y
  | i2, i1 => B.z
  | i2, i3 => -B.x
  | i3, i0 => E.z
  | i3, i1 => -B.y
  | i3, i2 => B.x
  | _, _ => 0

/-- Dual contravariant Maxwell tensor `Ftilde^{mu nu} = (1/2) eps^{mu nu rho sigma} F_{rho sigma}`. -/
def maxwellDualF (E B : Vec3) : Mat4
  | i0, i1 => -B.x
  | i0, i2 => -B.y
  | i0, i3 => -B.z
  | i1, i0 => B.x
  | i1, i2 => E.z
  | i1, i3 => -E.y
  | i2, i0 => B.y
  | i2, i1 => -E.z
  | i2, i3 => E.x
  | i3, i0 => B.z
  | i3, i1 => E.y
  | i3, i2 => -E.x
  | _, _ => 0

/-- Lorentz contraction `F_{ab} F^{ab} = sum_{a,b} eta_a eta_b (F^{ab})^2`. -/
def contractFF (F : Mat4) : Int :=
  (etaDiag i0 * etaDiag i0 * F i0 i0 * F i0 i0 + etaDiag i0 * etaDiag i1 * F i0 i1 * F i0 i1 +
   etaDiag i0 * etaDiag i2 * F i0 i2 * F i0 i2 + etaDiag i0 * etaDiag i3 * F i0 i3 * F i0 i3) +
  (etaDiag i1 * etaDiag i0 * F i1 i0 * F i1 i0 + etaDiag i1 * etaDiag i1 * F i1 i1 * F i1 i1 +
   etaDiag i1 * etaDiag i2 * F i1 i2 * F i1 i2 + etaDiag i1 * etaDiag i3 * F i1 i3 * F i1 i3) +
  (etaDiag i2 * etaDiag i0 * F i2 i0 * F i2 i0 + etaDiag i2 * etaDiag i1 * F i2 i1 * F i2 i1 +
   etaDiag i2 * etaDiag i2 * F i2 i2 * F i2 i2 + etaDiag i2 * etaDiag i3 * F i2 i3 * F i2 i3) +
  (etaDiag i3 * etaDiag i0 * F i3 i0 * F i3 i0 + etaDiag i3 * etaDiag i1 * F i3 i1 * F i3 i1 +
   etaDiag i3 * etaDiag i2 * F i3 i2 * F i3 i2 + etaDiag i3 * etaDiag i3 * F i3 i3 * F i3 i3)

/-- Lorentz contraction `F_{ab} G^{ab}`. -/
def contractFG (F G : Mat4) : Int :=
  (etaDiag i0 * etaDiag i0 * F i0 i0 * G i0 i0 + etaDiag i0 * etaDiag i1 * F i0 i1 * G i0 i1 +
   etaDiag i0 * etaDiag i2 * F i0 i2 * G i0 i2 + etaDiag i0 * etaDiag i3 * F i0 i3 * G i0 i3) +
  (etaDiag i1 * etaDiag i0 * F i1 i0 * G i1 i0 + etaDiag i1 * etaDiag i1 * F i1 i1 * G i1 i1 +
   etaDiag i1 * etaDiag i2 * F i1 i2 * G i1 i2 + etaDiag i1 * etaDiag i3 * F i1 i3 * G i1 i3) +
  (etaDiag i2 * etaDiag i0 * F i2 i0 * G i2 i0 + etaDiag i2 * etaDiag i1 * F i2 i1 * G i2 i1 +
   etaDiag i2 * etaDiag i2 * F i2 i2 * G i2 i2 + etaDiag i2 * etaDiag i3 * F i2 i3 * G i2 i3) +
  (etaDiag i3 * etaDiag i0 * F i3 i0 * G i3 i0 + etaDiag i3 * etaDiag i1 * F i3 i1 * G i3 i1 +
   etaDiag i3 * etaDiag i2 * F i3 i2 * G i3 i2 + etaDiag i3 * etaDiag i3 * F i3 i3 * G i3 i3)

/-- Canonical scaled Stress-Energy Tensor:
    `4 T^{mu nu} = 4 * sum_a F^{mu a} eta_a F^{a nu} + eta^{mu nu} * F_{ab} F^{ab}`. -/
def stressEnergy4 (F : Mat4) : Mat4 := fun mu nu =>
  4 * (F mu i0 * etaDiag i0 * F i0 nu + F mu i1 * etaDiag i1 * F i1 nu +
       F mu i2 * etaDiag i2 * F i2 nu + F mu i3 * etaDiag i3 * F i3 nu) +
  etaMat mu nu * contractFF F

/-- Minkowski trace `eta_{mu nu} T^{mu nu}`. -/
def minkTrace (T : Mat4) : Int :=
  etaDiag i0 * T i0 i0 + etaDiag i1 * T i1 i1 + etaDiag i2 * T i2 i2 + etaDiag i3 * T i3 i3

/-- Boosted E, B fields under an x-boost with parameters `(g, bg)`. -/
def boostX_E (g bg : Int) (E B : Vec3) : Vec3 :=
  ⟨E.x, g * E.y - bg * B.z, g * E.z + bg * B.y⟩

def boostX_B (g bg : Int) (E B : Vec3) : Vec3 :=
  ⟨B.x, g * B.y + bg * E.z, g * B.z - bg * E.y⟩

/-- Boosted E, B fields under a y-boost with parameters `(g, bg)`. -/
def boostY_E (g bg : Int) (E B : Vec3) : Vec3 :=
  ⟨g * E.x + bg * B.z, E.y, g * E.z - bg * B.x⟩

def boostY_B (g bg : Int) (E B : Vec3) : Vec3 :=
  ⟨g * B.x - bg * E.z, B.y, g * B.z + bg * E.x⟩

/-- Boosted E, B fields under a z-boost with parameters `(g, bg)`. -/
def boostZ_E (g bg : Int) (E B : Vec3) : Vec3 :=
  ⟨g * E.x - bg * B.y, g * E.y + bg * B.x, E.z⟩

def boostZ_B (g bg : Int) (E B : Vec3) : Vec3 :=
  ⟨g * B.x + bg * E.y, g * B.y - bg * E.x, B.z⟩

/-- Spatial z-rotated fields with `(c, s)`. -/
def rotZ_V (c s : Int) (V : Vec3) : Vec3 :=
  ⟨c * V.x - s * V.y, s * V.x + c * V.y, V.z⟩

/-- Universal antisymmetry of the Maxwell field tensor `F^{mu nu} + F^{nu mu} = 0`. -/
theorem maxwellF_antisym (E B : Vec3) (mu nu : Idx4) :
    maxwellF E B mu nu + maxwellF E B nu mu = 0 := by
  cases mu <;> cases nu <;> simp [maxwellF] <;> omega

/-- Universal exact scalar contraction `F_{ab} F^{ab} = 2 * (B^2 - E^2) = 2 * I1`. -/
theorem maxwell_F2_exact (E B : Vec3) :
    contractFF (maxwellF E B) = 2 * maxwellI1 E B := by
  simp only [contractFF, maxwellF, maxwellI1, normSq3, dot3, etaDiag]
  grind

/-- Universal exact dual contraction `F_{ab} Ftilde^{ab} = -4 * (E . B) = 4 * I2`. -/
theorem maxwell_F_dualF_exact (E B : Vec3) :
    contractFG (maxwellF E B) (maxwellDualF E B) = 4 * maxwellI2 E B := by
  simp only [contractFG, maxwellF, maxwellDualF, maxwellI2, dot3, etaDiag]
  grind

/-- Universal tensor transformation law: `boostX(g, bg) * F(E, B) * boostX(g, bg)^T = F(E', B')`
    for ALL fields `(E, B)` and ALL `(g, bg)` with `g^2 - bg^2 = 1`. -/
theorem maxwell_boost_x_tensor_law (g bg : Int) (h : g * g - bg * bg = 1) (E B : Vec3) :
    matMul (matMul (boostX g bg) (maxwellF E B)) (matT (boostX g bg)) =
    maxwellF (boostX_E g bg E B) (boostX_B g bg E B) := by
  funext i j
  cases i <;> cases j <;>
    simp [matMul, matT, boostX, scaledBoostX, maxwellF, boostX_E, boostX_B] <;> grind

/-- Universal Lorentz invariance of `I1 = B^2 - E^2` under x-boosts. -/
theorem maxwell_I1_boost_x_invariant (g bg : Int) (h : g * g - bg * bg = 1) (E B : Vec3) :
    maxwellI1 (boostX_E g bg E B) (boostX_B g bg E B) = maxwellI1 E B := by
  simp only [maxwellI1, boostX_E, boostX_B, normSq3, dot3]
  grind

/-- Universal Lorentz invariance of `I2 = -E . B` under x-boosts. -/
theorem maxwell_I2_boost_x_invariant (g bg : Int) (h : g * g - bg * bg = 1) (E B : Vec3) :
    maxwellI2 (boostX_E g bg E B) (boostX_B g bg E B) = maxwellI2 E B := by
  simp only [maxwellI2, boostX_E, boostX_B, dot3]
  grind

/-- Universal Lorentz invariance of `I1 = B^2 - E^2` under y-boosts. -/
theorem maxwell_I1_boost_y_invariant (g bg : Int) (h : g * g - bg * bg = 1) (E B : Vec3) :
    maxwellI1 (boostY_E g bg E B) (boostY_B g bg E B) = maxwellI1 E B := by
  simp only [maxwellI1, boostY_E, boostY_B, normSq3, dot3]
  grind

/-- Universal Lorentz invariance of `I2 = -E . B` under y-boosts. -/
theorem maxwell_I2_boost_y_invariant (g bg : Int) (h : g * g - bg * bg = 1) (E B : Vec3) :
    maxwellI2 (boostY_E g bg E B) (boostY_B g bg E B) = maxwellI2 E B := by
  simp only [maxwellI2, boostY_E, boostY_B, dot3]
  grind

/-- Universal Lorentz invariance of `I1 = B^2 - E^2` under z-boosts. -/
theorem maxwell_I1_boost_z_invariant (g bg : Int) (h : g * g - bg * bg = 1) (E B : Vec3) :
    maxwellI1 (boostZ_E g bg E B) (boostZ_B g bg E B) = maxwellI1 E B := by
  simp only [maxwellI1, boostZ_E, boostZ_B, normSq3, dot3]
  grind

/-- Universal Lorentz invariance of `I2 = -E . B` under z-boosts. -/
theorem maxwell_I2_boost_z_invariant (g bg : Int) (h : g * g - bg * bg = 1) (E B : Vec3) :
    maxwellI2 (boostZ_E g bg E B) (boostZ_B g bg E B) = maxwellI2 E B := by
  simp only [maxwellI2, boostZ_E, boostZ_B, dot3]
  grind

/-- Universal rotational invariance of `I1` and `I2` under z-rotations `c^2 + s^2 = 1`. -/
theorem maxwell_invariants_rot_z_invariant (c s : Int) (h : c * c + s * s = 1) (E B : Vec3) :
    maxwellI1 (rotZ_V c s E) (rotZ_V c s B) = maxwellI1 E B ∧
    maxwellI2 (rotZ_V c s E) (rotZ_V c s B) = maxwellI2 E B := by
  simp only [maxwellI1, maxwellI2, rotZ_V, normSq3, dot3]
  constructor <;> grind

/-- Universal symmetry of the Maxwell stress-energy tensor: `4 T^{mu nu} = 4 T^{nu mu}`. -/
theorem maxwell_stress_energy_symmetric (E B : Vec3) (mu nu : Idx4) :
    stressEnergy4 (maxwellF E B) mu nu = stressEnergy4 (maxwellF E B) nu mu := by
  cases mu <;> cases nu <;>
    simp [stressEnergy4, maxwellF, etaMat, etaDiag, contractFF] <;> grind

/-- Exact energy density & Weak Energy Condition: `4 T^{00} = 2 * (E^2 + B^2) >= 0`. -/
theorem maxwell_stress_energy_energy_density (E B : Vec3) :
    stressEnergy4 (maxwellF E B) i0 i0 = 2 * (normSq3 E + normSq3 B) ∧
    stressEnergy4 (maxwellF E B) i0 i0 ≥ 0 := by
  have heq : stressEnergy4 (maxwellF E B) i0 i0 = 2 * (normSq3 E + normSq3 B) := by
    simp only [stressEnergy4, maxwellF, etaMat, etaDiag, contractFF, normSq3, dot3]
    grind
  constructor
  · exact heq
  · rw [heq]
    simp only [normSq3, dot3]
    have := int_sq_nonneg E.x; have := int_sq_nonneg E.y; have := int_sq_nonneg E.z
    have := int_sq_nonneg B.x; have := int_sq_nonneg B.y; have := int_sq_nonneg B.z
    omega

/-- Exact Poynting flux vector: `(4 T^{01}, 4 T^{02}, 4 T^{03}) = 4 * (E x B)`. -/
theorem maxwell_stress_energy_poynting (E B : Vec3) :
    stressEnergy4 (maxwellF E B) i0 i1 = 4 * (cross3 E B).x ∧
    stressEnergy4 (maxwellF E B) i0 i2 = 4 * (cross3 E B).y ∧
    stressEnergy4 (maxwellF E B) i0 i3 = 4 * (cross3 E B).z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [stressEnergy4, maxwellF, etaMat, etaDiag, contractFF, cross3]; grind)

/-- Universal 4D Conformal Tracelessness of Maxwell's Stress-Energy Tensor:
    `eta_{mu nu} (4 T^{mu nu}) = 0` identically for ALL fields `(E, B) ∈ Z^3 x Z^3`. -/
theorem maxwell_stress_energy_traceless_universal (E B : Vec3) :
    minkTrace (stressEnergy4 (maxwellF E B)) = 0 := by
  simp only [minkTrace, stressEnergy4, maxwellF, etaMat, etaDiag, contractFF]
  grind

/-- Exact d-dimensional trace law: `Tr_d(4 T) = (d - 4) * F_{ab} F^{ab} = 2 * (d - 4) * I1`,
    proving that conformal tracelessness of Maxwell theory is uniquely 4-dimensional. -/
theorem maxwell_d_dim_trace_formula (d : Int) (E B : Vec3) :
    (-4 * contractFF (maxwellF E B) + d * contractFF (maxwellF E B)) =
    2 * (d - 4) * maxwellI1 E B := by
  rw [maxwell_F2_exact E B]
  grind

/-- Master Dominant Energy Condition Identity for ALL electromagnetic fields `(E, B) ∈ Z^3 x Z^3`:
    `(E^2 + B^2)^2 - 4 |E x B|^2 = (B^2 - E^2)^2 + 4 (E . B)^2 >= 0`. -/
theorem maxwell_dominant_energy_master_identity (E B : Vec3) :
    (normSq3 E + normSq3 B) * (normSq3 E + normSq3 B) - 4 * normSq3 (cross3 E B) =
    maxwellI1 E B * maxwellI1 E B + 4 * (maxwellI2 E B * maxwellI2 E B) ∧
    (normSq3 E + normSq3 B) * (normSq3 E + normSq3 B) - 4 * normSq3 (cross3 E B) ≥ 0 := by
  have hid : (normSq3 E + normSq3 B) * (normSq3 E + normSq3 B) - 4 * normSq3 (cross3 E B) =
      maxwellI1 E B * maxwellI1 E B + 4 * (maxwellI2 E B * maxwellI2 E B) := by
    simp only [normSq3, dot3, cross3, maxwellI1, maxwellI2]
    grind
  constructor
  · exact hid
  · rw [hid]
    have h1 := int_sq_nonneg (maxwellI1 E B)
    have h2 := int_sq_nonneg (maxwellI2 E B)
    omega

/-- Universal Dominant Energy Condition directly on `4 T^{mu nu}`:
    `(4 T^{00})^2 - ((4 T^{01})^2 + (4 T^{02})^2 + (4 T^{03})^2) = 4 I1^2 + 16 I2^2 >= 0`. -/
theorem maxwell_dominant_energy_condition_tensor (E B : Vec3) :
    let T := stressEnergy4 (maxwellF E B)
    T i0 i0 * T i0 i0 - (T i0 i1 * T i0 i1 + T i0 i2 * T i0 i2 + T i0 i3 * T i0 i3) =
    4 * (maxwellI1 E B * maxwellI1 E B) + 16 * (maxwellI2 E B * maxwellI2 E B) ∧
    T i0 i0 * T i0 i0 ≥ T i0 i1 * T i0 i1 + T i0 i2 * T i0 i2 + T i0 i3 * T i0 i3 := by
  have hT00 := (maxwell_stress_energy_energy_density E B).1
  have hP := maxwell_stress_energy_poynting E B
  have hM := maxwell_dominant_energy_master_identity E B
  have heq : stressEnergy4 (maxwellF E B) i0 i0 * stressEnergy4 (maxwellF E B) i0 i0 -
      (stressEnergy4 (maxwellF E B) i0 i1 * stressEnergy4 (maxwellF E B) i0 i1 +
       stressEnergy4 (maxwellF E B) i0 i2 * stressEnergy4 (maxwellF E B) i0 i2 +
       stressEnergy4 (maxwellF E B) i0 i3 * stressEnergy4 (maxwellF E B) i0 i3) =
      4 * ((normSq3 E + normSq3 B) * (normSq3 E + normSq3 B) - 4 * normSq3 (cross3 E B)) := by
    rw [hT00, hP.1, hP.2.1, hP.2.2]
    simp only [normSq3, dot3]
    grind
  constructor
  · rw [heq, hM.1]; grind
  · have hnn := hM.2
    omega

/-- Exact Null Plane-Wave Saturation Criterion:
    `T^{00} = |S|` (i.e. `(E^2+B^2)^2 = 4|E x B|^2`) iff BOTH Lorentz invariants vanish (`I1 = 0 ∧ I2 = 0`). -/
theorem maxwell_null_wave_saturation_iff (E B : Vec3) :
    (normSq3 E + normSq3 B) * (normSq3 E + normSq3 B) = 4 * normSq3 (cross3 E B) ↔
    maxwellI1 E B = 0 ∧ maxwellI2 E B = 0 := by
  have hM := (maxwell_dominant_energy_master_identity E B).1
  constructor
  · intro hsat
    have hz : maxwellI1 E B * maxwellI1 E B + (2 * maxwellI2 E B) * (2 * maxwellI2 E B) = 0 := by
      have : (2 * maxwellI2 E B) * (2 * maxwellI2 E B) = 4 * (maxwellI2 E B * maxwellI2 E B) := by grind
      omega
    have ⟨h1, h2⟩ := (sum_two_sq_eq_zero_iff (maxwellI1 E B) (2 * maxwellI2 E B)).mp hz
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hM
    omega

/-- Exact pure-E frame elimination: for `E=(0,5,0), B=(0,0,3)`, an x-boost at `beta = 3/5`
    (`r=4, p=3, q=5`) eliminates `B'` completely (`r*B'_z = 0, r*E'_y = 16`). -/
theorem maxwell_pure_E_frame_elimination :
    boostX_B 5 3 ⟨0, 5, 0⟩ ⟨0, 0, 3⟩ = ⟨0, 0, 0⟩ ∧
    boostX_E 5 3 ⟨0, 5, 0⟩ ⟨0, 0, 3⟩ = ⟨0, 16, 0⟩ := by
  decide

/-- Exact pure-B frame elimination: for `E=(0,3,0), B=(0,0,5)`, an x-boost at `beta = 3/5`
    (`r=4, p=3, q=5`) eliminates `E'` completely (`r*E'_y = 0, r*B'_z = 16`). -/
theorem maxwell_pure_B_frame_elimination :
    boostX_E 5 3 ⟨0, 3, 0⟩ ⟨0, 0, 5⟩ = ⟨0, 0, 0⟩ ∧
    boostX_B 5 3 ⟨0, 3, 0⟩ ⟨0, 0, 5⟩ = ⟨0, 0, 16⟩ := by
  decide

/-! =========================================================================
    SECTION 5: Universal Relativistic Kinematics & Particle Thresholds
    ========================================================================= -/

/-- Universal Mandelstam Sum Rule: for ALL 4-momenta `p1, p2, p3, p4 ∈ Z^{1,3}` satisfying
    4-momentum conservation `p1 + p2 = p3 + p4`, `s + t + u = p1^2 + p2^2 + p3^2 + p4^2`. -/
theorem mandelstam_sum_rule_universal (p1 p2 p3 p4 : Vec4)
    (hcons : vAdd p1 p2 = vAdd p3 p4) :
    minkSq (vAdd p1 p2) + minkSq (vSub p1 p3) + minkSq (vSub p1 p4) =
    minkSq p1 + minkSq p2 + minkSq p3 + minkSq p4 := by
  have ht : p1.t + p2.t = p3.t + p4.t := congrArg Vec4.t hcons
  have hx : p1.x + p2.x = p3.x + p4.x := congrArg Vec4.x hcons
  have hy : p1.y + p2.y = p3.y + p4.y := congrArg Vec4.y hcons
  have hz : p1.z + p2.z = p3.z + p4.z := congrArg Vec4.z hcons
  simp only [minkSq, minkDot, vAdd, vSub]
  grind

/-- Universal Bevatron Antiproton Threshold Theorem (`p + p -> p + p + p + pbar`):
    for ALL proton masses `m > 0`, `s = 2 m^2 + 2 m E_lab = (4 m)^2` iff `E_lab = 7 m`,
    giving lab kinetic energy `K_lab = E_lab - m = 6 m`. -/
theorem bevatron_antiproton_threshold_7m (m E_lab : Int) (hm : m > 0) :
    (2 * m * m + 2 * m * E_lab = (4 * m) * (4 * m) ↔ E_lab = 7 * m) ∧
    (E_lab = 7 * m → E_lab - m = 6 * m) := by
  constructor
  · constructor
    · intro h
      have hfac : 2 * m * (E_lab - 7 * m) = 0 := by grind
      rcases Int.mul_eq_zero.mp hfac with h1 | h2
      · omega
      · omega
    · intro h; rw [h]; grind
  · intro h; omega

/-- Exact `Z[sqrt(3)]` 4-momentum witness for Bevatron antiproton threshold:
    `p1 = (7m, 4*sqrt(3)*m)`, `p2 = (m, 0)`, each of 4 final nucleons `pf = (2m, sqrt(3)*m)`. -/
theorem bevatron_antiproton_zsqrt3_witness (m : Int) :
    (7 * m) * (7 * m) - 3 * (4 * m) * (4 * m) = m * m ∧
    (2 * m) * (2 * m) - 3 * m * m = m * m ∧
    4 * (2 * m) = 7 * m + m ∧
    4 * m = 4 * m + 0 := by
  refine ⟨by grind, by grind, by omega, by omega⟩

/-- Universal Electron Pair-Production Fixed-Target Threshold (`gamma + e- -> 3 e`):
    for ALL `m > 0`, `s = m^2 + 2 m E_gamma = (3 m)^2` iff `E_gamma = 4 m`. -/
theorem pair_production_threshold_4m (m E_gamma : Int) (hm : m > 0) :
    m * m + 2 * m * E_gamma = (3 * m) * (3 * m) ↔ E_gamma = 4 * m := by
  constructor
  · intro h
    have hfac : 2 * m * (E_gamma - 4 * m) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfac with h1 | h2
    · omega
    · omega
  · intro h; rw [h]; grind

/-- Universal Center-of-Mass Pair-Production Threshold (`gamma + gamma -> e- + e+`):
    total CM energy `2 E_cm = 2 m` (strictly half the fixed-target threshold `4 m`). -/
theorem pair_production_cm_threshold_2m (m E_cm : Int) (hm : m > 0) (he : E_cm ≥ 0) :
    (2 * E_cm) * (2 * E_cm) = (2 * m) * (2 * m) ↔ E_cm = m := by
  constructor
  · intro h
    have hfac : 4 * (E_cm - m) * (E_cm + m) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfac with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h4
      · omega
      · omega
    · omega
  · intro h; rw [h]

/-- Exact Pythagorean threshold witness for fixed-target `gamma + e- -> 3 e`:
    all 3 final electrons move at `beta_cm = 4/5, gamma_cm = 5/3`. -/
theorem pair_production_threshold_pythagorean_witness (m : Int) :
    let pe : Vec4 := ⟨3 * m, 0, 0, 0⟩
    let pg : Vec4 := ⟨12 * m, 12 * m, 0, 0⟩
    let pf : Vec4 := ⟨5 * m, 4 * m, 0, 0⟩
    minkSq pf = (3 * m) * (3 * m) ∧
    minkSq (vAdd pe pg) = (9 * m) * (9 * m) ∧
    3 * pf.t = pe.t + pg.t ∧ 3 * pf.x = pe.x + pg.x := by
  simp only [minkSq, minkDot, vAdd]
  refine ⟨by grind, by grind, by omega, by omega⟩

/-- Universal Compton Scattering Exact 4-Momentum & Mass-Shell Theorem:
    for ALL masses `m`, photon energies `w`, and rational scattering angles `(c/d, s/d)`
    satisfying `c^2 + s^2 = d^2`, with denominator `D = m*d + w*(d - c)` and scale `S = D*d`,
    the scattered photon is strictly massless AND the recoil electron lies EXACTLY on mass shell
    `(p'_e)^2 = (m * S)^2`. -/
theorem compton_energy_shift_exact (m w c s d : Int) (hang : c * c + s * s = d * d) :
    let D := m * d + w * (d - c)
    let S := D * d
    let pe : Vec4 := ⟨m * S, 0, 0, 0⟩
    let pg : Vec4 := ⟨w * S, w * S, 0, 0⟩
    let pgp : Vec4 := ⟨m * w * d * d, m * w * d * c, m * w * d * s, 0⟩
    let pep : Vec4 := vSub (vAdd pe pg) pgp
    minkSq pgp = 0 ∧
    minkSq pep = (m * S) * (m * S) ∧
    minkSq (vAdd pe pg) = minkSq (vAdd pep pgp) := by
  simp only [minkSq, minkDot, vAdd, vSub]
  refine ⟨by grind, by grind, by grind⟩

/-- Universal Compton wavelength shift formula (cleared of denominators):
    `1/w' - 1/w = (1 - cos theta) / m`. -/
theorem compton_wavelength_shift_universal (m w c d : Int) :
    let D := m * d + w * (d - c)
    m * (D - m * d) = m * w * (d - c) := by
  grind

/-- Exact Compton backscatter maximum energy shift at `cos theta = -1` (`c = -1, d = 1`):
    `w'_back = m*w / (m + 2*w)` is strictly less than or equal to `w'(theta)` for all `cos theta ∈ [-1, 1]`. -/
theorem compton_backscatter_min_energy (m w c d : Int)
    (hw : w > 0) (hc : -d ≤ c ∧ c ≤ d) :
    (m * d + w * (d - c)) ≤ (m + 2 * w) * d := by
  have h1 : d - c ≤ 2 * d := by omega
  have h2 : w * (2 * d - (d - c)) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have hid : (m + 2 * w) * d - (m * d + w * (d - c)) = w * (2 * d - (d - c)) := by grind
  omega

/-- Exact Compton forward scattering (`cos theta = 1`): zero energy shift `w' = w`. -/
theorem compton_forward_zero_shift (m w d : Int) :
    (m * d + w * (d - d)) = m * d := by
  grind

/-! =========================================================================
    SECTION 6: 16 Broken-Model Negative Controls (`neg_ctrl_01` .. `neg_ctrl_16`)
    ========================================================================= -/

/-- Galilean x-boost matrix scaled by `5` for `beta = 3/5`. -/
def galileanBoostX_3_5 : Mat4
  | i0, i0 => 5
  | i1, i0 => -3
  | i1, i1 => 5
  | i2, i2 => 5
  | i3, i3 => 5
  | _, _ => 0

/-- NEG_CTRL_01: Galilean boost violates Minkowski metric invariance `G^T eta G != 25 * eta`. -/
theorem neg_ctrl_01_galilean_boost_violates_eta :
    ¬ PreservesEtaScaled galileanBoostX_3_5 5 := by
  intro h
  have h00 := congrArg (fun M => M i0 i0) h
  simp [matMul, matT, matScale, etaMat, etaDiag, galileanBoostX_3_5] at h00

/-- NEG_CTRL_02: Superluminal velocity `p > q > 0` yields strictly negative `q^2 - p^2 < 0`. -/
theorem neg_ctrl_02_superluminal_negative_gamma_denom (p q : Int) (hq : q > 0) (hgt : p > q) :
    q * q - p * p < 0 := by
  have h := Int.mul_pos (show p - q > 0 by omega) (show p + q > 0 by omega)
  have hid : p * p - q * q = (p - q) * (p + q) := by grind
  omega

/-- NEG_CTRL_03: Galilean velocity addition `3/5 + 4/5 = 7/5 > 1` violates the speed-of-light barrier. -/
theorem neg_ctrl_03_galilean_vel_add_exceeds_c :
    qLt qOne (qAdd ⟨3, 5, by omega⟩ ⟨4, 5, by omega⟩) := by
  simp [qLt, qOne, qAdd]

/-- Spatial parity reflection `P = diag(1, -1, 1, 1)`. -/
def parityMat : Mat4
  | i0, i0 => 1
  | i1, i1 => -1
  | i2, i2 => 1
  | i3, i3 => 1
  | _, _ => 0

/-- NEG_CTRL_04: Improper spatial parity reflection has `det4(P) = -1 != 1` (excluded from `SO+(1,3)`). -/
theorem neg_ctrl_04_parity_reflection_det_neg_one :
    det4 parityMat = -1 ∧ det4 parityMat ≠ 1 := by
  constructor <;> simp [det4, det3, parityMat]

/-- Time-and-x reversal `T = diag(-1, -1, 1, 1)`. -/
def timeRevMat : Mat4
  | i0, i0 => -1
  | i1, i1 => -1
  | i2, i2 => 1
  | i3, i3 => 1
  | _, _ => 0

/-- NEG_CTRL_05: `T = diag(-1,-1,1,1)` preserves `eta` and has `det = 1`, yet fails orthochronous `T_00 > 0`. -/
theorem neg_ctrl_05_time_reversal_not_orthochronous :
    PreservesEta timeRevMat ∧ det4 timeRevMat = 1 ∧ ¬ (timeRevMat i0 i0 > 0) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    cases i <;> cases j <;> simp [matMul, matT, etaMat, etaDiag, timeRevMat]
  · simp [det4, det3, timeRevMat]
  · simp [timeRevMat]

/-- NEG_CTRL_06: Claiming orthogonal boosts commute is false (`(1,2)` commutator = 12 != 0). -/
theorem neg_ctrl_06_boosts_fail_commutativity :
    matMul (scaledBoostX 3 4 5) (scaledBoostY 4 3 5) i1 i2 -
    matMul (scaledBoostY 4 3 5) (scaledBoostX 3 4 5) i1 i2 = 12 := by
  simp [matMul, scaledBoostX, scaledBoostY]

/-- NEG_CTRL_07: Euclidean twin claim `tau >= T` is impossible for any nonzero subluminal motion. -/
theorem neg_ctrl_07_euclidean_twin_claim_false (T v c tau : Int)
    (hT : T > 0) (hc : c > 0) (hv_nz : v ≠ 0) (hv_lt : -c < v ∧ v < c)
    (htau_law : c * c * (tau * tau) = T * T * (c * c - v * v)) :
    ¬ (tau ≥ T) := by
  have hlt := minkowski_twin_paradox_universal T v c tau hT hc hv_nz hv_lt htau_law
  omega

/-- NEG_CTRL_08: Galilean field transformation breaks Maxwell invariant `I1` on `GENERAL_EB`. -/
theorem neg_ctrl_08_galilean_field_transform_breaks_I1 :
    let F := maxwellF ⟨3, -2, 6⟩ ⟨4, 5, -1⟩
    let Fg := matMul (matMul galileanBoostX_3_5 F) (matT galileanBoostX_3_5)
    contractFF Fg ≠ 625 * contractFF F := by
  decide

/-- NEG_CTRL_09: Flipping the sign of `-bg * B.z` to `+bg * B.z` in `E'_y` breaks `I2` invariance. -/
theorem neg_ctrl_09_wrong_boost_sign_breaks_I2 :
    let E : Vec3 := ⟨3, -2, 6⟩
    let B : Vec3 := ⟨4, 5, -1⟩
    let E_bad : Vec3 := ⟨4 * E.x, 5 * E.y + 3 * B.z, 5 * E.z + 3 * B.y⟩
    let B_ok  : Vec3 := ⟨4 * B.x, 5 * B.y + 3 * E.z, 5 * B.z - 3 * E.y⟩
    maxwellI2 E_bad B_ok ≠ 16 * maxwellI2 E B := by
  decide

/-- Non-antisymmetric perturbation of Maxwell tensor: sets `F^{00} = 1`. -/
def nonAntisymF (E B : Vec3) : Mat4 := fun i j =>
  if i = i0 ∧ j = i0 then 1 else maxwellF E B i j

/-- NEG_CTRL_10: Adding a non-antisymmetric entry `F^{00} = 1` breaks canonical stress-energy tracelessness. -/
theorem neg_ctrl_10_non_antisymmetric_F_breaks_tracelessness (E B : Vec3) :
    minkTrace (stressEnergy4 (nonAntisymF E B)) = 8 ∧
    minkTrace (stressEnergy4 (nonAntisymF E B)) ≠ 0 := by
  have h : minkTrace (stressEnergy4 (nonAntisymF E B)) = 8 := by
    simp only [minkTrace, stressEnergy4, nonAntisymF, maxwellF, etaMat, etaDiag, contractFF]
    grind
  exact ⟨h, by omega⟩

/-- NEG_CTRL_11: In any dimension `d != 4`, Maxwell trace `2*(d - 4)*I1` fails to vanish whenever `I1 != 0`. -/
theorem neg_ctrl_11_non_4d_breaks_tracelessness (d : Int) (E B : Vec3)
    (hd : d ≠ 4) (hI1 : maxwellI1 E B ≠ 0) :
    2 * (d - 4) * maxwellI1 E B ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · rcases Int.mul_eq_zero.mp h1 with h3 | h4
    · omega
    · exact hd (by omega)
  · exact hI1 h2

/-- NEG_CTRL_12: Non-null field `GENERAL_EB` cannot saturate `T^{00} = |S|` (gap = 113 > 0). -/
theorem neg_ctrl_12_non_null_field_cannot_saturate_DEC :
    let E : Vec3 := ⟨3, -2, 6⟩
    let B : Vec3 := ⟨4, 5, -1⟩
    (normSq3 E + normSq3 B) * (normSq3 E + normSq3 B) - 4 * normSq3 (cross3 E B) = 113 ∧
    (normSq3 E + normSq3 B) * (normSq3 E + normSq3 B) ≠ 4 * normSq3 (cross3 E B) := by
  decide

/-- NEG_CTRL_13: Naive Bevatron antiproton threshold `E_lab = 4 m` yields `s = 10 m^2 < 16 m^2`. -/
theorem neg_ctrl_13_naive_bevatron_4m_fails (m : Int) (hm : m > 0) :
    2 * m * m + 2 * m * (4 * m) < (4 * m) * (4 * m) := by
  have hm2 : m * m > 0 := Int.mul_pos hm hm
  have hid : (4 * m) * (4 * m) - (2 * m * m + 2 * m * (4 * m)) = 6 * (m * m) := by grind
  omega

/-- NEG_CTRL_14: Naive fixed-target pair-production threshold `E_gamma = 2 m` yields `s = 5 m^2 < 9 m^2`. -/
theorem neg_ctrl_14_naive_pair_prod_2m_fails (m : Int) (hm : m > 0) :
    m * m + 2 * m * (2 * m) < (3 * m) * (3 * m) := by
  have hm2 : m * m > 0 := Int.mul_pos hm hm
  have hid : (3 * m) * (3 * m) - (m * m + 2 * m * (2 * m)) = 4 * (m * m) := by grind
  omega

/-- NEG_CTRL_15: Wrong denominator sign in Compton formula (`m - w*(1-cos theta)`) breaks recoil mass shell. -/
theorem neg_ctrl_15_wrong_compton_sign_breaks_mass_shell :
    let pe : Vec4 := ⟨3, 0, 0, 0⟩
    let pg : Vec4 := ⟨2, 2, 0, 0⟩
    let pgp_bad : Vec4 := ⟨6, 0, 6, 0⟩
    let pep_bad : Vec4 := vSub (vAdd pe pg) pgp_bad
    minkSq pep_bad ≠ 9 := by
  decide

/-- NEG_CTRL_16: Violating 4-momentum conservation breaks the Mandelstam sum rule `s + t + u = sum m_i^2`. -/
theorem neg_ctrl_16_nonconserved_momentum_breaks_mandelstam :
    let p1 : Vec4 := ⟨5, 3, 0, 0⟩
    let p2 : Vec4 := ⟨13, -12, 0, 0⟩
    let p3 : Vec4 := ⟨10, -6, 0, 0⟩
    let p4_bad : Vec4 := ⟨9, -3, 0, 0⟩
    minkSq (vAdd p1 p2) + minkSq (vSub p1 p3) + minkSq (vSub p1 p4_bad) ≠
    minkSq p1 + minkSq p2 + minkSq p3 + minkSq p4_bad := by
  decide

end RelativityMaxwellLorentz
