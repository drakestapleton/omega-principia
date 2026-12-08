/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/hyperbolic_geometry_gauss_bonnet/HyperbolicGeometryGaussBonnetLaw.lean

  Standalone Zero-Mathlib Lean 4 Formal Certification for:
  Exact Zero-Float Non-Euclidean Geometry (H^2 vs S^2 vs R^2),
  Poincare Half-Plane & Hyperboloid Isometries, Modular Group PSL(2,Z),
  Constant-Curvature Trigonometry, Discrete Theorema Egregium,
  Platonic Gauss-Bonnet, & Hurwitz's (2,3,7) Minimal Area / 84(g-1) Bound.

  Contents:
  - Section 1: Exact Gaussian Integer (ZI) & Ordered-Ring Foundations
  - Section 2: Universal Poincare Upper Half-Plane H^2 & SL(2,Q)/SL(2,Z) Mobius Isometries
  - Section 3: Universal Cayley Transform H^2 <-> D Metric Isometry & Bijection
  - Section 4: Universal Hyperboloid Model H^2 c R^{1,2}, Reversed Cauchy-Schwarz,
               SO+(1,2) Lorentz Isometries, Hyperbolic Law of Cosines & Hyperbolic Pythagoras,
               & Universal Hyperboloid <-> Poincare Disk Stereographic Isometry
  - Section 5: Universal Spherical S^2 Geometry, Cauchy-Schwarz, SO(3) Isometries,
               Spherical Law of Cosines & Spherical Pythagoras
  - Section 6: Universal Classification of Regular {p,q} Tilings (K = +1, 0, -1),
               Universal Platonic Gauss-Bonnet (sum K_v = 4*pi), Universal Schwarz Triangle
               Classification, & Universal Hurwitz (2,3,7) Minimal Area >= pi/42 + 84(g-1) Bound
  - Section 7: Universal Discrete Theorema Egregium (Intrinsic Gram/Angle Invariance under
               Extrinsic 3D Hinge Bending) & Positive-Definite Binary Quadratic Form Reduction
  - Section 8: 18 Formal Broken-Model Negative Controls (neg_ctrl_01_* .. neg_ctrl_18_*)

  Standalone core Lean 4 (zero Mathlib, complete kernel-checked proofs,
  standard core axioms [propext, Classical.choice, Quot.sound] only).
-/

namespace HyperbolicGeometryGaussBonnetLaw

/-! ============================================================================
    SECTION 1: EXACT GAUSSIAN INTEGER (ZI) & ORDERED-RING FOUNDATIONS
    ============================================================================ -/

/-- Exact Gaussian integer a + b*i. -/
structure ZI where
  re : Int
  im : Int
  deriving DecidableEq

def zadd (x y : ZI) : ZI := ⟨x.re + y.re, x.im + y.im⟩
def zsub (x y : ZI) : ZI := ⟨x.re - y.re, x.im - y.im⟩
def zmul (x y : ZI) : ZI := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def zconj (x : ZI) : ZI := ⟨x.re, -x.im⟩
def znorm (x : ZI) : Int := x.re * x.re + x.im * x.im
def zscale (k : Int) (x : ZI) : ZI := ⟨k * x.re, k * x.im⟩

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := by grind
    omega

theorem int_sq_pos_of_ne_zero {a : Int} (h : a ≠ 0) : 0 < a * a := by
  by_cases hp : 0 < a
  · exact Int.mul_pos hp hp
  · have hn : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hn hn
    have heq : (-a) * (-a) = a * a := by grind
    omega

theorem int_sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ha
    · have hp := int_sq_pos_of_ne_zero ha
      omega
  · intro h; subst h; rfl

theorem int_sum_two_sq_nonneg (a b : Int) : 0 ≤ a * a + b * b := by
  have h1 := int_sq_nonneg a
  have h2 := int_sq_nonneg b
  omega

theorem int_sum_two_sq_eq_zero_iff (a b : Int) : a * a + b * b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h1 := int_sq_nonneg a
    have h2 := int_sq_nonneg b
    have ha : a * a = 0 := by omega
    have hb : b * b = 0 := by omega
    exact ⟨(int_sq_eq_zero_iff a).mp ha, (int_sq_eq_zero_iff b).mp hb⟩
  · intro ⟨ha, hb⟩; subst ha; subst hb; rfl

theorem int_sq_le_sq_of_nonneg {a b : Int} (hsq : a * a ≤ b * b) (hb : 0 ≤ b) :
    a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hlt : b < a := by omega
    have hdiff : 0 < (a - b) * (a + b) := Int.mul_pos (by omega) (by omega)
    have hid : (a - b) * (a + b) = a * a - b * b := by grind
    omega

theorem int_abs_le_of_sq_le_sq {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    -b ≤ a ∧ a ≤ b := by
  constructor
  · by_cases h : -b ≤ a
    · exact h
    · have h1 : 0 < (-a - b) * (-a + b) := Int.mul_pos (by omega) (by omega)
      have hid : (-a - b) * (-a + b) = a * a - b * b := by grind
      omega
  · by_cases h : a ≤ b
    · exact h
    · have h1 : 0 < (a - b) * (a + b) := Int.mul_pos (by omega) (by omega)
      have hid : (a - b) * (a + b) = a * a - b * b := by grind
      omega

theorem znorm_nonneg (x : ZI) : 0 ≤ znorm x :=
  int_sum_two_sq_nonneg x.re x.im

theorem znorm_eq_zero_iff (x : ZI) : znorm x = 0 ↔ x = ⟨0, 0⟩ := by
  unfold znorm
  constructor
  · intro h
    have ⟨h1, h2⟩ := (int_sum_two_sq_eq_zero_iff x.re x.im).mp h
    cases x; simp only at h1 h2; subst h1; subst h2; rfl
  · intro h; subst h; rfl

theorem znorm_conj (x : ZI) : znorm (zconj x) = znorm x := by
  unfold znorm zconj; grind

/-- Brahmagupta-Fibonacci multiplicative norm identity on Gaussian integers. -/
theorem znorm_mul (x y : ZI) : znorm (zmul x y) = znorm x * znorm y := by
  unfold znorm zmul; grind

theorem znorm_scale (k : Int) (x : ZI) : znorm (zscale k x) = k * k * znorm x := by
  unfold znorm zscale; grind

theorem zmul_comm (x y : ZI) : zmul x y = zmul y x := by
  unfold zmul; congr 1 <;> grind

theorem zmul_assoc (x y z : ZI) : zmul (zmul x y) z = zmul x (zmul y z) := by
  unfold zmul; congr 1 <;> grind

theorem zmul_conj_eq_norm (x : ZI) : zmul x (zconj x) = ⟨znorm x, 0⟩ := by
  unfold zmul zconj znorm; congr 1 <;> grind

/-! ============================================================================
    SECTION 2: UNIVERSAL POINCARE UPPER HALF-PLANE H^2 & SL(2,Q)/SL(2,Z) ISOMETRIES
    ============================================================================ -/

/-- Exact rational point z = (u + i*v) / q in the Poincare upper half-plane H^2 (v > 0, q > 0). -/
structure H2Pt where
  u : Int
  v : Int
  q : Int
  hv : 0 < v
  hq : 0 < q

/-- Exact rational equality of two points in H^2. -/
def H2Pt.equiv (z1 z2 : H2Pt) : Prop :=
  z1.u * z2.q = z2.u * z1.q ∧ z1.v * z2.q = z2.v * z1.q

/-- Exact element g = (1/m) * [[a, b], [c, d]] in SL(2,Q) with det(g) = (ad-bc)/m^2 = 1.
    SL(2,Z) is the exact subcase m = 1. -/
structure SL2Q where
  a : Int
  b : Int
  c : Int
  d : Int
  m : Int
  hm : 0 < m
  det_eq : a * d - b * c = m * m

def mobiusNumRe (g : SL2Q) (z : H2Pt) : Int :=
  (g.a * z.u + g.b * z.q) * (g.c * z.u + g.d * z.q) + (g.a * z.v) * (g.c * z.v)

def mobiusNumIm (g : SL2Q) (z : H2Pt) : Int :=
  (g.a * g.d - g.b * g.c) * z.v * z.q

def mobiusDen (g : SL2Q) (z : H2Pt) : Int :=
  (g.c * z.u + g.d * z.q) * (g.c * z.u + g.d * z.q) + (g.c * z.v) * (g.c * z.v)

/-- Universal non-vanishing denominator of any SL(2,Q) Mobius transformation on H^2. -/
theorem mobiusDen_pos (g : SL2Q) (z : H2Pt) : 0 < mobiusDen g z := by
  unfold mobiusDen
  by_cases hc : g.c = 0
  · have hdet : g.a * g.d = g.m * g.m := by have := g.det_eq; grind
    have hm2 : 0 < g.m * g.m := Int.mul_pos g.hm g.hm
    have hd : g.d ≠ 0 := by
      intro hd0; rw [hd0] at hdet; simp at hdet; omega
    have hdq : g.d * z.q ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · exact hd h1
      · have := z.hq; omega
    have hsq : 0 < (g.d * z.q) * (g.d * z.q) := int_sq_pos_of_ne_zero hdq
    have heq : (g.c * z.u + g.d * z.q) * (g.c * z.u + g.d * z.q) + (g.c * z.v) * (g.c * z.v) =
        (g.d * z.q) * (g.d * z.q) := by rw [hc]; grind
    omega
  · have hcv : g.c * z.v ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · exact hc h1
      · have := z.hv; omega
    have h1 := int_sq_nonneg (g.c * z.u + g.d * z.q)
    have h2 := int_sq_pos_of_ne_zero hcv
    omega

/-- Universal upper half-plane invariance: Im(g . z) > 0 for all g in SL(2,Q) and z in H^2. -/
theorem mobiusIm_pos (g : SL2Q) (z : H2Pt) : 0 < mobiusNumIm g z := by
  unfold mobiusNumIm
  rw [g.det_eq]
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos g.hm g.hm) z.hv) z.hq

/-- Exact Mobius action g . z on H^2. -/
def mobiusAct (g : SL2Q) (z : H2Pt) : H2Pt :=
  ⟨mobiusNumRe g z, mobiusNumIm g z, mobiusDen g z, mobiusIm_pos g z, mobiusDen_pos g z⟩

/-- Exact Poincare half-plane hyperbolic distance parameter delta(z1, z2) = |z1-z2|^2 / (2 Im z1 Im z2)
    = cosh(d(z1, z2)) - 1, stored as cleared numerator and positive denominator. -/
def h2DeltaNum (z1 z2 : H2Pt) : Int :=
  (z1.u * z2.q - z2.u * z1.q) * (z1.u * z2.q - z2.u * z1.q) +
  (z1.v * z2.q - z2.v * z1.q) * (z1.v * z2.q - z2.v * z1.q)

def h2DeltaDen (z1 z2 : H2Pt) : Int :=
  2 * z1.v * z2.v * z1.q * z2.q

theorem h2DeltaDen_pos (z1 z2 : H2Pt) : 0 < h2DeltaDen z1 z2 := by
  unfold h2DeltaDen
  have h1 := Int.mul_pos (by omega : (0 : Int) < 2) z1.hv
  have h2 := Int.mul_pos h1 z2.hv
  have h3 := Int.mul_pos h2 z1.hq
  exact Int.mul_pos h3 z2.hq

theorem h2DeltaNum_nonneg (z1 z2 : H2Pt) : 0 ≤ h2DeltaNum z1 z2 :=
  int_sum_two_sq_nonneg _ _

theorem h2Delta_symm (z1 z2 : H2Pt) :
    h2DeltaNum z1 z2 = h2DeltaNum z2 z1 ∧ h2DeltaDen z1 z2 = h2DeltaDen z2 z1 := by
  unfold h2DeltaNum h2DeltaDen
  constructor <;> grind

theorem h2Delta_eq_zero_iff (z1 z2 : H2Pt) : h2DeltaNum z1 z2 = 0 ↔ H2Pt.equiv z1 z2 := by
  unfold h2DeltaNum H2Pt.equiv
  rw [int_sum_two_sq_eq_zero_iff]
  constructor
  · intro ⟨h1, h2⟩; constructor <;> omega
  · intro ⟨h1, h2⟩; constructor <;> omega

/-- Fundamental complex-algebraic identity underlying Mobius distance invariance:
    |(a z1 + b)(c z2 + d) - (a z2 + b)(c z1 + d)|^2 = (ad-bc)^2 |z1 - z2|^2,
    expressed directly in cleared H^2 integer coordinates. -/
theorem mobius_diff_norm_identity (g : SL2Q) (z1 z2 : H2Pt) :
    h2DeltaNum (mobiusAct g z1) (mobiusAct g z2) =
      (g.a * g.d - g.b * g.c) * (g.a * g.d - g.b * g.c) *
      mobiusDen g z1 * mobiusDen g z2 * h2DeltaNum z1 z2 := by
  let N1 : ZI := ⟨g.a * z1.u + g.b * z1.q, g.a * z1.v⟩
  let D1 : ZI := ⟨g.c * z1.u + g.d * z1.q, g.c * z1.v⟩
  let N2 : ZI := ⟨g.a * z2.u + g.b * z2.q, g.a * z2.v⟩
  let D2 : ZI := ⟨g.c * z2.u + g.d * z2.q, g.c * z2.v⟩
  let W1 : ZI := zmul N1 (zconj D1)
  let W2 : ZI := zmul N2 (zconj D2)
  let DZ : ZI := ⟨z1.u * z2.q - z2.u * z1.q, z1.v * z2.q - z2.v * z1.q⟩
  let L : ZI := zsub (zscale (znorm D2) W1) (zscale (znorm D1) W2)
  let R : ZI := zmul (zscale (g.a * g.d - g.b * g.c) DZ) (zmul (zconj D1) (zconj D2))
  have hLR : L = R := by
    show zsub (zscale (znorm D2) W1) (zscale (znorm D1) W2) =
      zmul (zscale (g.a * g.d - g.b * g.c) DZ) (zmul (zconj D1) (zconj D2))
    simp only [W1, W2, N1, D1, N2, D2, DZ, zsub, zscale, znorm, zmul, zconj]
    congr 1 <;> grind
  have hnorm : znorm L = znorm R := congrArg znorm hLR
  have hL : znorm L = h2DeltaNum (mobiusAct g z1) (mobiusAct g z2) := by
    simp only [L, W1, W2, N1, D1, N2, D2, zsub, zscale, znorm, zmul, zconj,
      h2DeltaNum, mobiusAct, mobiusNumRe, mobiusNumIm, mobiusDen]
    grind
  have hR : znorm R =
      (g.a * g.d - g.b * g.c) * (g.a * g.d - g.b * g.c) *
      mobiusDen g z1 * mobiusDen g z2 * h2DeltaNum z1 z2 := by
    have h1 : znorm R = znorm (zscale (g.a * g.d - g.b * g.c) DZ) *
        (znorm (zconj D1) * znorm (zconj D2)) := by
      simp only [R]; rw [znorm_mul, znorm_mul]
    rw [h1, znorm_scale, znorm_conj, znorm_conj]
    have hDZ : znorm DZ = h2DeltaNum z1 z2 := rfl
    have hD1 : znorm D1 = mobiusDen g z1 := rfl
    have hD2 : znorm D2 = mobiusDen g z2 := rfl
    rw [hDZ, hD1, hD2]; grind
  rw [← hL, hnorm, hR]

/-- UNIVERSAL POINCARE HALF-PLANE MOBIUS ISOMETRY THEOREM:
    For ALL g in SL(2,Q) (including all SL(2,Z)) and ALL z1, z2 in H^2,
    delta(g . z1, g . z2) = delta(z1, z2) identically (zero drift). -/
theorem universal_poincare_mobius_isometry (g : SL2Q) (z1 z2 : H2Pt) :
    h2DeltaNum (mobiusAct g z1) (mobiusAct g z2) * h2DeltaDen z1 z2 =
      h2DeltaNum z1 z2 * h2DeltaDen (mobiusAct g z1) (mobiusAct g z2) := by
  rw [mobius_diff_norm_identity]
  unfold h2DeltaDen mobiusAct mobiusNumIm mobiusDen
  grind

/-- Exact SL(2,Z) generators I, -I, S, T, and group closure. -/
def sl2Id : SL2Q := ⟨1, 0, 0, 1, 1, by omega, by decide⟩
def sl2NegId : SL2Q := ⟨-1, 0, 0, -1, 1, by omega, by decide⟩
def sl2S : SL2Q := ⟨0, -1, 1, 0, 1, by omega, by decide⟩
def sl2T (k : Int) : SL2Q := ⟨1, k, 0, 1, 1, by omega, by grind⟩

def sl2Mul (g1 g2 : SL2Q) : SL2Q :=
  ⟨g1.a * g2.a + g1.b * g2.c, g1.a * g2.b + g1.b * g2.d,
   g1.c * g2.a + g1.d * g2.c, g1.c * g2.b + g1.d * g2.d,
   g1.m * g2.m, Int.mul_pos g1.hm g2.hm,
   by have h1 := g1.det_eq; have h2 := g2.det_eq; grind⟩

def sl2Inv (g : SL2Q) : SL2Q :=
  ⟨g.d, -g.b, -g.c, g.a, g.m, g.hm, by have h := g.det_eq; grind⟩

theorem sl2_id_act (z : H2Pt) : H2Pt.equiv (mobiusAct sl2Id z) z := by
  unfold H2Pt.equiv mobiusAct mobiusNumRe mobiusNumIm mobiusDen sl2Id
  constructor <;> grind

theorem sl2_neg_id_act (z : H2Pt) : H2Pt.equiv (mobiusAct sl2NegId z) z := by
  unfold H2Pt.equiv mobiusAct mobiusNumRe mobiusNumIm mobiusDen sl2NegId
  constructor <;> grind

theorem sl2_S_sq_eq_neg_id : sl2Mul sl2S sl2S = sl2NegId := by
  unfold sl2Mul sl2S sl2NegId; rfl

theorem sl2_ST_cube_eq_neg_id :
    sl2Mul (sl2Mul (sl2Mul sl2S (sl2T 1)) (sl2Mul sl2S (sl2T 1))) (sl2Mul sl2S (sl2T 1)) = sl2NegId := by
  unfold sl2Mul sl2S sl2T sl2NegId; rfl

theorem sl2_S_sq_acts_as_id (z : H2Pt) : H2Pt.equiv (mobiusAct (sl2Mul sl2S sl2S) z) z := by
  rw [sl2_S_sq_eq_neg_id]; exact sl2_neg_id_act z

theorem sl2_T_act (k : Int) (z : H2Pt) :
    H2Pt.equiv (mobiusAct (sl2T k) z) ⟨z.u + k * z.q, z.v, z.q, z.hv, z.hq⟩ := by
  unfold H2Pt.equiv mobiusAct mobiusNumRe mobiusNumIm mobiusDen sl2T
  constructor <;> grind

theorem sl2_mul_inv_acts_as_id (g : SL2Q) (z : H2Pt) :
    H2Pt.equiv (mobiusAct (sl2Mul g (sl2Inv g)) z) z := by
  unfold H2Pt.equiv mobiusAct mobiusNumRe mobiusNumIm mobiusDen sl2Mul sl2Inv
  have h := g.det_eq
  constructor <;> grind

theorem H2Pt.equiv_refl (z : H2Pt) : H2Pt.equiv z z := ⟨rfl, rfl⟩

theorem H2Pt.equiv_symm {z1 z2 : H2Pt} (h : H2Pt.equiv z1 z2) : H2Pt.equiv z2 z1 :=
  ⟨h.1.symm, h.2.symm⟩

theorem H2Pt.equiv_trans {z1 z2 z3 : H2Pt} (h12 : H2Pt.equiv z1 z2) (h23 : H2Pt.equiv z2 z3) :
    H2Pt.equiv z1 z3 := by
  unfold H2Pt.equiv at *
  have hq2 : z2.q ≠ 0 := by have := z2.hq; omega
  constructor
  · have h : (z1.u * z3.q - z3.u * z1.q) * z2.q = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hq2
  · have h : (z1.v * z3.q - z3.v * z1.q) * z2.q = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hq2

theorem sl2_mul_assoc (g1 g2 g3 : SL2Q) :
    sl2Mul (sl2Mul g1 g2) g3 = sl2Mul g1 (sl2Mul g2 g3) := by
  unfold sl2Mul; congr 1 <;> grind

theorem sl2_id_mul (g : SL2Q) : sl2Mul sl2Id g = g := by
  cases g; unfold sl2Mul sl2Id; congr 1 <;> grind

theorem sl2_mul_id (g : SL2Q) : sl2Mul g sl2Id = g := by
  cases g; unfold sl2Mul sl2Id; congr 1 <;> grind

/-- Group action compatibility: (g1 * g2) . z = g1 . (g2 . z) for all g1, g2 in SL(2,Q), z in H^2. -/
theorem sl2_act_comp (g1 g2 : SL2Q) (z : H2Pt) :
    H2Pt.equiv (mobiusAct (sl2Mul g1 g2) z) (mobiusAct g1 (mobiusAct g2 z)) := by
  let Z : ZI := ⟨z.u, z.v⟩
  let N2 : ZI := ⟨g2.a * z.u + g2.b * z.q, g2.a * z.v⟩
  let D2 : ZI := ⟨g2.c * z.u + g2.d * z.q, g2.c * z.v⟩
  let N12 : ZI := ⟨(g1.a * g2.a + g1.b * g2.c) * z.u + (g1.a * g2.b + g1.b * g2.d) * z.q,
                    (g1.a * g2.a + g1.b * g2.c) * z.v⟩
  let D12 : ZI := ⟨(g1.c * g2.a + g1.d * g2.c) * z.u + (g1.c * g2.b + g1.d * g2.d) * z.q,
                    (g1.c * g2.a + g1.d * g2.c) * z.v⟩
  let W2 : ZI := zmul N2 (zconj D2)
  let N1W : ZI := zadd (zscale g1.a W2) (zscale (g1.b * znorm D2) ⟨1, 0⟩)
  let D1W : ZI := zadd (zscale g1.c W2) (zscale (g1.d * znorm D2) ⟨1, 0⟩)
  have hN1W : N1W = zmul N12 (zconj D2) := by
    simp only [N1W, W2, N2, D2, N12, zadd, zscale, znorm, zmul, zconj]; congr 1 <;> grind
  have hD1W : D1W = zmul D12 (zconj D2) := by
    simp only [D1W, W2, N2, D2, D12, zadd, zscale, znorm, zmul, zconj]; congr 1 <;> grind
  have hden : znorm D1W = znorm D12 * znorm D2 := by
    rw [hD1W, znorm_mul, znorm_conj]
  have hnum : zmul N1W (zconj D1W) = zscale (znorm D2) (zmul N12 (zconj D12)) := by
    rw [hN1W, hD1W]
    simp only [zmul, zconj, zscale, znorm]; congr 1 <;> grind
  have hReL : mobiusNumRe (sl2Mul g1 g2) z = (zmul N12 (zconj D12)).re := by
    simp only [mobiusNumRe, sl2Mul, N12, D12, zmul, zconj]; grind
  have hImL : mobiusNumIm (sl2Mul g1 g2) z = (zmul N12 (zconj D12)).im := by
    simp only [mobiusNumIm, sl2Mul, N12, D12, zmul, zconj]; grind
  have hDenL : mobiusDen (sl2Mul g1 g2) z = znorm D12 := by
    simp only [mobiusDen, sl2Mul, D12, znorm]
  have hReR : mobiusNumRe g1 (mobiusAct g2 z) = (zmul N1W (zconj D1W)).re := by
    simp only [mobiusNumRe, mobiusAct, mobiusNumIm, mobiusDen,
      N1W, D1W, W2, N2, D2, zadd, zscale, znorm, zmul, zconj]; grind
  have hImR : mobiusNumIm g1 (mobiusAct g2 z) = (zmul N1W (zconj D1W)).im := by
    simp only [mobiusNumIm, mobiusAct, mobiusNumRe, mobiusDen,
      N1W, D1W, W2, N2, D2, zadd, zscale, znorm, zmul, zconj]; grind
  have hDenR : mobiusDen g1 (mobiusAct g2 z) = znorm D1W := by
    simp only [mobiusDen, mobiusAct, mobiusNumRe, mobiusNumIm,
      D1W, W2, N2, D2, zadd, zscale, znorm, zmul, zconj]; grind
  show mobiusNumRe (sl2Mul g1 g2) z * mobiusDen g1 (mobiusAct g2 z) =
      mobiusNumRe g1 (mobiusAct g2 z) * mobiusDen (sl2Mul g1 g2) z ∧
    mobiusNumIm (sl2Mul g1 g2) z * mobiusDen g1 (mobiusAct g2 z) =
      mobiusNumIm g1 (mobiusAct g2 z) * mobiusDen (sl2Mul g1 g2) z
  rw [hReL, hImL, hDenL, hReR, hImR, hDenR, hnum, hden]
  unfold zscale
  constructor <;> grind

/-! ============================================================================
    SECTION 3: UNIVERSAL CAYLEY TRANSFORM H^2 <-> D ISOMETRY
    ============================================================================ -/

/-- Exact rational point w = (u + i*v) / d strictly inside the Poincare disk D (|w|^2 < 1). -/
structure DiskPt where
  u : Int
  v : Int
  d : Int
  hd : 0 < d
  in_disk : u * u + v * v < d * d

def DiskPt.equiv (w1 w2 : DiskPt) : Prop :=
  w1.u * w2.d = w2.u * w1.d ∧ w1.v * w2.d = w2.v * w1.d

def cayleyRe (z : H2Pt) : Int := z.u * z.u + z.v * z.v - z.q * z.q
def cayleyIm (z : H2Pt) : Int := -2 * z.u * z.q
def cayleyDen (z : H2Pt) : Int := z.u * z.u + (z.v + z.q) * (z.v + z.q)

theorem cayleyDen_pos (z : H2Pt) : 0 < cayleyDen z := by
  unfold cayleyDen
  have h1 := int_sq_nonneg z.u
  have hvpq : 0 < z.v + z.q := by have := z.hv; have := z.hq; omega
  have h2 := Int.mul_pos hvpq hvpq
  omega

/-- Exact identity 1 - |w|^2 = 4*v*q / (u^2 + (v+q)^2) > 0 for the Cayley transform. -/
theorem cayley_one_minus_norm2_identity (z : H2Pt) :
    cayleyDen z * cayleyDen z - (cayleyRe z * cayleyRe z + cayleyIm z * cayleyIm z) =
      4 * z.v * z.q * cayleyDen z := by
  unfold cayleyDen cayleyRe cayleyIm; grind

theorem cayley_strictly_inside_disk (z : H2Pt) :
    cayleyRe z * cayleyRe z + cayleyIm z * cayleyIm z < cayleyDen z * cayleyDen z := by
  have hid := cayley_one_minus_norm2_identity z
  have hpos : 0 < 4 * z.v * z.q * cayleyDen z :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 4) z.hv) z.hq) (cayleyDen_pos z)
  omega

def cayleyMap (z : H2Pt) : DiskPt :=
  ⟨cayleyRe z, cayleyIm z, cayleyDen z, cayleyDen_pos z, cayley_strictly_inside_disk z⟩

/-- Poincare disk metric parameter delta_D(w1, w2) = 2 |w1 - w2|^2 / ((1 - |w1|^2)(1 - |w2|^2)). -/
def diskDeltaNum (w1 w2 : DiskPt) : Int :=
  2 * ((w1.u * w2.d - w2.u * w1.d) * (w1.u * w2.d - w2.u * w1.d) +
       (w1.v * w2.d - w2.v * w1.d) * (w1.v * w2.d - w2.v * w1.d))

def diskDeltaDen (w1 w2 : DiskPt) : Int :=
  (w1.d * w1.d - (w1.u * w1.u + w1.v * w1.v)) *
  (w2.d * w2.d - (w2.u * w2.u + w2.v * w2.v))

theorem diskDeltaDen_pos (w1 w2 : DiskPt) : 0 < diskDeltaDen w1 w2 := by
  unfold diskDeltaDen
  exact Int.mul_pos (by have := w1.in_disk; omega) (by have := w2.in_disk; omega)

theorem diskDelta_symm (w1 w2 : DiskPt) :
    diskDeltaNum w1 w2 = diskDeltaNum w2 w1 ∧ diskDeltaDen w1 w2 = diskDeltaDen w2 w1 := by
  unfold diskDeltaNum diskDeltaDen
  constructor <;> grind

/-- Exact complex norm identity for Cayley differences:
    |(z1-i)/(z1+i) - (z2-i)/(z2+i)|^2 = 4 |z1 - z2|^2 / (|z1+i|^2 |z2+i|^2). -/
theorem cayley_diff_norm_identity (z1 z2 : H2Pt) :
    diskDeltaNum (cayleyMap z1) (cayleyMap z2) =
      8 * cayleyDen z1 * cayleyDen z2 * h2DeltaNum z1 z2 := by
  let P1 : ZI := ⟨z1.u, z1.v + z1.q⟩
  let M1 : ZI := ⟨z1.u, z1.v - z1.q⟩
  let P2 : ZI := ⟨z2.u, z2.v + z2.q⟩
  let M2 : ZI := ⟨z2.u, z2.v - z2.q⟩
  let W1 : ZI := zmul M1 (zconj P1)
  let W2 : ZI := zmul M2 (zconj P2)
  let DZ : ZI := ⟨z1.u * z2.q - z2.u * z1.q, z1.v * z2.q - z2.v * z1.q⟩
  let L : ZI := zsub (zscale (znorm P2) W1) (zscale (znorm P1) W2)
  let R : ZI := zmul (zmul ⟨0, 2⟩ DZ) (zmul (zconj P1) (zconj P2))
  have hLR : L = R := by
    simp only [L, R, W1, W2, P1, M1, P2, M2, DZ, zsub, zscale, znorm, zmul, zconj]
    congr 1 <;> grind
  have hnorm : znorm L = znorm R := congrArg znorm hLR
  have hL : 2 * znorm L = diskDeltaNum (cayleyMap z1) (cayleyMap z2) := by
    simp only [L, W1, W2, P1, M1, P2, M2, zsub, zscale, znorm, zmul, zconj,
      diskDeltaNum, cayleyMap, cayleyRe, cayleyIm, cayleyDen]
    grind
  have hR : 2 * znorm R = 8 * cayleyDen z1 * cayleyDen z2 * h2DeltaNum z1 z2 := by
    have h1 : znorm R = znorm ⟨0, 2⟩ * znorm DZ * (znorm (zconj P1) * znorm (zconj P2)) := by
      simp only [R]; rw [znorm_mul, znorm_mul, znorm_mul]
    rw [h1, znorm_conj, znorm_conj]
    have h02 : znorm ⟨0, 2⟩ = 4 := rfl
    have hDZ : znorm DZ = h2DeltaNum z1 z2 := rfl
    have hP1 : znorm P1 = cayleyDen z1 := rfl
    have hP2 : znorm P2 = cayleyDen z2 := rfl
    rw [h02, hDZ, hP1, hP2]; grind
  rw [← hL, hnorm, hR]

/-- UNIVERSAL CAYLEY TRANSFORM H^2 -> D ISOMETRY THEOREM:
    For ALL z1, z2 in H^2, delta_D(C(z1), C(z2)) = delta_H(z1, z2) identically. -/
theorem universal_cayley_isometry (z1 z2 : H2Pt) :
    diskDeltaNum (cayleyMap z1) (cayleyMap z2) * h2DeltaDen z1 z2 =
      h2DeltaNum z1 z2 * diskDeltaDen (cayleyMap z1) (cayleyMap z2) := by
  rw [cayley_diff_norm_identity]
  unfold diskDeltaDen cayleyMap
  have h1 := cayley_one_minus_norm2_identity z1
  have h2 := cayley_one_minus_norm2_identity z2
  unfold h2DeltaDen
  grind

/-- Inverse Cayley transform C^{-1}(w) = i * (1 + w) / (1 - w) maps D into H^2. -/
def invCayleyRe (w : DiskPt) : Int := -2 * w.v * w.d
def invCayleyIm (w : DiskPt) : Int := w.d * w.d - (w.u * w.u + w.v * w.v)
def invCayleyDen (w : DiskPt) : Int := (w.d - w.u) * (w.d - w.u) + w.v * w.v

theorem invCayleyIm_pos (w : DiskPt) : 0 < invCayleyIm w := by
  unfold invCayleyIm; have := w.in_disk; omega

theorem invCayleyDen_pos (w : DiskPt) : 0 < invCayleyDen w := by
  unfold invCayleyDen
  have hlt : w.u < w.d := by
    have hsq : w.u * w.u ≤ w.d * w.d := by
      have hv := int_sq_nonneg w.v; have := w.in_disk; omega
    have ⟨_, hle⟩ := int_abs_le_of_sq_le_sq (by have := w.hd; omega) hsq
    by_cases heq : w.u = w.d
    · have hv := int_sq_nonneg w.v; have := w.in_disk; rw [heq] at this; omega
    · omega
  have h1 : 0 < (w.d - w.u) * (w.d - w.u) := int_sq_pos_of_ne_zero (by omega)
  have h2 := int_sq_nonneg w.v
  omega

def invCayleyMap (w : DiskPt) : H2Pt :=
  ⟨invCayleyRe w, invCayleyIm w, invCayleyDen w, invCayleyIm_pos w, invCayleyDen_pos w⟩

/-- Universal round-trip bijection C(C^{-1}(w)) = w for ALL w in D. -/
theorem cayley_inv_roundtrip (w : DiskPt) : DiskPt.equiv (cayleyMap (invCayleyMap w)) w := by
  unfold DiskPt.equiv cayleyMap invCayleyMap cayleyRe cayleyIm cayleyDen
    invCayleyRe invCayleyIm invCayleyDen
  constructor <;> grind

/-- Universal round-trip bijection C^{-1}(C(z)) = z for ALL z in H^2. -/
theorem inv_cayley_roundtrip (z : H2Pt) : H2Pt.equiv (invCayleyMap (cayleyMap z)) z := by
  unfold H2Pt.equiv invCayleyMap cayleyMap invCayleyRe invCayleyIm invCayleyDen
    cayleyRe cayleyIm cayleyDen
  constructor <;> grind

theorem DiskPt.equiv_refl (w : DiskPt) : DiskPt.equiv w w := ⟨rfl, rfl⟩

theorem DiskPt.equiv_symm {w1 w2 : DiskPt} (h : DiskPt.equiv w1 w2) : DiskPt.equiv w2 w1 :=
  ⟨h.1.symm, h.2.symm⟩

theorem DiskPt.equiv_trans {w1 w2 w3 : DiskPt} (h12 : DiskPt.equiv w1 w2) (h23 : DiskPt.equiv w2 w3) :
    DiskPt.equiv w1 w3 := by
  unfold DiskPt.equiv at *
  have hd2 : w2.d ≠ 0 := by have := w2.hd; omega
  constructor
  · have h : (w1.u * w3.d - w3.u * w1.d) * w2.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hd2
  · have h : (w1.v * w3.d - w3.v * w1.d) * w2.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hd2

/-! ============================================================================
    SECTION 4: UNIVERSAL HYPERBOLOID MODEL H^2 c R^{1,2}, REVERSED CAUCHY-SCHWARZ,
               SO+(1,2) ISOMETRIES & HYPERBOLIC TRIGONOMETRY
    ============================================================================ -/

/-- Exact rational point u = (t, x, y) / d on the upper sheet of the Minkowski hyperboloid
    t^2 - x^2 - y^2 = d^2, t > 0, d > 0. -/
structure HypPt where
  t : Int
  x : Int
  y : Int
  d : Int
  hd : 0 < d
  ht : 0 < t
  on_sheet : t * t - x * x - y * y = d * d

def HypPt.equiv (u v : HypPt) : Prop :=
  u.t * v.d = v.t * u.d ∧ u.x * v.d = v.x * u.d ∧ u.y * v.d = v.y * u.d

def minkInnerNum (u v : HypPt) : Int := u.t * v.t - u.x * v.x - u.y * v.y
def minkInnerDen (u v : HypPt) : Int := u.d * v.d

theorem hyp_t_ge_d (u : HypPt) : u.d ≤ u.t := by
  have hx := int_sq_nonneg u.x
  have hy := int_sq_nonneg u.y
  have hsq : u.d * u.d ≤ u.t * u.t := by have := u.on_sheet; omega
  exact int_sq_le_sq_of_nonneg hsq (by have := u.ht; omega)

theorem minkInnerDen_pos (u v : HypPt) : 0 < minkInnerDen u v :=
  Int.mul_pos u.hd v.hd

theorem minkInner_symm (u v : HypPt) :
    minkInnerNum u v = minkInnerNum v u ∧ minkInnerDen u v = minkInnerDen v u := by
  unfold minkInnerNum minkInnerDen
  constructor <;> grind

theorem minkInner_self (u : HypPt) : minkInnerNum u u = minkInnerDen u u := by
  unfold minkInnerNum minkInnerDen; exact u.on_sheet

/-- UNIVERSAL REVERSED CAUCHY-SCHWARZ INEQUALITY ON THE HYPERBOLOID H^2:
    For ALL u, v on the upper sheet t^2 - x^2 - y^2 = 1 (t > 0),
    <u, v>_M >= 1, i.e., t1*t2 - x1*x2 - y1*y2 >= d1*d2. -/
theorem universal_hyperboloid_reversed_cauchy_schwarz (u v : HypPt) :
    minkInnerDen u v ≤ minkInnerNum u v := by
  unfold minkInnerDen minkInnerNum
  have htu : u.d ≤ u.t := hyp_t_ge_d u
  have htv : v.d ≤ v.t := hyp_t_ge_d v
  have htd_nonneg : 0 ≤ u.t * v.t - u.d * v.d := by
    have h1 : u.d * v.d ≤ u.t * v.d := Int.mul_le_mul_of_nonneg_right htu (by have := v.hd; omega)
    have h2 : u.t * v.d ≤ u.t * v.t := Int.mul_le_mul_of_nonneg_left htv (by have := u.ht; omega)
    omega
  have hkey : (u.t * v.t - u.d * v.d) * (u.t * v.t - u.d * v.d) -
      (u.x * v.x + u.y * v.y) * (u.x * v.x + u.y * v.y) =
      (u.t * v.d - v.t * u.d) * (u.t * v.d - v.t * u.d) +
      (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x) := by
    have hu := u.on_sheet
    have hv := v.on_sheet
    grind
  have hsq_nonneg : 0 ≤ (u.t * v.d - v.t * u.d) * (u.t * v.d - v.t * u.d) +
      (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x) :=
    int_sum_two_sq_nonneg _ _
  have hsq : (u.x * v.x + u.y * v.y) * (u.x * v.x + u.y * v.y) ≤
      (u.t * v.t - u.d * v.d) * (u.t * v.t - u.d * v.d) := by omega
  have ⟨_, hle⟩ := int_abs_le_of_sq_le_sq htd_nonneg hsq
  omega

/-- UNIVERSAL REVERSED CAUCHY-SCHWARZ EQUALITY CONDITION:
    For ALL u, v in H^2, <u, v>_M = 1 if and only if u = v. -/
theorem universal_hyperboloid_reversed_cs_eq_iff (u v : HypPt) :
    minkInnerNum u v = minkInnerDen u v ↔ HypPt.equiv u v := by
  unfold minkInnerNum minkInnerDen HypPt.equiv
  constructor
  · intro heq
    have hkey : (u.t * v.t - u.d * v.d) * (u.t * v.t - u.d * v.d) -
        (u.x * v.x + u.y * v.y) * (u.x * v.x + u.y * v.y) =
        (u.t * v.d - v.t * u.d) * (u.t * v.d - v.t * u.d) +
        (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x) := by
      have hu := u.on_sheet; have hv := v.on_sheet; grind
    have hzero : (u.t * v.d - v.t * u.d) * (u.t * v.d - v.t * u.d) +
        (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x) = 0 := by
      have hxy : u.x * v.x + u.y * v.y = u.t * v.t - u.d * v.d := by omega
      rw [hxy] at hkey; omega
    have ⟨ht_eq, _⟩ := (int_sum_two_sq_eq_zero_iff _ _).mp hzero
    have htd : u.t * v.d = v.t * u.d := by omega
    have hdiff_xy : (u.x * v.d - v.x * u.d) * (u.x * v.d - v.x * u.d) +
        (u.y * v.d - v.y * u.d) * (u.y * v.d - v.y * u.d) = 0 := by
      have hu := u.on_sheet; have hv := v.on_sheet; grind
    have ⟨hx_eq, hy_eq⟩ := (int_sum_two_sq_eq_zero_iff _ _).mp hdiff_xy
    exact ⟨htd, by omega, by omega⟩
  · intro ⟨ht, hx, hy⟩
    have hdd : 0 < u.d * v.d := Int.mul_pos u.hd v.hd
    have hmul : (u.t * v.t - u.x * v.x - u.y * v.y) * (u.d * v.d) = (u.d * v.d) * (u.d * v.d) := by
      have hu := u.on_sheet; have hv := v.on_sheet; grind
    have hsub : (u.t * v.t - u.x * v.x - u.y * v.y - u.d * v.d) * (u.d * v.d) = 0 := by grind
    rcases Int.mul_eq_zero.mp hsub with h0 | h0
    · omega
    · omega

/-- Universal rational stereographic parametrization of H^2 from any (p, q, r) with r^2 > p^2 + q^2. -/
def hypStereo (p q r : Int) (h : p * p + q * q < r * r) : HypPt :=
  ⟨r * r + p * p + q * q, 2 * p * r, 2 * q * r, r * r - p * p - q * q,
   by omega,
   by have hp := int_sq_nonneg p; have hq := int_sq_nonneg q; omega,
   by grind⟩

/-- Exact rational SO+(1,2) Lorentz boost in x-direction parametrized by (m, n) with n^2 < m^2. -/
def lorentzBoostX (m n : Int) (hmn : n * n < m * m) (u : HypPt) : HypPt :=
  let ch := m * m + n * n
  let sh := 2 * m * n
  let bd := m * m - n * n
  ⟨ch * u.t + sh * u.x, sh * u.t + ch * u.x, bd * u.y, bd * u.d,
   Int.mul_pos (by omega) u.hd,
   by
     have h1 : 0 < (m * m + n * n) * u.t :=
       Int.mul_pos (by have hn := int_sq_nonneg n; omega) u.ht
     have hx2 : u.x * u.x < u.t * u.t := by
       have hy := int_sq_nonneg u.y; have hd2 := Int.mul_pos u.hd u.hd
       have := u.on_sheet; omega
     have hsh2 : (2 * m * n) * (2 * m * n) ≤ (m * m + n * n) * (m * m + n * n) := by
       have hd2 := int_sq_nonneg (m * m - n * n); grind
     have hprod_lt : (2 * m * n * u.x) * (2 * m * n * u.x) ≤
         ((m * m + n * n) * u.t) * ((m * m + n * n) * u.t) := by
       have hle1 : (2 * m * n) * (2 * m * n) * (u.x * u.x) ≤
           (m * m + n * n) * (m * m + n * n) * (u.x * u.x) :=
         Int.mul_le_mul_of_nonneg_right hsh2 (int_sq_nonneg u.x)
       have hle2 : (m * m + n * n) * (m * m + n * n) * (u.x * u.x) ≤
           (m * m + n * n) * (m * m + n * n) * (u.t * u.t) :=
         Int.mul_le_mul_of_nonneg_left (by omega) (int_sq_nonneg _)
       grind
     have ⟨hge, _⟩ := int_abs_le_of_sq_le_sq (by omega) hprod_lt
     by_cases hz : ch * u.t + sh * u.x = 0
     · have hsq_eq : (2 * m * n * u.x) * (2 * m * n * u.x) =
           ((m * m + n * n) * u.t) * ((m * m + n * n) * u.t) := by grind
       have hbd2 : 0 < (m * m - n * n) * (m * m - n * n) := Int.mul_pos (by omega) (by omega)
       have ht2 : 0 < u.t * u.t := Int.mul_pos u.ht u.ht
       have hcontra : 0 < (m * m - n * n) * (m * m - n * n) * (u.t * u.t) := Int.mul_pos hbd2 ht2
       have hdiff : ((m * m + n * n) * u.t) * ((m * m + n * n) * u.t) -
           (2 * m * n * u.x) * (2 * m * n * u.x) =
           (m * m - n * n) * (m * m - n * n) * (u.t * u.t) +
           (2 * m * n) * (2 * m * n) * (u.t * u.t - u.x * u.x) := by grind
       have h2nonneg : 0 ≤ (2 * m * n) * (2 * m * n) * (u.t * u.t - u.x * u.x) :=
         Int.mul_nonneg (int_sq_nonneg _) (by omega)
       omega
     · have : 0 ≤ ch * u.t + sh * u.x := by grind
       omega,
   by have hu := u.on_sheet; grind⟩

/-- Universal SO+(1,2) Lorentz boost isometry: preserves Minkowski inner product identically. -/
theorem lorentzBoostX_isometry (m n : Int) (hmn : n * n < m * m) (u v : HypPt) :
    minkInnerNum (lorentzBoostX m n hmn u) (lorentzBoostX m n hmn v) * minkInnerDen u v =
      minkInnerNum u v * minkInnerDen (lorentzBoostX m n hmn u) (lorentzBoostX m n hmn v) := by
  unfold minkInnerNum minkInnerDen lorentzBoostX; grind

/-- Exact rational SO+(1,2) Lorentz boost in y-direction parametrized by (m, n) with n^2 < m^2. -/
def lorentzBoostY (m n : Int) (hmn : n * n < m * m) (u : HypPt) : HypPt :=
  let ch := m * m + n * n
  let sh := 2 * m * n
  let bd := m * m - n * n
  ⟨ch * u.t + sh * u.y, bd * u.x, sh * u.t + ch * u.y, bd * u.d,
   Int.mul_pos (by omega) u.hd,
   by
     have h1 : 0 < (m * m + n * n) * u.t :=
       Int.mul_pos (by have hn := int_sq_nonneg n; omega) u.ht
     have hy2 : u.y * u.y < u.t * u.t := by
       have hx := int_sq_nonneg u.x; have hd2 := Int.mul_pos u.hd u.hd
       have := u.on_sheet; omega
     have hsh2 : (2 * m * n) * (2 * m * n) ≤ (m * m + n * n) * (m * m + n * n) := by
       have hd2 := int_sq_nonneg (m * m - n * n); grind
     have hprod_lt : (2 * m * n * u.y) * (2 * m * n * u.y) ≤
         ((m * m + n * n) * u.t) * ((m * m + n * n) * u.t) := by
       have hle1 : (2 * m * n) * (2 * m * n) * (u.y * u.y) ≤
           (m * m + n * n) * (m * m + n * n) * (u.y * u.y) :=
         Int.mul_le_mul_of_nonneg_right hsh2 (int_sq_nonneg u.y)
       have hle2 : (m * m + n * n) * (m * m + n * n) * (u.y * u.y) ≤
           (m * m + n * n) * (m * m + n * n) * (u.t * u.t) :=
         Int.mul_le_mul_of_nonneg_left (by omega) (int_sq_nonneg _)
       grind
     have ⟨hge, _⟩ := int_abs_le_of_sq_le_sq (by omega) hprod_lt
     by_cases hz : ch * u.t + sh * u.y = 0
     · have hsq_eq : (2 * m * n * u.y) * (2 * m * n * u.y) =
           ((m * m + n * n) * u.t) * ((m * m + n * n) * u.t) := by grind
       have hbd2 : 0 < (m * m - n * n) * (m * m - n * n) := Int.mul_pos (by omega) (by omega)
       have ht2 : 0 < u.t * u.t := Int.mul_pos u.ht u.ht
       have hcontra : 0 < (m * m - n * n) * (m * m - n * n) * (u.t * u.t) := Int.mul_pos hbd2 ht2
       have hdiff : ((m * m + n * n) * u.t) * ((m * m + n * n) * u.t) -
           (2 * m * n * u.y) * (2 * m * n * u.y) =
           (m * m - n * n) * (m * m - n * n) * (u.t * u.t) +
           (2 * m * n) * (2 * m * n) * (u.t * u.t - u.y * u.y) := by grind
       have h2nonneg : 0 ≤ (2 * m * n) * (2 * m * n) * (u.t * u.t - u.y * u.y) :=
         Int.mul_nonneg (int_sq_nonneg _) (by omega)
       omega
     · have : 0 ≤ ch * u.t + sh * u.y := by grind
       omega,
   by have hu := u.on_sheet; grind⟩

theorem lorentzBoostY_isometry (m n : Int) (hmn : n * n < m * m) (u v : HypPt) :
    minkInnerNum (lorentzBoostY m n hmn u) (lorentzBoostY m n hmn v) * minkInnerDen u v =
      minkInnerNum u v * minkInnerDen (lorentzBoostY m n hmn u) (lorentzBoostY m n hmn v) := by
  unfold minkInnerNum minkInnerDen lorentzBoostY; grind

theorem HypPt.equiv_refl (u : HypPt) : HypPt.equiv u u := ⟨rfl, rfl, rfl⟩

theorem HypPt.equiv_symm {u v : HypPt} (h : HypPt.equiv u v) : HypPt.equiv v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem HypPt.equiv_trans {u v w : HypPt} (h1 : HypPt.equiv u v) (h2 : HypPt.equiv v w) :
    HypPt.equiv u w := by
  unfold HypPt.equiv at *
  have hv : v.d ≠ 0 := by have := v.hd; omega
  refine ⟨?_, ?_, ?_⟩
  · have h : (u.t * w.d - w.t * u.d) * v.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hv
  · have h : (u.x * w.d - w.x * u.d) * v.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hv
  · have h : (u.y * w.d - w.y * u.d) * v.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hv

/-- Exact rational SO+(1,2) spatial rotation in (x, y) plane by Pythagorean angle (c, s, h). -/
def hypRotZ (c s h : Int) (hh : 0 < h) (hpyth : c * c + s * s = h * h) (u : HypPt) : HypPt :=
  ⟨h * u.t, c * u.x - s * u.y, s * u.x + c * u.y, h * u.d,
   Int.mul_pos hh u.hd, Int.mul_pos hh u.ht,
   by have hu := u.on_sheet; grind⟩

theorem hypRotZ_isometry (c s h : Int) (hh : 0 < h) (hpyth : c * c + s * s = h * h) (u v : HypPt) :
    minkInnerNum (hypRotZ c s h hh hpyth u) (hypRotZ c s h hh hpyth v) * minkInnerDen u v =
      minkInnerNum u v * minkInnerDen (hypRotZ c s h hh hpyth u) (hypRotZ c s h hh hpyth v) := by
  unfold minkInnerNum minkInnerDen hypRotZ; grind

/-- UNIVERSAL HYPERBOLIC LAW OF COSINES ON H^2:
    For ALL hyperbolic triangles with legs (cosh a, sinh a) = (ca, sa)/da,
    (cosh b, sinh b) = (cb, sb)/db, and included angle (cos C, sin C) = (cc, sc)/dc,
    <A, B>_M = cosh c = cosh a * cosh b - sinh a * sinh b * cos C identically! -/
theorem universal_hyperbolic_law_of_cosines
    (ca sa da cb sb db cc sc dc : Int)
    (hda : 0 < da) (hdb : 0 < db) (hdc : 0 < dc)
    (hca : 0 < ca) (hcb : 0 < cb)
    (ha : ca * ca - sa * sa = da * da)
    (hb : cb * cb - sb * sb = db * db)
    (hc : cc * cc + sc * sc = dc * dc) :
    let A : HypPt := ⟨ca, sa, 0, da, hda, hca, by grind⟩
    let B : HypPt := ⟨cb * dc, sb * cc, sb * sc, db * dc,
      Int.mul_pos hdb hdc, Int.mul_pos hcb hdc, by grind⟩
    minkInnerNum A B = ca * cb * dc - sa * sb * cc ∧
    minkInnerDen A B = da * db * dc := by
  unfold minkInnerNum minkInnerDen
  constructor <;> grind

/-- UNIVERSAL HYPERBOLIC PYTHAGOREAN THEOREM ON H^2:
    For ALL right hyperbolic triangles (cos C = 0, sin C = 1),
    cosh c = cosh a * cosh b identically! -/
theorem universal_hyperbolic_pythagoras
    (ca sa da cb sb db : Int)
    (hda : 0 < da) (hdb : 0 < db) (hca : 0 < ca) (hcb : 0 < cb)
    (ha : ca * ca - sa * sa = da * da)
    (hb : cb * cb - sb * sb = db * db) :
    let O : HypPt := ⟨1, 0, 0, 1, by omega, by omega, by decide⟩
    let A : HypPt := ⟨ca, sa, 0, da, hda, hca, by grind⟩
    let B : HypPt := ⟨cb, 0, sb, db, hdb, hcb, by grind⟩
    minkInnerNum A B * (minkInnerDen O A * minkInnerDen O B) =
      (minkInnerNum O A * minkInnerNum O B) * minkInnerDen A B := by
  unfold minkInnerNum minkInnerDen; grind

/-- Universal strict hypotenuse inequality for non-degenerate right hyperbolic triangles:
    cosh c > cosh a and cosh c > cosh b. -/
theorem universal_hyperbolic_hypotenuse_strict
    (ca da cb db : Int) (hda : 0 < da) (hdb : 0 < db) (ha : da < ca) (hb : db < cb) :
    ca * db < ca * cb ∧ cb * da < ca * cb := by
  constructor
  · exact Int.mul_lt_mul_of_pos_left hb (by omega)
  · have h := Int.mul_lt_mul_of_pos_right ha (by omega : 0 < cb)
    grind

/-- Universal stereographic projection from Hyperboloid H^2 to Poincare Disk D:
    (t, x, y)/d |-> (x, y)/(t + d). -/
def hypToDisk (u : HypPt) : DiskPt :=
  ⟨u.x, u.y, u.t + u.d, by have := u.ht; have := u.hd; omega,
   by
     have hu := u.on_sheet
     have htd := Int.mul_pos u.ht u.hd
     have hd2 := Int.mul_pos u.hd u.hd
     have hexp : (u.t + u.d) * (u.t + u.d) = u.t * u.t + 2 * (u.t * u.d) + u.d * u.d := by grind
     omega⟩

/-- UNIVERSAL HYPERBOLOID-TO-POINCARE-DISK ISOMETRY THEOREM:
    For ALL u, v on the hyperboloid H^2, the Poincare disk metric delta_D(P(u), P(v))
    equals <u, v>_M - 1 identically! -/
theorem universal_hyperboloid_to_disk_isometry (u v : HypPt) :
    diskDeltaNum (hypToDisk u) (hypToDisk v) * minkInnerDen u v =
      (minkInnerNum u v - minkInnerDen u v) * diskDeltaDen (hypToDisk u) (hypToDisk v) := by
  unfold diskDeltaNum diskDeltaDen hypToDisk minkInnerNum minkInnerDen
  have hu := u.on_sheet
  have hv := v.on_sheet
  grind

/-- Disk metric invariance under equivalent rational DiskPt representations. -/
theorem diskDelta_congr {w1 w1' w2 w2' : DiskPt}
    (h1 : DiskPt.equiv w1 w1') (h2 : DiskPt.equiv w2 w2') :
    diskDeltaNum w1 w2 * diskDeltaDen w1' w2' = diskDeltaNum w1' w2' * diskDeltaDen w1 w2 := by
  unfold DiskPt.equiv at h1 h2
  rcases h1 with ⟨au1, av1⟩
  rcases h2 with ⟨au2, av2⟩
  let s1 := w1.d * w2.d
  let s2 := w1'.d * w2'.d
  have hN : diskDeltaNum w1 w2 * (s2 * s2) = diskDeltaNum w1' w2' * (s1 * s1) := by
    have hu : (w1.u * w2.d - w2.u * w1.d) * s2 = (w1'.u * w2'.d - w2'.u * w1'.d) * s1 := by
      simp only [s1, s2]; grind
    have hv : (w1.v * w2.d - w2.v * w1.d) * s2 = (w1'.v * w2'.d - w2'.v * w1'.d) * s1 := by
      simp only [s1, s2]; grind
    unfold diskDeltaNum
    have hsq1 : ((w1.u * w2.d - w2.u * w1.d) * s2) * ((w1.u * w2.d - w2.u * w1.d) * s2) =
        ((w1'.u * w2'.d - w2'.u * w1'.d) * s1) * ((w1'.u * w2'.d - w2'.u * w1'.d) * s1) := by rw [hu]
    have hsq2 : ((w1.v * w2.d - w2.v * w1.d) * s2) * ((w1.v * w2.d - w2.v * w1.d) * s2) =
        ((w1'.v * w2'.d - w2'.v * w1'.d) * s1) * ((w1'.v * w2'.d - w2'.v * w1'.d) * s1) := by rw [hv]
    grind
  have hD : diskDeltaDen w1 w2 * (s2 * s2) = diskDeltaDen w1' w2' * (s1 * s1) := by
    have hf1 : (w1.d * w1.d - (w1.u * w1.u + w1.v * w1.v)) * (w1'.d * w1'.d) =
        (w1'.d * w1'.d - (w1'.u * w1'.u + w1'.v * w1'.v)) * (w1.d * w1.d) := by grind
    have hf2 : (w2.d * w2.d - (w2.u * w2.u + w2.v * w2.v)) * (w2'.d * w2'.d) =
        (w2'.d * w2'.d - (w2'.u * w2'.u + w2'.v * w2'.v)) * (w2.d * w2.d) := by grind
    unfold diskDeltaDen
    have hmul := congr (congrArg (· * ·) hf1) hf2
    simp only [s1, s2] at hmul ⊢
    grind
  have hpos1 : 0 < s1 * s1 := Int.mul_pos (Int.mul_pos w1.hd w2.hd) (Int.mul_pos w1.hd w2.hd)
  have hpos2 : 0 < s2 * s2 := Int.mul_pos (Int.mul_pos w1'.hd w2'.hd) (Int.mul_pos w1'.hd w2'.hd)
  have hzero : (diskDeltaNum w1 w2 * diskDeltaDen w1' w2' -
      diskDeltaNum w1' w2' * diskDeltaDen w1 w2) * ((s1 * s1) * (s2 * s2)) = 0 := by grind
  rcases Int.mul_eq_zero.mp hzero with h0 | h0
  · omega
  · have := Int.mul_pos hpos1 hpos2; omega

/-- UNIVERSAL HYPERBOLOID-TO-UPPER-HALF-PLANE ISOMETRY (TRI-MODEL EQUIVALENCE H^2_hyp <-> D <-> H^2):
    Composing stereographic projection H^2_hyp -> D with inverse Cayley D -> H^2 preserves
    the exact hyperbolic distance parameter delta_H = <u, v>_M - 1 for ALL u, v on H^2! -/
theorem universal_hyperboloid_to_h2_isometry (u v : HypPt) :
    let z1 := invCayleyMap (hypToDisk u)
    let z2 := invCayleyMap (hypToDisk v)
    h2DeltaNum z1 z2 * minkInnerDen u v = (minkInnerNum u v - minkInnerDen u v) * h2DeltaDen z1 z2 := by
  have h1 := universal_hyperboloid_to_disk_isometry u v
  have h2 := universal_cayley_isometry (invCayleyMap (hypToDisk u)) (invCayleyMap (hypToDisk v))
  have hdeq := diskDelta_congr (cayley_inv_roundtrip (hypToDisk u)) (cayley_inv_roundtrip (hypToDisk v))
  have hd_pos1 : 0 < diskDeltaDen (cayleyMap (invCayleyMap (hypToDisk u)))
      (cayleyMap (invCayleyMap (hypToDisk v))) := diskDeltaDen_pos _ _
  have hd_pos2 : 0 < diskDeltaDen (hypToDisk u) (hypToDisk v) := diskDeltaDen_pos _ _
  have hprod : (h2DeltaNum (invCayleyMap (hypToDisk u)) (invCayleyMap (hypToDisk v)) *
      minkInnerDen u v - (minkInnerNum u v - minkInnerDen u v) *
      h2DeltaDen (invCayleyMap (hypToDisk u)) (invCayleyMap (hypToDisk v))) *
      (diskDeltaDen (cayleyMap (invCayleyMap (hypToDisk u)))
        (cayleyMap (invCayleyMap (hypToDisk v))) * diskDeltaDen (hypToDisk u) (hypToDisk v)) = 0 := by
    grind
  rcases Int.mul_eq_zero.mp hprod with h0 | h0
  · omega
  · have hpos := Int.mul_pos hd_pos1 hd_pos2; omega

/-- Coordinate-free Hyperbolic Law of Cosines: invariant under arbitrary SO+(1,2) Lorentz boost. -/
theorem universal_hyperbolic_law_of_cosines_boost_invariant
    (m n ca sa da cb sb db cc sc dc : Int)
    (hmn : n * n < m * m)
    (hda : 0 < da) (hdb : 0 < db) (hdc : 0 < dc) (hca : 0 < ca) (hcb : 0 < cb)
    (ha : ca * ca - sa * sa = da * da) (hb : cb * cb - sb * sb = db * db)
    (hc : cc * cc + sc * sc = dc * dc) :
    let A : HypPt := ⟨ca, sa, 0, da, hda, hca, by grind⟩
    let B : HypPt := ⟨cb * dc, sb * cc, sb * sc, db * dc,
      Int.mul_pos hdb hdc, Int.mul_pos hcb hdc, by grind⟩
    let Ab := lorentzBoostX m n hmn A
    let Bb := lorentzBoostX m n hmn B
    minkInnerNum Ab Bb * (da * db * dc) = (ca * cb * dc - sa * sb * cc) * minkInnerDen Ab Bb := by
  have hiso := lorentzBoostX_isometry m n hmn
    ⟨ca, sa, 0, da, hda, hca, by grind⟩
    ⟨cb * dc, sb * cc, sb * sc, db * dc, Int.mul_pos hdb hdc, Int.mul_pos hcb hdc, by grind⟩
  have hloc := universal_hyperbolic_law_of_cosines ca sa da cb sb db cc sc dc hda hdb hdc hca hcb ha hb hc
  rcases hloc with ⟨hnum, hden⟩
  dsimp only at hiso hnum hden ⊢
  rw [hnum, hden] at hiso
  exact hiso

/-! ============================================================================
    SECTION 5: UNIVERSAL SPHERICAL S^2 GEOMETRY, CAUCHY-SCHWARZ & SPHERICAL TRIG
    ============================================================================ -/

/-- Exact rational point u = (x, y, z) / d on the unit sphere S^2 (x^2 + y^2 + z^2 = d^2, d > 0). -/
structure SphPt where
  x : Int
  y : Int
  z : Int
  d : Int
  hd : 0 < d
  on_sphere : x * x + y * y + z * z = d * d

def SphPt.equiv (u v : SphPt) : Prop :=
  u.x * v.d = v.x * u.d ∧ u.y * v.d = v.y * u.d ∧ u.z * v.d = v.z * u.d

def sphDotNum (u v : SphPt) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def sphDotDen (u v : SphPt) : Int := u.d * v.d

theorem sphDotDen_pos (u v : SphPt) : 0 < sphDotDen u v :=
  Int.mul_pos u.hd v.hd

theorem sphDot_symm (u v : SphPt) :
    sphDotNum u v = sphDotNum v u ∧ sphDotDen u v = sphDotDen v u := by
  unfold sphDotNum sphDotDen; constructor <;> grind

theorem sphDot_self (u : SphPt) : sphDotNum u u = sphDotDen u u := by
  unfold sphDotNum sphDotDen; exact u.on_sphere

/-- UNIVERSAL SPHERICAL CAUCHY-SCHWARZ INEQUALITY ON S^2:
    For ALL u, v in S^2, -1 <= <u, v> <= 1. -/
theorem universal_spherical_cauchy_schwarz (u v : SphPt) :
    -sphDotDen u v ≤ sphDotNum u v ∧ sphDotNum u v ≤ sphDotDen u v := by
  unfold sphDotDen sphDotNum
  have hlag : (u.d * v.d) * (u.d * v.d) - (u.x * v.x + u.y * v.y + u.z * v.z) *
      (u.x * v.x + u.y * v.y + u.z * v.z) =
      (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x) +
      (u.y * v.z - u.z * v.y) * (u.y * v.z - u.z * v.y) +
      (u.z * v.x - u.x * v.z) * (u.z * v.x - u.x * v.z) := by
    have hu := u.on_sphere; have hv := v.on_sphere; grind
  have h1 := int_sq_nonneg (u.x * v.y - u.y * v.x)
  have h2 := int_sq_nonneg (u.y * v.z - u.z * v.y)
  have h3 := int_sq_nonneg (u.z * v.x - u.x * v.z)
  have hsq : (u.x * v.x + u.y * v.y + u.z * v.z) * (u.x * v.x + u.y * v.y + u.z * v.z) ≤
      (u.d * v.d) * (u.d * v.d) := by omega
  exact int_abs_le_of_sq_le_sq (by have := Int.mul_pos u.hd v.hd; omega) hsq

/-- Universal spherical equality condition: <u, v> = 1 iff u = v. -/
theorem universal_spherical_cs_eq_iff (u v : SphPt) :
    sphDotNum u v = sphDotDen u v ↔ SphPt.equiv u v := by
  unfold sphDotNum sphDotDen SphPt.equiv
  constructor
  · intro heq
    have hnorm : (u.x * v.d - v.x * u.d) * (u.x * v.d - v.x * u.d) +
        (u.y * v.d - v.y * u.d) * (u.y * v.d - v.y * u.d) +
        (u.z * v.d - v.z * u.d) * (u.z * v.d - v.z * u.d) = 0 := by
      have hu := u.on_sphere; have hv := v.on_sphere; grind
    have h1 := int_sq_nonneg (u.x * v.d - v.x * u.d)
    have h2 := int_sq_nonneg (u.y * v.d - v.y * u.d)
    have h3 := int_sq_nonneg (u.z * v.d - v.z * u.d)
    have hx : (u.x * v.d - v.x * u.d) * (u.x * v.d - v.x * u.d) = 0 := by omega
    have hy : (u.y * v.d - v.y * u.d) * (u.y * v.d - v.y * u.d) = 0 := by omega
    have hz : (u.z * v.d - v.z * u.d) * (u.z * v.d - v.z * u.d) = 0 := by omega
    have hxe := (int_sq_eq_zero_iff _).mp hx
    have hye := (int_sq_eq_zero_iff _).mp hy
    have hze := (int_sq_eq_zero_iff _).mp hz
    exact ⟨by omega, by omega, by omega⟩
  · intro ⟨hx, hy, hz⟩
    have hdd : 0 < u.d * v.d := Int.mul_pos u.hd v.hd
    have hsub : (u.x * v.x + u.y * v.y + u.z * v.z - u.d * v.d) * (u.d * v.d) = 0 := by
      have hu := u.on_sphere; have hv := v.on_sphere; grind
    rcases Int.mul_eq_zero.mp hsub with h0 | h0
    · omega
    · omega

/-- Exact rational SO(3) rotations around z and x axes from Pythagorean triples. -/
def so3RotZ (c s h : Int) (hh : 0 < h) (hpyth : c * c + s * s = h * h) (u : SphPt) : SphPt :=
  ⟨c * u.x - s * u.y, s * u.x + c * u.y, h * u.z, h * u.d,
   Int.mul_pos hh u.hd, by have hu := u.on_sphere; grind⟩

def so3RotX (c s h : Int) (hh : 0 < h) (hpyth : c * c + s * s = h * h) (u : SphPt) : SphPt :=
  ⟨h * u.x, c * u.y - s * u.z, s * u.y + c * u.z, h * u.d,
   Int.mul_pos hh u.hd, by have hu := u.on_sphere; grind⟩

theorem so3RotZ_isometry (c s h : Int) (hh : 0 < h) (hpyth : c * c + s * s = h * h) (u v : SphPt) :
    sphDotNum (so3RotZ c s h hh hpyth u) (so3RotZ c s h hh hpyth v) * sphDotDen u v =
      sphDotNum u v * sphDotDen (so3RotZ c s h hh hpyth u) (so3RotZ c s h hh hpyth v) := by
  unfold sphDotNum sphDotDen so3RotZ; grind

theorem so3RotX_isometry (c s h : Int) (hh : 0 < h) (hpyth : c * c + s * s = h * h) (u v : SphPt) :
    sphDotNum (so3RotX c s h hh hpyth u) (so3RotX c s h hh hpyth v) * sphDotDen u v =
      sphDotNum u v * sphDotDen (so3RotX c s h hh hpyth u) (so3RotX c s h hh hpyth v) := by
  unfold sphDotNum sphDotDen so3RotX; grind

/-- UNIVERSAL SPHERICAL LAW OF COSINES ON S^2:
    For ALL spherical triangles with legs (cos a, sin a) = (ca, sa)/ha,
    (cos b, sin b) = (cb, sb)/hb, and included angle (cos C, sin C) = (cc, sc)/hc,
    <A, B> = cos c = cos a * cos b + sin a * sin b * cos C identically! -/
theorem universal_spherical_law_of_cosines
    (ca sa ha cb sb hb cc sc hc : Int)
    (hha : 0 < ha) (hhb : 0 < hb) (hhc : 0 < hc)
    (ha_eq : ca * ca + sa * sa = ha * ha)
    (hb_eq : cb * cb + sb * sb = hb * hb)
    (hc_eq : cc * cc + sc * sc = hc * hc) :
    let A : SphPt := ⟨sa, 0, ca, ha, hha, by grind⟩
    let B : SphPt := ⟨sb * cc, sb * sc, cb * hc, hb * hc, Int.mul_pos hhb hhc, by grind⟩
    sphDotNum A B = ca * cb * hc + sa * sb * cc ∧
    sphDotDen A B = ha * hb * hc := by
  unfold sphDotNum sphDotDen
  constructor <;> grind

/-- UNIVERSAL SPHERICAL PYTHAGOREAN THEOREM ON S^2:
    For ALL right spherical triangles (cos C = 0, sin C = 1),
    cos c = cos a * cos b identically! -/
theorem universal_spherical_pythagoras
    (ca sa ha cb sb hb : Int)
    (hha : 0 < ha) (hhb : 0 < hb)
    (ha_eq : ca * ca + sa * sa = ha * ha)
    (hb_eq : cb * cb + sb * sb = hb * hb) :
    let N : SphPt := ⟨0, 0, 1, 1, by omega, by decide⟩
    let A : SphPt := ⟨sa, 0, ca, ha, hha, by grind⟩
    let B : SphPt := ⟨0, sb, cb, hb, hhb, by grind⟩
    sphDotNum A B * (sphDotDen N A * sphDotDen N B) =
      (sphDotNum N A * sphDotNum N B) * sphDotDen A B := by
  unfold sphDotNum sphDotDen; grind

/-- Coordinate-free Spherical Law of Cosines: invariant under arbitrary SO(3) rotation. -/
theorem universal_spherical_law_of_cosines_rot_invariant
    (cr sr hr ca sa ha cb sb hb cc sc hc : Int)
    (hhr : 0 < hr) (hpr : cr * cr + sr * sr = hr * hr)
    (hha : 0 < ha) (hhb : 0 < hb) (hhc : 0 < hc)
    (ha_eq : ca * ca + sa * sa = ha * ha)
    (hb_eq : cb * cb + sb * sb = hb * hb)
    (hc_eq : cc * cc + sc * sc = hc * hc) :
    let A : SphPt := ⟨sa, 0, ca, ha, hha, by grind⟩
    let B : SphPt := ⟨sb * cc, sb * sc, cb * hc, hb * hc, Int.mul_pos hhb hhc, by grind⟩
    let Ar := so3RotZ cr sr hr hhr hpr A
    let Br := so3RotZ cr sr hr hhr hpr B
    sphDotNum Ar Br * (ha * hb * hc) = (ca * cb * hc + sa * sb * cc) * sphDotDen Ar Br := by
  have hiso := so3RotZ_isometry cr sr hr hhr hpr
    ⟨sa, 0, ca, ha, hha, by grind⟩
    ⟨sb * cc, sb * sc, cb * hc, hb * hc, Int.mul_pos hhb hhc, by grind⟩
  have hloc := universal_spherical_law_of_cosines ca sa ha cb sb hb cc sc hc hha hhb hhc ha_eq hb_eq hc_eq
  rcases hloc with ⟨hnum, hden⟩
  dsimp only at hiso hnum hden ⊢
  rw [hnum, hden] at hiso
  exact hiso

theorem SphPt.equiv_refl (u : SphPt) : SphPt.equiv u u := ⟨rfl, rfl, rfl⟩

theorem SphPt.equiv_symm {u v : SphPt} (h : SphPt.equiv u v) : SphPt.equiv v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem SphPt.equiv_trans {u v w : SphPt} (h1 : SphPt.equiv u v) (h2 : SphPt.equiv v w) :
    SphPt.equiv u w := by
  unfold SphPt.equiv at *
  have hv : v.d ≠ 0 := by have := v.hd; omega
  refine ⟨?_, ?_, ?_⟩
  · have h : (u.x * w.d - w.x * u.d) * v.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hv
  · have h : (u.y * w.d - w.y * u.d) * v.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hv
  · have h : (u.z * w.d - w.z * u.d) * v.d = 0 := by grind
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact absurd h0 hv

/-! ============================================================================
    SECTION 6: UNIVERSAL REGULAR TILING CLASSIFICATION, PLATONIC GAUSS-BONNET,
               SCHWARZ TRIANGLES & HURWITZ (2,3,7) MINIMAL AREA / 84(g-1) BOUND
    ============================================================================ -/

/-- UNIVERSAL CLASSIFICATION OF ALL SPHERICAL REGULAR TILINGS (THE 5 PLATONIC SOLIDS):
    For ALL p, q >= 3, (p - 2) * (q - 2) < 4 iff (p, q) is one of the exact 5 Platonic pairs. -/
theorem universal_spherical_tiling_classification (p q : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (p - 2) * (q - 2) < 4 ↔
      (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by
  constructor
  · intro h
    have hp_lt : p ≤ 5 := by
      by_cases h6 : 6 ≤ p
      · have : 4 ≤ (p - 2) * (q - 2) := by
          calc 4 = 4 * 1 := by omega
            _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hq_lt : q ≤ 5 := by
      by_cases h6 : 6 ≤ q
      · have : 4 ≤ (p - 2) * (q - 2) := by
          calc 4 = 1 * 4 := by omega
            _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hp' : p = 3 ∨ p = 4 ∨ p = 5 := by omega
    have hq' : q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> omega
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- UNIVERSAL CLASSIFICATION OF ALL EUCLIDEAN REGULAR TILINGS:
    For ALL p, q >= 3, (p - 2) * (q - 2) = 4 iff (p, q) in {(3,6), (4,4), (6,3)}. -/
theorem universal_euclidean_tiling_classification (p q : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (p - 2) * (q - 2) = 4 ↔ (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3) := by
  constructor
  · intro h
    have hp_lt : p ≤ 6 := by
      by_cases h7 : 7 ≤ p
      · have : 5 ≤ (p - 2) * (q - 2) := by
          calc 5 = 5 * 1 := by omega
            _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hq_lt : q ≤ 6 := by
      by_cases h7 : 7 ≤ q
      · have : 5 ≤ (p - 2) * (q - 2) := by
          calc 5 = 1 * 5 := by omega
            _ ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hp' : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    have hq' : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    rcases hp' with rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl <;> omega
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Universal infinite hyperbolic tiling family: every p >= 7, q >= 3 (or p >= 5, q >= 4)
    has strictly negative curvature (p - 2) * (q - 2) > 4. -/
theorem universal_hyperbolic_tiling_infinite_p7 (p q : Nat) (hp : 7 ≤ p) (hq : 3 ≤ q) :
    4 < (p - 2) * (q - 2) := by
  have : 5 * 1 ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem universal_hyperbolic_tiling_infinite_p5q4 (p q : Nat) (hp : 5 ≤ p) (hq : 4 ≤ q) :
    4 < (p - 2) * (q - 2) := by
  have : 3 * 2 ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Unified curvature trichotomy for all regular {p, q} tilings with p, q >= 3. -/
theorem universal_curvature_trichotomy (p q : Nat) :
    (p - 2) * (q - 2) < 4 ∨ (p - 2) * (q - 2) = 4 ∨ 4 < (p - 2) * (q - 2) := by
  omega

/-- UNIVERSAL DISCRETE GAUSS-BONNET THEOREM FOR REGULAR SPHERICAL POLYHEDRA:
    Whenever p*F = 2*E, q*V = 2*E, and Euler's formula V - E + F = 2 holds,
    the total angular defect sum_v (2*pi - q*(p-2)*pi/p) equals 4*pi = 2*pi*chi(S^2) identically! -/
theorem universal_platonic_gauss_bonnet (p q V E F : Int)
    (hpf : p * F = 2 * E) (hqv : q * V = 2 * E) (heuler : V - E + F = 2) :
    V * (2 * p - q * (p - 2)) = 4 * p := by
  grind

/-- Exact certification of all 5 Platonic solids (tetrahedron, cube, octahedron, dodecahedron, icosahedron). -/
theorem platonic_five_solids_gb :
    (4 * (2 * 3 - 3 * (3 - 2)) = 4 * 3) ∧
    (8 * (2 * 4 - 3 * (4 - 2)) = 4 * 4) ∧
    (6 * (2 * 3 - 4 * (3 - 2)) = 4 * 3) ∧
    (20 * (2 * 5 - 3 * (5 - 2)) = 4 * 5) ∧
    (12 * (2 * 3 - 5 * (3 - 2)) = 4 * 3) := by
  decide

/-- UNIVERSAL HURWITZ (2,3,7) MINIMAL HYPERBOLIC AREA THEOREM (ORDERED):
    For ALL integers 2 <= p <= q <= r, if 1/p + 1/q + 1/r < 1 (i.e., qr + pr + pq < pqr),
    then 1 - (1/p + 1/q + 1/r) >= 1/42 (i.e., 42 * (pqr - qr - pr - pq) >= pqr)! -/
theorem universal_hurwitz_237_minimal_area_ordered (p q r : Nat)
    (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hhyp : q * r + p * r + p * q < p * q * r) :
    p * q * r ≤ 42 * (p * q * r - (q * r + p * r + p * q)) := by
  by_cases hp4 : 4 ≤ p
  · -- p >= 4: qr + pr + pq <= 3*q*r, while p*q*r >= 4*q*r, so deficit >= q*r and 42*deficit >= 42*q*r
    -- Even better: 4*(pqr - qr - pr - pq) >= pqr since 3*pqr >= 4*(qr+pr+pq):
    -- Wait: 4*qr <= p*q*r, 4*pr <= p*q*r, 4*pq <= p*q*r => 4*(qr+pr+pq) <= 3*p*q*r!
    have h1 : 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right (q * r) hp4
    have h2 : 4 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right (p * r) (by omega)
    have h3 : 4 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right (p * q) (by omega)
    have hm1 : p * (q * r) = p * q * r := by grind
    have hm2 : q * (p * r) = p * q * r := by grind
    have hm3 : r * (p * q) = p * q * r := by grind
    omega
  · have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hp23 with rfl | rfl
    · -- p = 2
      by_cases hq5 : 5 ≤ q
      · have h1 : 5 * r ≤ q * r := Nat.mul_le_mul_right r hq5
        have h2qr : 2 * q * r = 2 * (q * r) := by grind
        omega
      · have hq234 : q = 2 ∨ q = 3 ∨ q = 4 := by omega
        rcases hq234 with rfl | rfl | rfl
        · omega
        · omega
        · omega
    · -- p = 3
      by_cases hq4 : 4 ≤ q
      · have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right r hq4
        have h3qr : 3 * q * r = 3 * (q * r) := by grind
        omega
      · have hq3 : q = 3 := by omega
        subst hq3
        omega

/-- UNIVERSAL HURWITZ (2,3,7) UNIQUENESS THEOREM:
    Among ALL ordered triples 2 <= p <= q <= r with 1/p + 1/q + 1/r < 1,
    exact minimal area 1/42 is achieved IF AND ONLY IF (p, q, r) = (2, 3, 7)! -/
theorem universal_hurwitz_237_unique_equality (p q r : Nat)
    (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hhyp : q * r + p * r + p * q < p * q * r) :
    42 * (p * q * r - (q * r + p * r + p * q)) = p * q * r ↔ p = 2 ∧ q = 3 ∧ r = 7 := by
  constructor
  · intro heq
    by_cases hp4 : 4 ≤ p
    · have h1 : 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right (q * r) hp4
      have h2 : 4 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right (p * r) (by omega)
      have h3 : 4 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right (p * q) (by omega)
      have hm1 : p * (q * r) = p * q * r := by grind
      have hm2 : q * (p * r) = p * q * r := by grind
      have hm3 : r * (p * q) = p * q * r := by grind
      have hpos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
    · have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with rfl | rfl
      · by_cases hq5 : 5 ≤ q
        · have h1 : 5 * r ≤ q * r := Nat.mul_le_mul_right r hq5
          have h2qr : 2 * q * r = 2 * (q * r) := by grind
          omega
        · have hq234 : q = 2 ∨ q = 3 ∨ q = 4 := by omega
          rcases hq234 with rfl | rfl | rfl
          · omega
          · exact ⟨rfl, rfl, by omega⟩
          · omega
      · by_cases hq4 : 4 ≤ q
        · have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right r hq4
          have h3qr : 3 * q * r = 3 * (q * r) := by grind
          omega
        · have hq3 : q = 3 := by omega
          subst hq3
          omega
  · intro ⟨hp2, hq3, hr7⟩; subst hp2; subst hq3; subst hr7; rfl

/-- UNIVERSAL HURWITZ (2,3,7) MINIMAL AREA THEOREM (UNORDERED):
    For ALL integers p, q, r >= 2 in ANY order, if 1/p + 1/q + 1/r < 1,
    then 1 - (1/p + 1/q + 1/r) >= 1/42! -/
theorem universal_hurwitz_237_unordered (p q r : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hhyp : q * r + p * r + p * q < p * q * r) :
    p * q * r ≤ 42 * (p * q * r - (q * r + p * r + p * q)) := by
  have symm_apply : ∀ a b c : Nat, 2 ≤ a → a ≤ b → b ≤ c →
      b * c + a * c + a * b < a * b * c →
      a * b * c ≤ 42 * (a * b * c - (b * c + a * c + a * b)) :=
    universal_hurwitz_237_minimal_area_ordered
  by_cases h1 : p ≤ q
  · by_cases h2 : q ≤ r
    · exact symm_apply p q r hp h1 h2 hhyp
    · by_cases h3 : p ≤ r
      · have h := symm_apply p r q hp h3 (by omega) (by grind)
        grind
      · have h := symm_apply r p q hr (by omega) h1 (by grind)
        grind
  · by_cases h2 : p ≤ r
    · have h := symm_apply q p r hq (by omega) h2 (by grind)
      grind
    · by_cases h3 : q ≤ r
      · have h := symm_apply q r p hq h3 (by omega) (by grind)
        grind
      · have h := symm_apply r q p hr (by omega) (by omega) (by grind)
        grind

/-- UNIVERSAL HURWITZ 84(g - 1) AUTOMORPHISM GROUP ORDER BOUND:
    For ANY compact Riemann surface of genus g >= 2 and ANY finite orientation-preserving
    automorphism group of order N acting with hyperbolic triangle signature (0; p, q, r)
    satisfying Riemann-Hurwitz: 2*(g - 1)*pqr = N*(pqr - qr - pr - pq),
    unconditionally N <= 84 * (g - 1)! -/
theorem universal_hurwitz_84_automorphism_bound (g N p q r : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hhyp : q * r + p * r + p * q < p * q * r)
    (hrh : 2 * (g - 1) * (p * q * r) = N * (p * q * r - (q * r + p * r + p * q))) :
    N ≤ 84 * (g - 1) := by
  have hmin := universal_hurwitz_237_unordered p q r hp hq hr hhyp
  have hpos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h1 : N * (p * q * r) ≤ N * (42 * (p * q * r - (q * r + p * r + p * q))) :=
    Nat.mul_le_mul_left N hmin
  have h2 : N * (42 * (p * q * r - (q * r + p * r + p * q))) =
      42 * (N * (p * q * r - (q * r + p * r + p * q))) := by grind
  rw [h2, ← hrh] at h1
  have h3 : 42 * (2 * (g - 1) * (p * q * r)) = (84 * (g - 1)) * (p * q * r) := by grind
  rw [h3] at h1
  exact Nat.le_of_mul_le_mul_right h1 hpos

/-- UNIVERSAL CLASSIFICATION OF ALL SPHERICAL SCHWARZ TRIANGLES (1/p + 1/q + 1/r > 1). -/
theorem universal_spherical_schwarz_classification (p q r : Nat)
    (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
    p * q * r < q * r + p * r + p * q ↔
      (p = 2 ∧ q = 2) ∨ (p = 2 ∧ q = 3 ∧ r = 3) ∨ (p = 2 ∧ q = 3 ∧ r = 4) ∨ (p = 2 ∧ q = 3 ∧ r = 5) := by
  constructor
  · intro h
    by_cases hp3 : 3 ≤ p
    · have h1 : 3 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right (q * r) hp3
      have h2 : 3 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right (p * r) (by omega)
      have h3 : 3 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right (p * q) (by omega)
      have hm1 : p * (q * r) = p * q * r := by grind
      have hm2 : q * (p * r) = p * q * r := by grind
      have hm3 : r * (p * q) = p * q * r := by grind
      omega
    · have hp2 : p = 2 := by omega
      subst hp2
      by_cases hq4 : 4 ≤ q
      · have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right r hq4
        have h2qr : 2 * q * r = 2 * (q * r) := by grind
        omega
      · have hq23 : q = 2 ∨ q = 3 := by omega
        rcases hq23 with rfl | rfl
        · left; exact ⟨rfl, rfl⟩
        · have hr5 : r = 3 ∨ r = 4 ∨ r = 5 := by omega
          rcases hr5 with rfl | rfl | rfl
          · right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; left; exact ⟨rfl, rfl, rfl⟩
          · right; right; right; exact ⟨rfl, rfl, rfl⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

/-- UNIVERSAL CLASSIFICATION OF ALL EUCLIDEAN SCHWARZ TRIANGLES (1/p + 1/q + 1/r = 1). -/
theorem universal_euclidean_schwarz_classification (p q r : Nat)
    (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
    q * r + p * r + p * q = p * q * r ↔
      (p = 2 ∧ q = 3 ∧ r = 6) ∨ (p = 2 ∧ q = 4 ∧ r = 4) ∨ (p = 3 ∧ q = 3 ∧ r = 3) := by
  constructor
  · intro h
    by_cases hp4 : 4 ≤ p
    · have h1 : 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right (q * r) hp4
      have h2 : 4 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right (p * r) (by omega)
      have h3 : 4 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right (p * q) (by omega)
      have hm1 : p * (q * r) = p * q * r := by grind
      have hm2 : q * (p * r) = p * q * r := by grind
      have hm3 : r * (p * q) = p * q * r := by grind
      have hpos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
    · have hp23 : p = 2 ∨ p = 3 := by omega
      rcases hp23 with rfl | rfl
      · by_cases hq5 : 5 ≤ q
        · have h1 : 5 * r ≤ q * r := Nat.mul_le_mul_right r hq5
          have h2qr : 2 * q * r = 2 * (q * r) := by grind
          omega
        · have hq234 : q = 2 ∨ q = 3 ∨ q = 4 := by omega
          rcases hq234 with rfl | rfl | rfl
          · omega
          · left; exact ⟨rfl, rfl, by omega⟩
          · right; left; exact ⟨rfl, rfl, by omega⟩
      · by_cases hq4 : 4 ≤ q
        · have h1 : 4 * r ≤ q * r := Nat.mul_le_mul_right r hq4
          have h3qr : 3 * q * r = 3 * (q * r) := by grind
          omega
        · have hq3 : q = 3 := by omega
          subst hq3
          right; right; exact ⟨rfl, rfl, by omega⟩
  · intro h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

/-- Exact Coxeter curvature-area trichotomy: (2,3,5) = +pi/30, (2,3,6) = 0, (2,3,7) = -pi/42. -/
theorem coxeter_235_236_237_trichotomy :
    ((3 * 5 + 2 * 5 + 2 * 3 - 2 * 3 * 5 : Int) * 30 = 1 * (2 * 3 * 5)) ∧
    ((3 * 6 + 2 * 6 + 2 * 3 - 2 * 3 * 6 : Int) = 0) ∧
    ((3 * 7 + 2 * 7 + 2 * 3 - 2 * 3 * 7 : Int) * 42 = -1 * (2 * 3 * 7)) := by
  decide

/-- Klein quartic (genus 3): achieves exact Hurwitz maximum 84*(3 - 1) = 168 = |PSL(2, 7)|. -/
theorem hurwitz_klein_quartic_genus3 :
    2 * (3 - 1) * (2 * 3 * 7) = 168 * (2 * 3 * 7 - (3 * 7 + 2 * 7 + 2 * 3)) ∧
    168 = 84 * (3 - 1) := by decide

/-- Macbeath surface (genus 7): achieves exact Hurwitz maximum 84*(7 - 1) = 504 = |PSL(2, 8)|. -/
theorem hurwitz_macbeath_genus7 :
    2 * (7 - 1) * (2 * 3 * 7) = 504 * (2 * 3 * 7 - (3 * 7 + 2 * 7 + 2 * 3)) ∧
    504 = 84 * (7 - 1) := by decide

/-- First Hurwitz triplet (genus 14): achieves exact Hurwitz maximum 84*(14 - 1) = 1092 = |PSL(2, 13)|. -/
theorem hurwitz_triplet_genus14 :
    2 * (14 - 1) * (2 * 3 * 7) = 1092 * (2 * 3 * 7 - (3 * 7 + 2 * 7 + 2 * 3)) ∧
    1092 = 84 * (14 - 1) := by decide

/-! ============================================================================
    SECTION 7: UNIVERSAL DISCRETE THEOREMA EGREGIUM & BINARY QUADRATIC FORMS
    ============================================================================ -/

structure Vec3 where
  x : Int
  y : Int
  z : Int

def vsub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def vdot (a b : Vec3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def vnorm2 (a : Vec3) : Int := vdot a a
def triGramDet (P Q R : Vec3) : Int :=
  vnorm2 (vsub Q P) * vnorm2 (vsub R P) - vdot (vsub Q P) (vsub R P) * vdot (vsub Q P) (vsub R P)

/-- UNIVERSAL DISCRETE THEOREMA EGREGIUM (INTRINSIC ANGLE COSINE LAW):
    For ALL 3D triangles (P, Q, R), 2 * <Q - P, R - P> depends ONLY on the intrinsic
    squared edge lengths ||Q - P||^2, ||R - P||^2, ||R - Q||^2. -/
theorem universal_discrete_theorema_egregium_dot (P Q R : Vec3) :
    2 * vdot (vsub Q P) (vsub R P) =
      vnorm2 (vsub Q P) + vnorm2 (vsub R P) - vnorm2 (vsub R Q) := by
  simp only [vnorm2, vdot, vsub]; grind

/-- UNIVERSAL DISCRETE THEOREMA EGREGIUM (INTRINSIC GRAM / HERON AREA FORMULA):
    For ALL 3D triangles (P, Q, R), 4 * gramDet(P, Q, R) = 16 * Area^2 depends ONLY
    on the three intrinsic squared edge lengths (a, b, c) and is therefore invariant
    under ALL ambient rigid isometries and ALL extrinsic isometric bendings! -/
theorem universal_discrete_theorema_egregium_gram (P Q R : Vec3) :
    let a := vnorm2 (vsub Q P)
    let b := vnorm2 (vsub R P)
    let c := vnorm2 (vsub R Q)
    4 * triGramDet P Q R = 4 * a * b - (a + b - c) * (a + b - c) := by
  simp only [triGramDet, vnorm2, vdot, vsub]; grind

/-- UNIVERSAL EXTRINSIC 3D HINGE-BENDING INVARIANCE (EXPLICIT DISCRETE THEOREMA EGREGIUM):
    For ANY Pythagorean hinge fold angle (cf, sf, hf) with cf^2 + sf^2 = hf^2,
    folding vertex P1 = (hf, 2*cf, 2*sf) of our 4-triangle star around the x-axis:
    1) preserves ALL 4 spoke lengths, ALL 4 rim lengths, ALL 4 dot products, ALL 4 Gram determinants;
    2) preserves exact zero discrete Gaussian curvature (Gaussian-integer angle sum = 2*pi);
    3) genuinely alters extrinsic 3D distance ||P1 - P3||^2 = 22*hf^2 + 12*cf*hf! -/
theorem universal_hinge_fold_intrinsic_invariance (cf sf hf : Int)
    (hpyth : cf * cf + sf * sf = hf * hf) :
    let O  : Vec3 := ⟨0, 0, 0⟩
    let P0 : Vec3 := ⟨3 * hf, 0, 0⟩
    let P1 : Vec3 := ⟨hf, 2 * cf, 2 * sf⟩
    let P2 : Vec3 := ⟨-4 * hf, 0, 0⟩
    let P3 : Vec3 := ⟨-2 * hf, -3 * hf, 0⟩
    let h2 := hf * hf
    let h4 := h2 * h2
    vnorm2 (vsub P0 O) = 9 * h2 ∧
    vnorm2 (vsub P1 O) = 5 * h2 ∧
    vnorm2 (vsub P2 O) = 16 * h2 ∧
    vnorm2 (vsub P3 O) = 13 * h2 ∧
    vnorm2 (vsub P1 P0) = 8 * h2 ∧
    vnorm2 (vsub P2 P1) = 29 * h2 ∧
    vnorm2 (vsub P3 P2) = 13 * h2 ∧
    vnorm2 (vsub P0 P3) = 34 * h2 ∧
    triGramDet O P0 P1 = 36 * h4 ∧
    triGramDet O P1 P2 = 64 * h4 ∧
    triGramDet O P2 P3 = 144 * h4 ∧
    triGramDet O P3 P0 = 81 * h4 ∧
    zmul (zmul ⟨vdot (vsub P0 O) (vsub P1 O), 6 * h2⟩ ⟨vdot (vsub P1 O) (vsub P2 O), 8 * h2⟩)
         (zmul ⟨vdot (vsub P2 O) (vsub P3 O), 12 * h2⟩ ⟨vdot (vsub P3 O) (vsub P0 O), 9 * h2⟩) =
      ⟨9360 * h4 * h4, 0⟩ ∧
    vnorm2 (vsub P1 P3) = 22 * h2 + 12 * cf * hf := by
  simp only [triGramDet, vnorm2, vdot, vsub, zmul]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
          by grind, by grind, by grind, by grind, ?_, by grind⟩
  congr 1 <;> grind

/-- Binary quadratic form Q(x, y) = a*x^2 + b*x*y + c*y^2 and its discriminant D = b^2 - 4*a*c. -/
def qformDisc (a b c : Int) : Int := b * b - 4 * a * c

def qformActA (a b c p r : Int) : Int := a * p * p + b * p * r + c * r * r
def qformActB (a b c p q r s : Int) : Int := 2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s
def qformActC (a b c q s : Int) : Int := a * q * q + b * q * s + c * s * s

/-- UNIVERSAL BINARY QUADRATIC FORM DISCRIMINANT INVARIANCE UNDER SL(2,Z):
    For ALL a, b, c and ALL M = [[p, q], [r, s]] in SL(2,Z) (p*s - q*r = 1),
    the transformed form Q'(x, y) = Q(p*x + q*y, r*x + s*y) has IDENTICAL discriminant! -/
theorem universal_qform_disc_sl2z_invariant (a b c p q r s : Int) (hdet : p * s - q * r = 1) :
    qformDisc (qformActA a b c p r) (qformActB a b c p q r s) (qformActC a b c q s) =
      qformDisc a b c := by
  unfold qformDisc qformActA qformActB qformActC; grind

/-- Translation step T^k preserves discriminant and positivity of a. -/
theorem qform_T_preserves_posdef (a b c k : Int) (ha : 0 < a) (hd : qformDisc a b c < 0) :
    let a' := a
    let b' := b + 2 * a * k
    let c' := a * k * k + b * k + c
    0 < a' ∧ qformDisc a' b' c' = qformDisc a b c ∧ 0 < c' := by
  unfold qformDisc at *
  have hdisc : (b + 2 * a * k) * (b + 2 * a * k) - 4 * a * (a * k * k + b * k + c) = b * b - 4 * a * c := by
    grind
  have h4ac : 0 < 4 * a * (a * k * k + b * k + c) := by
    have hsq := int_sq_nonneg (b + 2 * a * k); omega
  have hc' : 0 < a * k * k + b * k + c := by
    by_cases hle : a * k * k + b * k + c ≤ 0
    · have : 4 * a * (a * k * k + b * k + c) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · omega
  exact ⟨ha, hdisc, hc'⟩

/-- Inversion step S: (a, b, c) |-> (c, -b, a) preserves discriminant and positivity. -/
theorem qform_S_preserves_posdef (a b c : Int) (ha : 0 < a) (hd : qformDisc a b c < 0) :
    0 < c ∧ qformDisc c (-b) a = qformDisc a b c := by
  unfold qformDisc at *
  have h4ac : 0 < 4 * a * c := by have hsq := int_sq_nonneg b; omega
  have hc : 0 < c := by
    by_cases hle : c ≤ 0
    · have : 4 * a * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · omega
  exact ⟨hc, by grind⟩

/-- Exact fundamental domain equivalence for positive-definite quadratic forms:
    For tau_Q = (-b + i*sqrt(|D|)) / (2a), |Re(tau_Q)| <= 1/2 iff -a <= b <= a,
    and |tau_Q|^2 = (b^2 + (4ac - b^2))/(4a^2) = c/a >= 1 iff a <= c! -/
theorem qform_reduced_iff_fund_domain (a b c : Int) (ha : 0 < a) :
    ((-a ≤ b ∧ b ≤ a) ∧ a ≤ c) ↔
      (-a ≤ b ∧ b ≤ a) ∧ 4 * a * a ≤ b * b + (4 * a * c - b * b) := by
  constructor
  · intro ⟨hb, hac⟩
    refine ⟨hb, ?_⟩
    have h4a : 0 < 4 * a := by omega
    have hmul : 4 * a * a ≤ 4 * a * c := Int.mul_le_mul_of_nonneg_left hac (by omega)
    omega
  · intro ⟨hb, hnorm⟩
    refine ⟨hb, ?_⟩
    have h4a : 0 < 4 * a := by omega
    have hmul : 4 * a * a ≤ 4 * a * c := by omega
    by_cases hgt : c < a
    · have : 4 * a * c < 4 * a * a := Int.mul_lt_mul_of_pos_left hgt h4a
      omega
    · omega

/-! ============================================================================
    SECTION 8: 18 FORMAL BROKEN-MODEL NEGATIVE CONTROLS (neg_ctrl_01_* .. 18_*)
    ============================================================================ -/

/-- NC01: Non-unimodular matrix det = 2 fails SL(2,Z) unimodularity and distorts Im scaling. -/
theorem neg_ctrl_01_non_unimodular_det_fails :
    ¬ ((2 : Int) * 1 - 0 * 0 = 1 * 1) := by decide

/-- NC02: Negative-determinant Mobius matrix [[0, 1], [1, 0]] (det = -1) sends i to -i (Im < 0). -/
theorem neg_ctrl_02_neg_det_leaves_upper_half_plane :
    let det : Int := 0 * 0 - 1 * 1
    det * 1 * 1 < 0 := by decide

/-- NC03: Singular matrix [[2, 4], [1, 2]] has det = 0 and collapses Im to 0 (outside H^2). -/
theorem neg_ctrl_03_singular_matrix_collapses_im :
    ((2 : Int) * 2 - 4 * 1) * 1 * 1 = 0 := by decide

/-- NC04: Lower half-plane point z = 1/2 - i/2 fails Cayley |w|^2 < 1 (gives |w|^2 > 1). -/
theorem neg_ctrl_04_lower_half_plane_leaves_disk :
    let u : Int := 1; let v : Int := -1; let q : Int := 2
    let uw := u * u + v * v - q * q
    let vw := -2 * u * q
    let dw := u * u + (v + q) * (v + q)
    ¬ (uw * uw + vw * vw < dw * dw) := by decide

/-- NC05: Real-axis boundary point z = 3 + 0*i maps onto unit circle |w|^2 = 1 (not inside D). -/
theorem neg_ctrl_05_real_axis_hits_disk_boundary :
    let u : Int := 3; let v : Int := 0; let q : Int := 1
    let uw := u * u + v * v - q * q
    let vw := -2 * u * q
    let dw := u * u + (v + q) * (v + q)
    uw * uw + vw * vw = dw * dw := by decide

/-- NC06: Point z = 1/4 + i/2 violates fundamental domain norm condition |z|^2 >= 1. -/
theorem neg_ctrl_06_not_in_fund_domain_norm :
    ¬ ((1 : Int) * 1 + 2 * 2 ≥ 4 * 4) := by decide

/-- NC07: Point z = 3/4 + i violates fundamental domain strip condition |Re(z)| <= 1/2. -/
theorem neg_ctrl_07_not_in_fund_domain_strip :
    ¬ (2 * (3 : Int) ≤ 4) := by decide

/-- NC08: Indefinite binary quadratic form x^2 + 5xy + 2y^2 has D = 17 > 0 (not positive-definite). -/
theorem neg_ctrl_08_indefinite_qform_not_posdef :
    ¬ (qformDisc 1 5 2 < 0) := by decide

/-- NC09: Non-unimodular transformation [[2, 0], [0, 1]] scales discriminant by 4 != 1. -/
theorem neg_ctrl_09_non_unimodular_breaks_qform_disc :
    qformDisc (qformActA 1 1 1 2 0) (qformActB 1 1 1 2 0 0 1) (qformActC 1 1 1 0 1) ≠
      qformDisc 1 1 1 := by decide

/-- NC10: Off-hyperboloid point (1, 1, 1)/1 has Minkowski self-product -1 != 1, violating Reversed CS. -/
theorem neg_ctrl_10_off_hyperboloid_violates_reversed_cs :
    ¬ ((1 : Int) * 1 - 1 * 1 - 1 * 1 ≥ 1 * 1) := by decide

/-- NC11: Opposite-sheet hyperboloid points (1,0,0) and (-1,0,0) give <u,v>_M = -1 < 1. -/
theorem neg_ctrl_11_lower_sheet_violates_reversed_cs :
    ((1 : Int) * (-1) - 0 * 0 - 0 * 0) < 1 * 1 := by decide

/-- NC12: Euclidean additive Pythagoras (cosh c = cosh a + cosh b - 1) FAILS on right H^2 triangle
    with cosh a = 5/3, cosh b = 5/4 (true cosh c = 25/12 != 23/12). -/
theorem neg_ctrl_12_euclidean_pythagoras_fails_on_H2 :
    (5 : Int) * 5 * 12 ≠ (5 * 4 + 5 * 3 - 3 * 4) * (3 * 4) := by decide

/-- NC13: Euclidean additive law (cos c = cos a + cos b - 1) FAILS on right S^2 triangle
    with cos a = 3/5, cos b = 5/13 (true cos c = 15/65 != -1/65). -/
theorem neg_ctrl_13_euclidean_pythagoras_fails_on_S2 :
    (3 : Int) * 5 * 65 ≠ (3 * 13 + 5 * 5 - 5 * 13) * (5 * 13) := by decide

/-- NC14: Hexagonal tiling {6, 3} is Euclidean ((6-2)*(3-2) = 4), NOT hyperbolic. -/
theorem neg_ctrl_14_tiling_6_3_not_hyperbolic :
    ¬ (4 < (6 - 2) * (3 - 2)) := by decide

/-- NC15: Hyperbolic tiling {5, 4} has (5-2)*(4-2) = 6 > 4, NOT spherical. -/
theorem neg_ctrl_15_tiling_5_4_not_spherical :
    ¬ ((5 - 2) * (4 - 2) < 4) := by decide

/-- NC16: No 6th Platonic solid exists: ANY (p, q) >= 3 outside the 5 Platonic pairs has (p-2)(q-2) >= 4. -/
theorem neg_ctrl_16_no_sixth_platonic_solid (p q : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hnot : ¬ ((p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3))) :
    ¬ ((p - 2) * (q - 2) < 4) := by
  intro hlt
  exact hnot ((universal_spherical_tiling_classification p q hp hq).mp hlt)

/-- NC17: No hyperbolic Schwarz triangle (p, q, r >= 2) can beat Hurwitz's minimal area pi/42! -/
theorem neg_ctrl_17_no_hyperbolic_triangle_below_pi_over_42 (p q r : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hhyp : q * r + p * r + p * q < p * q * r) :
    ¬ (42 * (p * q * r - (q * r + p * r + p * q)) < p * q * r) := by
  have hmin := universal_hurwitz_237_unordered p q r hp hq hr hhyp
  omega

/-- NC18: Non-isometric extrinsic stretch (moving P1 from (1,2,0) to (1,3,0)) alters Gram determinant
    (from 36 to 81), contrasting with valid isometric bending in Theorema Egregium. -/
theorem neg_ctrl_18_non_isometric_stretch_breaks_egregium :
    triGramDet ⟨0, 0, 0⟩ ⟨3, 0, 0⟩ ⟨1, 3, 0⟩ ≠ triGramDet ⟨0, 0, 0⟩ ⟨3, 0, 0⟩ ⟨1, 2, 0⟩ := by
  decide

/-- NC19: Non-Lorentz spatial scaling (doubling x on (5, 4, 0)/3) leaves the hyperboloid sheet. -/
theorem neg_ctrl_19_non_lorentz_scale_leaves_hyperboloid :
    (5 : Int) * 5 - 8 * 8 - 0 * 0 ≠ 3 * 3 := by decide

/-- NC20: Non-orthogonal scaling (doubling z on (0, 0, 1)/1) leaves the unit sphere S^2. -/
theorem neg_ctrl_20_non_orthogonal_scale_leaves_sphere :
    (0 : Int) * 0 + 0 * 0 + 2 * 2 ≠ 1 * 1 := by decide

end HyperbolicGeometryGaussBonnetLaw
