/-
  CelestialSymplecticLaw.lean
  Standalone zero-Mathlib Lean 4 formalization for Track 17:
  Exact Celestial Mechanics, Symplectic Integrators Sp(2), Shadow Hamiltonians,
  N-Body Central-Force Conservation & Kepler Identities, Lagrange Equilateral
  Central Configurations (Z[sqrt(3)]), Gascheau-Routh Linear Stability (Z[sqrt(69)]),
  and Euler Collinear Quintic Monotonicity, Uniqueness, & Root Isolation (L1, L2, L3).

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace CelestialSymplectic

/-! =========================================================================
    SECTION 1: Exact 2x2 Symplectic Group Sp(2) & Integrator Compositions
    ========================================================================= -/

/-- Exact integer 2x2 matrix representing `(1/D) * [[a, b], [c, d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def matI : Mat2 := ⟨1, 0, 0, 1⟩
def matJ : Mat2 := ⟨0, 1, -1, 0⟩

def matMul (A B : Mat2) : Mat2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def matTrans (A : Mat2) : Mat2 := ⟨A.a, A.c, A.b, A.d⟩
def matDet (A : Mat2) : Int := A.a * A.d - A.b * A.c
def matScale (k : Int) (A : Mat2) : Mat2 := ⟨k * A.a, k * A.b, k * A.c, k * A.d⟩

/-- Scaled symplectic condition: `det(M) = D^2` and `M^T J M = D^2 J`. -/
def IsSp2 (D : Int) (M : Mat2) : Prop :=
  matDet M = D * D ∧ matMul (matTrans M) (matMul matJ M) = matScale (D * D) matJ

def kickMat (D s : Int) : Mat2 := ⟨D, 0, -s, D⟩
def driftMat (D t : Int) : Mat2 := ⟨D, t, 0, D⟩

/-- Exact scaled Stormer-Verlet (Kick-Drift-Kick) matrix for step `h` and `w2 = omega^2`:
    represents `(1/4) * [[4 - 2*h^2*w2, 4*h], [-h*w2*(4 - h^2*w2), 4 - 2*h^2*w2]]`. -/
def verletMat (h w2 : Int) : Mat2 :=
  ⟨4 - 2 * h * h * w2, 4 * h, -(h * w2 * (4 - h * h * w2)), 4 - 2 * h * h * w2⟩

/-- Exact cubic integer ring `Z[2^(1/3)]` with `alpha^3 = 2`. -/
structure ZCbrt2 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq, Repr

def z3Add (x y : ZCbrt2) : ZCbrt2 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def z3Sub (x y : ZCbrt2) : ZCbrt2 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def z3Scale (k : Int) (x : ZCbrt2) : ZCbrt2 := ⟨k * x.c0, k * x.c1, k * x.c2⟩
def z3Mul (x y : ZCbrt2) : ZCbrt2 :=
  ⟨x.c0 * y.c0 + 2 * (x.c1 * y.c2 + x.c2 * y.c1),
   x.c0 * y.c1 + x.c1 * y.c0 + 2 * (x.c2 * y.c2),
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩

theorem matMul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  simp only [matMul, Mat2.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem matDet_mul (A B : Mat2) :
    matDet (matMul A B) = matDet A * matDet B := by
  cases A; cases B
  simp only [matDet, matMul]
  grind

theorem matTrans_J_mul (M : Mat2) :
    matMul (matTrans M) (matMul matJ M) = matScale (matDet M) matJ := by
  cases M
  simp only [matMul, matTrans, matJ, matScale, matDet, Mat2.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem isSp2_iff_det (D : Int) (M : Mat2) :
    IsSp2 D M ↔ matDet M = D * D := by
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_⟩
    rw [matTrans_J_mul, h]

theorem sp2_id : IsSp2 1 matI := by
  rw [isSp2_iff_det]; decide

theorem sp2_mul_closed (D1 D2 : Int) (A B : Mat2)
    (hA : IsSp2 D1 A) (hB : IsSp2 D2 B) :
    IsSp2 (D1 * D2) (matMul A B) := by
  rw [isSp2_iff_det] at hA hB ⊢
  rw [matDet_mul, hA, hB]
  grind

theorem sp2_det_one (M : Mat2) (hM : IsSp2 1 M) : matDet M = 1 := by
  have h := hM.1
  simpa using h

theorem verlet_kick_symplectic (D s : Int) : IsSp2 D (kickMat D s) := by
  rw [isSp2_iff_det]
  simp only [kickMat, matDet]
  grind

theorem verlet_drift_symplectic (D t : Int) : IsSp2 D (driftMat D t) := by
  rw [isSp2_iff_det]
  simp only [driftMat, matDet]
  grind

theorem verlet_kick_drift_kick_decomp (h w2 : Int) :
    matMul (kickMat 2 (h * w2)) (matMul (driftMat 1 h) (kickMat 2 (h * w2))) = verletMat h w2 := by
  simp only [matMul, kickMat, driftMat, verletMat, Mat2.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem verlet_step_symplectic (h w2 : Int) : IsSp2 4 (verletMat h w2) := by
  rw [← verlet_kick_drift_kick_decomp]
  have h1 := verlet_kick_symplectic 2 (h * w2)
  have h2 := verlet_drift_symplectic 1 h
  have h23 := sp2_mul_closed 1 2 _ _ h2 h1
  have h123 := sp2_mul_closed 2 (1 * 2) _ _ h1 h23
  simpa using h123

theorem verlet_h10_symplectic : IsSp2 4000 ⟨3980, 400, -399, 3980⟩ := by
  rw [isSp2_iff_det]; decide

theorem ruth3_consistency :
    (7 : Int) + 18 + (-1) = 24 ∧ (2 : Int) + (-2) + 3 = 3 := by
  decide

theorem ruth3_h10_symplectic :
    IsSp2 1728000000 ⟨1719362400, 172512070, -172512240, 1719371993⟩ := by
  rw [isSp2_iff_det]; decide

theorem z3Mul_comm (x y : ZCbrt2) : z3Mul x y = z3Mul y x := by
  cases x; cases y
  simp only [z3Mul, ZCbrt2.mk.injEq]
  refine ⟨by grind, by grind, by grind⟩

theorem z3Mul_assoc (x y z : ZCbrt2) :
    z3Mul (z3Mul x y) z = z3Mul x (z3Mul y z) := by
  cases x; cases y; cases z
  simp only [z3Mul, ZCbrt2.mk.injEq]
  refine ⟨by grind, by grind, by grind⟩

theorem yoshida4_q2cbrt_order_conditions :
    let w1 : ZCbrt2 := ⟨4, 2, 1⟩
    let w0 : ZCbrt2 := ⟨-2, -4, -2⟩
    z3Add (z3Scale 2 w1) w0 = ⟨6, 0, 0⟩ ∧
    z3Add (z3Scale 2 (z3Mul (z3Mul w1 w1) w1)) (z3Mul (z3Mul w0 w0) w0) = ⟨0, 0, 0⟩ := by
  decide

theorem yoshida4_stage_symplectic_q2cbrt :
    let A : ZCbrt2 := ⟨861120, -2160, -1440⟩
    let B : ZCbrt2 := ⟨57600, 28800, 14400⟩
    let C : ZCbrt2 := ⟨-57420, -28656, -14292⟩
    z3Sub (z3Mul A A) (z3Mul B C) = ⟨864000 * 864000, 0, 0⟩ := by
  decide

/-! =========================================================================
    SECTION 2: Universal Stormer-Verlet Exact Shadow-Hamiltonian Conservation
    ========================================================================= -/

/-- Exact modified shadow Hamiltonian `H_tilde(q, p) = 4*p^2 + (4 - h^2*w^2)*w^2*q^2`. -/
def shadowH (h w q p : Int) : Int :=
  4 * p * p + (4 - h * h * w * w) * w * w * q * q

/-- Exact scaled Stormer-Verlet step `(q', p') = 4 * M_V(h, w^2) * (q, p)`. -/
def verletQ (h w q p : Int) : Int :=
  (4 - 2 * h * h * w * w) * q + 4 * h * p

def verletP (h w q p : Int) : Int :=
  -(h * w * w * (4 - h * h * w * w)) * q + (4 - 2 * h * h * w * w) * p

def verletIter : Nat → Int → Int → Int → Int → Int × Int
  | 0, _, _, q, p => (q, p)
  | n + 1, h, w, q, p =>
      let st := verletIter n h w q p
      (verletQ h w st.1 st.2, verletP h w st.1 st.2)

/-- Universal exact conservation of the modified shadow Hamiltonian by one Stormer-Verlet step! -/
theorem verlet_harmonic_exact_shadow_hamiltonian (h w q p : Int) :
    shadowH h w (verletQ h w q p) (verletP h w q p) = 16 * shadowH h w q p := by
  unfold shadowH verletQ verletP
  grind

/-- Universal exact shadow-Hamiltonian conservation over ALL `n : Nat` steps by induction! -/
theorem verlet_harmonic_shadow_iter (n : Nat) (h w q p : Int) :
    let st := verletIter n h w q p
    shadowH h w st.1 st.2 = (16 : Int) ^ n * shadowH h w q p := by
  induction n with
  | zero =>
    simp [verletIter]
  | succ k ih =>
    dsimp only [verletIter]
    rw [verlet_harmonic_exact_shadow_hamiltonian, ih, Int.pow_succ]
    grind

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hmul

private theorem sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  cases Int.lt_or_gt_of_ne hx with
  | inl h =>
    have hneg : 0 < -x := by omega
    have hmul : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hmul
  | inr h => exact Int.mul_pos h h

/-- Whenever `h^2 * w^2 < 4`, the shadow Hamiltonian is non-negative everywhere. -/
theorem verlet_shadow_nonneg (h w q p : Int) (hstab : h * h * w * w < 4) :
    0 ≤ shadowH h w q p := by
  unfold shadowH
  have hp : 0 ≤ p * p := sq_nonneg p
  have hk : 0 ≤ 4 - h * h * w * w := by omega
  have h2 : 0 ≤ (4 - h * h * w * w) * (w * w) := Int.mul_nonneg hk (sq_nonneg w)
  have h3 : 0 ≤ (4 - h * h * w * w) * (w * w) * (q * q) := Int.mul_nonneg h2 (sq_nonneg q)
  have heq : (4 - h * h * w * w) * w * w * q * q = (4 - h * h * w * w) * (w * w) * (q * q) := by grind
  have heqp : 4 * p * p = 4 * (p * p) := by grind
  rw [heq, heqp]; omega

/-- Positive-definiteness of the shadow Hamiltonian whenever `h^2 * w^2 < 4` and `w != 0`. -/
theorem verlet_shadow_pos_definite (h w q p : Int)
    (hstab : h * h * w * w < 4) (hw : w ≠ 0) :
    shadowH h w q p = 0 ↔ q = 0 ∧ p = 0 := by
  constructor
  · intro hz
    unfold shadowH at hz
    have hp : 0 ≤ p * p := sq_nonneg p
    have hk : 0 < 4 - h * h * w * w := by omega
    have hkw : 0 < (4 - h * h * w * w) * (w * w) := Int.mul_pos hk (sq_pos_of_ne_zero w hw)
    have hterm2 : 0 ≤ (4 - h * h * w * w) * (w * w) * (q * q) :=
      Int.mul_nonneg (Int.le_of_lt hkw) (sq_nonneg q)
    have heq : (4 - h * h * w * w) * w * w * q * q = (4 - h * h * w * w) * (w * w) * (q * q) := by grind
    have heqp : 4 * p * p = 4 * (p * p) := by grind
    rw [heq, heqp] at hz
    have hp0 : p = 0 := by
      cases Decidable.em (p = 0) with
      | inl he => exact he
      | inr hne =>
        have hpos : 0 < p * p := sq_pos_of_ne_zero p hne
        omega
    have hq0 : q = 0 := by
      cases Decidable.em (q = 0) with
      | inl he => exact he
      | inr hne =>
        have hpos : 0 < q * q := sq_pos_of_ne_zero q hne
        have hprod : 0 < (4 - h * h * w * w) * (w * w) * (q * q) := Int.mul_pos hkw hpos
        omega
    exact ⟨hq0, hp0⟩
  · intro ⟨hq, hp⟩
    subst hq; subst hp
    simp [shadowH]

/-- Bounded orbits for ALL time `n : Nat` whenever `h^2 * w^2 < 4`. -/
theorem verlet_orbit_bounded_all_time (n : Nat) (h w q p : Int)
    (hstab : h * h * w * w < 4) :
    let st := verletIter n h w q p
    4 * st.2 * st.2 ≤ (16 : Int) ^ n * shadowH h w q p ∧
    (4 - h * h * w * w) * w * w * st.1 * st.1 ≤ (16 : Int) ^ n * shadowH h w q p := by
  have hcons := verlet_harmonic_shadow_iter n h w q p
  dsimp only at hcons ⊢
  generalize verletIter n h w q p = st at hcons ⊢
  have hcons' : 4 * st.2 * st.2 + (4 - h * h * w * w) * w * w * st.1 * st.1 =
      (16 : Int) ^ n * shadowH h w q p := hcons
  have hp : 0 ≤ 4 * st.2 * st.2 := by
    have := sq_nonneg st.2
    have : 4 * st.2 * st.2 = 4 * (st.2 * st.2) := by grind
    omega
  have hk : 0 ≤ 4 - h * h * w * w := by omega
  have hterm : 0 ≤ (4 - h * h * w * w) * w * w * st.1 * st.1 := by
    have heq : (4 - h * h * w * w) * w * w * st.1 * st.1 =
        (4 - h * h * w * w) * (w * w) * (st.1 * st.1) := by grind
    rw [heq]
    exact Int.mul_nonneg (Int.mul_nonneg hk (sq_nonneg w)) (sq_nonneg st.1)
  constructor <;> omega

/-- Exact `h = 1/10, omega = 1` Stormer-Verlet recurrence:
    `Q' = 199*Q + P`, `P' = 199*P - 399*Q`. -/
def verletH10Step (Q P : Int) : Int × Int := (199 * Q + P, 199 * P - 399 * Q)

def verletH10Iter : Nat → Int → Int → Int × Int
  | 0, Q, P => (Q, P)
  | n + 1, Q, P =>
      let st := verletH10Iter n Q P
      verletH10Step st.1 st.2

theorem verlet_h10_recurrence_exact (Q P : Int) :
    let st := verletH10Step Q P
    st.2 * st.2 + 399 * (st.1 * st.1) = 40000 * (P * P + 399 * (Q * Q)) := by
  dsimp only [verletH10Step]
  grind

theorem verlet_h10_recurrence_iter (n : Nat) (Q P : Int) :
    let st := verletH10Iter n Q P
    st.2 * st.2 + 399 * (st.1 * st.1) = (40000 : Int) ^ n * (P * P + 399 * (Q * Q)) := by
  induction n with
  | zero => simp [verletH10Iter]
  | succ k ih =>
    dsimp only [verletH10Iter]
    rw [verlet_h10_recurrence_exact, ih, Int.pow_succ]
    grind

/-- Exact physical energy bracket `399/400 <= H_n <= 1` for initial `(q0, p0) = (1, 0)`. -/
theorem verlet_h10_physical_energy_bracket (Q P D : Int)
    (hinv : P * P + 399 * (Q * Q) = 399 * (D * D)) :
    399 * (D * D) ≤ P * P + 400 * (Q * Q) ∧ P * P + 400 * (Q * Q) ≤ 400 * (D * D) := by
  have hp : 0 ≤ P * P := sq_nonneg P
  have hq : 0 ≤ Q * Q := sq_nonneg Q
  constructor <;> omega

/-- Explicit Euler step & secular energy blowup `H_n = (1 + h^2*w^2)^n * H_0`. -/
def expEulerQ (h q p : Int) : Int := q + h * p
def expEulerP (h w q p : Int) : Int := p - h * w * w * q

def expEulerIter : Nat → Int → Int → Int → Int → Int × Int
  | 0, _, _, q, p => (q, p)
  | n + 1, h, w, q, p =>
      let st := expEulerIter n h w q p
      (expEulerQ h st.1 st.2, expEulerP h w st.1 st.2)

theorem explicit_euler_energy_growth_exact (h w q p : Int) :
    w * w * (expEulerQ h q p * expEulerQ h q p) + expEulerP h w q p * expEulerP h w q p =
    (1 + h * h * w * w) * (w * w * (q * q) + p * p) := by
  unfold expEulerQ expEulerP
  grind

theorem explicit_euler_energy_iter (n : Nat) (h w q p : Int) :
    let st := expEulerIter n h w q p
    w * w * (st.1 * st.1) + st.2 * st.2 =
    (1 + h * h * w * w) ^ n * (w * w * (q * q) + p * p) := by
  induction n with
  | zero => simp [expEulerIter]
  | succ k ih =>
    dsimp only [expEulerIter]
    rw [explicit_euler_energy_growth_exact, ih, Int.pow_succ]
    grind

/-! =========================================================================
    SECTION 3: Universal N-Body Conservation Laws & Kepler Identities
    ========================================================================= -/

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def v2Add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩
def v2Sub (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩
def v2Scale (k : Int) (u : Vec2) : Vec2 := ⟨k * u.x, k * u.y⟩
def cross2 (u v : Vec2) : Int := u.x * v.y - u.y * v.x

def v3Dot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def v3Cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
def v3Add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def v3Sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def v3Scale (k : Int) (u : Vec3) : Vec3 := ⟨k * u.x, k * u.y, k * u.z⟩

theorem vec2_cross_antisymm (u v : Vec2) : cross2 u v = -cross2 v u := by
  cases u; cases v; simp only [cross2]; grind

theorem vec2_cross_self (u : Vec2) : cross2 u u = 0 := by
  cases u; simp only [cross2]; grind

theorem vec3_cross_antisymm (u v : Vec3) :
    v3Cross u v = v3Scale (-1) (v3Cross v u) := by
  cases u; cases v
  simp only [v3Cross, v3Scale, Vec3.mk.injEq]
  refine ⟨by grind, by grind, by grind⟩

/-- 2-body central-force kick preserves total linear momentum identically. -/
theorem two_body_kick_momentum (m1 m2 c : Int) (q1 q2 v1 v2 : Vec2) :
    let dv1 := v2Scale (m2 * c) (v2Sub q2 q1)
    let dv2 := v2Scale (m1 * c) (v2Sub q1 q2)
    v2Add (v2Scale m1 (v2Add v1 dv1)) (v2Scale m2 (v2Add v2 dv2)) =
    v2Add (v2Scale m1 v1) (v2Scale m2 v2) := by
  cases q1; cases q2; cases v1; cases v2
  simp only [v2Add, v2Sub, v2Scale, Vec2.mk.injEq]
  exact ⟨by grind, by grind⟩

/-- 2-body central-force kick preserves total angular momentum `L_z` identically. -/
theorem two_body_kick_angmom (m1 m2 c : Int) (q1 q2 v1 v2 : Vec2) :
    let dv1 := v2Scale (m2 * c) (v2Sub q2 q1)
    let dv2 := v2Scale (m1 * c) (v2Sub q1 q2)
    m1 * cross2 q1 (v2Add v1 dv1) + m2 * cross2 q2 (v2Add v2 dv2) =
    m1 * cross2 q1 v1 + m2 * cross2 q2 v2 := by
  cases q1; cases q2; cases v1; cases v2
  simp only [v2Add, v2Sub, v2Scale, cross2]
  grind

/-- 2-body drift preserves total angular momentum `L_z` identically. -/
theorem two_body_drift_angmom (m1 m2 h : Int) (q1 q2 v1 v2 : Vec2) :
    m1 * cross2 (v2Add q1 (v2Scale h v1)) v1 + m2 * cross2 (v2Add q2 (v2Scale h v2)) v2 =
    m1 * cross2 q1 v1 + m2 * cross2 q2 v2 := by
  cases q1; cases q2; cases v1; cases v2
  simp only [v2Add, v2Scale, cross2]
  grind

/-- Full 2-body symplectic Kick-Drift-Kick step conserves `P`, `L_z`, and advances `M*R_cm` linearly! -/
theorem two_body_verlet_step_conserves_all (m1 m2 c1 c2 h : Int) (q1 q2 v1 v2 : Vec2) :
    let v1h := v2Add v1 (v2Scale (m2 * c1) (v2Sub q2 q1))
    let v2h := v2Add v2 (v2Scale (m1 * c1) (v2Sub q1 q2))
    let q1' := v2Add q1 (v2Scale h v1h)
    let q2' := v2Add q2 (v2Scale h v2h)
    let v1' := v2Add v1h (v2Scale (m2 * c2) (v2Sub q2' q1'))
    let v2' := v2Add v2h (v2Scale (m1 * c2) (v2Sub q1' q2'))
    v2Add (v2Scale m1 v1') (v2Scale m2 v2') = v2Add (v2Scale m1 v1) (v2Scale m2 v2) ∧
    m1 * cross2 q1' v1' + m2 * cross2 q2' v2' = m1 * cross2 q1 v1 + m2 * cross2 q2 v2 ∧
    v2Add (v2Scale m1 q1') (v2Scale m2 q2') =
      v2Add (v2Add (v2Scale m1 q1) (v2Scale m2 q2))
            (v2Scale h (v2Add (v2Scale m1 v1) (v2Scale m2 v2))) := by
  intro v1h v2h q1' q2' v1' v2'
  have hp1 : v2Add (v2Scale m1 v1h) (v2Scale m2 v2h) = v2Add (v2Scale m1 v1) (v2Scale m2 v2) :=
    two_body_kick_momentum m1 m2 c1 q1 q2 v1 v2
  have hp2 : v2Add (v2Scale m1 v1') (v2Scale m2 v2') = v2Add (v2Scale m1 v1h) (v2Scale m2 v2h) :=
    two_body_kick_momentum m1 m2 c2 q1' q2' v1h v2h
  have hl1 : m1 * cross2 q1 v1h + m2 * cross2 q2 v2h = m1 * cross2 q1 v1 + m2 * cross2 q2 v2 :=
    two_body_kick_angmom m1 m2 c1 q1 q2 v1 v2
  have hl2 : m1 * cross2 q1' v1h + m2 * cross2 q2' v2h = m1 * cross2 q1 v1h + m2 * cross2 q2 v2h :=
    two_body_drift_angmom m1 m2 h q1 q2 v1h v2h
  have hl3 : m1 * cross2 q1' v1' + m2 * cross2 q2' v2' = m1 * cross2 q1' v1h + m2 * cross2 q2' v2h :=
    two_body_kick_angmom m1 m2 c2 q1' q2' v1h v2h
  refine ⟨hp2.trans hp1, hl3.trans (hl2.trans hl1), ?_⟩
  have hcm : v2Add (v2Scale m1 q1') (v2Scale m2 q2') =
      v2Add (v2Add (v2Scale m1 q1) (v2Scale m2 q2))
            (v2Scale h (v2Add (v2Scale m1 v1h) (v2Scale m2 v2h))) := by
    dsimp only [q1', q2']
    cases q1; cases q2; cases v1h; cases v2h
    simp only [v2Add, v2Scale, Vec2.mk.injEq]
    exact ⟨by grind, by grind⟩
  rw [hcm, hp1]

/-- Universal 3-body pairwise central-force linear momentum conservation. -/
theorem newton_momentum_conservation
    (m1 m2 m3 c12 c13 c23 : Int) (q1 q2 q3 v1 v2 v3 : Vec2) :
    let v1' := v2Add v1 (v2Add (v2Scale (m2 * c12) (v2Sub q2 q1)) (v2Scale (m3 * c13) (v2Sub q3 q1)))
    let v2' := v2Add v2 (v2Add (v2Scale (m1 * c12) (v2Sub q1 q2)) (v2Scale (m3 * c23) (v2Sub q3 q2)))
    let v3' := v2Add v3 (v2Add (v2Scale (m1 * c13) (v2Sub q1 q3)) (v2Scale (m2 * c23) (v2Sub q2 q3)))
    v2Add (v2Add (v2Scale m1 v1') (v2Scale m2 v2')) (v2Scale m3 v3') =
    v2Add (v2Add (v2Scale m1 v1) (v2Scale m2 v2)) (v2Scale m3 v3) := by
  cases q1; cases q2; cases q3; cases v1; cases v2; cases v3
  simp only [v2Add, v2Sub, v2Scale, Vec2.mk.injEq]
  exact ⟨by grind, by grind⟩

/-- Universal 3-body pairwise central-force angular momentum conservation under kick-drift! -/
theorem newton_angular_momentum_conservation
    (m1 m2 m3 c12 c13 c23 h : Int) (q1 q2 q3 v1 v2 v3 : Vec2) :
    let v1' := v2Add v1 (v2Add (v2Scale (m2 * c12) (v2Sub q2 q1)) (v2Scale (m3 * c13) (v2Sub q3 q1)))
    let v2' := v2Add v2 (v2Add (v2Scale (m1 * c12) (v2Sub q1 q2)) (v2Scale (m3 * c23) (v2Sub q3 q2)))
    let v3' := v2Add v3 (v2Add (v2Scale (m1 * c13) (v2Sub q1 q3)) (v2Scale (m2 * c23) (v2Sub q2 q3)))
    let q1' := v2Add q1 (v2Scale h v1')
    let q2' := v2Add q2 (v2Scale h v2')
    let q3' := v2Add q3 (v2Scale h v3')
    m1 * cross2 q1' v1' + m2 * cross2 q2' v2' + m3 * cross2 q3' v3' =
    m1 * cross2 q1 v1 + m2 * cross2 q2 v2 + m3 * cross2 q3 v3 := by
  intro v1' v2' v3' q1' q2' q3'
  have d1 : cross2 q1' v1' = cross2 q1 v1' := by
    dsimp only [q1']; cases q1; cases v1'; simp only [v2Add, v2Scale, cross2]; grind
  have d2 : cross2 q2' v2' = cross2 q2 v2' := by
    dsimp only [q2']; cases q2; cases v2'; simp only [v2Add, v2Scale, cross2]; grind
  have d3 : cross2 q3' v3' = cross2 q3 v3' := by
    dsimp only [q3']; cases q3; cases v3'; simp only [v2Add, v2Scale, cross2]; grind
  rw [d1, d2, d3]
  dsimp only [v1', v2', v3']
  have hlin : ∀ (q a b c : Vec2), cross2 q (v2Add a (v2Add b c)) = cross2 q a + cross2 q b + cross2 q c := by
    intro q a b c; cases q; cases a; cases b; cases c; simp only [v2Add, cross2]; grind
  rw [hlin, hlin, hlin]
  have hpair : ∀ (mi mj cij : Int) (qi qj : Vec2),
      mi * cross2 qi (v2Scale (mj * cij) (v2Sub qj qi)) +
      mj * cross2 qj (v2Scale (mi * cij) (v2Sub qi qj)) = 0 := by
    intro mi mj cij qi qj; cases qi; cases qj; simp only [v2Sub, v2Scale, cross2]; grind
  have p12 := hpair m1 m2 c12 q1 q2
  have p13 := hpair m1 m3 c13 q1 q3
  have p23 := hpair m2 m3 c23 q2 q3
  grind

/-- Universal 3D pairwise central-force kick preserves ALL 3 components of 3D angular momentum! -/
theorem newton_3d_angmom_pair_kick (m1 m2 c : Int) (q1 q2 v1 v2 : Vec3) :
    let dv1 := v3Scale (m2 * c) (v3Sub q2 q1)
    let dv2 := v3Scale (m1 * c) (v3Sub q1 q2)
    v3Add (v3Scale m1 (v3Cross q1 (v3Add v1 dv1))) (v3Scale m2 (v3Cross q2 (v3Add v2 dv2))) =
    v3Add (v3Scale m1 (v3Cross q1 v1)) (v3Scale m2 (v3Cross q2 v2)) := by
  cases q1; cases q2; cases v1; cases v2
  simp only [v3Add, v3Sub, v3Scale, v3Cross, Vec3.mk.injEq]
  refine ⟨by grind, by grind, by grind⟩

/-- Exact algebraic Laplace-Runge-Lenz orthogonality `A . L = 0` for all `r, p : Vec3`. -/
theorem kepler_lrl_vector_orthogonal (r p : Vec3) (mu rlen : Int) :
    let L := v3Cross r p
    let A := v3Sub (v3Scale rlen (v3Cross p L)) (v3Scale mu r)
    v3Dot A L = 0 := by
  cases r; cases p
  simp only [v3Dot, v3Cross, v3Sub, v3Scale]
  grind

/-- Circular-orbit Virial theorem `2*T + U = 0` from exact centripetal balance `v^2 * r = mu`. -/
theorem kepler_virial_circular_identity (m v r mu : Int) (hcirc : v * v * r = mu) :
    m * (v * v * r) + (-(m * mu)) = 0 := by
  rw [hcirc]; omega

/-! =========================================================================
    SECTION 4: Lagrange Equilateral Central Configuration & Gascheau-Routh
    ========================================================================= -/

/-- Quadratic integer ring `Z[sqrt(d)]`. -/
structure ZSqrt (d : Int) where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def zadd {d : Int} (x y : ZSqrt d) : ZSqrt d := ⟨x.re + y.re, x.im + y.im⟩
def zsub {d : Int} (x y : ZSqrt d) : ZSqrt d := ⟨x.re - y.re, x.im - y.im⟩
def zmul {d : Int} (x y : ZSqrt d) : ZSqrt d :=
  ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩
def zscale {d : Int} (k : Int) (x : ZSqrt d) : ZSqrt d := ⟨k * x.re, k * x.im⟩

theorem zsqrt_mul_comm {d : Int} (x y : ZSqrt d) : zmul x y = zmul y x := by
  cases x; cases y; simp only [zmul, ZSqrt.mk.injEq]; exact ⟨by grind, by grind⟩

/-- 2D vector with coordinates in `Z[sqrt(3)]`. -/
structure Vec2Z3 where
  x : ZSqrt 3
  y : ZSqrt 3
  deriving DecidableEq, Repr

def v2z3Add (u v : Vec2Z3) : Vec2Z3 := ⟨zadd u.x v.x, zadd u.y v.y⟩
def v2z3Sub (u v : Vec2Z3) : Vec2Z3 := ⟨zsub u.x v.x, zsub u.y v.y⟩
def v2z3Scale (k : Int) (u : Vec2Z3) : Vec2Z3 := ⟨zscale k u.x, zscale k u.y⟩
def v2z3NormSq (u : Vec2Z3) : ZSqrt 3 := zadd (zmul u.x u.x) (zmul u.y u.y)

def lagQ1 : Vec2Z3 := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
def lagQ2 (s : Int) : Vec2Z3 := ⟨⟨2 * s, 0⟩, ⟨0, 0⟩⟩
def lagQ3 (s : Int) : Vec2Z3 := ⟨⟨s, 0⟩, ⟨0, s⟩⟩

/-- All three pairwise squared distances of the Lagrange equilateral triangle equal `4*s^2` in `Z[sqrt(3)]`. -/
theorem lagrange_equilateral_distances (s : Int) :
    v2z3NormSq (v2z3Sub (lagQ2 s) lagQ1) = ⟨4 * s * s, 0⟩ ∧
    v2z3NormSq (v2z3Sub (lagQ3 s) lagQ1) = ⟨4 * s * s, 0⟩ ∧
    v2z3NormSq (v2z3Sub (lagQ3 s) (lagQ2 s)) = ⟨4 * s * s, 0⟩ := by
  simp only [v2z3NormSq, v2z3Sub, lagQ1, lagQ2, lagQ3, zadd, zsub, zmul, ZSqrt.mk.injEq]
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- UNIVERSAL Lagrange Equilateral Central-Configuration Theorem:
    Exact vector force balance `sum_{j != i} m_j (q_j - q_i) = M * q_cm - M * q_i`
    holds identically for ALL masses `(m1, m2, m3)` and ALL side half-lengths `s` in `Z[sqrt(3)]`! -/
theorem lagrange_equilateral_force_balance (m1 m2 m3 s : Int) :
    let q1 := lagQ1
    let q2 := lagQ2 s
    let q3 := lagQ3 s
    let M := m1 + m2 + m3
    let Mqcm := v2z3Add (v2z3Add (v2z3Scale m1 q1) (v2z3Scale m2 q2)) (v2z3Scale m3 q3)
    v2z3Add (v2z3Scale m2 (v2z3Sub q2 q1)) (v2z3Scale m3 (v2z3Sub q3 q1)) =
      v2z3Sub Mqcm (v2z3Scale M q1) ∧
    v2z3Add (v2z3Scale m1 (v2z3Sub q1 q2)) (v2z3Scale m3 (v2z3Sub q3 q2)) =
      v2z3Sub Mqcm (v2z3Scale M q2) ∧
    v2z3Add (v2z3Scale m1 (v2z3Sub q1 q3)) (v2z3Scale m2 (v2z3Sub q2 q3)) =
      v2z3Sub Mqcm (v2z3Scale M q3) := by
  simp only [lagQ1, lagQ2, lagQ3, v2z3Add, v2z3Sub, v2z3Scale, zadd, zsub, zscale,
    Vec2Z3.mk.injEq, ZSqrt.mk.injEq]
  refine ⟨⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩,
          ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩,
          ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩⟩

/-- Gascheau-Routh numerator discriminant: `M^2 - 27*(m1*m2 + m2*m3 + m3*m1)`. -/
def gascheauDelta (m1 m2 m3 : Int) : Int :=
  (m1 + m2 + m3) * (m1 + m2 + m3) - 27 * (m1 * m2 + m2 * m3 + m3 * m1)

theorem gascheau_routh_discriminant_eq (m1 m2 m3 : Int) :
    let M := m1 + m2 + m3
    let S := m1 * m2 + m2 * m3 + m3 * m1
    (4 * M * M) * (4 * M * M) - 4 * (4 * M * M) * (27 * S) =
    16 * (M * M) * gascheauDelta m1 m2 m3 := by
  dsimp only [gascheauDelta]; grind

/-- Universal Gascheau-Routh Linear Stability Criterion:
    The linearized `L4/L5` quartic `4 M^2 u^2 + 4 M^2 u + 27 S = 0` (`u = lambda^2`) has
    strictly positive quadratic discriminant iff `27*(m1*m2 + m2*m3 + m3*m1) < (m1 + m2 + m3)^2`. -/
theorem gascheau_routh_discriminant_pos_iff (m1 m2 m3 : Int) (hM : m1 + m2 + m3 ≠ 0) :
    0 < 16 * ((m1 + m2 + m3) * (m1 + m2 + m3)) * gascheauDelta m1 m2 m3 ↔
    27 * (m1 * m2 + m2 * m3 + m3 * m1) < (m1 + m2 + m3) * (m1 + m2 + m3) := by
  have hpos : 0 < 16 * ((m1 + m2 + m3) * (m1 + m2 + m3)) := by
    have hsq := sq_pos_of_ne_zero (m1 + m2 + m3) hM
    omega
  constructor
  · intro h
    have hdel : 0 < gascheauDelta m1 m2 m3 := by
      cases Decidable.em (0 < gascheauDelta m1 m2 m3) with
      | inl hlt => exact hlt
      | inr hnot =>
        have hle : gascheauDelta m1 m2 m3 ≤ 0 := by omega
        have hmul : 16 * ((m1 + m2 + m3) * (m1 + m2 + m3)) * gascheauDelta m1 m2 m3 ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hpos) hle
        omega
    unfold gascheauDelta at hdel; omega
  · intro hlt
    have hdel : 0 < gascheauDelta m1 m2 m3 := by unfold gascheauDelta; omega
    exact Int.mul_pos hpos hdel

/-- Vieta sign certificate for `4 M^2 u^2 + 4 M^2 u + 27 S = 0`:
    whenever `M != 0`, `S > 0`, and `gascheauDelta > 0`, the quadratic has positive leading coeff,
    positive linear coeff (so root sum `-1 < 0`), positive constant term (so root product `> 0`),
    and positive discriminant — certifying two distinct strictly negative real roots `u_- < u_+ < 0`! -/
theorem gascheau_routh_vieta_distinct_neg_roots (m1 m2 m3 : Int)
    (hM : m1 + m2 + m3 ≠ 0) (hS : 0 < m1 * m2 + m2 * m3 + m3 * m1)
    (hgr : 27 * (m1 * m2 + m2 * m3 + m3 * m1) < (m1 + m2 + m3) * (m1 + m2 + m3)) :
    let M := m1 + m2 + m3
    let S := m1 * m2 + m2 * m3 + m3 * m1
    0 < 4 * M * M ∧ 0 < 27 * S ∧ 0 < (4 * M * M) * (4 * M * M) - 4 * (4 * M * M) * (27 * S) := by
  have hsq : 0 < (m1 + m2 + m3) * (m1 + m2 + m3) := sq_pos_of_ne_zero _ hM
  refine ⟨by grind, by omega, ?_⟩
  rw [gascheau_routh_discriminant_eq]
  exact (gascheau_routh_discriminant_pos_iff m1 m2 m3 hM).mpr hgr

/-- Exact `Z[sqrt(69)]` algebraic root identity for Routh's critical mass ratio
    `mu_R = (9 - sqrt(69))/18`: `27 * x_R * (18 - x_R) = 18^2`. -/
theorem gascheau_routh_z69_exact_root :
    let xR : ZSqrt 69 := ⟨9, -1⟩
    let oneMinusX : ZSqrt 69 := ⟨9, 1⟩
    zscale 27 (zmul xR oneMinusX) = ⟨18 * 18, 0⟩ := by
  decide

/-- Exact rational bracket lower bound `3852089/10^8 < mu_R = (9 - sqrt(69))/18`. -/
theorem gascheau_routh_mu_bracket_lower :
    (69 : Int) * 10000000000000000 < 830662398 * 830662398 := by
  decide

/-- Exact rational bracket upper bound `mu_R = (9 - sqrt(69))/18 < 3852090/10^8`. -/
theorem gascheau_routh_mu_bracket_upper :
    (830662380 : Int) * 830662380 < 69 * 10000000000000000 := by
  decide

theorem gascheau_routh_sun_jupiter_stable : 0 < gascheauDelta 1047 1 0 := by decide
theorem gascheau_routh_sun_earth_stable : 0 < gascheauDelta 332946 1 0 := by decide
theorem gascheau_routh_earth_moon_stable : 0 < gascheauDelta 813 10 0 := by decide
theorem gascheau_routh_pluto_charon_unstable : gascheauDelta 500 61 0 < 0 := by decide

/-- Universal instability of equal-mass Lagrange triangle `(m, m, m)` for ALL `m > 0`! -/
theorem gascheau_routh_equal_mass_unstable (m : Int) (hm : 0 < m) :
    gascheauDelta m m m < 0 := by
  unfold gascheauDelta
  have hpos : 0 < m * m := Int.mul_pos hm hm
  grind

/-! =========================================================================
    SECTION 5: Universal Euler Collinear Quintic Monotonicity & Root Isolation
    ========================================================================= -/

/-- Euler collinear quintic polynomial `P(r)` for ordered masses `(m1, m2, m3)`. -/
def eulerQuintic (m1 m2 m3 r : Int) : Int :=
  (m1 + m2) * r ^ 5 + (3 * m1 + 2 * m2) * r ^ 4 + (3 * m1 + m2) * r ^ 3 -
  (m2 + 3 * m3) * r ^ 2 - (2 * m2 + 3 * m3) * r - (m2 + m3)

/-- Derivative `P'(r)` of Euler's collinear quintic. -/
def eulerQuintic' (m1 m2 m3 r : Int) : Int :=
  5 * (m1 + m2) * r ^ 4 + 4 * (3 * m1 + 2 * m2) * r ^ 3 + 3 * (3 * m1 + m2) * r ^ 2 -
  2 * (m2 + 3 * m3) * r - (2 * m2 + 3 * m3)

/-- Homogeneous Euler quintic `H(p, q) = q^5 * P(p/q)` for exact rational evaluation. -/
def eulerHomog (m1 m2 m3 p q : Int) : Int :=
  (m1 + m2) * p ^ 5 + (3 * m1 + 2 * m2) * p ^ 4 * q + (3 * m1 + m2) * p ^ 3 * q ^ 2 -
  (m2 + 3 * m3) * p ^ 2 * q ^ 3 - (2 * m2 + 3 * m3) * p * q ^ 4 - (m2 + m3) * q ^ 5

theorem euler_quintic_at_zero_neg (m1 m2 m3 : Int) (hpos : 0 < m2 + m3) :
    eulerQuintic m1 m2 m3 0 < 0 := by
  unfold eulerQuintic; simp; omega

theorem euler_quintic_equal_mass_factor (m r : Int) :
    eulerQuintic m m m r = m * (r - 1) * (2 * r ^ 4 + 7 * r ^ 3 + 11 * r ^ 2 + 7 * r + 2) := by
  unfold eulerQuintic
  grind

theorem euler_quintic_equal_mass_root_one (m : Int) :
    eulerQuintic m m m 1 = 0 := by
  rw [euler_quintic_equal_mass_factor]; simp

/-- Exact algebraic factorization of `a^2 * P(b) - b^2 * P(a) = (b - a) * S(m1,m2,m3,a,b)`. -/
def eulerQDiffFactor (m1 m2 m3 a b : Int) : Int :=
  a * a * b * b * ((m1 + m2) * (b * b + a * b + a * a) +
                   (3 * m1 + 2 * m2) * (b + a) + (3 * m1 + m2)) +
  a * b * (2 * m2 + 3 * m3) + (a + b) * (m2 + m3)

theorem euler_quintic_q_diff_identity (m1 m2 m3 a b : Int) :
    a * a * eulerQuintic m1 m2 m3 b - b * b * eulerQuintic m1 m2 m3 a =
    (b - a) * eulerQDiffFactor m1 m2 m3 a b := by
  unfold eulerQuintic eulerQDiffFactor
  grind

/-- Universal strict monotonicity of `Q(r) = P(r)/r^2` on `(0, infinity)` for ALL non-negative
    masses with `m1 + m2 > 0`! -/
theorem euler_quintic_strictly_increasing_pos
    (m1 m2 m3 a b : Int)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hm12 : 0 < m1 + m2)
    (ha : 0 < a) (hab : a < b) :
    b * b * eulerQuintic m1 m2 m3 a < a * a * eulerQuintic m1 m2 m3 b := by
  have hdiff := euler_quintic_q_diff_identity m1 m2 m3 a b
  have hb : 0 < b := by omega
  have hba : 0 < b - a := by omega
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  have hb2 : 0 < b * b := Int.mul_pos hb hb
  have habp : 0 < a * b := Int.mul_pos ha hb
  have ha2b2 : 0 < a * a * b * b := by
    have : a * a * b * b = (a * a) * (b * b) := by grind
    rw [this]; exact Int.mul_pos ha2 hb2
  have hpoly : 0 < (m1 + m2) * (b * b + a * b + a * a) +
      (3 * m1 + 2 * m2) * (b + a) + (3 * m1 + m2) := by
    have p1 : 0 < (m1 + m2) * (b * b + a * b + a * a) :=
      Int.mul_pos hm12 (by omega)
    have p2 : 0 ≤ (3 * m1 + 2 * m2) * (b + a) :=
      Int.mul_nonneg (by omega) (by omega)
    omega
  have hfac : 0 < eulerQDiffFactor m1 m2 m3 a b := by
    unfold eulerQDiffFactor
    have f1 : 0 < a * a * b * b * ((m1 + m2) * (b * b + a * b + a * a) +
        (3 * m1 + 2 * m2) * (b + a) + (3 * m1 + m2)) := Int.mul_pos ha2b2 hpoly
    have f2 : 0 ≤ a * b * (2 * m2 + 3 * m3) := Int.mul_nonneg (Int.le_of_lt habp) (by omega)
    have f3 : 0 ≤ (a + b) * (m2 + m3) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hpos : 0 < (b - a) * eulerQDiffFactor m1 m2 m3 a b := Int.mul_pos hba hfac
  omega

/-- Universal uniqueness of the positive Euler collinear root for ALL positive mass triples! -/
theorem euler_quintic_positive_root_unique
    (m1 m2 m3 a b : Int)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hm12 : 0 < m1 + m2)
    (ha : 0 < a) (hb : 0 < b)
    (hPa : eulerQuintic m1 m2 m3 a = 0) (hPb : eulerQuintic m1 m2 m3 b = 0) :
    a = b := by
  cases Int.lt_trichotomy a b with
  | inl hlt =>
    have h := euler_quintic_strictly_increasing_pos m1 m2 m3 a b hm1 hm2 hm3 hm12 ha hlt
    rw [hPa, hPb] at h; simp at h
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have h := euler_quintic_strictly_increasing_pos m1 m2 m3 b a hm1 hm2 hm3 hm12 hb hgt
      rw [hPa, hPb] at h; simp at h

/-- Strict positivity of `P'(r) > 0` at every positive root and everywhere `P(r) >= 0`. -/
theorem euler_quintic_deriv_pos_at_nonneg
    (m1 m2 m3 r : Int)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hm12 : 0 < m1 + m2)
    (hr : 0 < r) (hP : 0 ≤ eulerQuintic m1 m2 m3 r) :
    0 < eulerQuintic' m1 m2 m3 r := by
  have hid : r * eulerQuintic' m1 m2 m3 r - 2 * eulerQuintic m1 m2 m3 r =
      3 * (m1 + m2) * r ^ 5 + 2 * (3 * m1 + 2 * m2) * r ^ 4 + (3 * m1 + m2) * r ^ 3 +
      (2 * m2 + 3 * m3) * r + 2 * (m2 + m3) := by
    unfold eulerQuintic eulerQuintic'
    grind
  have hr2 : 0 < r ^ 2 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; exact Int.mul_pos hr hr
  have hr3 : 0 < r ^ 3 := by rw [Int.pow_succ]; exact Int.mul_pos hr2 hr
  have hr4 : 0 < r ^ 4 := by rw [Int.pow_succ]; exact Int.mul_pos hr3 hr
  have hr5 : 0 < r ^ 5 := by rw [Int.pow_succ]; exact Int.mul_pos hr4 hr
  have t5 : 0 < 3 * (m1 + m2) * r ^ 5 := Int.mul_pos (by omega) hr5
  have t4 : 0 ≤ 2 * (3 * m1 + 2 * m2) * r ^ 4 := Int.mul_nonneg (by omega) (Int.le_of_lt hr4)
  have t3 : 0 ≤ (3 * m1 + m2) * r ^ 3 := Int.mul_nonneg (by omega) (Int.le_of_lt hr3)
  have t1 : 0 ≤ (2 * m2 + 3 * m3) * r := Int.mul_nonneg (by omega) (Int.le_of_lt hr)
  have hprod : 0 < r * eulerQuintic' m1 m2 m3 r := by omega
  cases Decidable.em (0 < eulerQuintic' m1 m2 m3 r) with
  | inl hlt => exact hlt
  | inr hnot =>
    have hle : eulerQuintic' m1 m2 m3 r ≤ 0 := by omega
    have hnp : r * eulerQuintic' m1 m2 m3 r ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hr) hle
    omega

/-- Exact certified sign-change root isolation brackets for Sun-Earth L1, L2, and L3! -/
theorem euler_quintic_sign_change_sun_earth_L1 :
    eulerHomog 332946 0 1 10070 1000000 < 0 ∧ 0 < eulerHomog 332946 0 1 10071 1000000 := by
  decide

theorem euler_quintic_sign_change_sun_earth_L2 :
    eulerHomog 332946 1 0 10037 1000000 < 0 ∧ 0 < eulerHomog 332946 1 0 10038 1000000 := by
  decide

theorem euler_quintic_sign_change_sun_earth_L3 :
    eulerHomog 0 332946 1 1000001 1000000 < 0 ∧ 0 < eulerHomog 0 332946 1 1000002 1000000 := by
  decide

/-- Exact certified sign-change root isolation brackets for Earth-Moon L1, L2, and L3! -/
theorem euler_quintic_sign_change_earth_moon_L1 :
    eulerHomog 813 0 10 177765 1000000 < 0 ∧ 0 < eulerHomog 813 0 10 177766 1000000 := by
  decide

theorem euler_quintic_sign_change_earth_moon_L2 :
    eulerHomog 813 10 0 167833 1000000 < 0 ∧ 0 < eulerHomog 813 10 0 167834 1000000 := by
  decide

theorem euler_quintic_sign_change_earth_moon_L3 :
    eulerHomog 0 813 10 1007138 1000000 < 0 ∧ 0 < eulerHomog 0 813 10 1007139 1000000 := by
  decide

/-- For equal positive masses `(m, m, m)`, `r = 1` is the UNIQUE positive integer root. -/
theorem euler_quintic_equal_mass_unique_one (m r : Int) (hm : 0 < m) (hr : 0 < r) :
    eulerQuintic m m m r = 0 ↔ r = 1 := by
  constructor
  · intro h
    exact euler_quintic_positive_root_unique m m m r 1
      (Int.le_of_lt hm) (Int.le_of_lt hm) (Int.le_of_lt hm) (by omega)
      hr (by omega) h (euler_quintic_equal_mass_root_one m)
  · intro h; subst h; exact euler_quintic_equal_mass_root_one m

/-! =========================================================================
    SECTION 6: 15 Broken-Model Negative Control Theorems
    ========================================================================= -/

/-- NEG_CTRL_01: Explicit Euler breaks `Sp(2)` for ALL `h != 0, w != 0` (`det = 1 + h^2*w^2 > 1`). -/
theorem neg_ctrl_01_explicit_euler_not_symplectic (h w : Int) (hh : h ≠ 0) (hw : w ≠ 0) :
    ¬ IsSp2 1 ⟨1, h, -(h * w * w), 1⟩ := by
  rw [isSp2_iff_det]
  simp only [matDet, Int.one_mul, Int.mul_neg]
  have hpos : 0 < h * (h * w * w) := by
    have : h * (h * w * w) = (h * h) * (w * w) := by grind
    rw [this]; exact Int.mul_pos (sq_pos_of_ne_zero h hh) (sq_pos_of_ne_zero w hw)
  omega

/-- NEG_CTRL_02: Explicit Euler strictly increases energy on every step for non-zero state! -/
theorem neg_ctrl_02_explicit_euler_strict_energy_growth
    (h w q p : Int) (hh : h ≠ 0) (hw : w ≠ 0) (hstate : q ≠ 0 ∨ p ≠ 0) :
    w * w * (q * q) + p * p <
    w * w * (expEulerQ h q p * expEulerQ h q p) + expEulerP h w q p * expEulerP h w q p := by
  rw [explicit_euler_energy_growth_exact]
  have hhw : 0 < h * h * w * w := by
    have : h * h * w * w = (h * h) * (w * w) := by grind
    rw [this]; exact Int.mul_pos (sq_pos_of_ne_zero h hh) (sq_pos_of_ne_zero w hw)
  have hE : 0 < w * w * (q * q) + p * p := by
    cases hstate with
    | inl hq =>
      have t1 := Int.mul_pos (sq_pos_of_ne_zero w hw) (sq_pos_of_ne_zero q hq)
      have t2 := sq_nonneg p
      omega
    | inr hp =>
      have t1 := Int.mul_nonneg (sq_nonneg w) (sq_nonneg q)
      have t2 := sq_pos_of_ne_zero p hp
      omega
  have hmul : 0 < (h * h * w * w) * (w * w * (q * q) + p * p) := Int.mul_pos hhw hE
  grind

/-- NEG_CTRL_03: Implicit Euler at `h = 1/10` breaks `Sp(2)` (artificial damping `det = 100/101 != 1`). -/
theorem neg_ctrl_03_implicit_euler_not_symplectic :
    ¬ IsSp2 101 ⟨100, 10, -10, 100⟩ := by
  rw [isSp2_iff_det]; decide

/-- NEG_CTRL_04: Perturbing Verlet entry `c = -398` (off by `1/4000`) destroys `Sp(2)`. -/
theorem neg_ctrl_04_perturbed_verlet_not_symplectic :
    ¬ IsSp2 4000 ⟨3980, 400, -398, 3980⟩ := by
  rw [isSp2_iff_det]; decide

/-- NEG_CTRL_05: Verlet step size `h*omega = 3 > 2` loses shadow-Hamiltonian positivity! -/
theorem neg_ctrl_05_verlet_step_too_large_indefinite :
    shadowH 3 1 1 0 < 0 := by
  decide

/-- NEG_CTRL_06: Perturbing Ruth-3 coefficient `c1 = 8/24` breaks consistency `sum(c) = 1`. -/
theorem neg_ctrl_06_ruth3_perturbed_inconsistent :
    (8 : Int) + 18 + (-1) ≠ 24 := by
  decide

/-- NEG_CTRL_07: Naive Yoshida `(w1, w0) = (1, -1)` satisfies order 1 yet fails order-4 cancellation. -/
theorem neg_ctrl_07_naive_yoshida_fails_order4 :
    let w1 : ZCbrt2 := ⟨1, 0, 0⟩
    let w0 : ZCbrt2 := ⟨-1, 0, 0⟩
    z3Add (z3Scale 2 w1) w0 = ⟨1, 0, 0⟩ ∧
    z3Add (z3Scale 2 (z3Mul (z3Mul w1 w1) w1)) (z3Mul (z3Mul w0 w0) w0) ≠ ⟨0, 0, 0⟩ := by
  decide

/-- NEG_CTRL_08: Non-central tangential torque `tau != 0` breaks 2-body angular momentum conservation. -/
theorem neg_ctrl_08_noncentral_torque_breaks_angmom (tau : Int) (ht : tau ≠ 0) :
    let q1 : Vec2 := ⟨0, 0⟩
    let q2 : Vec2 := ⟨1, 0⟩
    let v1 : Vec2 := ⟨0, 0⟩
    let v2 : Vec2 := ⟨0, 1⟩
    let v2_torqued : Vec2 := ⟨0, 1 + tau⟩
    cross2 q1 v1 + cross2 q2 v2_torqued ≠ cross2 q1 v1 + cross2 q2 v2 := by
  dsimp only [cross2]
  omega

/-- NEG_CTRL_09: Asymmetric coupling `c12 != c21` breaks 2-body linear momentum conservation. -/
theorem neg_ctrl_09_asymmetric_force_breaks_momentum (c12 c21 : Int) (hne : c12 ≠ c21) :
    let q1 : Vec2 := ⟨0, 0⟩
    let q2 : Vec2 := ⟨1, 0⟩
    let dv1 := v2Scale c12 (v2Sub q2 q1)
    let dv2 := v2Scale c21 (v2Sub q1 q2)
    v2Add dv1 dv2 ≠ ⟨0, 0⟩ := by
  intro q1 q2 dv1 dv2 heq
  simp only [q1, q2, dv1, dv2, v2Add, v2Sub, v2Scale, Vec2.mk.injEq] at heq
  omega

/-- NEG_CTRL_10: Non-equilateral isosceles triangle `(0,0), (2,0), (1,2)` fails Lagrange equidistance. -/
theorem neg_ctrl_10_non_equilateral_fails_lagrange :
    let q1 : Vec2Z3 := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    let q2 : Vec2Z3 := ⟨⟨2, 0⟩, ⟨0, 0⟩⟩
    let q3 : Vec2Z3 := ⟨⟨1, 0⟩, ⟨2, 0⟩⟩
    v2z3NormSq (v2z3Sub q2 q1) ≠ v2z3NormSq (v2z3Sub q3 q1) := by
  decide

/-- NEG_CTRL_11: Pluto-Charon `(500, 61, 0)` violates Gascheau-Routh linear stability! -/
theorem neg_ctrl_11_pluto_charon_fails_gascheau_routh :
    ¬ (27 * (500 * 61 + 61 * 0 + 0 * 500) < (500 + 61 + 0) * (500 + 61 + 0)) := by
  decide

/-- NEG_CTRL_12: Asymmetric mass triple `(2, 3, 5)` violates Gascheau-Routh linear stability! -/
theorem neg_ctrl_12_asymmetric_235_fails_gascheau_routh :
    ¬ (27 * (2 * 3 + 3 * 5 + 5 * 2) < (2 + 3 + 5) * (2 + 3 + 5)) := by
  decide

/-- NEG_CTRL_13: Bogus lower bound `mu_R > 3852090/10^8` fails exact `Z[sqrt(69)]` inequality. -/
theorem neg_ctrl_13_bogus_mu_R_lower_bound_rejected :
    ¬ ((69 : Int) * 10000000000000000 < 830662380 * 830662380) := by
  decide

/-- NEG_CTRL_14: Perturbed ratio `rho = 2` is NOT a root of equal-mass Euler quintic (`P(2) = 148`). -/
theorem neg_ctrl_14_equal_mass_rho2_not_root :
    eulerQuintic 1 1 1 2 = 148 ∧ eulerQuintic 1 1 1 2 ≠ 0 := by
  decide

/-- NEG_CTRL_15: Disjoint bracket `[10000/10^6, 10050/10^6]` fails Sun-Earth L1 sign change! -/
theorem neg_ctrl_15_disjoint_bracket_no_sign_change :
    eulerHomog 332946 0 1 10000 1000000 < 0 ∧ eulerHomog 332946 0 1 10050 1000000 < 0 := by
  decide

end CelestialSymplectic
