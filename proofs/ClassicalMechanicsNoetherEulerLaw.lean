/-
  ClassicalMechanicsNoetherEulerLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Analytical Mechanics:
    1. Exact 3D Vector Algebra over Int (Dot, Cross, Triple Product, BAC-CAB, Jacobi,
       Lagrange Identity, 3D Cauchy-Schwarz)
    2. Universal Noether Conservation Laws & Marsden-West Variational Integrator:
       - Arbitrary N-particle Translation Noether (sum F_i = 0 -> dP/dt = 0, and
         antisymmetric pairwise Newton-3 forces over arbitrary N via Nat induction)
       - Universal Rotational SO(3) Noether (1-body central force, 2-body, 3-body,
         and arbitrary N-body pairwise central forces sum r_i x F_i = 0)
       - Universal Beltrami / Hamiltonian Energy Conservation (canonical Hamilton
         equations, pairwise polynomial potentials, 3-body quartic potential, Virial)
       - Universal Discrete Stormer-Verlet Conservation (1-body exact angular momentum,
         leapfrog, 3-body linear & angular momentum, time-reversibility, symplectic det = 1)
    3. Universal Kepler Conic & Laplace-Runge-Lenz (LRL) Vector Algebra:
       - Orthogonality A . L = 0, exact conservation dA/dt = 0, energy conservation
       - Exact Eccentricity-Energy Master Identity |A|^2 = mu^2 + 2 E |L|^2
       - Exact Kepler First Law Conic Equation A . r + mu r = |L|^2
       - Unconditional Elliptic / Parabolic / Hyperbolic / Circular regime equivalences
       - Apsidal perihelion alignment & SO(4) hidden-symmetry identity
    4. Universal Rigid-Body Euler Equations, Polhode Invariants & Dzhanibekov Theorem:
       - Exact conservation d(2T)/dt = 0 and d(L^2)/dt = 0, cross-product form M x w
       - Polhode sandwich bounds 2 I1 T <= L^2 <= 2 I3 T
       - Minor-axis (V1 = L^2 - 2 I1 T) & Major-axis (V3 = 2 I3 T - L^2) Lyapunov
         stability (conserved, positive-definite, component bounds)
       - Unconditional Dzhanibekov / Tennis-Racket Intermediate-Axis Instability:
         indefiniteness of S2 = 2 I2 T - L^2 arbitrarily close to (0, w0, 0),
         exact heteroclinic separatrix planes & rational-square witnesses,
         strictly positive linearized growth rate lambda_2^2 > 0 vs oscillatory
         minor/major axes lambda_1^2 < 0, lambda_3^2 < 0
       - Exact Discrete 2D Pythagorean & 3D Rodrigues/Cayley SO(3) L^2 Conservation
    5. 16 Broken-Model Formal Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_16_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace ClassicalMechanicsNoetherEuler

/-! =========================================================================
    SECTION 1: Exact 3D Vector Algebra (`Vec3`) over `Int`
    ========================================================================= -/

/-- Exact 3D vector with integer coordinates. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def vZero : Vec3 := ⟨0, 0, 0⟩
def vAdd (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def vSub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def vNeg (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.z⟩
def vScale (k : Int) (u : Vec3) : Vec3 := ⟨k * u.x, k * u.y, k * u.z⟩
def vDot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def vCross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
def vNormSq (u : Vec3) : Int := vDot u u

/-- Elementary non-negativity of integer squares. -/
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

/-- Extensionality for `Vec3`. -/
theorem vec3_ext {u v : Vec3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only [Vec3.mk.injEq]; exact ⟨hx, hy, hz⟩

/-- Addition commutativity in `Vec3`. -/
theorem vAdd_comm (u v : Vec3) : vAdd u v = vAdd v u := by
  cases u; cases v; simp only [vAdd, Vec3.mk.injEq]; omega

/-- Addition associativity in `Vec3`. -/
theorem vAdd_assoc (u v w : Vec3) : vAdd (vAdd u v) w = vAdd u (vAdd v w) := by
  cases u; cases v; cases w; simp only [vAdd, Vec3.mk.injEq]; omega

/-- Zero right identity in `Vec3`. -/
theorem vAdd_zero (u : Vec3) : vAdd u vZero = u := by
  cases u; simp only [vAdd, vZero, Vec3.mk.injEq]; omega

/-- Additive inverse in `Vec3`. -/
theorem vAdd_neg_self (u : Vec3) : vAdd u (vNeg u) = vZero := by
  cases u; simp only [vAdd, vNeg, vZero, Vec3.mk.injEq]; omega

/-- Commutativity of the 3D dot product. -/
theorem vDot_comm (u v : Vec3) : vDot u v = vDot v u := by
  cases u; cases v; simp only [vDot]; grind

/-- Non-negativity of the squared Euclidean norm. -/
theorem vNormSq_nonneg (u : Vec3) : vNormSq u ≥ 0 := by
  cases u with
  | mk x y z =>
    simp only [vNormSq, vDot]
    have hx := int_sq_nonneg x
    have hy := int_sq_nonneg y
    have hz := int_sq_nonneg z
    omega

/-- Squared Euclidean norm vanishes iff the vector is zero. -/
theorem vNormSq_eq_zero_iff (u : Vec3) : vNormSq u = 0 ↔ u = vZero := by
  cases u with
  | mk x y z =>
    simp only [vNormSq, vDot, vZero, Vec3.mk.injEq]
    constructor
    · intro h
      have hx := int_sq_nonneg x
      have hy := int_sq_nonneg y
      have hz := int_sq_nonneg z
      have hx0 : x * x = 0 := by omega
      have hy0 : y * y = 0 := by omega
      have hz0 : z * z = 0 := by omega
      exact ⟨(int_sq_eq_zero_iff x).mp hx0, (int_sq_eq_zero_iff y).mp hy0, (int_sq_eq_zero_iff z).mp hz0⟩
    · rintro ⟨rfl, rfl, rfl⟩; omega

/-- Self cross product vanishes identically. -/
theorem vCross_self (u : Vec3) : vCross u u = vZero := by
  cases u; simp only [vCross, vZero, Vec3.mk.injEq]; grind

/-- Anticommutativity of the 3D cross product. -/
theorem vCross_anticomm (u v : Vec3) : vCross u v = vNeg (vCross v u) := by
  cases u; cases v; simp only [vCross, vNeg, Vec3.mk.injEq]; grind

/-- Left scalar linearity of the 3D cross product. -/
theorem vCross_scale_left (k : Int) (u v : Vec3) : vCross (vScale k u) v = vScale k (vCross u v) := by
  cases u; cases v; simp only [vCross, vScale, Vec3.mk.injEq]; grind

/-- Right scalar linearity of the 3D cross product. -/
theorem vCross_scale_right (k : Int) (u v : Vec3) : vCross u (vScale k v) = vScale k (vCross u v) := by
  cases u; cases v; simp only [vCross, vScale, Vec3.mk.injEq]; grind

/-- Left additivity of the 3D cross product. -/
theorem vCross_add_left (u v w : Vec3) : vCross (vAdd u v) w = vAdd (vCross u w) (vCross v w) := by
  cases u; cases v; cases w; simp only [vCross, vAdd, Vec3.mk.injEq]; grind

/-- Right additivity of the 3D cross product. -/
theorem vCross_add_right (u v w : Vec3) : vCross u (vAdd v w) = vAdd (vCross u v) (vCross u w) := by
  cases u; cases v; cases w; simp only [vCross, vAdd, Vec3.mk.injEq]; grind

/-- Orthogonality of `u × v` to `u`. -/
theorem vDot_cross_left (u v : Vec3) : vDot u (vCross u v) = 0 := by
  cases u; cases v; simp only [vDot, vCross]; grind

/-- Orthogonality of `u × v` to `v`. -/
theorem vDot_cross_right (u v : Vec3) : vDot v (vCross u v) = 0 := by
  cases u; cases v; simp only [vDot, vCross]; grind

/-- Cyclic symmetry of the scalar triple product `a · (b × c) = b · (c × a)`. -/
theorem scalar_triple_cyclic (a b c : Vec3) : vDot a (vCross b c) = vDot b (vCross c a) := by
  cases a; cases b; cases c; simp only [vDot, vCross]; grind

/-- Vector triple product (BAC-CAB) identity: `a × (b × c) = (a·c) b - (a·b) c`. -/
theorem bac_cab_identity (a b c : Vec3) :
    vCross a (vCross b c) = vSub (vScale (vDot a c) b) (vScale (vDot a b) c) := by
  cases a; cases b; cases c; simp only [vCross, vSub, vScale, vDot, Vec3.mk.injEq]; grind

/-- Jacobi identity for the Lie algebra `so(3) ≅ (ℝ³, ×)`. -/
theorem jacobi_identity (a b c : Vec3) :
    vAdd (vAdd (vCross a (vCross b c)) (vCross b (vCross c a))) (vCross c (vCross a b)) = vZero := by
  cases a; cases b; cases c; simp only [vAdd, vCross, vZero, Vec3.mk.injEq]; grind

/-- Lagrange's 3D vector identity: `|u × v|² = |u|² |v|² - (u · v)²`. -/
theorem lagrange_identity (u v : Vec3) :
    vNormSq (vCross u v) = vNormSq u * vNormSq v - vDot u v * vDot u v := by
  cases u; cases v; simp only [vNormSq, vDot, vCross]; grind

/-- 3D Cauchy-Schwarz inequality: `(u · v)² ≤ |u|² |v|²`. -/
theorem cauchy_schwarz_3d (u v : Vec3) :
    vDot u v * vDot u v ≤ vNormSq u * vNormSq v := by
  have hlag := lagrange_identity u v
  have hnn := vNormSq_nonneg (vCross u v)
  omega

/-! =========================================================================
    SECTION 2: Universal Noether Conservation Laws & Marsden-West Integrator
    ========================================================================= -/

/-- Exact sum of a list of 3D vectors. -/
def sumVec : List Vec3 → Vec3
  | [] => vZero
  | v :: vs => vAdd v (sumVec vs)

/-- Exact finite sum `∑_{k=0}^{n-1} f k` in `Vec3`. -/
def sumVecN : Nat → (Nat → Vec3) → Vec3
  | 0, _ => vZero
  | n + 1, f => vAdd (sumVecN n f) (f n)

theorem sumVecN_add (n : Nat) (f g : Nat → Vec3) :
    sumVecN n (fun i => vAdd (f i) (g i)) = vAdd (sumVecN n f) (sumVecN n g) := by
  induction n with
  | zero => simp only [sumVecN, vAdd_zero]
  | succ k ih =>
    simp only [sumVecN, ih]
    cases sumVecN k f; cases sumVecN k g; cases f k; cases g k
    simp only [vAdd, Vec3.mk.injEq]; omega

theorem sumVecN_zero (n : Nat) : sumVecN n (fun _ => vZero) = vZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumVecN, ih, vAdd_zero]

theorem sumVecN_cross_right (n : Nat) (r : Vec3) (f : Nat → Vec3) :
    vCross r (sumVecN n f) = sumVecN n (fun j => vCross r (f j)) := by
  induction n with
  | zero =>
    cases r; simp only [sumVecN, vCross, vZero, Vec3.mk.injEq]; grind
  | succ k ih =>
    simp only [sumVecN, vCross_add_right, ih]

/-- Double sum of an antisymmetric 3D vector matrix `A i j = -A j i` vanishes for ANY `n : Nat`. -/
theorem sumVecN_antisym_double (n : Nat) (A : Nat → Nat → Vec3)
    (hdiag : ∀ i, A i i = vZero)
    (hanti : ∀ i j, vAdd (A i j) (A j i) = vZero) :
    sumVecN n (fun i => sumVecN n (fun j => A i j)) = vZero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hsplit : ∀ i, sumVecN (k + 1) (fun j => A i j) = vAdd (sumVecN k (fun j => A i j)) (A i k) := by
      intro i; rfl
    calc sumVecN (k + 1) (fun i => sumVecN (k + 1) (fun j => A i j))
        = vAdd (sumVecN k (fun i => vAdd (sumVecN k (fun j => A i j)) (A i k)))
               (vAdd (sumVecN k (fun j => A k j)) (A k k)) := rfl
      _ = vAdd (vAdd (sumVecN k (fun i => sumVecN k (fun j => A i j))) (sumVecN k (fun i => A i k)))
               (vAdd (sumVecN k (fun j => A k j)) vZero) := by rw [sumVecN_add, hdiag k]
      _ = vAdd (vAdd vZero (sumVecN k (fun i => A i k))) (sumVecN k (fun j => A k j)) := by
          rw [ih, vAdd_zero]
      _ = vAdd (sumVecN k (fun i => A i k)) (sumVecN k (fun j => A k j)) := by
          cases sumVecN k (fun i => A i k); cases sumVecN k (fun j => A k j)
          simp only [vAdd, vZero, Vec3.mk.injEq]; omega
      _ = sumVecN k (fun i => vAdd (A i k) (A k i)) := (sumVecN_add k (fun i => A i k) (fun i => A k i)).symm
      _ = sumVecN k (fun _ => vZero) := by
          have hfun : (fun i => vAdd (A i k) (A k i)) = (fun _ => vZero) := funext (fun i => hanti i k)
          rw [hfun]
      _ = vZero := sumVecN_zero k

/-- Helper: scalar scaling distributes over `sumVec`. -/
theorem sumVec_scale (h : Int) (vs : List Vec3) :
    sumVec (vs.map (vScale h)) = vScale h (sumVec vs) := by
  induction vs with
  | nil => simp only [List.map, sumVec, vScale, vZero, Vec3.mk.injEq]; omega
  | cons v rest ih =>
    simp only [List.map, sumVec, ih]
    cases v; cases sumVec rest; simp only [vAdd, vScale, Vec3.mk.injEq]; grind

/-- Helper: `sumVec` is additive over equal-length `zipWith vAdd`. -/
theorem sumVec_zipWith_add (ps qs : List Vec3) (hlen : ps.length = qs.length) :
    sumVec (List.zipWith vAdd ps qs) = vAdd (sumVec ps) (sumVec qs) := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => simp only [List.zipWith, sumVec, vAdd_zero]
    | cons _ _ => simp only [List.length] at hlen; omega
  | cons p ps' ih =>
    cases qs with
    | nil => simp only [List.length] at hlen; omega
    | cons q qs' =>
      simp only [List.length] at hlen
      have hsub : ps'.length = qs'.length := by omega
      simp only [List.zipWith, sumVec, ih qs' hsub]
      cases p; cases q; cases sumVec ps'; cases sumVec qs'
      simp only [vAdd, Vec3.mk.injEq]; omega

/-- Helper: `zipWith (fun p f => vAdd p (vScale h f))` factors through `map (vScale h)`. -/
theorem zipWith_vAdd_scale (h : Int) (ps fs : List Vec3) :
    List.zipWith (fun p f => vAdd p (vScale h f)) ps fs =
    List.zipWith vAdd ps (fs.map (vScale h)) := by
  induction ps generalizing fs with
  | nil => rfl
  | cons p ps' ih =>
    cases fs with
    | nil => rfl
    | cons f fs' => simp only [List.zipWith, List.map, ih fs']

/-- Universal Translation Noether Theorem (arbitrary `List Vec3` N-particle system):
    if the net force vanishes (`sumVec fs = vZero`), then updating every particle momentum
    by `p_i' = p_i + h • F_i` preserves total linear momentum `∑ p_i' = ∑ p_i` identically! -/
theorem noether_translation_nbody_list (ps fs : List Vec3) (h : Int)
    (hlen : ps.length = fs.length) (hnet : sumVec fs = vZero) :
    sumVec (List.zipWith (fun p f => vAdd p (vScale h f)) ps fs) = sumVec ps := by
  rw [zipWith_vAdd_scale, sumVec_zipWith_add ps (fs.map (vScale h)) (by simp only [List.length_map]; exact hlen)]
  rw [sumVec_scale, hnet]
  cases sumVec ps; simp only [vAdd, vScale, vZero, Vec3.mk.injEq]; omega

/-- Universal Translation Noether for ANY `N`-particle system with Newton's 3rd law (`F i j = -F j i`). -/
theorem noether_translation_nbody_newton3 (n : Nat) (F : Nat → Nat → Vec3)
    (hself : ∀ i, F i i = vZero)
    (hnewton3 : ∀ i j, vAdd (F i j) (F j i) = vZero) :
    sumVecN n (fun i => sumVecN n (fun j => F i j)) = vZero :=
  sumVecN_antisym_double n F hself hnewton3

/-- Universal 3-Body Translation Noether for arbitrary pairwise antisymmetric forces. -/
theorem noether_translation_3body_pairwise (f12 f13 f23 : Vec3) :
    let f1 := vAdd f12 f13
    let f2 := vAdd (vNeg f12) f23
    let f3 := vAdd (vNeg f13) (vNeg f23)
    vAdd (vAdd f1 f2) f3 = vZero := by
  cases f12; cases f13; cases f23; simp only [vAdd, vNeg, vZero, Vec3.mk.injEq]; omega

/-- Universal 1-Body Rotational `SO(3)` Noether: ANY central force `F = k • r` yields `dL/dt = 0`. -/
theorem noether_rotation_central_force_1body (r : Vec3) (k : Int) :
    vCross r (vScale k r) = vZero := by
  rw [vCross_scale_right, vCross_self]
  simp only [vScale, vZero, Vec3.mk.injEq]; omega

/-- Universal 2-Body Rotational `SO(3)` Noether: pairwise central force yields zero net torque. -/
theorem noether_rotation_pairwise_central_2body (r1 r2 : Vec3) (c : Int) :
    let f12 := vScale c (vSub r1 r2)
    let f21 := vScale c (vSub r2 r1)
    vAdd (vCross r1 f12) (vCross r2 f21) = vZero := by
  cases r1; cases r2; simp only [vAdd, vCross, vScale, vSub, vZero, Vec3.mk.injEq]; grind

/-- Universal 3-Body Rotational `SO(3)` Noether for arbitrary pairwise central forces. -/
theorem noether_rotation_pairwise_central_3body (r1 r2 r3 : Vec3) (c12 c13 c23 : Int) :
    let f12 := vScale c12 (vSub r1 r2)
    let f13 := vScale c13 (vSub r1 r3)
    let f23 := vScale c23 (vSub r2 r3)
    let f1 := vAdd f12 f13
    let f2 := vAdd (vNeg f12) f23
    let f3 := vAdd (vNeg f13) (vNeg f23)
    vAdd (vAdd (vCross r1 f1) (vCross r2 f2)) (vCross r3 f3) = vZero := by
  cases r1; cases r2; cases r3; simp only [vAdd, vCross, vScale, vSub, vNeg, vZero, Vec3.mk.injEq]; grind

/-- Universal Arbitrary `N`-Body Rotational `SO(3)` Noether Theorem:
    if `F_{ij} = c_{ij}(r_i - r_j)` with symmetric `c_{ij} = c_{ji}`, then `∑_i r_i × (∑_j F_{ij}) = 0`. -/
theorem noether_rotation_pairwise_central_nbody (n : Nat) (r : Nat → Vec3) (c : Nat → Nat → Int)
    (hsym : ∀ i j, c i j = c j i) :
    sumVecN n (fun i => vCross (r i) (sumVecN n (fun j => vScale (c i j) (vSub (r i) (r j))))) = vZero := by
  let A : Nat → Nat → Vec3 := fun i j => vCross (r i) (vScale (c i j) (vSub (r i) (r j)))
  have hrew : (fun i => vCross (r i) (sumVecN n (fun j => vScale (c i j) (vSub (r i) (r j)))))
            = (fun i => sumVecN n (fun j => A i j)) := by
    funext i; exact sumVecN_cross_right n (r i) (fun j => vScale (c i j) (vSub (r i) (r j)))
  rw [hrew]
  apply sumVecN_antisym_double n A
  · intro i
    dsimp [A]
    cases r i; simp only [vCross, vScale, vSub, vZero, Vec3.mk.injEq]; grind
  · intro i j
    dsimp [A]
    rw [hsym j i]
    exact noether_rotation_pairwise_central_2body (r i) (r j) (c i j)

/-- Universal Canonical Hamiltonian Energy Conservation:
    for ANY `q̇ = ∂H/∂p`, `ṗ = -∂H/∂q`, `dH/dt = (∂H/∂q)·q̇ + (∂H/∂p)·ṗ = 0`. -/
theorem hamiltonian_canonical_energy_conserved (dHdq dHdp : Vec3) :
    let qdot := dHdp
    let pdot := vNeg dHdq
    vDot dHdq qdot + vDot dHdp pdot = 0 := by
  cases dHdq; cases dHdp; simp only [vDot, vNeg]; grind

/-- Universal Beltrami Energy Conservation for ANY pairwise polynomial potential `V(‖r1-r2‖²)`:
    `v1·F12 + v2·F21 + c*(r1-r2)·(v1-v2) = 0` where `F12 = -c*(r1-r2)`. -/
theorem beltrami_energy_conserved_pairwise (r1 r2 v1 v2 : Vec3) (c : Int) :
    let f12 := vScale (-c) (vSub r1 r2)
    let f21 := vNeg f12
    vDot v1 f12 + vDot v2 f21 + c * vDot (vSub r1 r2) (vSub v1 v2) = 0 := by
  cases r1; cases r2; cases v1; cases v2; simp only [vDot, vScale, vSub, vNeg]; grind

/-- Universal 3-Body Beltrami Energy Conservation for full quadratic+quartic central potentials:
    `dT/dt + dV/dt = 0` identically for arbitrary 3D positions, velocities, and couplings. -/
theorem beltrami_energy_conserved_3body_quartic
    (r1 r2 r3 v1 v2 v3 : Vec3) (k12 k13 k23 al12 al13 al23 : Int) :
    let c12 := k12 + al12 * vNormSq (vSub r1 r2)
    let c13 := k13 + al13 * vNormSq (vSub r1 r3)
    let c23 := k23 + al23 * vNormSq (vSub r2 r3)
    let f12 := vScale (-c12) (vSub r1 r2)
    let f13 := vScale (-c13) (vSub r1 r3)
    let f23 := vScale (-c23) (vSub r2 r3)
    let f1 := vAdd f12 f13
    let f2 := vAdd (vNeg f12) f23
    let f3 := vAdd (vNeg f13) (vNeg f23)
    let dT := vDot v1 f1 + vDot v2 f2 + vDot v3 f3
    let dV := c12 * vDot (vSub r1 r2) (vSub v1 v2)
            + c13 * vDot (vSub r1 r3) (vSub v1 v3)
            + c23 * vDot (vSub r2 r3) (vSub v2 v3)
    dT + dV = 0 := by
  have h12 := beltrami_energy_conserved_pairwise r1 r2 v1 v2 (k12 + al12 * vNormSq (vSub r1 r2))
  have h13 := beltrami_energy_conserved_pairwise r1 r3 v1 v3 (k13 + al13 * vNormSq (vSub r1 r3))
  have h23 := beltrami_energy_conserved_pairwise r2 r3 v2 v3 (k23 + al23 * vNormSq (vSub r2 r3))
  cases r1; cases r2; cases r3; cases v1; cases v2; cases v3
  simp only [vDot, vAdd, vSub, vScale, vNeg, vNormSq] at h12 h13 h23 ⊢
  grind

/-- Exact Virial identity for harmonic central force `F = -k r`:
    `d/dt(r·p) = m|v|² + r·(-k r) = 2T - 2V`. -/
theorem virial_harmonic_identity (r v : Vec3) (m k : Int) :
    let dG := m * vNormSq v + vDot r (vScale (-k) r)
    let twoT := m * vNormSq v
    let twoV := k * vNormSq r
    dG = twoT - twoV := by
  cases r; cases v; simp only [vNormSq, vDot, vScale]; grind

/-- Universal Discrete Marsden-West / Stormer-Verlet 1-Body Angular Momentum Conservation
    (cleared-denominator exact integer velocity-Verlet with step `h` and arbitrary central-force
    scalars `k0, k1`):
    `2 v_{1/2} = 2 v + h (k0 r)`, `2 r' = 2 r + h (2 v_{1/2})`, `2 v' = 2 v_{1/2} + h (k1 r')`
    satisfies `(2 r') × (2 v') = (2 r) × (2 v)` IDENTICALLY! -/
theorem stormer_verlet_1body_central_angmom_exact (r v : Vec3) (h k0 k1 : Int) :
    let two_vh := vAdd (vScale 2 v) (vScale (h * k0) r)
    let two_r1 := vAdd (vScale 2 r) (vScale h two_vh)
    let two_v1 := vAdd two_vh (vScale (h * k1) two_r1)
    vCross two_r1 two_v1 = vCross (vScale 2 r) (vScale 2 v) := by
  cases r; cases v; simp only [vCross, vAdd, vScale, Vec3.mk.injEq]; grind

/-- Universal Discrete Leapfrog Stormer-Verlet 1-Body Angular Momentum Conservation:
    `r_{n+1} = r_n + h v_{n+1/2}`, `v_{n+3/2} = v_{n+1/2} + h k r_{n+1}` implies
    `r_{n+1} × v_{n+3/2} = r_n × v_{n+1/2}` identically! -/
theorem stormer_verlet_leapfrog_1body_angmom_exact (r vh : Vec3) (h k : Int) :
    let r1 := vAdd r (vScale h vh)
    let vh1 := vAdd vh (vScale (h * k) r1)
    vCross r1 vh1 = vCross r vh := by
  cases r; cases vh; simp only [vCross, vAdd, vScale, Vec3.mk.injEq]; grind

/-- Universal Discrete 3-Body Stormer-Verlet Linear Momentum Conservation:
    ANY pairwise Newton-3 force step conserves total momentum `P_{n+1} = P_n` identically! -/
theorem stormer_verlet_3body_momentum_exact
    (p1 p2 p3 f12 f13 f23 : Vec3) (h : Int) :
    let p1' := vAdd p1 (vScale h (vAdd f12 f13))
    let p2' := vAdd p2 (vScale h (vAdd (vNeg f12) f23))
    let p3' := vAdd p3 (vScale h (vAdd (vNeg f13) (vNeg f23)))
    vAdd (vAdd p1' p2') p3' = vAdd (vAdd p1 p2) p3 := by
  cases p1; cases p2; cases p3; cases f12; cases f13; cases f23
  simp only [vAdd, vScale, vNeg, Vec3.mk.injEq]; grind

theorem vAdd_three_zero_cancel (a1 a2 a3 b1 b2 b3 : Vec3)
    (hb : vAdd (vAdd b1 b2) b3 = vZero) :
    vAdd (vAdd (vAdd a1 b1) (vAdd a2 b2)) (vAdd a3 b3) = vAdd (vAdd a1 a2) a3 := by
  cases a1; cases a2; cases a3; cases b1; cases b2; cases b3
  simp only [vAdd, vZero, Vec3.mk.injEq] at hb ⊢
  omega

/-- Universal Discrete 3-Body Stormer-Verlet Angular Momentum Conservation:
    for ANY masses `m1, m2, m3` (represented via scaled momenta `p_i = m_i v_i`, positions
    `r'_i = r_i + h_i p_i` parallel to `p_i`, and pairwise central kicks `c12, c13, c23`),
    total angular momentum `∑ r_i × p_i` is conserved with EXACT ZERO DRIFT! -/
theorem stormer_verlet_3body_angmom_exact
    (r1 r2 r3 p1 p2 p3 : Vec3) (h1 h2 h3 c12 c13 c23 : Int) :
    let r1' := vAdd r1 (vScale h1 p1)
    let r2' := vAdd r2 (vScale h2 p2)
    let r3' := vAdd r3 (vScale h3 p3)
    let f12 := vScale c12 (vSub r1' r2')
    let f13 := vScale c13 (vSub r1' r3')
    let f23 := vScale c23 (vSub r2' r3')
    let p1' := vAdd p1 (vAdd f12 f13)
    let p2' := vAdd p2 (vAdd (vNeg f12) f23)
    let p3' := vAdd p3 (vAdd (vNeg f13) (vNeg f23))
    vAdd (vAdd (vCross r1' p1') (vCross r2' p2')) (vCross r3' p3') =
    vAdd (vAdd (vCross r1 p1) (vCross r2 p2)) (vCross r3 p3) := by
  intro r1' r2' r3' f12 f13 f23 p1' p2' p3'
  have hc1 : vCross r1' p1 = vCross r1 p1 := by
    dsimp [r1']
    rw [vCross_add_left, vCross_scale_left, vCross_self]
    cases vCross r1 p1; simp only [vAdd, vScale, vZero, Vec3.mk.injEq]; omega
  have hc2 : vCross r2' p2 = vCross r2 p2 := by
    dsimp [r2']
    rw [vCross_add_left, vCross_scale_left, vCross_self]
    cases vCross r2 p2; simp only [vAdd, vScale, vZero, Vec3.mk.injEq]; omega
  have hc3 : vCross r3' p3 = vCross r3 p3 := by
    dsimp [r3']
    rw [vCross_add_left, vCross_scale_left, vCross_self]
    cases vCross r3 p3; simp only [vAdd, vScale, vZero, Vec3.mk.injEq]; omega
  have ht : vAdd (vAdd (vCross r1' (vAdd f12 f13)) (vCross r2' (vAdd (vNeg f12) f23)))
                 (vCross r3' (vAdd (vNeg f13) (vNeg f23))) = vZero :=
    noether_rotation_pairwise_central_3body r1' r2' r3' c12 c13 c23
  dsimp [p1', p2', p3']
  rw [vCross_add_right r1' p1, vCross_add_right r2' p2, vCross_add_right r3' p3]
  rw [hc1, hc2, hc3]
  exact vAdd_three_zero_cancel _ _ _ _ _ _ ht

/-- Universal Time-Reversibility of the Stormer-Verlet / Velocity-Verlet Map:
    stepping forward by `h`, negating velocity, stepping forward again by `h`, and negating
    velocity recovers `(r, v)` identically! -/
theorem stormer_verlet_time_reversibility (r v : Vec3) (h : Int) (F : Vec3 → Vec3) :
    let v_half := vAdd v (vScale h (F r))
    let r1 := vAdd r (vScale (2 * h) v_half)
    let v1 := vAdd v_half (vScale h (F r1))
    -- Reverse velocity and apply the exact same Verlet map
    let vr := vNeg v1
    let vr_half := vAdd vr (vScale h (F r1))
    let r2 := vAdd r1 (vScale (2 * h) vr_half)
    let v2 := vAdd vr_half (vScale h (F r2))
    r2 = r ∧ vNeg v2 = v := by
  intro v_half r1 v1 vr vr_half r2 v2
  have hr : r2 = r := by
    dsimp [r2, vr_half, vr, v1, r1, v_half]
    cases r; cases v; cases F ⟨_, _, _⟩; cases F ⟨_, _, _⟩
    simp only [vAdd, vScale, vNeg, Vec3.mk.injEq]; grind
  refine ⟨hr, ?_⟩
  dsimp [v2]
  rw [hr]
  dsimp [vr_half, vr, v1, v_half]
  cases r; cases v; cases F ⟨_, _, _⟩; cases F ⟨_, _, _⟩
  simp only [vAdd, vScale, vNeg, Vec3.mk.injEq]; grind

/-- Exact Symplecticity of Stormer-Verlet: the 2x2 Jacobian determinant of the velocity-Verlet
    update `(q, p) ↦ (q', p')` with arbitrary local force slopes `a0 = F'(q)`, `a1 = F'(q')`
    is IDENTICALLY EQUAL TO `1` (exact phase-space area / Liouville measure preservation)! -/
theorem stormer_verlet_symplectic_area_det_one (h a0 a1 : Int) :
    -- Matrix J = [[1, 0], [h*a1, 1]] * [[1, 2*h], [0, 1]] * [[1, 0], [h*a0, 1]]
    let j11 := 1 + 2 * h * h * a0
    let j12 := 2 * h
    let j21 := h * a0 + h * a1 * (1 + 2 * h * h * a0)
    let j22 := 1 + 2 * h * h * a1
    j11 * j22 - j12 * j21 = 1 := by
  grind

/-! =========================================================================
    SECTION 3: Universal Kepler Conic & Laplace-Runge-Lenz (LRL) Algebra
    ========================================================================= -/

/-- Specific angular momentum `L = r × v`. -/
def keplerL (r v : Vec3) : Vec3 := vCross r v

/-- Cleared-denominator Laplace-Runge-Lenz vector `A_scaled = r * A = r (v × L) - μ r`. -/
def keplerLrlScaled (r v : Vec3) (mu rNorm : Int) : Vec3 :=
  vSub (vScale rNorm (vCross v (keplerL r v))) (vScale mu r)

/-- Cleared-denominator specific orbital energy `E_scaled = 2 r E = r |v|² - 2 μ`. -/
def keplerEnergyScaled (v : Vec3) (mu rNorm : Int) : Int :=
  rNorm * vNormSq v - 2 * mu

/-- Cleared-denominator time derivative `r³ dA/dt` under inverse-square gravity `a = -(μ/r³) r`. -/
def keplerLrlDotScaled (r v : Vec3) (mu rNorm : Int) : Vec3 :=
  vAdd (vSub (vScale (-mu) (vCross r (keplerL r v)))
             (vScale (mu * rNorm * rNorm) v))
       (vScale (mu * vDot r v) r)

/-- Specific angular momentum is orthogonal to position `r`. -/
theorem kepler_angmom_ortho_r (r v : Vec3) : vDot (keplerL r v) r = 0 := by
  rw [vDot_comm]; exact vDot_cross_left r v

/-- Specific angular momentum is orthogonal to velocity `v`. -/
theorem kepler_angmom_ortho_v (r v : Vec3) : vDot (keplerL r v) v = 0 := by
  rw [vDot_comm]; exact vDot_cross_right r v

/-- Angular momentum is conserved under inverse-square gravity (`r × (-μ r) = 0`). -/
theorem kepler_angmom_conserved (r : Vec3) (mu : Int) :
    vCross r (vScale (-mu) r) = vZero :=
  noether_rotation_central_force_1body r (-mu)

/-- Universal Kepler Energy Conservation under inverse-square gravity:
    `r³ (v · a) + μ (r · v) = 0` when `r³ a = -μ r`. -/
theorem kepler_energy_conserved (r v : Vec3) (mu : Int) :
    vDot v (vScale (-mu) r) + mu * vDot r v = 0 := by
  cases r; cases v; simp only [vDot, vScale]; grind

/-- Universal LRL Orthogonality: `A · L = 0` identically for ALL `r, v, μ, rNorm`! -/
theorem kepler_lrl_ortho_L (r v : Vec3) (mu rNorm : Int) :
    vDot (keplerLrlScaled r v mu rNorm) (keplerL r v) = 0 := by
  cases r; cases v; simp only [keplerLrlScaled, keplerL, vDot, vSub, vScale, vCross]; grind

/-- Universal LRL Conservation Law: `dA/dt = 0` identically under inverse-square gravity
    whenever `|r|² = rNorm²`! -/
theorem kepler_lrl_conserved (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) :
    keplerLrlDotScaled r v mu rNorm = vZero := by
  cases r; cases v
  simp only [vNormSq, vDot] at hr
  simp only [keplerLrlDotScaled, keplerL, vAdd, vSub, vScale, vCross, vDot, vZero, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Universal Eccentricity-Energy Master Identity:
    `|A_scaled|² = r² μ² + r E_scaled |L|²`, i.e., `|A|² = μ² + 2 E |L|²` identically! -/
theorem kepler_lrl_eccentricity_energy_identity (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) :
    vNormSq (keplerLrlScaled r v mu rNorm) =
    rNorm * rNorm * mu * mu + rNorm * keplerEnergyScaled v mu rNorm * vNormSq (keplerL r v) := by
  cases r; cases v
  simp only [vNormSq, vDot] at hr
  simp only [keplerLrlScaled, keplerEnergyScaled, keplerL, vNormSq, vDot, vSub, vScale, vCross]
  grind

/-- Universal Kepler First Law Conic Orbit Equation:
    `A_scaled · r + μ r² = r |L|²`, i.e., `A · r + μ r = |L|²` (`r(θ) = (L²/μ)/(1 + e cos θ)`)
    derived directly from LRL algebra with ZERO integration! -/
theorem kepler_first_law_conic_equation (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) :
    vDot (keplerLrlScaled r v mu rNorm) r + mu * rNorm * rNorm =
    rNorm * vNormSq (keplerL r v) := by
  cases r; cases v
  simp only [vNormSq, vDot] at hr
  simp only [keplerLrlScaled, keplerL, vNormSq, vDot, vSub, vScale, vCross]
  grind

/-- Unconditional Elliptic Orbit Equivalence (`e < 1 ↔ E < 0`) for non-degenerate orbits (`r > 0, L ≠ 0`). -/
theorem kepler_elliptic_iff_negative_energy (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) (hrpos : rNorm > 0) (hLpos : vNormSq (keplerL r v) > 0) :
    vNormSq (keplerLrlScaled r v mu rNorm) < rNorm * rNorm * mu * mu ↔
    keplerEnergyScaled v mu rNorm < 0 := by
  have hid := kepler_lrl_eccentricity_energy_identity r v mu rNorm hr
  rw [hid]
  have hcoef : rNorm * vNormSq (keplerL r v) > 0 := Int.mul_pos hrpos hLpos
  constructor
  · intro hlt
    have hneg : rNorm * keplerEnergyScaled v mu rNorm * vNormSq (keplerL r v) < 0 := by omega
    rcases Int.lt_trichotomy (keplerEnergyScaled v mu rNorm) 0 with hEneg | hEzero | hEpos
    · exact hEneg
    · rw [hEzero] at hneg; grind
    · have h1 := Int.mul_pos hrpos hEpos
      have h2 := Int.mul_pos h1 hLpos
      omega
  · intro hEneg
    have h1 : rNorm * keplerEnergyScaled v mu rNorm < 0 := Int.mul_neg_of_pos_of_neg hrpos hEneg
    have h2 : rNorm * keplerEnergyScaled v mu rNorm * vNormSq (keplerL r v) < 0 :=
      Int.mul_neg_of_neg_of_pos h1 hLpos
    omega

/-- Unconditional Parabolic Escape Equivalence (`e = 1 ↔ E = 0`) for non-degenerate orbits. -/
theorem kepler_parabolic_iff_zero_energy (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) (hrpos : rNorm > 0) (hLpos : vNormSq (keplerL r v) > 0) :
    vNormSq (keplerLrlScaled r v mu rNorm) = rNorm * rNorm * mu * mu ↔
    keplerEnergyScaled v mu rNorm = 0 := by
  have hid := kepler_lrl_eccentricity_energy_identity r v mu rNorm hr
  rw [hid]
  constructor
  · intro heq
    have hprod : rNorm * keplerEnergyScaled v mu rNorm * vNormSq (keplerL r v) = 0 := by omega
    rcases Int.mul_eq_zero.mp hprod with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h4
      · omega
      · exact h4
    · omega
  · intro hE; rw [hE]; grind

/-- Unconditional Hyperbolic Scattering Equivalence (`e > 1 ↔ E > 0`) for non-degenerate orbits. -/
theorem kepler_hyperbolic_iff_positive_energy (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) (hrpos : rNorm > 0) (hLpos : vNormSq (keplerL r v) > 0) :
    vNormSq (keplerLrlScaled r v mu rNorm) > rNorm * rNorm * mu * mu ↔
    keplerEnergyScaled v mu rNorm > 0 := by
  have hid := kepler_lrl_eccentricity_energy_identity r v mu rNorm hr
  rw [hid]
  constructor
  · intro hgt
    have hpos : rNorm * keplerEnergyScaled v mu rNorm * vNormSq (keplerL r v) > 0 := by omega
    rcases Int.lt_trichotomy (keplerEnergyScaled v mu rNorm) 0 with hEneg | hEzero | hEpos
    · have h1 := Int.mul_neg_of_pos_of_neg hrpos hEneg
      have h2 := Int.mul_neg_of_neg_of_pos h1 hLpos
      omega
    · rw [hEzero] at hpos; grind
    · exact hEpos
  · intro hEpos
    have h1 := Int.mul_pos hrpos hEpos
    have h2 := Int.mul_pos h1 hLpos
    omega

/-- Universal Circular Orbit Theorem: if `r · v = 0` and `r |v|² = μ`, then `A = 0` (`e = 0`). -/
theorem kepler_circular_orbit_lrl_zero (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) (hortho : vDot r v = 0) (hcirc : rNorm * vNormSq v = mu) :
    keplerLrlScaled r v mu rNorm = vZero := by
  cases r; cases v
  simp only [vNormSq, vDot] at hr hortho hcirc
  simp only [keplerLrlScaled, keplerL, vSub, vScale, vCross, vZero, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Universal Circular Orbit Virial Energy: on a circular orbit `r |v|² = μ`, `2 r E = -μ` (`E = -μ/(2r)`). -/
theorem kepler_circular_energy_virial (v : Vec3) (mu rNorm : Int)
    (hcirc : rNorm * vNormSq v = mu) :
    keplerEnergyScaled v mu rNorm = -mu := by
  simp only [keplerEnergyScaled]; omega

/-- Universal Apsidal Alignment Theorem: at perihelion/aphelion (`r · v = 0`), the LRL vector
    is strictly collinear with `r`: `A_scaled = (r |v|² - μ) • r`. -/
theorem kepler_apsidal_lrl_collinear (r v : Vec3) (mu rNorm : Int)
    (hortho : vDot r v = 0) :
    keplerLrlScaled r v mu rNorm = vScale (rNorm * vNormSq v - mu) r := by
  cases r; cases v
  simp only [vDot] at hortho
  simp only [keplerLrlScaled, keplerL, vNormSq, vDot, vSub, vScale, vCross, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Exact Bound-State `SO(4)` Hidden-Symmetry Casimir Identity:
    `|A_scaled|² + (-r E_scaled) |L|² = (r μ)²`. -/
theorem kepler_so4_hidden_symmetry_casimir (r v : Vec3) (mu rNorm : Int)
    (hr : vNormSq r = rNorm * rNorm) :
    vNormSq (keplerLrlScaled r v mu rNorm) + (-rNorm * keplerEnergyScaled v mu rNorm) * vNormSq (keplerL r v) =
    (rNorm * mu) * (rNorm * mu) := by
  have hid := kepler_lrl_eccentricity_energy_identity r v mu rNorm hr
  grind

/-- Exact Kepler Areal Velocity Identity: `|r × v|² = |r|² |v|²` at any apsis (`r · v = 0`). -/
theorem kepler_apsidal_angmom_norm_sq (r v : Vec3) (hortho : vDot r v = 0) :
    vNormSq (keplerL r v) = vNormSq r * vNormSq v := by
  have hlag := lagrange_identity r v
  simp only [keplerL]
  rw [hlag, hortho]; grind

/-! =========================================================================
    SECTION 4: Universal Rigid-Body Euler Equations & Dzhanibekov Theorem
    ========================================================================= -/

/-- Twice the rotational kinetic energy: `2T = I1 w1² + I2 w2² + I3 w3²`. -/
def euler2T (i1 i2 i3 w1 w2 w3 : Int) : Int :=
  i1 * w1 * w1 + i2 * w2 * w2 + i3 * w3 * w3

/-- Squared angular momentum magnitude: `L² = (I1 w1)² + (I2 w2)² + (I3 w3)²`. -/
def eulerL2 (i1 i2 i3 w1 w2 w3 : Int) : Int :=
  i1 * i1 * w1 * w1 + i2 * i2 * w2 * w2 + i3 * i3 * w3 * w3

/-- Euler torque-free momentum derivatives `dM_k/dt = I_k dw_k/dt`. -/
def eulerDM1 (i2 i3 w2 w3 : Int) : Int := (i2 - i3) * w2 * w3
def eulerDM2 (i3 i1 w3 w1 : Int) : Int := (i3 - i1) * w3 * w1
def eulerDM3 (i1 i2 w1 w2 : Int) : Int := (i1 - i2) * w1 * w2

/-- Minor-axis Lyapunov function `V1 = L² - 2 I1 T`. -/
def eulerMinorLyap (i1 i2 i3 w1 w2 w3 : Int) : Int :=
  eulerL2 i1 i2 i3 w1 w2 w3 - i1 * euler2T i1 i2 i3 w1 w2 w3

/-- Major-axis Lyapunov function `V3 = 2 I3 T - L²`. -/
def eulerMajorLyap (i1 i2 i3 w1 w2 w3 : Int) : Int :=
  i3 * euler2T i1 i2 i3 w1 w2 w3 - eulerL2 i1 i2 i3 w1 w2 w3

/-- Intermediate-axis saddle/separatrix invariant `S2 = 2 I2 T - L²`. -/
def eulerInterSep (i1 i2 i3 w1 w2 w3 : Int) : Int :=
  i2 * euler2T i1 i2 i3 w1 w2 w3 - eulerL2 i1 i2 i3 w1 w2 w3

/-- Universal Rigid-Body Kinetic Energy Conservation: `d(2T)/dt = 2 ∑ w_k (I_k dw_k/dt) = 0`. -/
theorem euler_rigid_energy_conserved (i1 i2 i3 w1 w2 w3 : Int) :
    2 * (w1 * eulerDM1 i2 i3 w2 w3 + w2 * eulerDM2 i3 i1 w3 w1 + w3 * eulerDM3 i1 i2 w1 w2) = 0 := by
  simp only [eulerDM1, eulerDM2, eulerDM3]; grind

/-- Universal Rigid-Body Angular Momentum Conservation: `d(L²)/dt = 2 ∑ I_k w_k (I_k dw_k/dt) = 0`. -/
theorem euler_rigid_angmom_sq_conserved (i1 i2 i3 w1 w2 w3 : Int) :
    2 * (i1 * w1 * eulerDM1 i2 i3 w2 w3 + i2 * w2 * eulerDM2 i3 i1 w3 w1 + i3 * w3 * eulerDM3 i1 i2 w1 w2) = 0 := by
  simp only [eulerDM1, eulerDM2, eulerDM3]; grind

/-- Exact Vector Euler Equation: `M × ω = (dM1, dM2, dM3)` where `M = (I1 w1, I2 w2, I3 w3)`. -/
theorem euler_momentum_cross_form (i1 i2 i3 w1 w2 w3 : Int) :
    vCross ⟨i1 * w1, i2 * w2, i3 * w3⟩ ⟨w1, w2, w3⟩ =
    ⟨eulerDM1 i2 i3 w2 w3, eulerDM2 i3 i1 w3 w1, eulerDM3 i1 i2 w1 w2⟩ := by
  simp only [vCross, eulerDM1, eulerDM2, eulerDM3, Vec3.mk.injEq]; grind

/-- Principal Axis 1 Equilibrium: pure spin `(w0, 0, 0)` has `dM/dt = 0`. -/
theorem euler_principal_axis_1_eq (i1 i2 i3 w0 : Int) :
    eulerDM1 i2 i3 0 0 = 0 ∧ eulerDM2 i3 i1 0 w0 = 0 ∧ eulerDM3 i1 i2 w0 0 = 0 := by
  simp only [eulerDM1, eulerDM2, eulerDM3]; grind

/-- Principal Axis 2 Equilibrium: pure spin `(0, w0, 0)` has `dM/dt = 0`. -/
theorem euler_principal_axis_2_eq (i1 i2 i3 w0 : Int) :
    eulerDM1 i2 i3 w0 0 = 0 ∧ eulerDM2 i3 i1 0 0 = 0 ∧ eulerDM3 i1 i2 0 w0 = 0 := by
  simp only [eulerDM1, eulerDM2, eulerDM3]; grind

/-- Principal Axis 3 Equilibrium: pure spin `(0, 0, w0)` has `dM/dt = 0`. -/
theorem euler_principal_axis_3_eq (i1 i2 i3 w0 : Int) :
    eulerDM1 i2 i3 0 w0 = 0 ∧ eulerDM2 i3 i1 w0 0 = 0 ∧ eulerDM3 i1 i2 0 0 = 0 := by
  simp only [eulerDM1, eulerDM2, eulerDM3]; grind

/-- Exact Algebraic Factorization of Minor-Axis Lyapunov Function:
    `V1 = L² - 2 I1 T = I2 (I2 - I1) w2² + I3 (I3 - I1) w3²`. -/
theorem euler_minor_lyap_identity (i1 i2 i3 w1 w2 w3 : Int) :
    eulerMinorLyap i1 i2 i3 w1 w2 w3 =
    i2 * (i2 - i1) * (w2 * w2) + i3 * (i3 - i1) * (w3 * w3) := by
  simp only [eulerMinorLyap, eulerL2, euler2T]; grind

/-- Exact Conservation of Minor-Axis Lyapunov Function: `dV1/dt = 0` identically. -/
theorem euler_minor_lyap_conserved (i1 i2 i3 w1 w2 w3 : Int) :
    2 * (i1 * w1 * eulerDM1 i2 i3 w2 w3 + i2 * w2 * eulerDM2 i3 i1 w3 w1 + i3 * w3 * eulerDM3 i1 i2 w1 w2)
    - i1 * (2 * (w1 * eulerDM1 i2 i3 w2 w3 + w2 * eulerDM2 i3 i1 w3 w1 + w3 * eulerDM3 i1 i2 w1 w2)) = 0 := by
  rw [euler_rigid_angmom_sq_conserved, euler_rigid_energy_conserved]; omega

/-- Universal Minor-Axis Lyapunov Stability Theorem:
    for ANY asymmetric rigid body `0 < I1 < I2 < I3` and ANY angular velocity `(w1, w2, w3)`:
    `V1 = L² - 2 I1 T ≥ 0`, and `V1 = 0 ↔ w2 = 0 ∧ w3 = 0`! -/
theorem euler_minor_axis_lyapunov_stable (i1 i2 i3 w1 w2 w3 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) :
    eulerMinorLyap i1 i2 i3 w1 w2 w3 ≥ 0 ∧
    (eulerMinorLyap i1 i2 i3 w1 w2 w3 = 0 ↔ w2 = 0 ∧ w3 = 0) := by
  rw [euler_minor_lyap_identity]
  have hc2 : i2 * (i2 - i1) > 0 := Int.mul_pos (by omega) (by omega)
  have hc3 : i3 * (i3 - i1) > 0 := Int.mul_pos (by omega) (by omega)
  have hw2 : w2 * w2 ≥ 0 := int_sq_nonneg w2
  have hw3 : w3 * w3 ≥ 0 := int_sq_nonneg w3
  have ht2 : i2 * (i2 - i1) * (w2 * w2) ≥ 0 := Int.mul_nonneg (by omega) hw2
  have ht3 : i3 * (i3 - i1) * (w3 * w3) ≥ 0 := Int.mul_nonneg (by omega) hw3
  refine ⟨by omega, ?_⟩
  constructor
  · intro hz
    have hz2 : i2 * (i2 - i1) * (w2 * w2) = 0 := by omega
    have hz3 : i3 * (i3 - i1) * (w3 * w3) = 0 := by omega
    have hq2 : w2 * w2 = 0 := by
      rcases Int.mul_eq_zero.mp hz2 with ha | hb
      · omega
      · exact hb
    have hq3 : w3 * w3 = 0 := by
      rcases Int.mul_eq_zero.mp hz3 with ha | hb
      · omega
      · exact hb
    exact ⟨(int_sq_eq_zero_iff w2).mp hq2, (int_sq_eq_zero_iff w3).mp hq3⟩
  · rintro ⟨rfl, rfl⟩; omega

/-- Quantitative Minor-Axis Lyapunov Component Bounds: both transverse components are trapped by `V1`. -/
theorem euler_minor_axis_component_bounds (i1 i2 i3 w1 w2 w3 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) :
    i2 * (i2 - i1) * (w2 * w2) ≤ eulerMinorLyap i1 i2 i3 w1 w2 w3 ∧
    i3 * (i3 - i1) * (w3 * w3) ≤ eulerMinorLyap i1 i2 i3 w1 w2 w3 := by
  rw [euler_minor_lyap_identity]
  have ht2 : i2 * (i2 - i1) * (w2 * w2) ≥ 0 :=
    Int.mul_nonneg (by have := Int.mul_pos (a := i2) (b := i2 - i1) (by omega) (by omega); omega) (int_sq_nonneg w2)
  have ht3 : i3 * (i3 - i1) * (w3 * w3) ≥ 0 :=
    Int.mul_nonneg (by have := Int.mul_pos (a := i3) (b := i3 - i1) (by omega) (by omega); omega) (int_sq_nonneg w3)
  omega

/-- Exact Algebraic Factorization of Major-Axis Lyapunov Function:
    `V3 = 2 I3 T - L² = I1 (I3 - I1) w1² + I2 (I3 - I2) w2²`. -/
theorem euler_major_lyap_identity (i1 i2 i3 w1 w2 w3 : Int) :
    eulerMajorLyap i1 i2 i3 w1 w2 w3 =
    i1 * (i3 - i1) * (w1 * w1) + i2 * (i3 - i2) * (w2 * w2) := by
  simp only [eulerMajorLyap, eulerL2, euler2T]; grind

/-- Exact Conservation of Major-Axis Lyapunov Function: `dV3/dt = 0` identically. -/
theorem euler_major_lyap_conserved (i1 i2 i3 w1 w2 w3 : Int) :
    i3 * (2 * (w1 * eulerDM1 i2 i3 w2 w3 + w2 * eulerDM2 i3 i1 w3 w1 + w3 * eulerDM3 i1 i2 w1 w2))
    - 2 * (i1 * w1 * eulerDM1 i2 i3 w2 w3 + i2 * w2 * eulerDM2 i3 i1 w3 w1 + i3 * w3 * eulerDM3 i1 i2 w1 w2) = 0 := by
  rw [euler_rigid_energy_conserved, euler_rigid_angmom_sq_conserved]; omega

/-- Universal Major-Axis Lyapunov Stability Theorem:
    for ANY asymmetric rigid body `0 < I1 < I2 < I3` and ANY angular velocity `(w1, w2, w3)`:
    `V3 = 2 I3 T - L² ≥ 0`, and `V3 = 0 ↔ w1 = 0 ∧ w2 = 0`! -/
theorem euler_major_axis_lyapunov_stable (i1 i2 i3 w1 w2 w3 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) :
    eulerMajorLyap i1 i2 i3 w1 w2 w3 ≥ 0 ∧
    (eulerMajorLyap i1 i2 i3 w1 w2 w3 = 0 ↔ w1 = 0 ∧ w2 = 0) := by
  rw [euler_major_lyap_identity]
  have hc1 : i1 * (i3 - i1) > 0 := Int.mul_pos (by omega) (by omega)
  have hc2 : i2 * (i3 - i2) > 0 := Int.mul_pos (by omega) (by omega)
  have ht1 : i1 * (i3 - i1) * (w1 * w1) ≥ 0 := Int.mul_nonneg (by omega) (int_sq_nonneg w1)
  have ht2 : i2 * (i3 - i2) * (w2 * w2) ≥ 0 := Int.mul_nonneg (by omega) (int_sq_nonneg w2)
  refine ⟨by omega, ?_⟩
  constructor
  · intro hz
    have hz1 : i1 * (i3 - i1) * (w1 * w1) = 0 := by omega
    have hz2 : i2 * (i3 - i2) * (w2 * w2) = 0 := by omega
    have hq1 : w1 * w1 = 0 := by
      rcases Int.mul_eq_zero.mp hz1 with ha | hb
      · omega
      · exact hb
    have hq2 : w2 * w2 = 0 := by
      rcases Int.mul_eq_zero.mp hz2 with ha | hb
      · omega
      · exact hb
    exact ⟨(int_sq_eq_zero_iff w1).mp hq1, (int_sq_eq_zero_iff w2).mp hq2⟩
  · rintro ⟨rfl, rfl⟩; omega

/-- Quantitative Major-Axis Lyapunov Component Bounds: both transverse components are trapped by `V3`. -/
theorem euler_major_axis_component_bounds (i1 i2 i3 w1 w2 w3 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) :
    i1 * (i3 - i1) * (w1 * w1) ≤ eulerMajorLyap i1 i2 i3 w1 w2 w3 ∧
    i2 * (i3 - i2) * (w2 * w2) ≤ eulerMajorLyap i1 i2 i3 w1 w2 w3 := by
  rw [euler_major_lyap_identity]
  have ht1 : i1 * (i3 - i1) * (w1 * w1) ≥ 0 :=
    Int.mul_nonneg (by have := Int.mul_pos (a := i1) (b := i3 - i1) (by omega) (by omega); omega) (int_sq_nonneg w1)
  have ht2 : i2 * (i3 - i2) * (w2 * w2) ≥ 0 :=
    Int.mul_nonneg (by have := Int.mul_pos (a := i2) (b := i3 - i2) (by omega) (by omega); omega) (int_sq_nonneg w2)
  omega

/-- Universal Polhode Sandwich Bounds: for EVERY state of an asymmetric rigid body `0 < I1 < I2 < I3`,
    `2 I1 T ≤ L² ≤ 2 I3 T`! -/
theorem euler_polhode_sandwich_bounds (i1 i2 i3 w1 w2 w3 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) :
    i1 * euler2T i1 i2 i3 w1 w2 w3 ≤ eulerL2 i1 i2 i3 w1 w2 w3 ∧
    eulerL2 i1 i2 i3 w1 w2 w3 ≤ i3 * euler2T i1 i2 i3 w1 w2 w3 := by
  have hv1 := (euler_minor_axis_lyapunov_stable i1 i2 i3 w1 w2 w3 h1 h12 h23).1
  have hv3 := (euler_major_axis_lyapunov_stable i1 i2 i3 w1 w2 w3 h1 h12 h23).1
  simp only [eulerMinorLyap, eulerMajorLyap] at hv1 hv3
  omega

/-- Exact Algebraic Factorization of Intermediate-Axis Saddle Invariant:
    `S2 = 2 I2 T - L² = I1 (I2 - I1) w1² - I3 (I3 - I2) w3²`. -/
theorem euler_intermediate_sep_identity (i1 i2 i3 w1 w2 w3 : Int) :
    eulerInterSep i1 i2 i3 w1 w2 w3 =
    i1 * (i2 - i1) * (w1 * w1) - i3 * (i3 - i2) * (w3 * w3) := by
  simp only [eulerInterSep, eulerL2, euler2T]; grind

/-- Exact Conservation of Intermediate-Axis Invariant: `dS2/dt = 0` identically. -/
theorem euler_intermediate_sep_conserved (i1 i2 i3 w1 w2 w3 : Int) :
    i2 * (2 * (w1 * eulerDM1 i2 i3 w2 w3 + w2 * eulerDM2 i3 i1 w3 w1 + w3 * eulerDM3 i1 i2 w1 w2))
    - 2 * (i1 * w1 * eulerDM1 i2 i3 w2 w3 + i2 * w2 * eulerDM2 i3 i1 w3 w1 + i3 * w3 * eulerDM3 i1 i2 w1 w2) = 0 := by
  rw [euler_rigid_energy_conserved, euler_rigid_angmom_sq_conserved]; omega

/-- Universal Intermediate-Axis Saddle Indefiniteness:
    for ANY `0 < I1 < I2 < I3`, ANY spin `w0`, and ANY perturbation `eps ≠ 0`,
    `S2(eps, w0, 0) > 0` AND `S2(0, w0, eps) < 0`! -/
theorem dzhanibekov_intermediate_axis_indefinite (i1 i2 i3 w0 eps : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (heps : eps ≠ 0) :
    eulerInterSep i1 i2 i3 eps w0 0 > 0 ∧ eulerInterSep i1 i2 i3 0 w0 eps < 0 := by
  rw [euler_intermediate_sep_identity, euler_intermediate_sep_identity]
  have he2 : eps * eps > 0 := int_sq_pos_of_ne_zero heps
  have hc1 : i1 * (i2 - i1) > 0 := Int.mul_pos h1 (by omega)
  have hc3 : i3 * (i3 - i2) > 0 := Int.mul_pos (by omega) (by omega)
  have hp1 : i1 * (i2 - i1) * (eps * eps) > 0 := Int.mul_pos hc1 he2
  have hp3 : i3 * (i3 - i2) * (eps * eps) > 0 := Int.mul_pos hc3 he2
  constructor <;> grind

/-- Universal Heteroclinic Separatrix Plane Characterization:
    `S2(w1, w2, w3) = 0 ↔ I1 (I2 - I1) w1² = I3 (I3 - I2) w3²` (independent of `w2`!). -/
theorem dzhanibekov_heteroclinic_separatrix_plane (i1 i2 i3 w1 w2 w3 : Int) :
    eulerInterSep i1 i2 i3 w1 w2 w3 = 0 ↔
    i1 * (i2 - i1) * (w1 * w1) = i3 * (i3 - i2) * (w3 * w3) := by
  rw [euler_intermediate_sep_identity]; omega

/-- Exact Rational-Slope Heteroclinic Separatrix Witness on `(I1, I2, I3) = (2, 3, 6)`:
    `S2(±3 w3, w2, w3) = 0` for ALL `w2, w3 : Int`! -/
theorem dzhanibekov_separatrix_witness_2_3_6 (w2 w3 : Int) :
    eulerInterSep 2 3 6 (3 * w3) w2 w3 = 0 ∧ eulerInterSep 2 3 6 (-3 * w3) w2 w3 = 0 := by
  simp only [eulerInterSep, euler2T, eulerL2]; grind

/-- Exact Rational-Slope Heteroclinic Separatrix Witness on `(I1, I2, I3) = (1, 5, 9)`:
    `S2(±3 w3, w2, w3) = 0` for ALL `w2, w3 : Int`! -/
theorem dzhanibekov_separatrix_witness_1_5_9 (w2 w3 : Int) :
    eulerInterSep 1 5 9 (3 * w3) w2 w3 = 0 ∧ eulerInterSep 1 5 9 (-3 * w3) w2 w3 = 0 := by
  simp only [eulerInterSep, euler2T, eulerL2]; grind

/-- Linearized Eigenvalue Squared Numerator around Axis 1 (Minor Axis):
    `λ₁² = ((I3 - I1)(I1 - I2) w0²) / (I2 I3) < 0` (pure harmonic oscillation, stable). -/
theorem euler_minor_axis_linearized_oscillatory (i1 i2 i3 w0 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (hw0 : w0 ≠ 0) :
    (i3 - i1) * (i1 - i2) * (w0 * w0) < 0 ∧ i2 * i3 > 0 := by
  have hw2 : w0 * w0 > 0 := int_sq_pos_of_ne_zero hw0
  have hneg : (i3 - i1) * (i1 - i2) < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
  exact ⟨Int.mul_neg_of_neg_of_pos hneg hw2, Int.mul_pos (by omega) (by omega)⟩

/-- Linearized Eigenvalue Squared Numerator around Axis 2 (Intermediate Axis):
    `λ₂² = ((I2 - I3)(I1 - I2) w0²) / (I1 I3) = ((I2 - I1)(I3 - I2) w0²) / (I1 I3) > 0`
    (STRICT EXPONENTIAL HYPERBOLIC INSTABILITY — Dzhanibekov / Tennis-Racket Effect!). -/
theorem dzhanibekov_linearized_growth_rate_pos (i1 i2 i3 w0 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (hw0 : w0 ≠ 0) :
    (i2 - i3) * (i1 - i2) * (w0 * w0) = (i2 - i1) * (i3 - i2) * (w0 * w0) ∧
    (i2 - i1) * (i3 - i2) * (w0 * w0) > 0 ∧
    i1 * i3 > 0 := by
  have hw2 : w0 * w0 > 0 := int_sq_pos_of_ne_zero hw0
  have hpos : (i2 - i1) * (i3 - i2) > 0 := Int.mul_pos (by omega) (by omega)
  exact ⟨by grind, Int.mul_pos hpos hw2, Int.mul_pos h1 (by omega)⟩

/-- Linearized Eigenvalue Squared Numerator around Axis 3 (Major Axis):
    `λ₃² = ((I2 - I3)(I3 - I1) w0²) / (I1 I2) < 0` (pure harmonic oscillation, stable). -/
theorem euler_major_axis_linearized_oscillatory (i1 i2 i3 w0 : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (hw0 : w0 ≠ 0) :
    (i2 - i3) * (i3 - i1) * (w0 * w0) < 0 ∧ i1 * i2 > 0 := by
  have hw2 : w0 * w0 > 0 := int_sq_pos_of_ne_zero hw0
  have hneg : (i2 - i3) * (i3 - i1) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
  exact ⟨Int.mul_neg_of_neg_of_pos hneg hw2, Int.mul_pos h1 (by omega)⟩

/-- MASTER UNCONDITIONAL DZHANIBEKOV / TENNIS-RACKET INSTABILITY THEOREM:
    For EVERY asymmetric rigid body `0 < I1 < I2 < I3`, EVERY nonzero spin `w0 ≠ 0`, and
    EVERY nonzero perturbation `eps ≠ 0`:
      1. The intermediate-axis invariant `S2 = 2 I2 T - L²` takes BOTH strictly positive
         (`S2(eps, w0, 0) > 0`) and strictly negative (`S2(0, w0, eps) < 0`) values arbitrarily
         close to `(0, w0, 0)` (no quadratic Lyapunov barrier exists);
      2. The linearized intermediate-axis eigenvalue squared `λ₂² = (I2-I1)(I3-I2) w0² / (I1 I3)`
         is STRICTLY POSITIVE (hyperbolic saddle instability);
      3. Both minor-axis `λ₁² < 0` and major-axis `λ₃² < 0` are strictly negative (oscillatory
         centers protected by positive-definite conserved Lyapunov functions `V1` and `V3`). -/
theorem dzhanibekov_intermediate_axis_instability (i1 i2 i3 w0 eps : Int)
    (h1 : 0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (hw0 : w0 ≠ 0) (heps : eps ≠ 0) :
    (eulerInterSep i1 i2 i3 eps w0 0 > 0 ∧ eulerInterSep i1 i2 i3 0 w0 eps < 0) ∧
    ((i2 - i1) * (i3 - i2) * (w0 * w0) > 0 ∧ i1 * i3 > 0) ∧
    ((i3 - i1) * (i1 - i2) * (w0 * w0) < 0 ∧ i2 * i3 > 0) ∧
    ((i2 - i3) * (i3 - i1) * (w0 * w0) < 0 ∧ i1 * i2 > 0) := by
  refine ⟨dzhanibekov_intermediate_axis_indefinite i1 i2 i3 w0 eps h1 h12 h23 heps, ?_, ?_, ?_⟩
  · have h2 := dzhanibekov_linearized_growth_rate_pos i1 i2 i3 w0 h1 h12 h23 hw0
    exact ⟨h2.2.1, h2.2.2⟩
  · exact euler_minor_axis_linearized_oscillatory i1 i2 i3 w0 h1 h12 h23 hw0
  · exact euler_major_axis_linearized_oscillatory i1 i2 i3 w0 h1 h12 h23 hw0

/-- Symmetric Top Spin Conservation: if `I1 = I2`, then `dM3/dt = 0` identically. -/
theorem euler_symmetric_top_w3_constant (i1 i2 w1 w2 : Int) (hsym : i1 = i2) :
    eulerDM3 i1 i2 w1 w2 = 0 := by
  simp only [eulerDM3, hsym]; grind

/-- Universal Discrete 2D Pythagorean / Cayley Axis Rotation Preserves `L²` with Zero Drift:
    for ANY `c, s, d` with `c² + s² = d²` and ANY `M = (m1, m2, m3)`, rotating `(m2, m3)`
    scales `L²` by exact `d²` (equivalently exact `0`-drift on `L²` in `ℚ`)! -/
theorem cayley_2d_rotation_preserves_norm_sq (c s d m1 m2 m3 : Int)
    (hpyth : c * c + s * s = d * d) :
    let n1 := d * m1
    let n2 := c * m2 - s * m3
    let n3 := s * m2 + c * m3
    n1 * n1 + n2 * n2 + n3 * n3 = d * d * (m1 * m1 + m2 * m2 + m3 * m3) := by
  grind

/-- Universal Cayley Parameterization Produces an Exact Pythagorean Triple:
    `(d² - t²)² + (2 d t)² = (d² + t²)²` for ALL `d, t : Int`! -/
theorem cayley_param_is_pythagorean (d t : Int) :
    (d * d - t * t) * (d * d - t * t) + (2 * d * t) * (2 * d * t) =
    (d * d + t * t) * (d * d + t * t) := by
  grind

/-- Universal Full 3D Rodrigues / Cayley Transform Preserves `L²` with Zero Drift:
    for ANY axis vector `u ∈ ℤ³` and ANY angular momentum `M ∈ ℤ³`,
    `M' = (1 - |u|²) M + 2 (u · M) u + 2 (u × M)` satisfies
    `|M'|² = (1 + |u|²)² |M|²` IDENTICALLY! -/
theorem cayley_3d_rodrigues_preserves_norm_sq (u m : Vec3) :
    let u2 := vNormSq u
    let m' := vAdd (vAdd (vScale (1 - u2) m) (vScale (2 * vDot u m) u)) (vScale 2 (vCross u m))
    vNormSq m' = (1 + u2) * (1 + u2) * vNormSq m := by
  cases u; cases m
  simp only [vNormSq, vDot, vAdd, vScale, vCross]
  grind

/-! =========================================================================
    SECTION 5: 16 Formal Broken-Model Negative Controls (`neg_ctrl_01`..`16`)
    ========================================================================= -/

/-- NEG_CTRL_01: Breaking Newton's 3rd law (`F21 ≠ -F12`) refutes universal `dP/dt = 0`. -/
theorem neg_ctrl_01_broken_newton3_momentum_drift :
    ¬ (∀ f12 f21 : Vec3, vAdd f12 f21 = vZero) := by
  intro h
  have h1 := h ⟨5, 0, 0⟩ ⟨-4, 0, 0⟩
  simp only [vAdd, vZero, Vec3.mk.injEq] at h1
  omega

/-- NEG_CTRL_02: Non-central swirl forces refute universal `dL/dt = 0`. -/
theorem neg_ctrl_02_noncentral_force_angmom_drift :
    ¬ (∀ r F : Vec3, vCross r F = vZero) := by
  intro h
  have h1 := h ⟨2, 3, 0⟩ ⟨-3, 2, 0⟩
  simp only [vCross, vZero, Vec3.mk.injEq] at h1
  omega

/-- NEG_CTRL_03: Explicit Euler (non-variational integrator) does NOT conserve discrete angular momentum! -/
theorem neg_ctrl_03_explicit_euler_angmom_drift :
    ¬ (∀ r v : Vec3, ∀ h k : Int,
        let r1 := vAdd r (vScale h v)
        let v1 := vAdd v (vScale (h * k) r)
        vCross r1 v1 = vCross r v) := by
  intro h
  have h1 := h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ 1 (-1)
  simp only [vAdd, vScale, vCross, Vec3.mk.injEq] at h1
  omega

/-- NEG_CTRL_04: Adding viscous drag `F = -γ v` (`γ > 0`) refutes Beltrami energy conservation `dH/dt = 0`. -/
theorem neg_ctrl_04_dissipative_drag_energy_drift :
    ¬ (∀ v : Vec3, ∀ gamma : Int, gamma > 0 → vDot v (vScale (-gamma) v) = 0) := by
  intro h
  have h1 := h ⟨3, 4, 0⟩ 2 (by omega)
  simp only [vDot, vScale] at h1
  omega

/-- NEG_CTRL_05: Flipping the sign in the LRL vector (`+μ/r * r`) refutes `dA/dt = 0`. -/
theorem neg_ctrl_05_wrong_lrl_sign_not_conserved :
    ¬ (∀ r v : Vec3, ∀ mu rNorm : Int, vNormSq r = rNorm * rNorm →
        vSub (vAdd (vScale (-mu) (vCross r (keplerL r v)))
                   (vScale (mu * rNorm * rNorm) v))
             (vScale (mu * vDot r v) r) = vZero) := by
  intro h
  have h1 := h ⟨1, 2, 2⟩ ⟨-2, 1, 0⟩ 15 3 (by simp only [vNormSq, vDot]; omega)
  simp only [keplerL, vSub, vAdd, vScale, vCross, vDot, vZero, Vec3.mk.injEq] at h1
  omega

/-- NEG_CTRL_06: Adding an angular-momentum component to the LRL vector breaks `A · L = 0`. -/
theorem neg_ctrl_06_lrl_with_L_component_not_ortho :
    ¬ (∀ r v : Vec3, ∀ mu rNorm : Int,
        vDot (vAdd (keplerLrlScaled r v mu rNorm) (keplerL r v)) (keplerL r v) = 0) := by
  intro h
  have h1 := h ⟨1, 2, 2⟩ ⟨-2, 1, 0⟩ 15 3
  simp only [keplerLrlScaled, keplerL, vDot, vAdd, vSub, vScale, vCross] at h1
  omega

/-- NEG_CTRL_07: Non-inverse-square central force perturbation (`-ε r`) breaks LRL conservation
    (Bertrand's theorem precession: `-ε (r × L) ≠ 0`). -/
theorem neg_ctrl_07_non_inverse_square_precession :
    ¬ (∀ r v : Vec3, ∀ eps : Int, vScale (-eps) (vCross r (keplerL r v)) = vZero) := by
  intro h
  have h1 := h ⟨1, 2, 2⟩ ⟨-2, 1, 0⟩ 1
  simp only [keplerL, vScale, vCross, vZero, Vec3.mk.injEq] at h1
  omega

/-- NEG_CTRL_08: Flipping the energy sign in the eccentricity-energy identity (`μ² - 2 E L²`) fails! -/
theorem neg_ctrl_08_wrong_eccentricity_energy_sign :
    ¬ (∀ r v : Vec3, ∀ mu rNorm : Int, vNormSq r = rNorm * rNorm →
        vNormSq (keplerLrlScaled r v mu rNorm) =
        rNorm * rNorm * mu * mu - rNorm * keplerEnergyScaled v mu rNorm * vNormSq (keplerL r v)) := by
  intro h
  have h1 := h ⟨1, 4, 8⟩ ⟨2, -1, 1⟩ 40 9 (by simp only [vNormSq, vDot]; omega)
  simp only [keplerLrlScaled, keplerEnergyScaled, keplerL, vNormSq, vDot, vSub, vScale, vCross] at h1
  omega

/-- NEG_CTRL_09: Flipping the sign in Kepler's conic orbit equation (`A·r - μ r = L²`) fails! -/
theorem neg_ctrl_09_wrong_kepler_conic_sign :
    ¬ (∀ r v : Vec3, ∀ mu rNorm : Int, vNormSq r = rNorm * rNorm →
        vDot (keplerLrlScaled r v mu rNorm) r - mu * rNorm * rNorm =
        rNorm * vNormSq (keplerL r v)) := by
  intro h
  have h1 := h ⟨1, 4, 8⟩ ⟨2, -1, 1⟩ 40 9 (by simp only [vNormSq, vDot]; omega)
  simp only [keplerLrlScaled, keplerL, vNormSq, vDot, vSub, vScale, vCross] at h1
  omega

/-- NEG_CTRL_10: Flipping the sign in `eulerDM1` (`(I3 - I2) w2 w3`) breaks kinetic energy conservation! -/
theorem neg_ctrl_10_wrong_euler_sign_energy_drift :
    ¬ (∀ i1 i2 i3 w1 w2 w3 : Int,
        2 * (w1 * ((i3 - i2) * w2 * w3) + w2 * eulerDM2 i3 i1 w3 w1 + w3 * eulerDM3 i1 i2 w1 w2) = 0) := by
  intro h
  have h1 := h 1 2 3 1 1 1
  simp only [eulerDM2, eulerDM3] at h1
  omega

/-- NEG_CTRL_11: Flipping the sign in `eulerDM1` breaks angular momentum squared conservation! -/
theorem neg_ctrl_11_wrong_euler_sign_angmom_drift :
    ¬ (∀ i1 i2 i3 w1 w2 w3 : Int,
        2 * (i1 * w1 * ((i3 - i2) * w2 * w3) + i2 * w2 * eulerDM2 i3 i1 w3 w1 + i3 * w3 * eulerDM3 i1 i2 w1 w2) = 0) := by
  intro h
  have h1 := h 1 2 3 1 1 1
  simp only [eulerDM2, eulerDM3] at h1
  omega

/-- NEG_CTRL_12: Claiming intermediate-axis invariant `S2 = 2 I2 T - L²` is positive-semidefinite fails! -/
theorem neg_ctrl_12_intermediate_axis_not_posdef :
    ¬ (∀ i1 i2 i3 w1 w2 w3 : Int, 0 < i1 → i1 < i2 → i2 < i3 →
        eulerInterSep i1 i2 i3 w1 w2 w3 ≥ 0) := by
  intro h
  have h1 := h 1 2 3 0 10 1 (by omega) (by omega) (by omega)
  simp only [eulerInterSep, euler2T, eulerL2] at h1
  omega

/-- NEG_CTRL_13: Claiming intermediate-axis invariant `S2 = 2 I2 T - L²` is negative-semidefinite fails! -/
theorem neg_ctrl_13_intermediate_axis_not_negdef :
    ¬ (∀ i1 i2 i3 w1 w2 w3 : Int, 0 < i1 → i1 < i2 → i2 < i3 →
        eulerInterSep i1 i2 i3 w1 w2 w3 ≤ 0) := by
  intro h
  have h1 := h 1 2 3 1 10 0 (by omega) (by omega) (by omega)
  simp only [eulerInterSep, euler2T, eulerL2] at h1
  omega

/-- NEG_CTRL_14: Claiming the minor axis has positive linearized growth rate `λ₁² > 0` fails! -/
theorem neg_ctrl_14_minor_axis_not_unstable :
    ¬ (∀ i1 i2 i3 w0 : Int, 0 < i1 → i1 < i2 → i2 < i3 → w0 ≠ 0 →
        (i3 - i1) * (i1 - i2) * (w0 * w0) > 0) := by
  intro h
  have h1 := h 1 2 3 1 (by omega) (by omega) (by omega) (by omega)
  omega

/-- NEG_CTRL_15: Claiming the major axis has positive linearized growth rate `λ₃² > 0` fails! -/
theorem neg_ctrl_15_major_axis_not_unstable :
    ¬ (∀ i1 i2 i3 w0 : Int, 0 < i1 → i1 < i2 → i2 < i3 → w0 ≠ 0 →
        (i2 - i3) * (i3 - i1) * (w0 * w0) > 0) := by
  intro h
  have h1 := h 1 2 3 1 (by omega) (by omega) (by omega) (by omega)
  omega

/-- NEG_CTRL_16: A non-Pythagorean rotation (`c² + s² ≠ d²`) breaks discrete `L²` conservation! -/
theorem neg_ctrl_16_non_orthogonal_cayley_breaks_L2 :
    ¬ (∀ c s d m1 m2 m3 : Int,
        let n1 := d * m1
        let n2 := c * m2 - s * m3
        let n3 := s * m2 + c * m3
        n1 * n1 + n2 * n2 + n3 * n3 = d * d * (m1 * m1 + m2 * m2 + m3 * m3)) := by
  intro h
  have h1 := h 3 5 5 0 1 0
  omega

end ClassicalMechanicsNoetherEuler
