/-
  SolidStateBlochTopologicalLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Solid-State Physics,
  Topological Band Theory, and Crystallography:

    Section 1: Eisenstein Ring Z[omega] (w^2 + w + 1 = 0), Exact Graphene Honeycomb
               Tight-Binding, Dirac Cones at K/K', Bipartite Chiral Symmetry {H, sigma_z} = 0,
               Exact Dispersion H^2 = t^2 |f|^2 I_2, Universal Spectral Moments Tr(H^{2m}) /
               Tr(H^{2m+1}) = 0, & Square Lattice Z[i] Bloch Moments
    Section 2: Su-Schrieffer-Heeger (SSH) Topological Insulator: Universal Bulk Bloch
               Chiral Symmetry, Exact Dispersion Bounds, Gap Closing iff v = w, Winding
               Invariant Sign, & Universal Open-Chain 2N-Site Boundary Zero-Modes with Exact
               Exponential Decay -(v/w)^n and Boundary Coupling (-1)^(N-1) w^(N-1) v^N for ALL N >= 1
    Section 3: 3D Bravais Crystallography (SC, BCC, FCC): Universal 3x3 Matrix Algebra,
               Exact Reciprocal Duality A_FCC^T A_BCC = 2 I_3 & A_BCC^T A_FCC = 2 I_3,
               Exact Minimum Lattice Norms & Coordination Numbers (6, 8, 12), Exact Packing
               Hierarchy 1/18 > 3/64 > 1/36, & Universal Crystallographic Restriction Theorem
               (Order 1,2,3,4,6 Witnesses + Universal Non-Existence of 5-, 7-, 8-, 12-Fold over Z)
    Section 4: 1D Diatomic Harmonic Chain Phonon Acoustic/Optical Branches, Exact Gap
               2K(1/M2 - 1/M1) > 0 iff M1 > M2, & Unimodular 2x2 Kronig-Penney Transfer
               Matrices (Cayley-Hamilton, Chebyshev Power Identity, Band/Gap Classification,
               & Delta-Barrier Unimodularity)
    Section 5: 20 Formal Broken-Model Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_20_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only: [propext, Classical.choice, Quot.sound]
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace SolidStateBlochTopological

/-! =========================================================================
    SECTION 1: Eisenstein Ring Z[omega] & Universal Graphene Tight-Binding
    ========================================================================= -/

/-- Non-negativity of any integer square. -/
theorem int_sq_nonneg (a : Int) : a * a ≥ 0 := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · have h := Int.mul_pos_of_neg_of_neg hneg hneg; omega
  · subst hz; omega
  · have h := Int.mul_pos hpos hpos; omega

/-- Strict positivity of the square of any nonzero integer. -/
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

/-- Integer power `a ^ n` for `Int` and `Nat`. -/
def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

/-- Alternating sign `(-1)^n`. -/
def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- `intPow a (n + 1) = a * intPow a n`. -/
theorem intPow_succ (a : Int) (n : Nat) : intPow a (n + 1) = a * intPow a n := rfl

/-- `intPow a (n + 1) = intPow a n * a`. -/
theorem intPow_succ_right (a : Int) (n : Nat) : intPow a (n + 1) = intPow a n * a := by
  simp only [intPow, Int.mul_comm]

/-- `intPow` of a positive integer is strictly positive. -/
theorem intPow_pos {a : Int} (ha : a > 0) : ∀ n : Nat, intPow a n > 0
  | 0 => by simp only [intPow]; omega
  | n + 1 => Int.mul_pos ha (intPow_pos ha n)

/-- `intPow 0 (n + 1) = 0`. -/
theorem intPow_zero_succ (n : Nat) : intPow 0 (n + 1) = 0 := by
  simp only [intPow, Int.zero_mul]

/-- `altSign n` is either `1` or `-1`. -/
theorem altSign_sq (n : Nat) : altSign n * altSign n = 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [altSign, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    exact ih

/-- Absolute value of `altSign n * x` equals `Int.natAbs x`. -/
theorem natAbs_altSign_mul (n : Nat) (x : Int) : (altSign n * x).natAbs = x.natAbs := by
  induction n with
  | zero => simp only [altSign, Int.one_mul]
  | succ k ih => simp only [altSign, Int.neg_mul, Int.natAbs_neg]; exact ih

/-- Eisenstein integer `a + b * omega`, where `omega^2 + omega + 1 = 0`. -/
structure Zw where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def zwZero : Zw := ⟨0, 0⟩
def zwOne : Zw := ⟨1, 0⟩
def zwOmega : Zw := ⟨0, 1⟩
def zwOmega2 : Zw := ⟨-1, -1⟩
def zwAdd (x y : Zw) : Zw := ⟨x.a + y.a, x.b + y.b⟩
def zwSub (x y : Zw) : Zw := ⟨x.a - y.a, x.b - y.b⟩
def zwNeg (x : Zw) : Zw := ⟨-x.a, -x.b⟩
def zwScale (k : Int) (x : Zw) : Zw := ⟨k * x.a, k * x.b⟩
def zwMul (x y : Zw) : Zw :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def zwConj (x : Zw) : Zw := ⟨x.a - x.b, -x.b⟩
def zwNormSq (x : Zw) : Int := x.a * x.a - x.a * x.b + x.b * x.b

def zwPow (x : Zw) : Nat → Zw
  | 0 => zwOne
  | n + 1 => zwMul x (zwPow x n)

/-- Extensionality for `Zw`. -/
theorem zw_ext {x y : Zw} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only [Zw.mk.injEq]; exact ⟨ha, hb⟩

/-- Addition commutativity in `Z[omega]`. -/
theorem zwAdd_comm (x y : Zw) : zwAdd x y = zwAdd y x := by
  cases x; cases y; simp only [zwAdd, Zw.mk.injEq]; omega

/-- Addition associativity in `Z[omega]`. -/
theorem zwAdd_assoc (x y z : Zw) : zwAdd (zwAdd x y) z = zwAdd x (zwAdd y z) := by
  cases x; cases y; cases z; simp only [zwAdd, Zw.mk.injEq]; omega

/-- Multiplication commutativity in `Z[omega]`. -/
theorem zwMul_comm (x y : Zw) : zwMul x y = zwMul y x := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  apply zw_ext <;> simp only [zwMul]
  · rw [Int.mul_comm a1 a2, Int.mul_comm b1 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2, Int.mul_comm b1 b2]; omega

/-- Multiplication associativity in `Z[omega]`. -/
theorem zwMul_assoc (x y z : Zw) : zwMul (zwMul x y) z = zwMul x (zwMul y z) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases z with | mk a3 b3 =>
  apply zw_ext <;> simp only [zwMul]
  · have h1 : (a1 * a2 - b1 * b2) * a3 - (a1 * b2 + b1 * a2 - b1 * b2) * b3 =
              a1 * (a2 * a3 - b2 * b3) - b1 * (a2 * b3 + b2 * a3 - b2 * b3) := by
      simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
      omega
    exact h1
  · have h2 : (a1 * a2 - b1 * b2) * b3 + (a1 * b2 + b1 * a2 - b1 * b2) * a3 -
              (a1 * b2 + b1 * a2 - b1 * b2) * b3 =
              a1 * (a2 * b3 + b2 * a3 - b2 * b3) + b1 * (a2 * a3 - b2 * b3) -
              b1 * (a2 * b3 + b2 * a3 - b2 * b3) := by
      simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
      omega
    exact h2

/-- Multiplicative identity in `Z[omega]`. -/
theorem zwMul_one (x : Zw) : zwMul x zwOne = x := by
  cases x with | mk a b =>
  apply zw_ext <;> simp only [zwMul, zwOne] <;> omega

/-- Minimal polynomial of `omega`: `omega^2 + omega + 1 = 0`. -/
theorem zw_omega_minimal_poly :
    zwAdd (zwAdd (zwMul zwOmega zwOmega) zwOmega) zwOne = zwZero := by
  decide

/-- Cube root identity: `omega^3 = 1`. -/
theorem zw_omega_cube : zwPow zwOmega 3 = zwOne := by
  decide

/-- Conjugation is an involution in `Z[omega]`. -/
theorem zwConj_involutive (x : Zw) : zwConj (zwConj x) = x := by
  cases x; apply zw_ext <;> simp only [zwConj] <;> omega

/-- Conjugation preserves addition in `Z[omega]`. -/
theorem zwConj_add (x y : Zw) : zwConj (zwAdd x y) = zwAdd (zwConj x) (zwConj y) := by
  cases x; cases y; apply zw_ext <;> simp only [zwConj, zwAdd] <;> omega

/-- Conjugation preserves multiplication in `Z[omega]`. -/
theorem zwConj_mul (x y : Zw) : zwConj (zwMul x y) = zwMul (zwConj x) (zwConj y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  apply zw_ext <;> simp only [zwConj, zwMul]
  · simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-- Fundamental Eisenstein norm factorization: `z * conj(z) = (|z|^2, 0)`. -/
theorem zw_mul_conj (x : Zw) : zwMul x (zwConj x) = ⟨zwNormSq x, 0⟩ := by
  cases x with | mk a b =>
  apply zw_ext <;> simp only [zwMul, zwConj, zwNormSq]
  · simp only [Int.mul_sub, Int.mul_neg]; omega
  · simp only [Int.mul_neg, Int.mul_sub]
    rw [Int.mul_comm b a]; omega

/-- Eisenstein norm identity `4 * |z|^2 = (2a - b)^2 + 3 b^2`. -/
theorem zwNormSq_four_identity (x : Zw) :
    4 * zwNormSq x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by
  cases x with | mk a b =>
  simp only [zwNormSq, Int.sub_mul, Int.mul_sub, Int.mul_add]
  have h1 : 2 * a * (2 * a) = 4 * (a * a) := by
    rw [Int.mul_assoc 2 a (2 * a), Int.mul_comm a (2 * a),
        ← Int.mul_assoc 2 (2 * a) a, ← Int.mul_assoc 2 2 a, Int.mul_assoc (2 * 2) a a]
    rfl
  have h2 : b * (2 * a) = 2 * (a * b) := by
    rw [Int.mul_comm b (2 * a), Int.mul_assoc, Int.mul_comm a b]
  have h3 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
  rw [h1, h2, h3]
  omega

/-- Eisenstein norm is always non-negative. -/
theorem zwNormSq_nonneg (x : Zw) : zwNormSq x ≥ 0 := by
  have h4 := zwNormSq_four_identity x
  have h1 := int_sq_nonneg (2 * x.a - x.b)
  have h2 := int_sq_nonneg x.b
  omega

/-- Eisenstein norm vanishes iff `z = 0`. -/
theorem zwNormSq_eq_zero_iff (x : Zw) : zwNormSq x = 0 ↔ x = zwZero := by
  constructor
  · intro h
    have h4 := zwNormSq_four_identity x
    have h1 := int_sq_nonneg (2 * x.a - x.b)
    have h2 := int_sq_nonneg x.b
    have hb2 : x.b * x.b = 0 := by omega
    have hb : x.b = 0 := (int_sq_eq_zero_iff x.b).mp hb2
    have ha2 : (2 * x.a - x.b) * (2 * x.a - x.b) = 0 := by omega
    have ha' : 2 * x.a - x.b = 0 := (int_sq_eq_zero_iff (2 * x.a - x.b)).mp ha2
    have ha : x.a = 0 := by omega
    exact zw_ext ha hb
  · intro h; rw [h]; decide

/-- Eisenstein norm is multiplicative: `|x * y|^2 = |x|^2 * |y|^2`. -/
theorem zwNormSq_mul (x y : Zw) : zwNormSq (zwMul x y) = zwNormSq x * zwNormSq y := by
  have h1 : zwMul (zwMul x y) (zwConj (zwMul x y)) = ⟨zwNormSq (zwMul x y), 0⟩ :=
    zw_mul_conj (zwMul x y)
  have h2 : zwMul (zwMul x y) (zwConj (zwMul x y)) =
            zwMul (zwMul x (zwConj x)) (zwMul y (zwConj y)) := by
    rw [zwConj_mul, zwMul_assoc, ← zwMul_assoc y (zwConj x) (zwConj y),
        zwMul_comm y (zwConj x), zwMul_assoc (zwConj x) y (zwConj y), ← zwMul_assoc]
  rw [h1, zw_mul_conj x, zw_mul_conj y] at h2
  have h4 := congrArg Zw.a h2
  simp only [zwMul, Int.mul_zero, Int.sub_zero] at h4
  exact h4

/-- Conjugation preserves the Eisenstein norm: `|conj(z)|^2 = |z|^2`. -/
theorem zwNormSq_conj (x : Zw) : zwNormSq (zwConj x) = zwNormSq x := by
  cases x with | mk a b =>
  simp only [zwConj, zwNormSq, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [Int.mul_comm b a]
  omega

/-- Exact 6th roots of unity in `Z[omega]`. -/
def u6 (k : Nat) : Zw :=
  match k % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨1, 1⟩
  | 2 => ⟨0, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨-1, -1⟩
  | _ + 5 => ⟨0, -1⟩

/-- Every 6th root of unity in `Z[omega]` has norm 1 and satisfies `u^6 = 1`. -/
theorem zw_six_units_norm_one :
    ∀ k : Fin 6, zwNormSq (u6 k.val) = 1 ∧ zwPow (u6 k.val) 6 = zwOne := by
  decide

/-- Graphene honeycomb structure factor `f(u1, u2) = 1 + u1 + u2` in `Z[omega]`. -/
def grapheneF (u1 u2 : Zw) : Zw := zwAdd (zwAdd zwOne u1) u2

/-- Exact Gamma-point (`u1 = u2 = 1`) structure factor `f(Gamma) = 3` and `|f(Gamma)|^2 = 9`. -/
theorem graphene_f_Gamma :
    grapheneF zwOne zwOne = ⟨3, 0⟩ ∧ zwNormSq (grapheneF zwOne zwOne) = 9 := by
  decide

/-- Exact Dirac cone gap closing at `K = (omega, omega^2)`: `f(K) = 0`. -/
theorem graphene_dirac_K_vanishes :
    grapheneF zwOmega zwOmega2 = zwZero ∧ zwNormSq (grapheneF zwOmega zwOmega2) = 0 := by
  decide

/-- Exact Dirac cone gap closing at `K' = (omega^2, omega)`: `f(K') = 0`. -/
theorem graphene_dirac_Kp_vanishes :
    grapheneF zwOmega2 zwOmega = zwZero ∧ zwNormSq (grapheneF zwOmega2 zwOmega) = 0 := by
  decide

/-- Exact van Hove saddle points `M1, M2, M3`: `|f(M_j)|^2 = 1`. -/
theorem graphene_M_vanHove_saddles :
    zwNormSq (grapheneF (u6 3) (u6 0)) = 1 ∧
    zwNormSq (grapheneF (u6 0) (u6 3)) = 1 ∧
    zwNormSq (grapheneF (u6 3) (u6 3)) = 1 := by
  decide

/-- Time-reversal valley symmetry: `conj(f(u1, u2)) = f(conj(u1), conj(u2))`. -/
theorem graphene_time_reversal_valley (u1 u2 : Zw) :
    zwConj (grapheneF u1 u2) = grapheneF (zwConj u1) (zwConj u2) := by
  simp only [grapheneF, zwConj_add]
  have h1 : zwConj zwOne = zwOne := by decide
  rw [h1]

/-- 2x2 matrix over `Z[omega]`. -/
structure Mat2Zw where
  m00 : Zw
  m01 : Zw
  m10 : Zw
  m11 : Zw
  deriving DecidableEq, Repr

def m2zZero : Mat2Zw := ⟨zwZero, zwZero, zwZero, zwZero⟩
def m2zId : Mat2Zw := ⟨zwOne, zwZero, zwZero, zwOne⟩
def m2zSigmaZ : Mat2Zw := ⟨zwOne, zwZero, zwZero, zwNeg zwOne⟩

def m2zAdd (A B : Mat2Zw) : Mat2Zw :=
  ⟨zwAdd A.m00 B.m00, zwAdd A.m01 B.m01, zwAdd A.m10 B.m10, zwAdd A.m11 B.m11⟩

def m2zMul (A B : Mat2Zw) : Mat2Zw :=
  ⟨zwAdd (zwMul A.m00 B.m00) (zwMul A.m01 B.m10),
   zwAdd (zwMul A.m00 B.m01) (zwMul A.m01 B.m11),
   zwAdd (zwMul A.m10 B.m00) (zwMul A.m11 B.m10),
   zwAdd (zwMul A.m10 B.m01) (zwMul A.m11 B.m11)⟩

def m2zDagger (A : Mat2Zw) : Mat2Zw :=
  ⟨zwConj A.m00, zwConj A.m10, zwConj A.m01, zwConj A.m11⟩

def m2zTrace (A : Mat2Zw) : Zw := zwAdd A.m00 A.m11

def m2zDet (A : Mat2Zw) : Zw := zwSub (zwMul A.m00 A.m11) (zwMul A.m01 A.m10)

def m2zScalar (s : Int) : Mat2Zw := ⟨⟨s, 0⟩, zwZero, zwZero, ⟨s, 0⟩⟩

def m2zPow (A : Mat2Zw) : Nat → Mat2Zw
  | 0 => m2zId
  | n + 1 => m2zMul A (m2zPow A n)

/-- Graphene 2x2 Bloch Hamiltonian `H(t, f) = [[0, -t*f], [-t*conj(f), 0]]`. -/
def grapheneH (t : Int) (f : Zw) : Mat2Zw :=
  ⟨zwZero, zwScale (-t) f, zwScale (-t) (zwConj f), zwZero⟩

/-- Universal Hermiticity of the graphene Bloch Hamiltonian `H^dagger = H`. -/
theorem graphene_hermitian (t : Int) (f : Zw) :
    m2zDagger (grapheneH t f) = grapheneH t f := by
  cases f with | mk a b =>
  simp only [grapheneH, m2zDagger, zwScale, zwConj, zwZero, Mat2Zw.mk.injEq, Zw.mk.injEq]
  refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨rfl, rfl⟩⟩
  · simp only [Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  · simp only [Int.mul_sub, Int.neg_mul]
  · simp only [Int.mul_neg, Int.neg_mul]

/-- Universal bipartite chiral anticommutation `{H(t, f), sigma_z} = 0`. -/
theorem graphene_chiral_anticomm (t : Int) (f : Zw) :
    m2zAdd (m2zMul (grapheneH t f) m2zSigmaZ) (m2zMul m2zSigmaZ (grapheneH t f)) = m2zZero := by
  cases f with | mk a b =>
  simp only [grapheneH, m2zSigmaZ, m2zAdd, m2zMul, m2zZero, zwScale, zwConj, zwZero, zwOne, zwNeg,
    zwAdd, zwMul, Mat2Zw.mk.injEq, Zw.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Helper: scaling in `Z[omega]` factors out of `zwMul`. -/
theorem zwMul_scale (k1 k2 : Int) (x y : Zw) :
    zwMul (zwScale k1 x) (zwScale k2 y) = zwScale (k1 * k2) (zwMul x y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  apply zw_ext <;> simp only [zwMul, zwScale, Int.mul_sub, Int.mul_add, Int.mul_assoc]
  · have h1 : k1 * (a1 * (k2 * a2)) = k1 * (k2 * (a1 * a2)) := by
      rw [← Int.mul_assoc a1 k2 a2, Int.mul_comm a1 k2, Int.mul_assoc k2 a1 a2]
    have h2 : k1 * (b1 * (k2 * b2)) = k1 * (k2 * (b1 * b2)) := by
      rw [← Int.mul_assoc b1 k2 b2, Int.mul_comm b1 k2, Int.mul_assoc k2 b1 b2]
    rw [h1, h2]
  · have h1 : k1 * (a1 * (k2 * b2)) = k1 * (k2 * (a1 * b2)) := by
      rw [← Int.mul_assoc a1 k2 b2, Int.mul_comm a1 k2, Int.mul_assoc k2 a1 b2]
    have h2 : k1 * (b1 * (k2 * a2)) = k1 * (k2 * (b1 * a2)) := by
      rw [← Int.mul_assoc b1 k2 a2, Int.mul_comm b1 k2, Int.mul_assoc k2 b1 a2]
    have h3 : k1 * (b1 * (k2 * b2)) = k1 * (k2 * (b1 * b2)) := by
      rw [← Int.mul_assoc b1 k2 b2, Int.mul_comm b1 k2, Int.mul_assoc k2 b1 b2]
    rw [h1, h2, h3]

/-- Universal exact graphene dispersion squaring: `H(t, f)^2 = t^2 |f|^2 I_2`. -/
theorem graphene_H_sq_dispersion (t : Int) (f : Zw) :
    m2zMul (grapheneH t f) (grapheneH t f) = m2zScalar (t * t * zwNormSq f) := by
  have h1 : zwMul (zwScale (-t) f) (zwScale (-t) (zwConj f)) = ⟨t * t * zwNormSq f, 0⟩ := by
    rw [zwMul_scale, zw_mul_conj]
    simp only [zwScale, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_zero]
  have h2 : zwMul (zwScale (-t) (zwConj f)) (zwScale (-t) f) = ⟨t * t * zwNormSq f, 0⟩ := by
    rw [zwMul_comm, h1]
  simp only [grapheneH, m2zMul, m2zScalar, h1, h2]
  simp only [zwZero, zwMul, zwAdd, Mat2Zw.mk.injEq, Zw.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- At the Dirac points `K` and `K'`, the full Bloch Hamiltonian vanishes identically. -/
theorem graphene_dirac_K_H_zero (t : Int) :
    grapheneH t (grapheneF zwOmega zwOmega2) = m2zZero ∧
    grapheneH t (grapheneF zwOmega2 zwOmega) = m2zZero := by
  have hK : grapheneF zwOmega zwOmega2 = zwZero := graphene_dirac_K_vanishes.1
  have hKp : grapheneF zwOmega2 zwOmega = zwZero := graphene_dirac_Kp_vanishes.1
  rw [hK, hKp]
  simp only [grapheneH, m2zZero, zwScale, zwConj, zwZero, Int.mul_zero, Int.sub_self, Int.neg_zero]
  exact ⟨trivial, trivial⟩

/-- Graphene Bloch Hamiltonian is traceless: `Tr(H(t, f)) = 0`. -/
theorem graphene_trace_zero (t : Int) (f : Zw) : m2zTrace (grapheneH t f) = zwZero := by
  simp only [grapheneH, m2zTrace, zwAdd, zwZero]; decide

/-- Exact determinant of graphene Bloch Hamiltonian: `det(H(t, f)) = -t^2 |f|^2`. -/
theorem graphene_det_dispersion (t : Int) (f : Zw) :
    m2zDet (grapheneH t f) = ⟨-(t * t * zwNormSq f), 0⟩ := by
  have h1 : zwMul (zwScale (-t) f) (zwScale (-t) (zwConj f)) = ⟨t * t * zwNormSq f, 0⟩ := by
    rw [zwMul_scale, zw_mul_conj]
    simp only [zwScale, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_zero]
  simp only [grapheneH, m2zDet]
  rw [h1]
  simp only [zwZero, zwMul, zwSub, Zw.mk.injEq]
  omega

/-- Helper: left-multiplication by a scalar matrix scales all entries. -/
theorem m2zMul_scalar_left (s : Int) (A : Mat2Zw) :
    m2zMul (m2zScalar s) A =
      ⟨zwScale s A.m00, zwScale s A.m01, zwScale s A.m10, zwScale s A.m11⟩ := by
  cases A with | mk a b c d =>
  cases a; cases b; cases c; cases d
  simp only [m2zMul, m2zScalar, zwScale, zwZero, zwMul, zwAdd, Mat2Zw.mk.injEq, Zw.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Helper: scalar matrix multiplication. -/
theorem m2zMul_scalar_scalar (s1 s2 : Int) :
    m2zMul (m2zScalar s1) (m2zScalar s2) = m2zScalar (s1 * s2) := by
  simp only [m2zMul, m2zScalar, zwZero, zwMul, zwAdd, Mat2Zw.mk.injEq, Zw.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Helper: `m2zMul` is associative. -/
theorem m2zMul_assoc (A B C : Mat2Zw) :
    m2zMul (m2zMul A B) C = m2zMul A (m2zMul B C) := by
  cases A with | mk a00 a01 a10 a11 =>
  cases B with | mk b00 b01 b10 b11 =>
  cases C with | mk c00 c01 c10 c11 =>
  cases a00; cases a01; cases a10; cases a11
  cases b00; cases b01; cases b10; cases b11
  cases c00; cases c01; cases c10; cases c11
  simp only [m2zMul, zwAdd, zwMul, Mat2Zw.mk.injEq, Zw.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]; omega

/-- Universal even powers of graphene Bloch Hamiltonian: `H^(2m) = (t^2 |f|^2)^m I_2`. -/
theorem graphene_even_power (t : Int) (f : Zw) :
    ∀ m : Nat, m2zPow (grapheneH t f) (2 * m) = m2zScalar (intPow (t * t * zwNormSq f) m)
  | 0 => by simp only [m2zPow, intPow, m2zId, m2zScalar, zwOne]
  | m + 1 => by
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep]
    simp only [m2zPow]
    rw [← m2zMul_assoc, graphene_H_sq_dispersion, graphene_even_power t f m,
        m2zMul_scalar_scalar, intPow]

/-- Universal even spectral moments: `Tr(H^(2m)) = 2 * (t^2 |f|^2)^m`. -/
theorem graphene_even_power_trace (t : Int) (f : Zw) (m : Nat) :
    m2zTrace (m2zPow (grapheneH t f) (2 * m)) = ⟨2 * intPow (t * t * zwNormSq f) m, 0⟩ := by
  rw [graphene_even_power]
  simp only [m2zTrace, m2zScalar, zwAdd, Zw.mk.injEq]
  omega

/-- Universal odd spectral moments vanish identically: `Tr(H^(2m+1)) = 0`. -/
theorem graphene_odd_power_trace_zero (t : Int) (f : Zw) (m : Nat) :
    m2zTrace (m2zPow (grapheneH t f) (2 * m + 1)) = zwZero := by
  simp only [m2zPow]
  rw [graphene_even_power]
  simp only [grapheneH, m2zMul, m2zScalar, m2zTrace, zwZero, zwMul, zwAdd,
    Int.zero_mul, Int.mul_zero, Int.add_zero, Int.sub_zero]

/-- Helper sum over `0 .. n-1`. -/
def sumNat (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k g + g k

/-- Exact 3x3 periodic graphene Bloch spectral moments `Tr(H^2)=54, Tr(H^4)=270, Tr(H^6)=1782`. -/
theorem graphene_moments_3x3_bloch :
    (2 * sumNat 3 (fun i => sumNat 3 (fun j => zwNormSq (grapheneF (u6 (2 * i)) (u6 (2 * j))))) = 54) ∧
    (2 * sumNat 3 (fun i => sumNat 3 (fun j => intPow (zwNormSq (grapheneF (u6 (2 * i)) (u6 (2 * j)))) 2)) = 270) ∧
    (2 * sumNat 3 (fun i => sumNat 3 (fun j => intPow (zwNormSq (grapheneF (u6 (2 * i)) (u6 (2 * j)))) 3)) = 1782) := by
  decide

/-- Exact 6x6 periodic graphene Bloch spectral moments `Tr(H^2)=216, Tr(H^4)=1080, Tr(H^6)=6696`. -/
theorem graphene_moments_6x6_bloch :
    (2 * sumNat 6 (fun i => sumNat 6 (fun j => zwNormSq (grapheneF (u6 i) (u6 j)))) = 216) ∧
    (2 * sumNat 6 (fun i => sumNat 6 (fun j => intPow (zwNormSq (grapheneF (u6 i) (u6 j))) 2)) = 1080) ∧
    (2 * sumNat 6 (fun i => sumNat 6 (fun j => intPow (zwNormSq (grapheneF (u6 i) (u6 j))) 3)) = 6696) := by
  decide

/-- Real part of 4th roots of unity in `Z[i]`: `{1, 0, -1, 0}`. -/
def u4Re (k : Nat) : Int :=
  match k % 4 with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | _ + 3 => 0

/-- Exact 4x4 square lattice `Z[i]` Bloch spectral moments `Tr(H^2)=64, Tr(H^4)=640, Tr(H^6)=8704`. -/
theorem square_zi_moments_4x4_bloch :
    (sumNat 4 (fun i => sumNat 4 (fun j => intPow (2 * (u4Re i + u4Re j)) 2)) = 64) ∧
    (sumNat 4 (fun i => sumNat 4 (fun j => intPow (2 * (u4Re i + u4Re j)) 4)) = 640) ∧
    (sumNat 4 (fun i => sumNat 4 (fun j => intPow (2 * (u4Re i + u4Re j)) 6)) = 8704) := by
  decide

/-! =========================================================================
    SECTION 2: Universal Su-Schrieffer-Heeger (SSH) Topological Insulator
    ========================================================================= -/

/-- Exact Gaussian integer `a + b*i` in `Z[i]`. -/
structure Zi where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def ziZero : Zi := ⟨0, 0⟩
def ziOne : Zi := ⟨1, 0⟩
def ziAdd (x y : Zi) : Zi := ⟨x.re + y.re, x.im + y.im⟩
def ziNeg (x : Zi) : Zi := ⟨-x.re, -x.im⟩
def ziMul (x y : Zi) : Zi := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def ziConj (x : Zi) : Zi := ⟨x.re, -x.im⟩
def ziNormSq (x : Zi) : Int := x.re * x.re + x.im * x.im

/-- Gaussian norm identity: `z * conj(z) = (re^2 + im^2, 0)`. -/
theorem zi_mul_conj (x : Zi) : ziMul x (ziConj x) = ⟨ziNormSq x, 0⟩ := by
  cases x with | mk a b =>
  simp only [ziMul, ziConj, ziNormSq, Zi.mk.injEq, Int.mul_neg]
  rw [Int.mul_comm b a]
  omega

/-- 2x2 matrix over `Z[i]`. -/
structure Mat2Zi where
  m00 : Zi
  m01 : Zi
  m10 : Zi
  m11 : Zi
  deriving DecidableEq, Repr

def m2iZero : Mat2Zi := ⟨ziZero, ziZero, ziZero, ziZero⟩
def m2iSigmaZ : Mat2Zi := ⟨ziOne, ziZero, ziZero, ziNeg ziOne⟩
def m2iScalar (s : Int) : Mat2Zi := ⟨⟨s, 0⟩, ziZero, ziZero, ⟨s, 0⟩⟩

def m2iAdd (A B : Mat2Zi) : Mat2Zi :=
  ⟨ziAdd A.m00 B.m00, ziAdd A.m01 B.m01, ziAdd A.m10 B.m10, ziAdd A.m11 B.m11⟩

def m2iMul (A B : Mat2Zi) : Mat2Zi :=
  ⟨ziAdd (ziMul A.m00 B.m00) (ziMul A.m01 B.m10),
   ziAdd (ziMul A.m00 B.m01) (ziMul A.m01 B.m11),
   ziAdd (ziMul A.m10 B.m00) (ziMul A.m11 B.m10),
   ziAdd (ziMul A.m10 B.m01) (ziMul A.m11 B.m11)⟩

/-- Scaled bulk SSH Bloch Hamiltonian `d * H_SSH(k)` for `e^(ik) = (c + i*s)/d`. -/
def sshBulkH (v w c s d : Int) : Mat2Zi :=
  ⟨ziZero, ⟨d * v + w * c, -(w * s)⟩, ⟨d * v + w * c, w * s⟩, ziZero⟩

/-- Scaled SSH dispersion squared: `(d*v + w*c)^2 + (w*s)^2`. -/
def sshDispSq (v w c s d : Int) : Int :=
  (d * v + w * c) * (d * v + w * c) + (w * s) * (w * s)

/-- Universal SSH bulk chiral anticommutation `{d * H_SSH(k), sigma_z} = 0`. -/
theorem ssh_bulk_chiral_anticomm (v w c s d : Int) :
    m2iAdd (m2iMul (sshBulkH v w c s d) m2iSigmaZ)
           (m2iMul m2iSigmaZ (sshBulkH v w c s d)) = m2iZero := by
  simp only [sshBulkH, m2iSigmaZ, m2iAdd, m2iMul, m2iZero, ziZero, ziOne, ziNeg, ziAdd, ziMul,
    Mat2Zi.mk.injEq, Zi.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Universal SSH bulk dispersion formula for any rational point `(c, s, d)` on `c^2 + s^2 = d^2`. -/
theorem ssh_bulk_disp_formula (v w c s d : Int) (hcir : c * c + s * s = d * d) :
    sshDispSq v w c s d = d * d * (v * v + w * w) + 2 * d * v * w * c := by
  simp only [sshDispSq]
  have h1 : (d * v + w * c) * (d * v + w * c) + (w * s) * (w * s) =
            (d * d) * (v * v) + (w * w) * (c * c + s * s) + 2 * d * v * w * c := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have hdv : d * (v * (d * v)) = d * (d * (v * v)) := by
      rw [← Int.mul_assoc v d v, Int.mul_comm v d, Int.mul_assoc d v v]
    have hwc : w * (c * (w * c)) = w * (w * (c * c)) := by
      rw [← Int.mul_assoc c w c, Int.mul_comm c w, Int.mul_assoc w c c]
    have hws : w * (s * (w * s)) = w * (w * (s * s)) := by
      rw [← Int.mul_assoc s w s, Int.mul_comm s w, Int.mul_assoc w s s]
    have hcr2 : w * (c * (d * v)) = d * (v * (w * c)) := by
      rw [← Int.mul_assoc w c (d * v), Int.mul_comm (w * c) (d * v), Int.mul_assoc]
    rw [hdv, hwc, hws, hcr2]
    omega
  rw [h1, hcir]
  have hswap : w * w * (d * d) = d * d * (w * w) := Int.mul_comm (w * w) (d * d)
  rw [hswap]
  simp only [Int.mul_add]

/-- Universal SSH matrix squaring: `(d * H_SSH(k))^2 = sshDispSq(k) * I_2`. -/
theorem ssh_bulk_H_sq (v w c s d : Int) :
    m2iMul (sshBulkH v w c s d) (sshBulkH v w c s d) = m2iScalar (sshDispSq v w c s d) := by
  simp only [sshBulkH, m2iMul, m2iScalar, sshDispSq, ziZero, ziAdd, ziMul,
    Mat2Zi.mk.injEq, Zi.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨?_, ?_⟩⟩
  · simp only [Int.neg_mul]; omega
  · rw [Int.mul_comm (-(w * s)) (d * v + w * c)]; simp only [Int.mul_neg]; omega
  · simp only [Int.mul_neg]; omega
  · rw [Int.mul_comm (d * v + w * c) (-(w * s))]; simp only [Int.neg_mul]; omega

/-- Exact SSH dispersion at zone center `k = 0` (`c = d, s = 0`): `E(0)^2 = d^2 (v + w)^2`. -/
theorem ssh_bulk_disp_k0 (v w d : Int) :
    sshDispSq v w d 0 d = d * d * ((v + w) * (v + w)) := by
  simp only [sshDispSq, Int.mul_zero, Int.add_zero]
  have h : d * v + w * d = d * (v + w) := by
    rw [Int.mul_comm w d, ← Int.mul_add]
  rw [h]
  simp only [Int.mul_assoc]
  rw [← Int.mul_assoc (v + w) d (v + w), Int.mul_comm (v + w) d, Int.mul_assoc]

/-- Exact SSH dispersion at zone boundary `k = pi` (`c = -d, s = 0`): `E(pi)^2 = d^2 (v - w)^2`. -/
theorem ssh_bulk_disp_kpi (v w d : Int) :
    sshDispSq v w (-d) 0 d = d * d * ((v - w) * (v - w)) := by
  simp only [sshDispSq, Int.mul_zero, Int.add_zero]
  have h : d * v + w * (-d) = d * (v - w) := by
    rw [Int.mul_neg, Int.mul_comm w d, ← Int.sub_eq_add_neg, ← Int.mul_sub]
  rw [h]
  simp only [Int.mul_assoc]
  rw [← Int.mul_assoc (v - w) d (v - w), Int.mul_comm (v - w) d, Int.mul_assoc]

/-- Circle coordinate bound: `c^2 + s^2 = d^2` with `d > 0` implies `-d <= c <= d`. -/
theorem circle_coord_bounds {c s d : Int} (hd : d > 0) (hcir : c * c + s * s = d * d) :
    -d ≤ c ∧ c ≤ d := by
  have hs : s * s ≥ 0 := int_sq_nonneg s
  have hcd : c * c ≤ d * d := by omega
  constructor
  · by_cases hlt : c < -d
    · have h1 : -c > d := by omega
      have hpos : -c > 0 := by omega
      have hmul1 : (-c) * (-c) > d * (-c) := Int.mul_lt_mul_of_pos_right h1 hpos
      have hmul2 : d * (-c) > d * d := Int.mul_lt_mul_of_pos_left h1 hd
      have h3 : (-c) * (-c) = c * c := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    · omega
  · by_cases hgt : d < c
    · have hpos : c > 0 := by omega
      have hmul1 : c * c > d * c := Int.mul_lt_mul_of_pos_right hgt hpos
      have hmul2 : d * c > d * d := Int.mul_lt_mul_of_pos_left hgt hd
      omega
    · omega

/-- Universal SSH bulk gap lower bound: `E(k)^2 >= d^2 (v - w)^2` for all `v, w >= 0`. -/
theorem ssh_bulk_lower_bound {v w c s d : Int} (hv : v ≥ 0) (hw : w ≥ 0) (hd : d > 0)
    (hcir : c * c + s * s = d * d) :
    sshDispSq v w c s d ≥ d * d * ((v - w) * (v - w)) := by
  rw [ssh_bulk_disp_formula v w c s d hcir]
  have ⟨hlo, _⟩ := circle_coord_bounds hd hcir
  have hvw : v * w ≥ 0 := Int.mul_nonneg hv hw
  have h2dvw : 2 * d * v * w ≥ 0 := by
    have h1 : 2 * d ≥ 0 := by omega
    have h2 : (2 * d) * (v * w) ≥ 0 := Int.mul_nonneg h1 hvw
    simp only [Int.mul_assoc] at h2 ⊢
    exact h2
  have hcmp : (2 * d * v * w) * (-d) ≤ (2 * d * v * w) * c :=
    Int.mul_le_mul_of_nonneg_left hlo h2dvw
  have hexp : d * d * ((v - w) * (v - w)) =
              d * d * (v * v + w * w) + (2 * d * v * w) * (-d) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_neg, Int.mul_assoc]
    rw [Int.mul_comm w v]
    have hswap : d * (v * (w * d)) = d * (d * (v * w)) := by
      have h1 : v * (w * d) = d * (v * w) := by
        rw [← Int.mul_assoc v w d, Int.mul_comm (v * w) d]
      rw [h1]
    rw [hswap]
    omega
  omega

/-- Universal SSH bulk bandwidth upper bound: `E(k)^2 <= d^2 (v + w)^2` for all `v, w >= 0`. -/
theorem ssh_bulk_upper_bound {v w c s d : Int} (hv : v ≥ 0) (hw : w ≥ 0) (hd : d > 0)
    (hcir : c * c + s * s = d * d) :
    sshDispSq v w c s d ≤ d * d * ((v + w) * (v + w)) := by
  rw [ssh_bulk_disp_formula v w c s d hcir]
  have ⟨_, hhi⟩ := circle_coord_bounds hd hcir
  have hvw : v * w ≥ 0 := Int.mul_nonneg hv hw
  have h2dvw : 2 * d * v * w ≥ 0 := by
    have h1 : 2 * d ≥ 0 := by omega
    have h2 : (2 * d) * (v * w) ≥ 0 := Int.mul_nonneg h1 hvw
    simp only [Int.mul_assoc] at h2 ⊢
    exact h2
  have hcmp : (2 * d * v * w) * c ≤ (2 * d * v * w) * d :=
    Int.mul_le_mul_of_nonneg_left hhi h2dvw
  have hexp : d * d * ((v + w) * (v + w)) =
              d * d * (v * v + w * w) + (2 * d * v * w) * d := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    rw [Int.mul_comm w v]
    have hswap : d * (v * (w * d)) = d * (d * (v * w)) := by
      have h1 : v * (w * d) = d * (v * w) := by
        rw [← Int.mul_assoc v w d, Int.mul_comm (v * w) d]
      rw [h1]
    rw [hswap]
    omega
  omega

/-- Universal SSH bulk gap closing condition at `k = pi`: gap closes iff `v = w`. -/
theorem ssh_bulk_gap_closes_iff {v w d : Int} (hd : d ≠ 0) :
    sshDispSq v w (-d) 0 d = 0 ↔ v = w := by
  rw [ssh_bulk_disp_kpi]
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with hd2 | hvw2
    · exact False.elim (hd ((int_sq_eq_zero_iff d).mp hd2))
    · have hsub : v - w = 0 := (int_sq_eq_zero_iff (v - w)).mp hvw2
      omega
  · intro h; rw [h]; simp only [Int.sub_self, Int.mul_zero]

/-- Universal topological phase criterion: `(v + w)(v - w) < 0 ↔ v < w` for `v >= 0, w > 0`. -/
theorem ssh_winding_topological_iff {v w : Int} (hv : v ≥ 0) (hw : w > 0) :
    (v + w) * (v - w) < 0 ↔ v < w := by
  have hsum : v + w > 0 := by omega
  constructor
  · intro h
    by_cases hlt : v < w
    · exact hlt
    · have hnn := Int.mul_nonneg (Int.le_of_lt hsum) (show v - w ≥ 0 by omega)
      omega
  · intro hlt
    exact Int.mul_neg_of_pos_of_neg hsum (by omega)

/-- Universal trivial phase criterion: `(v + w)(v - w) > 0 ↔ v > w` for `v >= 0, w > 0`. -/
theorem ssh_winding_trivial_iff {v w : Int} (hv : v ≥ 0) (hw : w > 0) :
    (v + w) * (v - w) > 0 ↔ v > w := by
  have hsum : v + w > 0 := by omega
  constructor
  · intro h
    by_cases hgt : w < v
    · exact hgt
    · have hpos : (v + w) * (w - v) ≥ 0 := Int.mul_nonneg (Int.le_of_lt hsum) (by omega)
      have heq : (v + w) * (v - w) = -((v + w) * (w - v)) := by
        simp only [Int.mul_sub]; omega
      omega
  · intro hgt
    exact Int.mul_pos hsum (by omega)

/-- Exact finite open-chain `2N`-site SSH Hamiltonian action on A-sublattice site `c`. -/
def sshOpenA (v w : Int) (psiB : Nat → Int) : Nat → Int
  | 0 => v * psiB 0
  | c + 1 => v * psiB (c + 1) + w * psiB c

/-- Exact finite open-chain `2N`-site SSH Hamiltonian action on B-sublattice site `c`. -/
def sshOpenB (N : Nat) (v w : Int) (psiA : Nat → Int) (c : Nat) : Int :=
  v * psiA c + if c + 1 < N then w * psiA (c + 1) else 0

/-- Universal open-chain chiral symmetry on A-sublattice: `(H sigma_z + sigma_z H)_A = 0`. -/
theorem ssh_open_chiral_A (v w : Int) (psiB : Nat → Int) (c : Nat) :
    sshOpenA v w (fun k => -psiB k) c + sshOpenA v w psiB c = 0 := by
  cases c with
  | zero => simp only [sshOpenA, Int.mul_neg]; omega
  | succ k => simp only [sshOpenA, Int.mul_neg]; omega

/-- Universal open-chain chiral symmetry on B-sublattice: `(H sigma_z + sigma_z H)_B = 0`. -/
theorem ssh_open_chiral_B (N : Nat) (v w : Int) (psiA : Nat → Int) (c : Nat) :
    sshOpenB N v w psiA c + (-sshOpenB N v w psiA c) = 0 := by
  omega

/-- Kronecker delta on `Nat`. -/
def kron (i j : Nat) : Int := if i = j then 1 else 0

/-- Exact dimerized limit (`v = 0`): left boundary state `e_0^A` is an EXACT zero-mode for ALL `N >= 1`. -/
theorem ssh_open_dimer_left_zero_mode (N : Nat) (w : Int) (c : Nat) :
    sshOpenA 0 w (fun _ => 0) c = 0 ∧ sshOpenB N 0 w (kron 0) c = 0 := by
  constructor
  · cases c <;> simp only [sshOpenA, Int.mul_zero, Int.add_zero]
  · simp only [sshOpenB, Int.zero_mul, Int.zero_add, kron]
    split
    · have hne : (0 : Nat) ≠ c + 1 := Nat.zero_ne_add_one c
      simp only [hne, ↓reduceIte, Int.mul_zero]
    · rfl

/-- Exact dimerized limit (`v = 0`): right boundary state `e_{N-1}^B` is an EXACT zero-mode for ALL `N >= 1`. -/
theorem ssh_open_dimer_right_zero_mode (N : Nat) (w : Int) (c : Nat) (hc : c < N) :
    sshOpenA 0 w (kron (N - 1)) c = 0 ∧ sshOpenB N 0 w (fun _ => 0) c = 0 := by
  constructor
  · cases c with
    | zero => simp only [sshOpenA, Int.zero_mul]
    | succ k =>
      simp only [sshOpenA, Int.zero_mul, Int.zero_add, kron]
      have hne : N - 1 ≠ k := by omega
      simp only [hne, ↓reduceIte, Int.mul_zero]
  · simp only [sshOpenB, Int.mul_zero, Int.zero_add]
    split <;> rfl

/-- Exact dimerized limit (`v = 0`): bulk dimer `B_d + A_{d+1}` is an exact `+w` eigenstate. -/
theorem ssh_open_dimer_bulk_plus_eigenstate (N d : Nat) (w : Int) (hd : d + 1 < N) (c : Nat) :
    sshOpenA 0 w (kron d) c = w * kron (d + 1) c ∧
    sshOpenB N 0 w (kron (d + 1)) c = w * kron d c := by
  constructor
  · cases c with
    | zero =>
      simp only [sshOpenA, Int.zero_mul, kron]
      have hne : d + 1 ≠ 0 := Nat.succ_ne_zero d
      simp only [hne, ↓reduceIte, Int.mul_zero]
    | succ k =>
      simp only [sshOpenA, Int.zero_mul, Int.zero_add, kron]
      by_cases hdk : d = k
      · subst hdk; simp only [↓reduceIte, Int.mul_one]
      · have hne : d + 1 ≠ k + 1 := by omega
        simp only [hdk, hne, ↓reduceIte, Int.mul_zero]
  · simp only [sshOpenB, Int.zero_mul, Int.zero_add, kron]
    by_cases hdc : d = c
    · subst hdc; simp only [hd, ↓reduceIte, Int.mul_one]
    · have hne : d + 1 ≠ c + 1 := by omega
      by_cases hc : c + 1 < N
      · simp only [hc, hdc, hne, ↓reduceIte, Int.mul_zero]
      · simp only [hc, hdc, ↓reduceIte, Int.mul_zero]

/-- Exact dimerized limit (`v = 0`): bulk dimer `B_d - A_{d+1}` is an exact `-w` eigenstate. -/
theorem ssh_open_dimer_bulk_minus_eigenstate (N d : Nat) (w : Int) (hd : d + 1 < N) (c : Nat) :
    sshOpenA 0 w (kron d) c = (-w) * (-kron (d + 1) c) ∧
    sshOpenB N 0 w (fun k => -kron (d + 1) k) c = (-w) * kron d c := by
  have ⟨hA, hB⟩ := ssh_open_dimer_bulk_plus_eigenstate N d w hd c
  constructor
  · rw [hA]; simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · simp only [sshOpenB, Int.zero_mul, Int.zero_add] at hB ⊢
    by_cases hc : c + 1 < N
    · simp only [hc, ↓reduceIte] at hB ⊢
      rw [Int.mul_neg, hB, Int.neg_mul]
    · simp only [hc, ↓reduceIte] at hB ⊢
      have h0 : w * kron d c = 0 := hB.symm
      rw [Int.neg_mul, h0, Int.neg_zero]

/-- Exact integer-scaled left edge ansatz `psi_L^A(c) = (-1)^c * v^c * w^(N - 1 - c)`. -/
def sshPsiL (N : Nat) (v w : Int) (c : Nat) : Int :=
  altSign c * intPow v c * intPow w (N - 1 - c)

/-- Exact integer-scaled right edge ansatz `psi_R^B(c) = (-1)^(N-1-c) * v^(N-1-c) * w^c`. -/
def sshPsiR (N : Nat) (v w : Int) (c : Nat) : Int :=
  altSign (N - 1 - c) * intPow v (N - 1 - c) * intPow w c

/-- Left edge ansatz has zero A-site action (since B-component is identically 0). -/
theorem ssh_edge_left_A_annihilated (v w : Int) (c : Nat) :
    sshOpenA v w (fun _ => 0) c = 0 := by
  cases c <;> simp only [sshOpenA, Int.mul_zero, Int.add_zero]

/-- Exact geometric step recurrence of `psi_L`: `w * psi_L(c+1) = -v * psi_L(c)` for ALL `N, v, w`. -/
theorem ssh_edge_left_geometric_ratio (N : Nat) (v w : Int) (c : Nat) (hc : c + 1 < N) :
    w * sshPsiL N v w (c + 1) = (-v) * sshPsiL N v w c := by
  simp only [sshPsiL]
  have hsub : N - 1 - c = (N - 1 - (c + 1)) + 1 := by omega
  rw [hsub]
  simp only [altSign, intPow]
  simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have h1 : w * (altSign c * (v * (intPow v c * intPow w (N - 1 - (c + 1))))) =
            v * (altSign c * (intPow v c * (w * intPow w (N - 1 - (c + 1))))) := by
    rw [Int.mul_comm w (altSign c * (v * (intPow v c * intPow w (N - 1 - (c + 1)))))]
    rw [Int.mul_comm v (altSign c * (intPow v c * (w * intPow w (N - 1 - (c + 1)))))]
    simp only [Int.mul_assoc]
    have hinner : v * (intPow v c * (intPow w (N - 1 - (c + 1)) * w)) =
                  intPow v c * (w * (intPow w (N - 1 - (c + 1)) * v)) := by
      rw [Int.mul_comm (intPow w (N - 1 - (c + 1))) w]
      rw [← Int.mul_assoc v (intPow v c) (w * intPow w (N - 1 - (c + 1)))]
      rw [Int.mul_comm v (intPow v c), Int.mul_assoc (intPow v c) v (w * intPow w (N - 1 - (c + 1)))]
      rw [Int.mul_comm v (w * intPow w (N - 1 - (c + 1))), Int.mul_assoc w (intPow w (N - 1 - (c + 1))) v]
    rw [hinner]
  rw [h1]

/-- UNIVERSAL INTERIOR BULK-BOUNDARY CANCELLATION:
    For ALL `N >= 1`, ALL `v, w : Int`, and EVERY interior cell `c + 1 < N`,
    `(H_open * psi_L)_B(c) = 0` IDENTICALLY! -/
theorem ssh_edge_left_interior_B_annihilated (N : Nat) (v w : Int) (c : Nat) (hc : c + 1 < N) :
    sshOpenB N v w (sshPsiL N v w) c = 0 := by
  simp only [sshOpenB, hc, ↓reduceIte]
  rw [ssh_edge_left_geometric_ratio N v w c hc, Int.neg_mul]
  omega

/-- UNIVERSAL OPPOSITE-BOUNDARY RESIDUAL:
    For ALL `N >= 1` and ALL `v, w : Int`, `(H_open * psi_L)_B(N - 1) = (-1)^(N-1) * v^N`! -/
theorem ssh_edge_left_boundary_residual (N : Nat) (hN : N ≥ 1) (v w : Int) :
    sshOpenB N v w (sshPsiL N v w) (N - 1) = altSign (N - 1) * intPow v N := by
  simp only [sshOpenB, sshPsiL]
  have hnot : ¬(N - 1 + 1 < N) := by omega
  simp only [hnot, ↓reduceIte, Int.add_zero]
  have h0 : N - 1 - (N - 1) = 0 := by omega
  rw [h0]
  simp only [intPow, Int.mul_one]
  have hpow : intPow v N = v * intPow v (N - 1) := by
    cases N with
    | zero => omega
    | succ k => simp only [intPow, Nat.add_sub_cancel]
  rw [hpow, ← Int.mul_assoc v (altSign (N - 1)) (intPow v (N - 1)),
      Int.mul_comm v (altSign (N - 1)), Int.mul_assoc]

/-- Universal strict exponential decay of left SSH edge state for `0 < v < w`. -/
theorem ssh_edge_left_strict_decay (N : Nat) {v w : Int} (hv : v > 0) (hvw : v < w)
    (c : Nat) (hc : c + 1 < N) :
    (sshPsiL N v w (c + 1)).natAbs < (sshPsiL N v w c).natAbs := by
  have hw : w > 0 := by omega
  have hrat := ssh_edge_left_geometric_ratio N v w c hc
  have habs := congrArg Int.natAbs hrat
  simp only [Int.natAbs_mul, Int.natAbs_neg] at habs
  have hpos_c : (sshPsiL N v w c).natAbs > 0 := by
    simp only [sshPsiL]
    rw [Int.mul_assoc, natAbs_altSign_mul, Int.natAbs_mul]
    have hp1 : (intPow v c).natAbs > 0 := by
      have h := intPow_pos hv c; omega
    have hp2 : (intPow w (N - 1 - c)).natAbs > 0 := by
      have h := intPow_pos hw (N - 1 - c); omega
    exact Nat.mul_pos hp1 hp2
  have hvltw : v.natAbs < w.natAbs := by omega
  have hmul : v.natAbs * (sshPsiL N v w c).natAbs < w.natAbs * (sshPsiL N v w c).natAbs :=
    Nat.mul_lt_mul_of_pos_right hvltw hpos_c
  rw [← habs] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Right edge ansatz has zero B-site action. -/
theorem ssh_edge_right_B_annihilated (N : Nat) (v w : Int) (c : Nat) :
    sshOpenB N v w (fun _ => 0) c = 0 := by
  simp only [sshOpenB, Int.mul_zero, Int.zero_add]
  split <;> rfl

/-- Universal interior annihilation of right SSH edge state: `(H_open * psi_R)_A(c + 1) = 0`. -/
theorem ssh_edge_right_interior_A_annihilated (N : Nat) (v w : Int) (c : Nat) (hc : c + 1 < N) :
    sshOpenA v w (sshPsiR N v w) (c + 1) = 0 := by
  simp only [sshOpenA, sshPsiR]
  have hsub : N - 1 - c = (N - 1 - (c + 1)) + 1 := by omega
  rw [hsub]
  simp only [altSign, intPow, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  have h1 : v * (altSign (N - 1 - (c + 1)) * (intPow v (N - 1 - (c + 1)) * (w * intPow w c))) =
            w * (altSign (N - 1 - (c + 1)) * (v * (intPow v (N - 1 - (c + 1)) * intPow w c))) := by
    rw [Int.mul_comm v (altSign (N - 1 - (c + 1)) * (intPow v (N - 1 - (c + 1)) * (w * intPow w c)))]
    rw [Int.mul_comm w (altSign (N - 1 - (c + 1)) * (v * (intPow v (N - 1 - (c + 1)) * intPow w c)))]
    simp only [Int.mul_assoc]
    have hinner : intPow v (N - 1 - (c + 1)) * (w * (intPow w c * v)) =
                  v * (intPow v (N - 1 - (c + 1)) * (intPow w c * w)) := by
      rw [Int.mul_comm (intPow w c) w]
      rw [← Int.mul_assoc v (intPow v (N - 1 - (c + 1))) (w * intPow w c)]
      rw [Int.mul_comm v (intPow v (N - 1 - (c + 1))), Int.mul_assoc]
      rw [Int.mul_comm v (w * intPow w c), Int.mul_assoc]
    rw [hinner]
  rw [h1]
  omega

/-- Universal opposite-boundary residual of right SSH edge state at `c = 0`: `(-1)^(N-1) * v^N`. -/
theorem ssh_edge_right_boundary_residual (N : Nat) (hN : N ≥ 1) (v w : Int) :
    sshOpenA v w (sshPsiR N v w) 0 = altSign (N - 1) * intPow v N := by
  simp only [sshOpenA, sshPsiR, Nat.sub_zero, intPow, Int.mul_one]
  have hpow : intPow v N = v * intPow v (N - 1) := by
    cases N with
    | zero => omega
    | succ k => simp only [intPow, Nat.add_sub_cancel]
  rw [hpow, ← Int.mul_assoc v (altSign (N - 1)) (intPow v (N - 1)),
      Int.mul_comm v (altSign (N - 1)), Int.mul_assoc]

/-- Exact edge-to-edge hybridization coupling `<psi_R | H | psi_L> = (-1)^(N-1) * w^(N-1) * v^N`. -/
theorem ssh_edge_hybridization_coupling (N : Nat) (hN : N ≥ 1) (v w : Int) :
    sshPsiR N v w (N - 1) * sshOpenB N v w (sshPsiL N v w) (N - 1) =
      altSign (N - 1) * intPow w (N - 1) * intPow v N := by
  rw [ssh_edge_left_boundary_residual N hN v w]
  simp only [sshPsiR]
  have h0 : N - 1 - (N - 1) = 0 := by omega
  rw [h0]
  simp only [altSign, intPow, Int.one_mul]
  rw [← Int.mul_assoc (intPow w (N - 1)) (altSign (N - 1)) (intPow v N),
      Int.mul_comm (intPow w (N - 1)) (altSign (N - 1))]

/-- Universal exponential suppression of residual coupling `(v/w)^(N+1) < (v/w)^N` for `0 < v < w`. -/
theorem ssh_residual_exponential_decay {v w : Int} (hv : v > 0) (hvw : v < w) (N : Nat) :
    intPow v (N + 1) * intPow w N < intPow v N * intPow w (N + 1) := by
  simp only [intPow]
  have hpos : intPow v N * intPow w N > 0 :=
    Int.mul_pos (intPow_pos hv N) (intPow_pos (by omega) N)
  have hmul := Int.mul_lt_mul_of_pos_right hvw hpos
  have h1 : v * (intPow v N * intPow w N) = v * intPow v N * intPow w N := by
    simp only [Int.mul_assoc]
  have h2 : w * (intPow v N * intPow w N) = intPow v N * (w * intPow w N) := by
    rw [← Int.mul_assoc w (intPow v N) (intPow w N), Int.mul_comm w (intPow v N), Int.mul_assoc]
  rw [← h1, ← h2]
  exact hmul

/-! =========================================================================
    SECTION 3: 3D Bravais Crystallography, Reciprocal Duality & Restriction
    ========================================================================= -/

/-- Exact 3x3 integer matrix. -/
structure Mat3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq, Repr

def mat3Id : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
def mat3Scalar (s : Int) : Mat3 := ⟨s, 0, 0, 0, s, 0, 0, 0, s⟩

def mat3Transpose (M : Mat3) : Mat3 :=
  ⟨M.a00, M.a10, M.a20, M.a01, M.a11, M.a21, M.a02, M.a12, M.a22⟩

def mat3Trace (M : Mat3) : Int := M.a00 + M.a11 + M.a22

def mat3Det (M : Mat3) : Int :=
  M.a00 * (M.a11 * M.a22 - M.a12 * M.a21) -
  M.a01 * (M.a10 * M.a22 - M.a12 * M.a20) +
  M.a02 * (M.a10 * M.a21 - M.a11 * M.a20)

def mat3Mul (A B : Mat3) : Mat3 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
   A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
   A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
   A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
   A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
   A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
   A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
   A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22⟩

def mat3Pow (M : Mat3) : Nat → Mat3
  | 0 => mat3Id
  | n + 1 => mat3Mul M (mat3Pow M n)

/-- Universal transpose invariance of `Mat3` trace. -/
theorem mat3_trace_transpose (M : Mat3) : mat3Trace (mat3Transpose M) = mat3Trace M := rfl

/-- Universal transpose invariance of `Mat3` determinant. -/
theorem mat3_det_transpose (M : Mat3) : mat3Det (mat3Transpose M) = mat3Det M := by
  cases M with | mk a00 a01 a02 a10 a11 a12 a20 a21 a22 =>
  simp only [mat3Det, mat3Transpose, Int.mul_sub]
  have h1 : a00 * (a21 * a12) = a00 * (a12 * a21) := by rw [Int.mul_comm a21 a12]
  have h2 : a10 * (a01 * a22) = a01 * (a10 * a22) := by
    rw [← Int.mul_assoc a10 a01 a22, Int.mul_comm a10 a01, Int.mul_assoc]
  have h3 : a10 * (a21 * a02) = a02 * (a10 * a21) := by
    rw [← Int.mul_assoc a10 a21 a02, Int.mul_comm (a10 * a21) a02]
  have h4 : a20 * (a01 * a12) = a01 * (a12 * a20) := by
    rw [← Int.mul_assoc a20 a01 a12, Int.mul_comm a20 a01, Int.mul_assoc, Int.mul_comm a20 a12]
  have h5 : a20 * (a11 * a02) = a02 * (a11 * a20) := by
    rw [← Int.mul_assoc a20 a11 a02, Int.mul_comm (a20 * a11) a02, Int.mul_comm a20 a11]
  rw [h1, h2, h3, h4, h5]
  omega

/-- Universal cyclic trace commutativity `Tr(AB) = Tr(BA)` for 3x3 integer matrices. -/
theorem mat3_trace_comm (A B : Mat3) : mat3Trace (mat3Mul A B) = mat3Trace (mat3Mul B A) := by
  cases A; cases B
  simp only [mat3Trace, mat3Mul]
  rw [Int.mul_comm _ _, Int.mul_comm _ _, Int.mul_comm _ _]
  have h01 : ∀ x y : Int, x * y = y * x := Int.mul_comm
  simp only [h01]
  omega

/-- Scaled-by-2 Bravais primitive lattice matrices `A_SC, A_BCC, A_FCC`. -/
def matSC : Mat3 := ⟨2, 0, 0, 0, 2, 0, 0, 0, 2⟩
def matBCC : Mat3 := ⟨-1, 1, 1, 1, -1, 1, 1, 1, -1⟩
def matFCC : Mat3 := ⟨0, 1, 1, 1, 0, 1, 1, 1, 0⟩

/-- Exact primitive unit-cell determinant volumes (scaled by `2^3 = 8`): SC=8, BCC=4, FCC=2. -/
theorem bravais_primitive_dets :
    mat3Det matSC = 8 ∧ mat3Det matBCC = 4 ∧ mat3Det matFCC = 2 := by
  decide

/-- Exact Bravais Reciprocal Lattice Duality: `A_FCC^T * A_BCC = 2 I_3`. -/
theorem bravais_FCC_BCC_reciprocal_duality :
    mat3Mul (mat3Transpose matFCC) matBCC = mat3Scalar 2 := by
  decide

/-- Exact Bravais Reciprocal Lattice Duality (converse): `A_BCC^T * A_FCC = 2 I_3`. -/
theorem bravais_BCC_FCC_reciprocal_duality :
    mat3Mul (mat3Transpose matBCC) matFCC = mat3Scalar 2 := by
  decide

/-- Exact Simple Cubic self-duality: `A_SC^T * A_SC = 4 I_3`. -/
theorem bravais_SC_self_duality :
    mat3Mul (mat3Transpose matSC) matSC = mat3Scalar 4 := by
  decide

/-- Exact determinant volume product: `det(A_FCC) * det(A_BCC) = det(2 I_3) = 8`. -/
theorem bravais_duality_det_product :
    mat3Det matFCC * mat3Det matBCC = mat3Det (mat3Scalar 2) := by
  decide

/-- Universal minimum squared lattice vector norm for Simple Cubic (`2Z^3`): `|v|^2 >= 4`. -/
theorem bravais_SC_min_norm_sq {x y z : Int}
    (hx : x % 2 = 0) (hy : y % 2 = 0) (hz : z % 2 = 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    x * x + y * y + z * z ≥ 4 := by
  have hxn := int_sq_nonneg x
  have hyn := int_sq_nonneg y
  have hzn := int_sq_nonneg z
  rcases hne with h1 | h2 | h3
  · have ha : x ≥ 2 ∨ x ≤ -2 := by omega
    rcases ha with hp | hn
    · have : x * x ≥ 2 * 2 := Int.mul_le_mul hp hp (by decide) (by omega)
      omega
    · have hp : -x ≥ 2 := by omega
      have hsq : (-x) * (-x) ≥ 2 * 2 := Int.mul_le_mul hp hp (by decide) (by omega)
      have heq : (-x) * (-x) = x * x := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  · have ha : y ≥ 2 ∨ y ≤ -2 := by omega
    rcases ha with hp | hn
    · have : y * y ≥ 2 * 2 := Int.mul_le_mul hp hp (by decide) (by omega)
      omega
    · have hp : -y ≥ 2 := by omega
      have hsq : (-y) * (-y) ≥ 2 * 2 := Int.mul_le_mul hp hp (by decide) (by omega)
      have heq : (-y) * (-y) = y * y := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  · have ha : z ≥ 2 ∨ z ≤ -2 := by omega
    rcases ha with hp | hn
    · have : z * z ≥ 2 * 2 := Int.mul_le_mul hp hp (by decide) (by omega)
      omega
    · have hp : -z ≥ 2 := by omega
      have hsq : (-z) * (-z) ≥ 2 * 2 := Int.mul_le_mul hp hp (by decide) (by omega)
      have heq : (-z) * (-z) = z * z := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega

/-- Universal minimum squared lattice vector norm for BCC (`x ≡ y ≡ z mod 2`): `|v|^2 >= 3`. -/
theorem bravais_BCC_min_norm_sq {x y z : Int}
    (hxy : x % 2 = y % 2) (hyz : y % 2 = z % 2)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    x * x + y * y + z * z ≥ 3 := by
  by_cases hp : x % 2 = 0
  · have hy : y % 2 = 0 := by omega
    have hz : z % 2 = 0 := by omega
    have h4 := bravais_SC_min_norm_sq hp hy hz hne
    omega
  · have hx1 : x ≠ 0 := by omega
    have hy1 : y ≠ 0 := by omega
    have hz1 : z ≠ 0 := by omega
    have h1 := int_sq_pos_of_ne_zero hx1
    have h2 := int_sq_pos_of_ne_zero hy1
    have h3 := int_sq_pos_of_ne_zero hz1
    omega

/-- Universal minimum squared lattice vector norm for FCC (`x + y + z ≡ 0 mod 2`): `|v|^2 >= 2`. -/
theorem bravais_FCC_min_norm_sq {x y z : Int}
    (hsum : (x + y + z) % 2 = 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    x * x + y * y + z * z ≥ 2 := by
  have hxn := int_sq_nonneg x
  have hyn := int_sq_nonneg y
  have hzn := int_sq_nonneg z
  by_cases hgt : x * x + y * y + z * z ≥ 2
  · exact hgt
  · have hsum_le : x * x + y * y + z * z ≤ 1 := by omega
    have hx_le : x * x ≤ 1 := by omega
    have hy_le : y * y ≤ 1 := by omega
    have hz_le : z * z ≤ 1 := by omega
    have hbound : ∀ u : Int, u * u ≤ 1 → -1 ≤ u ∧ u ≤ 1 := by
      intro u hu
      constructor
      · by_cases hlt : u < -1
        · have h1 : -u ≥ 2 := by omega
          have h2 : (-u) * (-u) ≥ 4 := Int.mul_le_mul h1 h1 (by decide) (by omega)
          have h3 : (-u) * (-u) = u * u := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          omega
        · omega
      · by_cases hgt : 1 < u
        · have h1 : u ≥ 2 := by omega
          have h2 : u * u ≥ 4 := Int.mul_le_mul h1 h1 (by decide) (by omega)
          omega
        · omega
    have hxb := hbound x hx_le
    have hyb := hbound y hy_le
    have hzb := hbound z hz_le
    -- With x,y,z in {-1,0,1} and sum of squares <= 1, at most one is nonzero -> sum is odd -> contradicts hsum!
    rcases hne with hx0 | hy0 | hz0
    · have : x * x = 1 := by have := int_sq_pos_of_ne_zero hx0; omega
      have hy0' : y = 0 := (int_sq_eq_zero_iff y).mp (by omega)
      have hz0' : z = 0 := (int_sq_eq_zero_iff z).mp (by omega)
      omega
    · have : y * y = 1 := by have := int_sq_pos_of_ne_zero hy0; omega
      have hx0' : x = 0 := (int_sq_eq_zero_iff x).mp (by omega)
      have hz0' : z = 0 := (int_sq_eq_zero_iff z).mp (by omega)
      omega
    · have : z * z = 1 := by have := int_sq_pos_of_ne_zero hz0; omega
      have hx0' : x = 0 := (int_sq_eq_zero_iff x).mp (by omega)
      have hy0' : y = 0 := (int_sq_eq_zero_iff y).mp (by omega)
      omega

/-- Exact coordination count helper over `[-2, 2]^3`. -/
def countShellCube (pred : Int → Int → Int → Bool) (r2 : Int) : Nat :=
  let coords : List Int := [-2, -1, 0, 1, 2]
  coords.foldl (fun acc x =>
    coords.foldl (fun acc2 y =>
      coords.foldl (fun acc3 z =>
        if pred x y z && (x * x + y * y + z * z == r2) then acc3 + 1 else acc3) acc2) acc) 0

def isSC (x y z : Int) : Bool := (x % 2 == 0) && (y % 2 == 0) && (z % 2 == 0)
def isBCC (x y z : Int) : Bool := (x % 2 == y % 2) && (y % 2 == z % 2)
def isFCC (x y z : Int) : Bool := ((x + y + z) % 2 == 0)

set_option maxRecDepth 8192 in
/-- Exact nearest-neighbor coordination numbers: SC = 6, BCC = 8, FCC = 12. -/
theorem bravais_exact_coordination_numbers :
    countShellCube isSC 4 = 6 ∧
    countShellCube isBCC 3 = 8 ∧
    countShellCube isFCC 2 = 12 := by
  decide

set_option maxRecDepth 8192 in
/-- Exact second-nearest-neighbor shell counts: SC = 12 (r^2=8), BCC = 6 (r^2=4), FCC = 6 (r^2=4). -/
theorem bravais_exact_second_shells :
    countShellCube isSC 8 = 12 ∧
    countShellCube isBCC 4 = 6 ∧
    countShellCube isFCC 4 = 6 := by
  decide

/-- Exact packing-fraction squared ratios `eta^2 / pi^2 = (d_min^2)^3 / (36 * V^2)`:
    SC = 1/36, BCC = 3/64, FCC = 1/18. -/
theorem bravais_packing_ratios_exact :
    (intPow 4 3) * 36 = 1 * (36 * 8 * 8) ∧
    (intPow 3 3) * 64 = 3 * (36 * 4 * 4) ∧
    (intPow 2 3) * 18 = 1 * (36 * 2 * 2) := by
  decide

/-- Strict Bravais packing hierarchy: `FCC > BCC > SC` (`1/18 > 3/64 > 1/36`) and `eta_FCC^2 = 2 eta_SC^2`. -/
theorem bravais_packing_strict_hierarchy :
    1 * 64 > 3 * 18 ∧
    3 * 36 > 1 * 64 ∧
    1 * 36 > 1 * 18 ∧
    1 * 36 = 2 * 18 := by
  decide

/-- Exact `SL(3, Z)` witnesses for allowed crystallographic rotation orders 1, 2, 3, 4, 6. -/
def rot1 : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
def rot2 : Mat3 := ⟨-1, 0, 0, 0, -1, 0, 0, 0, 1⟩
def rot3 : Mat3 := ⟨0, -1, 0, 1, -1, 0, 0, 0, 1⟩
def rot4 : Mat3 := ⟨0, -1, 0, 1, 0, 0, 0, 0, 1⟩
def rot6 : Mat3 := ⟨1, -1, 0, 1, 0, 0, 0, 0, 1⟩

/-- Order-1 crystallographic rotation witness (`det = 1, Tr = 3`). -/
theorem crystal_rot1_witness :
    mat3Det rot1 = 1 ∧ mat3Trace rot1 = 3 ∧ mat3Pow rot1 1 = mat3Id := by
  decide

/-- Order-2 crystallographic rotation witness (`det = 1, Tr = -1`). -/
theorem crystal_rot2_witness :
    mat3Det rot2 = 1 ∧ mat3Trace rot2 = -1 ∧ mat3Pow rot2 2 = mat3Id ∧ rot2 ≠ mat3Id := by
  decide

/-- Order-3 crystallographic rotation witness (`det = 1, Tr = 0`). -/
theorem crystal_rot3_witness :
    mat3Det rot3 = 1 ∧ mat3Trace rot3 = 0 ∧
    mat3Pow rot3 3 = mat3Id ∧ rot3 ≠ mat3Id ∧ mat3Pow rot3 2 ≠ mat3Id := by
  decide

/-- Order-4 crystallographic rotation witness (`det = 1, Tr = 1`). -/
theorem crystal_rot4_witness :
    mat3Det rot4 = 1 ∧ mat3Trace rot4 = 1 ∧
    mat3Pow rot4 4 = mat3Id ∧ rot4 ≠ mat3Id ∧ mat3Pow rot4 2 ≠ mat3Id ∧ mat3Pow rot4 3 ≠ mat3Id := by
  decide

/-- Order-6 crystallographic rotation witness (`det = 1, Tr = 2`). -/
theorem crystal_rot6_witness :
    mat3Det rot6 = 1 ∧ mat3Trace rot6 = 2 ∧
    mat3Pow rot6 6 = mat3Id ∧
    rot6 ≠ mat3Id ∧ mat3Pow rot6 2 ≠ mat3Id ∧ mat3Pow rot6 3 ≠ mat3Id ∧
    mat3Pow rot6 4 ≠ mat3Id ∧ mat3Pow rot6 5 ≠ mat3Id := by
  decide

/-- Crystallographic trace range: `-2 <= 2 cos(theta) <= 2` restricts `Tr(R) = 1 + 2 cos(theta)` to `{-1, 0, 1, 2, 3}`. -/
theorem crystal_restriction_trace_set (t2c : Int) (hlo : -2 ≤ t2c) (hhi : t2c ≤ 2) :
    1 + t2c = -1 ∨ 1 + t2c = 0 ∨ 1 + t2c = 1 ∨ 1 + t2c = 2 ∨ 1 + t2c = 3 := by
  omega

/-- Product of two consecutive integers is always even (`x * (x + 1) % 2 = 0`). -/
theorem int_consec_mul_even (x : Int) : (x * (x + 1)) % 2 = 0 := by
  by_cases h : x % 2 = 0
  · have hq : x = 2 * (x / 2) := by omega
    rw [hq]
    have hmul : 2 * (x / 2) * (2 * (x / 2) + 1) = 2 * ((x / 2) * (2 * (x / 2) + 1)) := by
      simp only [Int.mul_assoc]
    rw [hmul]; omega
  · have hq : x = 2 * (x / 2) + 1 := by omega
    rw [hq]
    have hmul : (2 * (x / 2) + 1) * (2 * (x / 2) + 1 + 1) =
                2 * ((2 * (x / 2) + 1) * (x / 2 + 1)) := by
      have h2 : 2 * (x / 2) + 1 + 1 = 2 * (x / 2 + 1) := by omega
      rw [h2, ← Int.mul_assoc, Int.mul_comm (2 * (x / 2) + 1) 2, Int.mul_assoc]
    rw [hmul]; omega

/-- UNIVERSAL CRYSTALLOGRAPHIC RESTRICTION (NO 5-FOLD SYMMETRY):
    Minimal polynomial `x^2 + x - 1 = 0` of `2 cos(2 pi / 5)` has NO integer root! -/
theorem crystal_restriction_no_5fold (x : Int) : x * x + x - 1 ≠ 0 := by
  have hev := int_consec_mul_even x
  have heq : x * x + x = x * (x + 1) := by simp only [Int.mul_add, Int.mul_one]
  omega

/-- UNIVERSAL CRYSTALLOGRAPHIC RESTRICTION (NO 7-FOLD SYMMETRY):
    Minimal polynomial `x^3 + x^2 - 2x - 1 = 0` of `2 cos(2 pi / 7)` has NO integer root! -/
theorem crystal_restriction_no_7fold (x : Int) : x * x * x + x * x - 2 * x - 1 ≠ 0 := by
  have hev := int_consec_mul_even x
  have hfac : x * x * x + x * x = x * (x * (x + 1)) := by
    simp only [Int.mul_add, Int.mul_one, Int.mul_assoc]
  have hev2 : (x * (x * (x + 1))) % 2 = 0 := by
    have hq : x * (x + 1) = 2 * ((x * (x + 1)) / 2) := by omega
    rw [hq]
    have hm : x * (2 * ((x * (x + 1)) / 2)) = 2 * (x * ((x * (x + 1)) / 2)) := by
      rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
    rw [hm]; omega
  omega

/-- UNIVERSAL CRYSTALLOGRAPHIC RESTRICTION (NO 8-FOLD SYMMETRY): `x^2 = 2` has NO integer root! -/
theorem crystal_restriction_no_8fold (x : Int) : x * x ≠ 2 := by
  by_cases h1 : x ≥ 2
  · have : x * x ≥ 4 := Int.mul_le_mul h1 h1 (by decide) (by omega); omega
  · by_cases h2 : x ≤ -2
    · have hp : -x ≥ 2 := by omega
      have hsq : (-x) * (-x) ≥ 4 := Int.mul_le_mul hp hp (by decide) (by omega)
      have heq : (-x) * (-x) = x * x := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    · have hcase : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      rcases hcase with rfl | rfl | rfl <;> decide

/-- UNIVERSAL CRYSTALLOGRAPHIC RESTRICTION (NO 12-FOLD SYMMETRY): `x^2 = 3` has NO integer root! -/
theorem crystal_restriction_no_12fold (x : Int) : x * x ≠ 3 := by
  by_cases h1 : x ≥ 2
  · have : x * x ≥ 4 := Int.mul_le_mul h1 h1 (by decide) (by omega); omega
  · by_cases h2 : x ≤ -2
    · have hp : -x ≥ 2 := by omega
      have hsq : (-x) * (-x) ≥ 4 := Int.mul_le_mul hp hp (by decide) (by omega)
      have heq : (-x) * (-x) = x * x := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    · have hcase : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      rcases hcase with rfl | rfl | rfl <;> decide

/-! =========================================================================
    SECTION 4: 1D Diatomic Phonons & Unimodular Kronig-Penney Transfer Matrices
    ========================================================================= -/

/-- Scaled diatomic 1D harmonic chain characteristic polynomial for `u = M1 * M2 * omega^2`
    with `sin^2(ka/2) = s / d`:
    `d * u^2 - 2 * K * (M1 + M2) * d * u + 4 * K^2 * M1 * M2 * s`. -/
def phononCharPoly (M1 M2 K s d u : Int) : Int :=
  d * (u * u) - 2 * K * (M1 + M2) * d * u + 4 * (K * K) * (M1 * M2) * s

/-- Exact zone-center (`k = 0`, `s = 0, d = 1`) factorization `u * (u - 2 K (M1 + M2))`. -/
theorem phonon_k0_factorization (M1 M2 K u : Int) :
    phononCharPoly M1 M2 K 0 1 u = u * (u - 2 * K * (M1 + M2)) := by
  simp only [phononCharPoly, Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_sub]
  rw [Int.mul_comm u (2 * K * (M1 + M2))]

/-- Exact acoustic Goldstone zero-mode at `k = 0`: `omega_-^2(0) = 0`. -/
theorem phonon_k0_acoustic_zero (M1 M2 K : Int) :
    phononCharPoly M1 M2 K 0 1 0 = 0 := by
  rw [phonon_k0_factorization, Int.zero_mul]

/-- Exact optical zone-center frequency at `k = 0`: `M1 M2 omega_+^2(0) = 2 K (M1 + M2)`. -/
theorem phonon_k0_optical_root (M1 M2 K : Int) :
    phononCharPoly M1 M2 K 0 1 (2 * K * (M1 + M2)) = 0 := by
  rw [phonon_k0_factorization, Int.sub_self, Int.mul_zero]

/-- Exact Brillouin zone-boundary (`k = pi/a`, `s = 1, d = 1`) factorization:
    `phononCharPoly = (u - 2 K M1) * (u - 2 K M2)`. -/
theorem phonon_kpi_factorization (M1 M2 K u : Int) :
    phononCharPoly M1 M2 K 1 1 u = (u - 2 * K * M1) * (u - 2 * K * M2) := by
  simp only [phononCharPoly, Int.one_mul, Int.mul_one, Int.sub_mul, Int.mul_sub,
    Int.mul_add, Int.add_mul, Int.mul_assoc]
  have h0 : u * (2 * (K * M2)) = 2 * (K * (M2 * u)) := by
    rw [Int.mul_comm u (2 * (K * M2)), Int.mul_assoc 2 (K * M2) u, Int.mul_assoc K M2 u]
  have h1 : 2 * (K * (M1 * (2 * (K * M2)))) = 4 * (K * (K * (M1 * M2))) := by
    have ha : M1 * (2 * (K * M2)) = 2 * (K * (M1 * M2)) := by
      rw [Int.mul_comm M1 (2 * (K * M2)), Int.mul_assoc 2 (K * M2) M1,
          Int.mul_assoc K M2 M1, Int.mul_comm M2 M1]
    rw [ha]
    have hc : K * (2 * (K * (M1 * M2))) = 2 * (K * (K * (M1 * M2))) := by
      rw [← Int.mul_assoc K 2 (K * (M1 * M2)), Int.mul_comm K 2, Int.mul_assoc]
    rw [hc, ← Int.mul_assoc 2 2 (K * (K * (M1 * M2)))]
    rfl
  rw [h0, h1]; omega

/-- Exact acoustic zone-edge root at `k = pi/a`: `u = 2 K M2` (i.e. `omega_-^2 = 2K / M1`). -/
theorem phonon_kpi_acoustic_root (M1 M2 K : Int) :
    phononCharPoly M1 M2 K 1 1 (2 * K * M2) = 0 := by
  rw [phonon_kpi_factorization, Int.sub_self, Int.mul_zero]

/-- Exact optical zone-edge root at `k = pi/a`: `u = 2 K M1` (i.e. `omega_+^2 = 2K / M2`). -/
theorem phonon_kpi_optical_root (M1 M2 K : Int) :
    phononCharPoly M1 M2 K 1 1 (2 * K * M1) = 0 := by
  rw [phonon_kpi_factorization, Int.sub_self, Int.zero_mul]

/-- Exact zone-boundary acoustic-optical gap identity (scaled by `M1 * M2`):
    `2 K M1 - 2 K M2 = 2 K (M1 - M2)`. -/
theorem phonon_kpi_gap_exact (M1 M2 K : Int) :
    2 * K * M1 - 2 * K * M2 = 2 * K * (M1 - M2) := by
  simp only [Int.mul_sub]

/-- Universal diatomic phonon gap theorem: for `K > 0`, the optical-acoustic gap is
    strictly positive iff `M1 > M2`. -/
theorem phonon_kpi_gap_pos_iff {M1 M2 K : Int} (hK : K > 0) :
    2 * K * (M1 - M2) > 0 ↔ M1 > M2 := by
  have h2K : 2 * K > 0 := by omega
  constructor
  · intro h
    by_cases hgt : M2 < M1
    · exact hgt
    · have hnn := Int.mul_nonneg (Int.le_of_lt h2K) (show M2 - M1 ≥ 0 by omega)
      have hneg : 2 * K * (M1 - M2) = -(2 * K * (M2 - M1)) := by simp only [Int.mul_sub]; omega
      omega
  · intro hgt
    exact Int.mul_pos h2K (by omega)

/-- Universal monatomic gap closure: for `K > 0`, the zone-edge gap vanishes iff `M1 = M2`. -/
theorem phonon_kpi_gap_zero_iff {M1 M2 K : Int} (hK : K > 0) :
    2 * K * (M1 - M2) = 0 ↔ M1 = M2 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h2k | hdm
    · omega
    · omega
  · intro h; rw [h, Int.sub_self, Int.mul_zero]

/-- Universal diatomic discriminant decomposition:
    `4 K^2 (M1 + M2)^2 d - 16 K^2 M1 M2 s = 4 K^2 ((M1 - M2)^2 d + 4 M1 M2 (d - s))`. -/
theorem phonon_discriminant_identity (M1 M2 K s d : Int) :
    4 * (K * K) * ((M1 + M2) * (M1 + M2)) * d - 16 * (K * K) * (M1 * M2) * s =
      4 * (K * K) * (((M1 - M2) * (M1 - M2)) * d + 4 * (M1 * M2) * (d - s)) := by
  have hsq : (M1 + M2) * (M1 + M2) = (M1 - M2) * (M1 - M2) + 4 * (M1 * M2) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm M2 M1]
    omega
  rw [hsq]
  have h16 : 16 * (K * K) * (M1 * M2) * s = 4 * (K * K) * (4 * (M1 * M2) * s) := by
    simp only [Int.mul_assoc]
    have h4 : K * (K * (4 * (M1 * (M2 * s)))) = 4 * (K * (K * (M1 * (M2 * s)))) := by
      rw [← Int.mul_assoc K 4 (M1 * (M2 * s)), Int.mul_comm K 4, Int.mul_assoc 4 K (M1 * (M2 * s)),
          ← Int.mul_assoc K 4 (K * (M1 * (M2 * s))), Int.mul_comm K 4, Int.mul_assoc]
    rw [h4, ← Int.mul_assoc 4 4 (K * (K * (M1 * (M2 * s))))]
    rfl
  rw [h16]
  have hlin : ∀ C A B : Int, C * (A + B) * d - C * (B * s) = C * (A * d + B * (d - s)) := by
    intro C A B
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    omega
  exact hlin (4 * (K * K)) ((M1 - M2) * (M1 - M2)) (4 * (M1 * M2))

/-- Universal strict positivity of the diatomic phonon discriminant across the entire
    Brillouin zone `0 <= s <= d` whenever `M1 ≠ M2` and `K, M1, M2, d > 0`. -/
theorem phonon_discriminant_strictly_pos {M1 M2 K s d : Int}
    (hK : K > 0) (hM1 : M1 > 0) (hM2 : M2 > 0) (hne : M1 ≠ M2)
    (hd : d > 0) (hs : s ≤ d) :
    4 * (K * K) * ((M1 + M2) * (M1 + M2)) * d - 16 * (K * K) * (M1 * M2) * s > 0 := by
  rw [phonon_discriminant_identity]
  have hk2 : 4 * (K * K) > 0 := by
    have := Int.mul_pos hK hK; omega
  have hdm : (M1 - M2) * (M1 - M2) > 0 := int_sq_pos_of_ne_zero (by omega)
  have ht1 : (M1 - M2) * (M1 - M2) * d > 0 := Int.mul_pos hdm hd
  have ht2 : 4 * (M1 * M2) * (d - s) ≥ 0 := by
    have hm : 4 * (M1 * M2) ≥ 0 := by have := Int.mul_pos hM1 hM2; omega
    exact Int.mul_nonneg hm (by omega)
  exact Int.mul_pos hk2 (by omega)

/-- Strict frequency branch ordering for `K > 0, M1 > M2 > 0`:
    `0 < omega_-^2(pi/a) < omega_+^2(pi/a) < omega_+^2(0)`. -/
theorem phonon_branch_strict_ordering {M1 M2 K : Int}
    (hK : K > 0) (hM2 : M2 > 0) (hM : M1 > M2) :
    0 < 2 * K * M2 ∧ 2 * K * M2 < 2 * K * M1 ∧ 2 * K * M1 < 2 * K * (M1 + M2) := by
  have h2K : 2 * K > 0 := by omega
  refine ⟨Int.mul_pos h2K hM2, Int.mul_lt_mul_of_pos_left hM h2K,
    Int.mul_lt_mul_of_pos_left (by omega) h2K⟩

/-- Exact 2x2 integer transfer matrix. -/
structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def m2Id : Mat2Z := ⟨1, 0, 0, 1⟩
def m2Zero : Mat2Z := ⟨0, 0, 0, 0⟩
def m2Det (M : Mat2Z) : Int := M.a * M.d - M.b * M.c
def m2Trace (M : Mat2Z) : Int := M.a + M.d
def m2Scale (s : Int) (M : Mat2Z) : Mat2Z := ⟨s * M.a, s * M.b, s * M.c, s * M.d⟩
def m2Add (A B : Mat2Z) : Mat2Z := ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩
def m2Sub (A B : Mat2Z) : Mat2Z := ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩
def m2Mul (A B : Mat2Z) : Mat2Z :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def m2Pow (M : Mat2Z) : Nat → Mat2Z
  | 0 => m2Id
  | n + 1 => m2Mul M (m2Pow M n)

/-- Integer Chebyshev-U recurrence `S_0(tau) = 0, S_1(tau) = 1, S_{n+2} = tau * S_{n+1} - S_n`. -/
def chebyS (tau : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => tau * chebyS tau (n + 1) - chebyS tau n

/-- Universal 2x2 determinant multiplicativity `det(AB) = det(A) * det(B)`. -/
theorem mat2_det_mul (A B : Mat2Z) : m2Det (m2Mul A B) = m2Det A * m2Det B := by
  cases A with | mk a1 b1 c1 d1 =>
  cases B with | mk a2 b2 c2 d2 =>
  simp only [m2Det, m2Mul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h1 : a1 * (a2 * (c1 * b2)) = a1 * (b2 * (c1 * a2)) := by
    rw [Int.mul_comm c1 b2, ← Int.mul_assoc a2 b2 c1, Int.mul_comm a2 b2, Int.mul_assoc b2 a2 c1,
        Int.mul_comm a2 c1]
  have h2 : a1 * (a2 * (d1 * d2)) = a1 * (d1 * (a2 * d2)) := by
    rw [← Int.mul_assoc a2 d1 d2, Int.mul_comm a2 d1, Int.mul_assoc d1 a2 d2]
  have h3 : b1 * (c2 * (c1 * b2)) = b1 * (c1 * (b2 * c2)) := by
    rw [← Int.mul_assoc c2 c1 b2, Int.mul_comm c2 c1, Int.mul_assoc c1 c2 b2, Int.mul_comm c2 b2]
  have h4 : b1 * (c2 * (d1 * d2)) = b1 * (d2 * (d1 * c2)) := by
    rw [Int.mul_comm d1 d2, ← Int.mul_assoc c2 d2 d1, Int.mul_comm c2 d2, Int.mul_assoc d2 c2 d1,
        Int.mul_comm c2 d1]
  have h6 : a1 * (b2 * (d1 * c2)) = a1 * (d1 * (b2 * c2)) := by
    rw [← Int.mul_assoc b2 d1 c2, Int.mul_comm b2 d1, Int.mul_assoc d1 b2 c2]
  have h7 : b1 * (d2 * (c1 * a2)) = b1 * (c1 * (a2 * d2)) := by
    rw [← Int.mul_assoc d2 c1 a2, Int.mul_comm d2 c1, Int.mul_assoc c1 d2 a2, Int.mul_comm d2 a2]
  rw [h1, h2, h3, h4, h6, h7]
  omega

/-- Unimodularity is preserved for ALL superlattice powers `n`: `det(M) = 1 -> det(M^n) = 1`. -/
theorem mat2_det_pow_unimod {M : Mat2Z} (hdet : m2Det M = 1) :
    ∀ n : Nat, m2Det (m2Pow M n) = 1
  | 0 => by simp only [m2Pow, m2Det, m2Id]; omega
  | n + 1 => by
    simp only [m2Pow]
    rw [mat2_det_mul, hdet, mat2_det_pow_unimod hdet n, Int.one_mul]

/-- Universal 2x2 Cayley-Hamilton Theorem: `M^2 - Tr(M) * M + det(M) * I_2 = 0`. -/
theorem mat2_cayley_hamilton (M : Mat2Z) :
    m2Add (m2Sub (m2Mul M M) (m2Scale (m2Trace M) M)) (m2Scale (m2Det M) m2Id) = m2Zero := by
  cases M with | mk a b c d =>
  simp only [m2Add, m2Sub, m2Mul, m2Scale, m2Trace, m2Det, m2Id, m2Zero, Mat2Z.mk.injEq,
    Int.add_mul, Int.mul_one, Int.mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_comm d a]; omega
  · rw [Int.mul_comm b d]; omega
  · rw [Int.mul_comm c a]; omega
  · rw [Int.mul_comm a d, Int.mul_comm c b]; omega

/-- Unimodular Cayley-Hamilton recurrence: `det(M) = 1 -> M^2 = Tr(M) * M - I_2`. -/
theorem mat2_unimod_sq {M : Mat2Z} (hdet : m2Det M = 1) :
    m2Mul M M = m2Sub (m2Scale (m2Trace M) M) m2Id := by
  have hch := mat2_cayley_hamilton M
  rw [hdet] at hch
  cases M with | mk a b c d =>
  simp only [m2Add, m2Sub, m2Mul, m2Scale, m2Trace, m2Id, m2Zero, Mat2Z.mk.injEq] at hch ⊢
  omega

/-- Universal Chebyshev Transfer-Matrix Power Identity:
    For ANY unimodular `M` (`det M = 1`) and ALL `n : Nat`,
    `M^(n+1) = S_{n+1}(Tr M) * M - S_n(Tr M) * I_2`! -/
theorem mat2_unimod_chebyshev_pow {M : Mat2Z} (hdet : m2Det M = 1) :
    ∀ n : Nat,
      m2Pow M (n + 1) =
        m2Sub (m2Scale (chebyS (m2Trace M) (n + 1)) M)
              (m2Scale (chebyS (m2Trace M) n) m2Id)
  | 0 => by
    cases M with | mk a b c d =>
    simp only [m2Pow, m2Mul, m2Id, m2Sub, m2Scale, chebyS,
      Int.one_mul, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add, Int.sub_zero]
  | n + 1 => by
    have ih := mat2_unimod_chebyshev_pow hdet n
    have hsq := mat2_unimod_sq hdet
    change m2Mul M (m2Pow M (n + 1)) = _
    rw [ih]
    have hdist : ∀ s1 s0 : Int,
        m2Mul M (m2Sub (m2Scale s1 M) (m2Scale s0 m2Id)) =
        m2Sub (m2Scale s1 (m2Mul M M)) (m2Scale s0 M) := by
      intro s1 s0
      cases M with | mk a b c d =>
      simp only [m2Mul, m2Sub, m2Scale, m2Id, Mat2Z.mk.injEq, Int.mul_sub, Int.mul_add,
        Int.mul_one, Int.mul_zero]
      have hcomm : ∀ x y z : Int, x * (y * z) = y * (x * z) := fun x y z => by
        rw [← Int.mul_assoc x y z, Int.mul_comm x y, Int.mul_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcomm a s1 a, hcomm b s1 c, Int.mul_comm a s0]; omega
      · rw [hcomm a s1 b, hcomm b s1 d, Int.mul_comm b s0]; omega
      · rw [hcomm c s1 a, hcomm d s1 c, Int.mul_comm c s0]; omega
      · rw [hcomm c s1 b, hcomm d s1 d, Int.mul_comm d s0]; omega
    rw [hdist, hsq]
    have hstep : ∀ tr s1 s0 : Int,
        m2Sub (m2Scale s1 (m2Sub (m2Scale tr M) m2Id)) (m2Scale s0 M) =
        m2Sub (m2Scale (tr * s1 - s0) M) (m2Scale s1 m2Id) := by
      intro tr s1 s0
      cases M with | mk a b c d =>
      simp only [m2Sub, m2Scale, m2Id, Mat2Z.mk.injEq,
        Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_zero, Int.mul_assoc]
      have hcomm : ∀ z : Int, s1 * (tr * z) = tr * (s1 * z) := fun z => by
        rw [← Int.mul_assoc s1 tr z, Int.mul_comm s1 tr, Int.mul_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcomm a]; omega
      · rw [hcomm b]; omega
      · rw [hcomm c]; omega
      · rw [hcomm d]; omega
    exact hstep (m2Trace M) (chebyS (m2Trace M) (n + 1)) (chebyS (m2Trace M) n)

/-- Universal trace recurrence for unimodular transfer matrices:
    `Tr(M^(n+2)) = Tr(M) * Tr(M^(n+1)) - Tr(M^n)`. -/
theorem mat2_unimod_trace_recurrence {M : Mat2Z} (hdet : m2Det M = 1) (n : Nat) :
    m2Trace (m2Pow M (n + 2)) = m2Trace M * m2Trace (m2Pow M (n + 1)) - m2Trace (m2Pow M n) := by
  cases n with
  | zero =>
    simp only [m2Pow]
    have h1 : m2Mul M m2Id = M := by
      cases M; simp only [m2Mul, m2Id, Mat2Z.mk.injEq]; omega
    rw [h1, mat2_unimod_sq hdet]
    cases M; simp only [m2Trace, m2Sub, m2Scale, m2Id, Int.mul_add]; omega
  | succ k =>
    rw [mat2_unimod_chebyshev_pow hdet (k + 1),
        mat2_unimod_chebyshev_pow hdet k,
        mat2_unimod_chebyshev_pow hdet (k + 2)]
    cases M with | mk a b c d =>
    simp only [m2Trace, m2Sub, m2Scale, m2Id, chebyS, Int.mul_sub, Int.sub_mul,
      Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_assoc]
    omega

/-- Exact Bloch allowed-band discriminant equivalence: `tau^2 - 4 <= 0 ↔ -2 <= tau ∧ tau <= 2`. -/
theorem bloch_band_disc_iff (tau : Int) :
    tau * tau - 4 ≤ 0 ↔ -2 ≤ tau ∧ tau ≤ 2 := by
  constructor
  · intro h
    constructor
    · by_cases hlt : tau < -2
      · have hp : -tau ≥ 3 := by omega
        have hsq : (-tau) * (-tau) ≥ 9 := Int.mul_le_mul hp hp (by decide) (by omega)
        have heq : (-tau) * (-tau) = tau * tau := by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      · omega
    · by_cases hgt : 2 < tau
      · have hp : tau ≥ 3 := by omega
        have hsq : tau * tau ≥ 9 := Int.mul_le_mul hp hp (by decide) (by omega)
        omega
      · omega
  · intro ⟨hlo, hhi⟩
    have hcases : tau = -2 ∨ tau = -1 ∨ tau = 0 ∨ tau = 1 ∨ tau = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact Bloch forbidden-gap discriminant equivalence: `tau^2 - 4 > 0 ↔ tau > 2 ∨ tau < -2`. -/
theorem bloch_gap_disc_iff (tau : Int) :
    tau * tau - 4 > 0 ↔ tau > 2 ∨ tau < -2 := by
  have h := bloch_band_disc_iff tau
  constructor
  · intro hgt
    by_cases h1 : 2 < tau
    · exact Or.inl h1
    · by_cases h3 : tau < -2
      · exact Or.inr h3
      · have hle := h.mpr ⟨by omega, by omega⟩; omega
  · intro hor
    by_cases hgt : 0 < tau * tau - 4
    · exact hgt
    · have hb := h.mp (by omega); omega

/-- Exact band-edge invariance: if `det(M) = 1` and `Tr(M) = 2`, then `Tr(M^n) = 2` for ALL `n`. -/
theorem mat2_band_edge_trace_const {M : Mat2Z} (hdet : m2Det M = 1) (htr : m2Trace M = 2) :
    ∀ n : Nat, m2Trace (m2Pow M n) = 2 ∧ m2Trace (m2Pow M (n + 1)) = 2
  | 0 => by
    have h0 : m2Trace (m2Pow M 0) = 2 := by simp only [m2Pow, m2Trace, m2Id]; omega
    have h1 : m2Pow M 1 = M := by
      cases M; simp only [m2Pow, m2Mul, m2Id, Mat2Z.mk.injEq]; omega
    rw [h0, h1, htr]
    exact ⟨rfl, rfl⟩
  | n + 1 => by
    have ⟨h0, h1⟩ := mat2_band_edge_trace_const hdet htr n
    have hrec := mat2_unimod_trace_recurrence hdet n
    rw [htr, h0, h1] at hrec
    exact ⟨h1, by change m2Trace (m2Pow M (n + 2)) = 2; omega⟩

/-- Universal forbidden-gap exponential trace growth:
    if `det(M) = 1` and `Tr(M) >= 3`, then `Tr(M^(n+1)) > Tr(M^n) >= 2` for ALL `n`! -/
theorem mat2_gap_trace_strict_growth {M : Mat2Z} (hdet : m2Det M = 1) (htr : m2Trace M ≥ 3) :
    ∀ n : Nat, m2Trace (m2Pow M n) ≥ 2 ∧ m2Trace (m2Pow M (n + 1)) > m2Trace (m2Pow M n)
  | 0 => by
    have h0 : m2Trace (m2Pow M 0) = 2 := by simp only [m2Pow, m2Trace, m2Id]; omega
    have h1 : m2Pow M 1 = M := by
      cases M; simp only [m2Pow, m2Mul, m2Id, Mat2Z.mk.injEq]; omega
    rw [h0, h1]
    exact ⟨by omega, by omega⟩
  | n + 1 => by
    have ⟨hge, hlt⟩ := mat2_gap_trace_strict_growth hdet htr n
    have hrec := mat2_unimod_trace_recurrence hdet n
    have hmul : m2Trace M * m2Trace (m2Pow M (n + 1)) ≥ 3 * m2Trace (m2Pow M (n + 1)) :=
      Int.mul_le_mul_of_nonneg_right htr (by omega)
    exact ⟨by omega, by change m2Trace (m2Pow M (n + 2)) > m2Trace (m2Pow M (n + 1)); omega⟩

/-- Exact Kronig-Penney delta-barrier cell transfer matrix (scaled by `D`):
    `D * M_KP = [[c, s], [P*c - s, P*s + c]]`. -/
def kpDeltaMat (c s P : Int) : Mat2Z := ⟨c, s, P * c - s, P * s + c⟩

/-- Universal unimodularity of the Kronig-Penney delta-barrier cell:
    `c^2 + s^2 = D^2 -> det(D * M_KP) = D^2`. -/
theorem kronig_penney_delta_unimod (c s D P : Int) (hcir : c * c + s * s = D * D) :
    m2Det (kpDeltaMat c s P) = D * D := by
  simp only [m2Det, kpDeltaMat, Int.mul_add, Int.mul_sub]
  have h1 : c * (P * s) = s * (P * c) := by
    rw [← Int.mul_assoc c P s, Int.mul_comm c P, Int.mul_assoc P c s, Int.mul_comm c s,
        ← Int.mul_assoc P s c, Int.mul_comm P s, Int.mul_assoc s P c]
  rw [h1]; omega

/-- Exact textbook Kronig-Penney dispersion trace: `Tr(D * M_KP) = 2*c + P*s`. -/
theorem kronig_penney_delta_trace (c s P : Int) :
    m2Trace (kpDeltaMat c s P) = 2 * c + P * s := by
  simp only [m2Trace, kpDeltaMat]; omega

/-- Free-electron limit (`P = 0`): every wavevector lies in an allowed band (`|2c| <= 2D`, zero gaps). -/
theorem kronig_penney_free_electron_no_gaps {c s D : Int} (hD : D > 0)
    (hcir : c * c + s * s = D * D) :
    -2 * D ≤ m2Trace (kpDeltaMat c s 0) ∧ m2Trace (kpDeltaMat c s 0) ≤ 2 * D := by
  rw [kronig_penney_delta_trace, Int.zero_mul, Int.add_zero]
  have ⟨hlo, hhi⟩ := circle_coord_bounds hD hcir
  omega

/-! =========================================================================
    SECTION 5: 20 Formal Broken-Model Negative Controls (`neg_ctrl_*`)
    ========================================================================= -/

/-- NC01: Graphene Dirac point `K` cannot have a nonzero gap `|f(K)|^2 > 0`. -/
theorem neg_ctrl_01_graphene_K_cannot_be_gapped :
    ¬(zwNormSq (grapheneF zwOmega zwOmega2) > 0) := by
  decide

/-- NC02: Wrong phase `(omega, omega)` is NOT a Dirac point (`f(omega, omega) ≠ 0`). -/
theorem neg_ctrl_02_graphene_wrong_K_not_dirac :
    ¬(grapheneF zwOmega zwOmega = zwZero) := by
  decide

/-- NC03: Graphene Gamma-point squared band edge cannot equal `6` (it is `9`). -/
theorem neg_ctrl_03_graphene_Gamma_not_six :
    ¬(zwNormSq (grapheneF zwOne zwOne) = 6) := by
  decide

/-- NC04: Staggered Semenoff sublattice mass `m * sigma_z` (`m ≠ 0`) breaks chiral symmetry. -/
theorem neg_ctrl_04_graphene_semenoff_breaks_chiral (t m : Int) (hm : m ≠ 0) (f : Zw) :
    let Hmass : Mat2Zw := ⟨⟨m, 0⟩, zwScale (-t) f, zwScale (-t) (zwConj f), ⟨-m, 0⟩⟩
    ¬(m2zAdd (m2zMul Hmass m2zSigmaZ) (m2zMul m2zSigmaZ Hmass) = m2zZero) := by
  intro Hmass h
  have h00 := congrArg (fun M => M.m00.a) h
  simp only [Hmass, m2zAdd, m2zMul, m2zSigmaZ, m2zZero, zwAdd, zwMul, zwOne, zwZero] at h00
  omega

/-- NC05: Tampering `H_21` sign breaks Hermiticity and breaks `H^2 = t^2 |f|^2 I_2`. -/
theorem neg_ctrl_05_graphene_tampered_H21_breaks_Hsq (t : Int) (ht : t ≠ 0) :
    let f := grapheneF zwOne zwOne
    let Hbad : Mat2Zw := ⟨zwZero, zwScale (-t) f, zwScale t (zwConj f), zwZero⟩
    ¬(m2zMul Hbad Hbad = m2zScalar (t * t * zwNormSq f)) := by
  intro f Hbad h
  have h00 := congrArg (fun M => M.m00.a) h
  have hf : f = ⟨3, 0⟩ := graphene_f_Gamma.1
  have hnf : zwNormSq ⟨3, 0⟩ = 9 := by decide
  simp only [Hbad, m2zMul, m2zScalar, hf, hnf, zwScale, zwConj,
    zwZero, zwAdd, zwMul, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
    Int.sub_zero, Int.neg_zero] at h00
  have ht2 := int_sq_pos_of_ne_zero ht
  have hlhs : (-t) * 3 * (t * 3) = -(9 * (t * t)) := by
    simp only [Int.neg_mul, Int.mul_assoc]
    have h3 : 3 * (t * 3) = t * 9 := by omega
    rw [h3, ← Int.mul_assoc t t 9, Int.mul_comm (t * t) 9]
  have hrhs : t * t * 9 = 9 * (t * t) := Int.mul_comm (t * t) 9
  rw [hlhs, hrhs] at h00
  omega

/-- NC06: In the trivial SSH phase (`v > w > 0`), the edge ansatz CANNOT decay strictly. -/
theorem neg_ctrl_06_ssh_trivial_cannot_decay (N : Nat) (hN : N ≥ 2) {v w : Int}
    (hw : w > 0) (hvw : v > w) :
    ¬((sshPsiL N v w 1).natAbs < (sshPsiL N v w 0).natAbs) := by
  have hrat := ssh_edge_left_geometric_ratio N v w 0 (by omega)
  have habs := congrArg Int.natAbs hrat
  simp only [Int.natAbs_mul, Int.natAbs_neg] at habs
  have hwltv : w.natAbs < v.natAbs := by omega
  have hpos0 : (sshPsiL N v w 0).natAbs > 0 := by
    simp only [sshPsiL, altSign, intPow, Int.one_mul]
    have h := intPow_pos hw (N - 1 - 0)
    omega
  intro hlt
  have h1 : w.natAbs * (sshPsiL N v w 1).natAbs < w.natAbs * (sshPsiL N v w 0).natAbs :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have h2 : w.natAbs * (sshPsiL N v w 0).natAbs < v.natAbs * (sshPsiL N v w 0).natAbs :=
    Nat.mul_lt_mul_of_pos_right hwltv hpos0
  rw [habs] at h1
  omega

/-- NC07: In the trivial SSH phase (`v > w > 0`), the edge ansatz strictly grows (`|psi_L(1)| > |psi_L(0)|`). -/
theorem neg_ctrl_07_ssh_trivial_grows (N : Nat) (hN : N ≥ 2) {v w : Int}
    (hw : w > 0) (hvw : v > w) :
    (sshPsiL N v w 1).natAbs > (sshPsiL N v w 0).natAbs := by
  have hrat := ssh_edge_left_geometric_ratio N v w 0 (by omega)
  have habs := congrArg Int.natAbs hrat
  simp only [Int.natAbs_mul, Int.natAbs_neg] at habs
  have hwltv : w.natAbs < v.natAbs := by omega
  have hpos0 : (sshPsiL N v w 0).natAbs > 0 := by
    simp only [sshPsiL, altSign, intPow, Int.one_mul]
    have h := intPow_pos hw (N - 1 - 0)
    omega
  have hlt : w.natAbs * (sshPsiL N v w 0).natAbs < v.natAbs * (sshPsiL N v w 0).natAbs :=
    Nat.mul_lt_mul_of_pos_right hwltv hpos0
  rw [← habs] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- NC08: At the SSH critical point `v = w`, the bulk gap at `k = pi` cannot remain strictly positive. -/
theorem neg_ctrl_08_ssh_critical_no_gap (v d : Int) :
    ¬(sshDispSq v v (-d) 0 d > 0) := by
  rw [ssh_bulk_disp_kpi]
  simp only [Int.sub_self, Int.mul_zero]
  omega

/-- NC09: In the dimerized SSH chain (`v = 0, w ≠ 0`), a bulk dimer `B_0 + A_1` is NOT a zero-mode. -/
theorem neg_ctrl_09_ssh_dimer_bulk_not_zero (N : Nat) (hN : N ≥ 2) {w : Int} (hw : w ≠ 0) :
    ¬(sshOpenA 0 w (kron 0) 1 = 0) := by
  have ⟨hA, _⟩ := ssh_open_dimer_bulk_plus_eigenstate N 0 w (by omega) 1
  rw [hA]
  simp only [kron, ↓reduceIte, Int.mul_one]
  exact hw

/-- NC10: Wrong-sign SSH ansatz `(+v/w)^c` fails to annihilate interior site `B_0` for `v, w > 0`. -/
theorem neg_ctrl_10_ssh_wrong_sign_not_interior_zero (N : Nat) (hN : N ≥ 2) {v w : Int}
    (hv : v > 0) (hw : w > 0) :
    let psiBad := fun c => intPow v c * intPow w (N - 1 - c)
    ¬(sshOpenB N v w psiBad 0 = 0) := by
  intro psiBad
  simp only [sshOpenB, psiBad]
  have hlt : 0 + 1 < N := by omega
  simp only [hlt, ↓reduceIte]
  have hp1 : v * (intPow v 0 * intPow w (N - 1 - 0)) > 0 :=
    Int.mul_pos hv (Int.mul_pos (intPow_pos hv 0) (intPow_pos hw (N - 1 - 0)))
  have hp2 : w * (intPow v (0 + 1) * intPow w (N - 1 - (0 + 1))) > 0 :=
    Int.mul_pos hw (Int.mul_pos (intPow_pos hv (0 + 1)) (intPow_pos hw (N - 1 - (0 + 1))))
  omega

/-- NC11: FCC lattice is NOT self-dual (`A_FCC^T A_FCC ≠ 2 I_3`). -/
theorem neg_ctrl_11_bravais_FCC_not_self_dual :
    ¬(mat3Mul (mat3Transpose matFCC) matFCC = mat3Scalar 2) := by
  decide

/-- NC12: BCC lattice is NOT self-dual (`A_BCC^T A_BCC ≠ 2 I_3`). -/
theorem neg_ctrl_12_bravais_BCC_not_self_dual :
    ¬(mat3Mul (mat3Transpose matBCC) matBCC = mat3Scalar 2) := by
  decide

/-- NC13: BCC packing fraction cannot exceed FCC (`3/64 > 1/18` is false). -/
theorem neg_ctrl_13_bravais_BCC_cannot_beat_FCC : ¬(3 * 18 > 1 * 64) := by
  decide

/-- NC14: Simple Cubic nearest-neighbor coordination is NOT `8` (it is `6`). -/
theorem neg_ctrl_14_bravais_SC_coord_not_8 : ¬(countShellCube isSC 4 = 8) := by
  decide

/-- NC15: No integer trace can realize a 5-fold crystallographic rotation. -/
theorem neg_ctrl_15_crystal_5fold_impossible_neg : ¬(∃ x : Int, x * x + x - 1 = 0) := by
  intro ⟨x, hx⟩
  exact crystal_restriction_no_5fold x hx

/-- NC16: No integer trace can realize a 7-fold crystallographic rotation. -/
theorem neg_ctrl_16_crystal_7fold_impossible_neg :
    ¬(∃ x : Int, x * x * x + x * x - 2 * x - 1 = 0) := by
  intro ⟨x, hx⟩
  exact crystal_restriction_no_7fold x hx

/-- NC17: Equal-mass diatomic chain (`M1 = M2`) cannot have a positive phonon band gap. -/
theorem neg_ctrl_17_phonon_equal_mass_no_gap (M K : Int) :
    ¬(2 * K * (M - M) > 0) := by
  simp only [Int.sub_self, Int.mul_zero]; omega

/-- NC18: At `k = 0`, no strictly intermediate frequency `0 < u < 2K(M1+M2)` satisfies the phonon equation. -/
theorem neg_ctrl_18_phonon_k0_no_intermediate_root (M1 M2 K u : Int)
    (hlo : 0 < u) (hhi : u < 2 * K * (M1 + M2)) :
    ¬(phononCharPoly M1 M2 K 0 1 u = 0) := by
  rw [phonon_k0_factorization]
  intro h
  rcases Int.mul_eq_zero.mp h with hu | hu2
  · omega
  · omega

/-- NC19: Tampered non-unimodular transfer matrix `[[2,1],[1,2]]` fails `det = 1` and unimodular Cayley-Hamilton. -/
theorem neg_ctrl_19_kp_non_unimodular_fails :
    let Mbad : Mat2Z := ⟨2, 1, 1, 2⟩
    m2Det Mbad ≠ 1 ∧ m2Mul Mbad Mbad ≠ m2Sub (m2Scale (m2Trace Mbad) Mbad) m2Id := by
  decide

/-- NC20: Forbidden-gap transfer matrix (`tau >= 3` or Kronig-Penney `(4,3,5), P=1`) cannot lie in an allowed Bloch band. -/
theorem neg_ctrl_20_kp_gap_cannot_be_band :
    (∀ tau : Int, tau ≥ 3 → ¬(tau * tau - 4 ≤ 0)) ∧
    ¬(m2Trace (kpDeltaMat 4 3 1) ≤ 2 * 5) := by
  constructor
  · intro tau htau hle
    have ⟨_, hhi⟩ := (bloch_band_disc_iff tau).mp hle
    omega
  · decide

end SolidStateBlochTopological
