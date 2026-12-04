/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
PhysGaugeE8AlbertRoots.lean -- Formal Lean 4.36.0 proofs for:
  1. Exact Integer Octonion Algebra O_Z (Cayley-Dickson / Fano plane):
     - Universal Degen-Graves 8-square multiplicativity N(x*y) = N(x)*N(y)
     - Universal left/right alternativity, flexibility, trace associativity Re((xy)z) = Re(x(yz)),
       conjugation anti-homomorphism, and explicit non-associativity witness
  2. Exact 27-Dimensional Exceptional Jordan / Albert Algebra J_3(O_Z):
     - Universal Freudenthal Adjoint Identity: 2 * (X o X#) = 2 * det(X) * I_3
     - Universal Freudenthal-Jordan Cubic Cayley-Hamilton Identity:
       2*(X o X^2) - 2*Tr(X)*X^2 + 2*S(X)*X - 2*det(X)*I_3 = 0 for ALL X in J_3(O_Z)
     - Universal E_6 Rank-1 Primitive Idempotent theorem (X# = 0 & Tr(X) = 1 -> X^2 = X & det(X) = 0)
  3. Exact 240-Root E_8 Lattice, Lossless NVFP4 E2M1 Codec, Spherical 7-Design, and
     E_8 -> E_6 x SU(3) -> SO(10) x U(1)_psi x SU(3) -> G_SM x U(1)_chi x U(1)_psi:
     - All 240 roots distinct, all ||v||^2 = 2, exact Gram spectrum (240, 13440, 30240, 13440, 240)
     - 100% lossless NVFP4 E2M1 roundtrip theorem on all 240 x 8 = 1,920 coordinates
     - Exact spherical 7-design moments (60, 36, 30) and degree-8 anisotropy break (57/2 != 39)
     - Exact branching 240 = 72 + 6 + 27 + 27 + 27 + 81 with all 13 U(1)_Y x U(1)_chi x U(1)_psi
       anomalies vanishing and 6 even SU(2)_L doublets on each of the 3 generations
  4. Four adversarial broken-model negative controls (neg_ctrl_*).

Strict hygiene: 0 sorry, 0 native_decide, standard core axioms only.
-/

namespace PhysGaugeE8AlbertRoots

/-! ## Section 1: Exact Integer Octonion Algebra O_Z (Cayley-Dickson / Fano Plane) -/

structure Oct where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  deriving DecidableEq, Repr

namespace Oct

def zero : Oct := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : Oct := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def ofInt (k : Int) : Oct := ⟨k, 0, 0, 0, 0, 0, 0, 0⟩

def add (a b : Oct) : Oct :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

def sub (a b : Oct) : Oct :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
   a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩

def neg (a : Oct) : Oct :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def smul (k : Int) (a : Oct) : Oct :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3,
   k * a.c4, k * a.c5, k * a.c6, k * a.c7⟩

def conj (a : Oct) : Oct :=
  ⟨a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def re (a : Oct) : Int := a.c0

def norm (a : Oct) : Int :=
  a.c0 * a.c0 + a.c1 * a.c1 + a.c2 * a.c2 + a.c3 * a.c3 +
  a.c4 * a.c4 + a.c5 * a.c5 + a.c6 * a.c6 + a.c7 * a.c7

def dot (a b : Oct) : Int :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 +
  a.c4 * b.c4 + a.c5 * b.c5 + a.c6 * b.c6 + a.c7 * b.c7

/-- Exact Cayley-Dickson octonion multiplication with oriented Fano triples:
    (1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5). -/
def mul (a b : Oct) : Oct :=
  ⟨ a.c0 * b.c0 - a.c1 * b.c1 - a.c2 * b.c2 - a.c3 * b.c3 - a.c4 * b.c4 - a.c5 * b.c5 - a.c6 * b.c6 - a.c7 * b.c7,
    a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c3 - a.c3 * b.c2 + a.c4 * b.c5 - a.c5 * b.c4 - a.c6 * b.c7 + a.c7 * b.c6,
    a.c0 * b.c2 + a.c2 * b.c0 + a.c3 * b.c1 - a.c1 * b.c3 + a.c4 * b.c6 - a.c6 * b.c4 + a.c5 * b.c7 - a.c7 * b.c5,
    a.c0 * b.c3 + a.c3 * b.c0 + a.c1 * b.c2 - a.c2 * b.c1 + a.c4 * b.c7 - a.c7 * b.c4 + a.c6 * b.c5 - a.c5 * b.c6,
    a.c0 * b.c4 + a.c4 * b.c0 + a.c5 * b.c1 - a.c1 * b.c5 + a.c6 * b.c2 - a.c2 * b.c6 + a.c7 * b.c3 - a.c3 * b.c7,
    a.c0 * b.c5 + a.c5 * b.c0 + a.c1 * b.c4 - a.c4 * b.c1 + a.c7 * b.c2 - a.c2 * b.c7 + a.c3 * b.c6 - a.c6 * b.c3,
    a.c0 * b.c6 + a.c6 * b.c0 + a.c1 * b.c7 - a.c7 * b.c1 + a.c2 * b.c4 - a.c4 * b.c2 + a.c5 * b.c3 - a.c3 * b.c5,
    a.c0 * b.c7 + a.c7 * b.c0 + a.c6 * b.c1 - a.c1 * b.c6 + a.c2 * b.c5 - a.c5 * b.c2 + a.c3 * b.c4 - a.c4 * b.c3 ⟩

/-- Broken Fano multiplication (negative control): sign flipped on (e4*e5, e6*e7) in c1. -/
def mulBrokenFano (a b : Oct) : Oct :=
  let m := mul a b
  { m with c1 := a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c3 - a.c3 * b.c2 - a.c4 * b.c5 + a.c5 * b.c4 + a.c6 * b.c7 - a.c7 * b.c6 }

def e1 : Oct := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def e2 : Oct := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def e4 : Oct := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

theorem conj_conj (a : Oct) : conj (conj a) = a := by
  cases a; simp [conj]

theorem conj_add (a b : Oct) : conj (add a b) = add (conj a) (conj b) := by
  cases a; cases b; simp only [conj, add, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem conj_mul (a b : Oct) : conj (mul a b) = mul (conj b) (conj a) := by
  cases a; cases b
  simp only [conj, mul, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem re_mul_conj (a b : Oct) : re (mul a (conj b)) = dot a b := by
  cases a; cases b; simp only [re, mul, conj, dot]; grind

theorem re_mul_comm (a b : Oct) : re (mul a b) = re (mul b a) := by
  cases a; cases b; simp only [re, mul]; grind

theorem re_conj (a : Oct) : re (conj a) = re a := by
  cases a; rfl

theorem re_mul_assoc (a b c : Oct) : re (mul (mul a b) c) = re (mul a (mul b c)) := by
  cases a; cases b; cases c; simp only [re, mul]; grind

/-- Universal Theorem 1a (Degen-Graves 8-Square Multiplicativity):
    N(x * y) = N(x) * N(y) for ALL integer octonions x, y in O_Z. -/
theorem norm_mul (a b : Oct) : norm (mul a b) = norm a * norm b := by
  cases a; cases b; simp only [norm, mul]; grind

/-- Universal Theorem 1b (Left & Right Conjugate Cancellation):
    conj(x) * (x * y) = N(x) * y and (y * x) * conj(x) = N(x) * y for ALL x, y in O_Z. -/
theorem conj_mul_left_cancel (a b : Oct) : mul (conj a) (mul a b) = smul (norm a) b := by
  cases a; cases b
  simp only [mul, conj, smul, norm, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem conj_mul_right_cancel (a b : Oct) : mul (mul b a) (conj a) = smul (norm a) b := by
  cases a; cases b
  simp only [mul, conj, smul, norm, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Universal Theorem 1c (Left Alternativity, Right Alternativity, Flexibility):
    (x*x)*y = x*(x*y), (y*x)*x = y*(x*x), and (x*y)*x = x*(y*x) for ALL x, y in O_Z. -/
theorem left_alt (a b : Oct) : mul (mul a a) b = mul a (mul a b) := by
  cases a; cases b
  simp only [mul, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem right_alt (a b : Oct) : mul (mul b a) a = mul b (mul a a) := by
  cases a; cases b
  simp only [mul, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem flexible (a b : Oct) : mul (mul a b) a = mul a (mul b a) := by
  cases a; cases b
  simp only [mul, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Strict Non-Associativity Witness: (e1 * e2) * e4 = +e7 ≠ -e7 = e1 * (e2 * e4). -/
theorem nonassociative_witness : mul (mul e1 e2) e4 ≠ mul e1 (mul e2 e4) := by
  decide

end Oct

/-! ## Section 2: 27-Dimensional Exceptional Jordan / Albert Algebra J_3(O_Z) -/

/-- An element of the 27-dimensional exceptional Jordan / Albert algebra J_3(O_Z):
    X = [[α, z, conj(y)], [conj(z), β, x], [y, conj(x), γ]]. -/
structure Albert where
  α : Int
  β : Int
  γ : Int
  x : Oct
  y : Oct
  z : Oct
  deriving DecidableEq, Repr

namespace Albert

def zero : Albert := ⟨0, 0, 0, Oct.zero, Oct.zero, Oct.zero⟩
def idMat : Albert := ⟨1, 1, 1, Oct.zero, Oct.zero, Oct.zero⟩

def add (A B : Albert) : Albert :=
  ⟨A.α + B.α, A.β + B.β, A.γ + B.γ, Oct.add A.x B.x, Oct.add A.y B.y, Oct.add A.z B.z⟩

def sub (A B : Albert) : Albert :=
  ⟨A.α - B.α, A.β - B.β, A.γ - B.γ, Oct.sub A.x B.x, Oct.sub A.y B.y, Oct.sub A.z B.z⟩

def smul (k : Int) (A : Albert) : Albert :=
  ⟨k * A.α, k * A.β, k * A.γ, Oct.smul k A.x, Oct.smul k A.y, Oct.smul k A.z⟩

/-- Exact trace Tr(X) = α + β + γ. -/
def tr (X : Albert) : Int := X.α + X.β + X.γ

/-- Exact quadratic invariant S(X) = αβ + βγ + γα - N(x) - N(y) - N(z). -/
def s2 (X : Albert) : Int :=
  X.α * X.β + X.β * X.γ + X.γ * X.α - Oct.norm X.x - Oct.norm X.y - Oct.norm X.z

/-- Exact Freudenthal-Cartan E_6 cubic determinant:
    det(X) = αβγ + 2*Re((x*y)*z) - α*N(x) - β*N(y) - γ*N(z). -/
def det (X : Albert) : Int :=
  X.α * X.β * X.γ + 2 * Oct.re (Oct.mul (Oct.mul X.x X.y) X.z) -
  X.α * Oct.norm X.x - X.β * Oct.norm X.y - X.γ * Oct.norm X.z

/-- Exact Jordan square X^2 in J_3(O_Z). -/
def sq (X : Albert) : Albert :=
  ⟨ X.α * X.α + Oct.norm X.z + Oct.norm X.y,
    X.β * X.β + Oct.norm X.z + Oct.norm X.x,
    X.γ * X.γ + Oct.norm X.y + Oct.norm X.x,
    Oct.add (Oct.smul (X.β + X.γ) X.x) (Oct.mul (Oct.conj X.z) (Oct.conj X.y)),
    Oct.add (Oct.smul (X.γ + X.α) X.y) (Oct.mul (Oct.conj X.x) (Oct.conj X.z)),
    Oct.add (Oct.smul (X.α + X.β) X.z) (Oct.mul (Oct.conj X.y) (Oct.conj X.x)) ⟩

/-- Exact Freudenthal adjoint X# = X^2 - Tr(X)*X + S(X)*I_3. -/
def adj (X : Albert) : Albert :=
  ⟨ X.β * X.γ - Oct.norm X.x,
    X.γ * X.α - Oct.norm X.y,
    X.α * X.β - Oct.norm X.z,
    Oct.sub (Oct.mul (Oct.conj X.z) (Oct.conj X.y)) (Oct.smul X.α X.x),
    Oct.sub (Oct.mul (Oct.conj X.x) (Oct.conj X.z)) (Oct.smul X.β X.y),
    Oct.sub (Oct.mul (Oct.conj X.y) (Oct.conj X.x)) (Oct.smul X.γ X.z) ⟩

/-- Exact doubled Jordan product 2*(A o B) = A*B + B*A in J_3(O_Z) (exact integer!). -/
def jprod2 (A B : Albert) : Albert :=
  ⟨ 2 * (A.α * B.α + Oct.dot A.z B.z + Oct.dot A.y B.y),
    2 * (A.β * B.β + Oct.dot A.z B.z + Oct.dot A.x B.x),
    2 * (A.γ * B.γ + Oct.dot A.y B.y + Oct.dot A.x B.x),
    Oct.add (Oct.add (Oct.smul (A.β + A.γ) B.x) (Oct.smul (B.β + B.γ) A.x))
            (Oct.add (Oct.mul (Oct.conj A.z) (Oct.conj B.y)) (Oct.mul (Oct.conj B.z) (Oct.conj A.y))),
    Oct.add (Oct.add (Oct.smul (A.γ + A.α) B.y) (Oct.smul (B.γ + B.α) A.y))
            (Oct.add (Oct.mul (Oct.conj A.x) (Oct.conj B.z)) (Oct.mul (Oct.conj B.x) (Oct.conj A.z))),
    Oct.add (Oct.add (Oct.smul (A.α + A.β) B.z) (Oct.smul (B.α + B.β) A.z))
            (Oct.add (Oct.mul (Oct.conj A.y) (Oct.conj B.x)) (Oct.mul (Oct.conj B.y) (Oct.conj A.x))) ⟩

theorem adj_eq_poly (X : Albert) :
    adj X = add (sub (sq X) (smul (tr X) X)) (smul (s2 X) idMat) := by
  rcases X with ⟨α, β, γ, x, y, z⟩
  cases x; cases y; cases z
  simp only [adj, add, sub, sq, smul, tr, s2, idMat, Oct.add, Oct.sub, Oct.smul, Oct.zero, Oct.norm,
             Albert.mk.injEq, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind,
          ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩⟩

private theorem oct_dot_conj_mul (a b c : Oct) :
    Oct.dot a (Oct.mul (Oct.conj b) (Oct.conj c)) = Oct.re (Oct.mul (Oct.mul c b) a) := by
  have h1 : Oct.dot a (Oct.mul (Oct.conj b) (Oct.conj c)) =
      Oct.re (Oct.mul a (Oct.conj (Oct.mul (Oct.conj b) (Oct.conj c)))) := by
    rw [Oct.re_mul_conj]
  rw [h1, Oct.conj_mul, Oct.conj_conj, Oct.conj_conj, Oct.re_mul_comm]

private theorem oct_dot_smul_right (a b : Oct) (k : Int) :
    Oct.dot a (Oct.smul k b) = k * Oct.dot a b := by
  cases a; cases b; simp only [Oct.dot, Oct.smul]; grind

private theorem oct_dot_sub_right (a b c : Oct) :
    Oct.dot a (Oct.sub b c) = Oct.dot a b - Oct.dot a c := by
  cases a; cases b; cases c; simp only [Oct.dot, Oct.sub]; grind

private theorem oct_dot_self (a : Oct) : Oct.dot a a = Oct.norm a := by
  cases a; rfl

private theorem oct_mul_sub_right (a b c : Oct) :
    Oct.mul a (Oct.sub b c) = Oct.sub (Oct.mul a b) (Oct.mul a c) := by
  cases a; cases b; cases c
  simp only [Oct.mul, Oct.sub, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem oct_mul_sub_left (a b c : Oct) :
    Oct.mul (Oct.sub a b) c = Oct.sub (Oct.mul a c) (Oct.mul b c) := by
  cases a; cases b; cases c
  simp only [Oct.mul, Oct.sub, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem oct_conj_sub (a b : Oct) :
    Oct.conj (Oct.sub a b) = Oct.sub (Oct.conj a) (Oct.conj b) := by
  cases a; cases b
  simp only [Oct.conj, Oct.sub, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem oct_conj_smul (k : Int) (a : Oct) :
    Oct.conj (Oct.smul k a) = Oct.smul k (Oct.conj a) := by
  cases a
  simp only [Oct.conj, Oct.smul, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem oct_mul_smul_right (a b : Oct) (k : Int) :
    Oct.mul a (Oct.smul k b) = Oct.smul k (Oct.mul a b) := by
  cases a; cases b
  simp only [Oct.mul, Oct.smul, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem oct_mul_smul_left (k : Int) (a b : Oct) :
    Oct.mul (Oct.smul k a) b = Oct.smul k (Oct.mul a b) := by
  cases a; cases b
  simp only [Oct.mul, Oct.smul, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem albert_offdiag_cancel (α β γ : Int) (x y z : Oct) :
    Oct.add (Oct.add (Oct.smul (β + γ) (Oct.sub (Oct.mul (Oct.conj z) (Oct.conj y)) (Oct.smul α x)))
                     (Oct.smul ((γ * α - Oct.norm y) + (α * β - Oct.norm z)) x))
            (Oct.add (Oct.mul (Oct.conj z) (Oct.conj (Oct.sub (Oct.mul (Oct.conj x) (Oct.conj z)) (Oct.smul β y))))
                     (Oct.mul (Oct.conj (Oct.sub (Oct.mul (Oct.conj y) (Oct.conj x)) (Oct.smul γ z))) (Oct.conj y))) =
    Oct.zero := by
  rw [oct_conj_sub, oct_conj_sub, Oct.conj_mul, Oct.conj_mul,
      Oct.conj_conj, Oct.conj_conj, Oct.conj_conj,
      oct_conj_smul, oct_conj_smul,
      oct_mul_sub_right, oct_mul_sub_left,
      oct_mul_smul_right, oct_mul_smul_left,
      Oct.conj_mul_left_cancel z x, Oct.conj_mul_right_cancel y x]
  generalize Oct.mul (Oct.conj z) (Oct.conj y) = p
  cases x; cases p
  simp only [Oct.add, Oct.sub, Oct.smul, Oct.zero, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- MAIN THEOREM 2a (Universal Freudenthal Adjoint Identity in 27D Albert Algebra J_3(O_Z)):
    For EVERY X in J_3(O_Z), 2 * (X o X#) = 2 * det(X) * I_3. -/
theorem freudenthal_adjoint_identity (X : Albert) :
    jprod2 X (adj X) = smul (2 * det X) idMat := by
  rcases X with ⟨α, β, γ, x, y, z⟩
  simp only [jprod2, adj, smul, det, idMat, Albert.mk.injEq]
  have hzero : Oct.smul (2 * (α * β * γ + 2 * Oct.re (Oct.mul (Oct.mul x y) z) -
      α * Oct.norm x - β * Oct.norm y - γ * Oct.norm z)) Oct.zero = Oct.zero := by
    simp [Oct.smul, Oct.zero]
  rw [hzero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oct_dot_sub_right, oct_dot_sub_right, oct_dot_smul_right, oct_dot_smul_right,
        oct_dot_self, oct_dot_self, oct_dot_conj_mul, oct_dot_conj_mul]
    have hcyc : Oct.re (Oct.mul (Oct.mul z x) y) = Oct.re (Oct.mul (Oct.mul x y) z) := by
      rw [Oct.re_mul_comm (Oct.mul z x) y, ← Oct.re_mul_assoc y z x, Oct.re_mul_comm (Oct.mul y z) x,
          ← Oct.re_mul_assoc x y z]
    rw [hcyc]; grind
  · rw [oct_dot_sub_right, oct_dot_sub_right, oct_dot_smul_right, oct_dot_smul_right,
        oct_dot_self, oct_dot_self, oct_dot_conj_mul, oct_dot_conj_mul]
    have hcyc : Oct.re (Oct.mul (Oct.mul y z) x) = Oct.re (Oct.mul (Oct.mul x y) z) := by
      rw [Oct.re_mul_comm (Oct.mul y z) x, ← Oct.re_mul_assoc x y z]
    rw [hcyc]; grind
  · rw [oct_dot_sub_right, oct_dot_sub_right, oct_dot_smul_right, oct_dot_smul_right,
        oct_dot_self, oct_dot_self, oct_dot_conj_mul, oct_dot_conj_mul]
    have h1 : Oct.re (Oct.mul (Oct.mul z x) y) = Oct.re (Oct.mul (Oct.mul x y) z) := by
      rw [Oct.re_mul_comm (Oct.mul z x) y, ← Oct.re_mul_assoc y z x, Oct.re_mul_comm (Oct.mul y z) x,
          ← Oct.re_mul_assoc x y z]
    have h2 : Oct.re (Oct.mul (Oct.mul y z) x) = Oct.re (Oct.mul (Oct.mul x y) z) := by
      rw [Oct.re_mul_comm (Oct.mul y z) x, ← Oct.re_mul_assoc x y z]
    rw [h1, h2]; grind
  · exact albert_offdiag_cancel α β γ x y z
  · exact albert_offdiag_cancel β γ α y z x
  · exact albert_offdiag_cancel γ α β z x y

private theorem jprod2_self (X : Albert) : jprod2 X X = smul 2 (sq X) := by
  rcases X with ⟨α, β, γ, x, y, z⟩
  simp only [jprod2, smul, sq, oct_dot_self, Albert.mk.injEq]
  refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
  · generalize Oct.mul (Oct.conj z) (Oct.conj y) = p; cases x; cases p
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj x) (Oct.conj z) = p; cases y; cases p
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj y) (Oct.conj x) = p; cases z; cases p
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem jprod2_id (X : Albert) : jprod2 X idMat = smul 2 X := by
  rcases X with ⟨α, β, γ, x, y, z⟩
  cases x; cases y; cases z
  simp only [jprod2, idMat, smul, Oct.dot, Oct.conj, Oct.mul, Oct.add, Oct.smul, Oct.zero,
             Albert.mk.injEq, Oct.mk.injEq]
  refine ⟨by grind, by grind, by grind,
          ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩⟩

private theorem jprod2_add_right (A B C : Albert) :
    jprod2 A (add B C) = add (jprod2 A B) (jprod2 A C) := by
  rcases A with ⟨α1, β1, γ1, x1, y1, z1⟩
  rcases B with ⟨α2, β2, γ2, x2, y2, z2⟩
  rcases C with ⟨α3, β3, γ3, x3, y3, z3⟩
  have hdot : ∀ u v w : Oct, Oct.dot u (Oct.add v w) = Oct.dot u v + Oct.dot u w := by
    intro u v w; cases u; cases v; cases w; simp only [Oct.dot, Oct.add]; grind
  have hmulR : ∀ u v w : Oct, Oct.mul u (Oct.add v w) = Oct.add (Oct.mul u v) (Oct.mul u w) := by
    intro u v w; cases u; cases v; cases w; simp only [Oct.mul, Oct.add, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  have hmulL : ∀ u v w : Oct, Oct.mul (Oct.add u v) w = Oct.add (Oct.mul u w) (Oct.mul v w) := by
    intro u v w; cases u; cases v; cases w; simp only [Oct.mul, Oct.add, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  simp only [jprod2, add, hdot, Oct.conj_add, hmulR, hmulL, Albert.mk.injEq]
  refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
  · generalize Oct.mul (Oct.conj z1) (Oct.conj y2) = p1
    generalize Oct.mul (Oct.conj z1) (Oct.conj y3) = p2
    generalize Oct.mul (Oct.conj z2) (Oct.conj y1) = q1
    generalize Oct.mul (Oct.conj z3) (Oct.conj y1) = q2
    cases x1; cases x2; cases x3; cases p1; cases p2; cases q1; cases q2
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj x1) (Oct.conj z2) = p1
    generalize Oct.mul (Oct.conj x1) (Oct.conj z3) = p2
    generalize Oct.mul (Oct.conj x2) (Oct.conj z1) = q1
    generalize Oct.mul (Oct.conj x3) (Oct.conj z1) = q2
    cases y1; cases y2; cases y3; cases p1; cases p2; cases q1; cases q2
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj y1) (Oct.conj x2) = p1
    generalize Oct.mul (Oct.conj y1) (Oct.conj x3) = p2
    generalize Oct.mul (Oct.conj y2) (Oct.conj x1) = q1
    generalize Oct.mul (Oct.conj y3) (Oct.conj x1) = q2
    cases z1; cases z2; cases z3; cases p1; cases p2; cases q1; cases q2
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem jprod2_sub_right (A B C : Albert) :
    jprod2 A (sub B C) = sub (jprod2 A B) (jprod2 A C) := by
  rcases A with ⟨α1, β1, γ1, x1, y1, z1⟩
  rcases B with ⟨α2, β2, γ2, x2, y2, z2⟩
  rcases C with ⟨α3, β3, γ3, x3, y3, z3⟩
  simp only [jprod2, sub, oct_dot_sub_right, oct_conj_sub, oct_mul_sub_right, oct_mul_sub_left,
             Albert.mk.injEq]
  refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
  · generalize Oct.mul (Oct.conj z1) (Oct.conj y2) = p1
    generalize Oct.mul (Oct.conj z1) (Oct.conj y3) = p2
    generalize Oct.mul (Oct.conj z2) (Oct.conj y1) = q1
    generalize Oct.mul (Oct.conj z3) (Oct.conj y1) = q2
    cases x1; cases x2; cases x3; cases p1; cases p2; cases q1; cases q2
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj x1) (Oct.conj z2) = p1
    generalize Oct.mul (Oct.conj x1) (Oct.conj z3) = p2
    generalize Oct.mul (Oct.conj x2) (Oct.conj z1) = q1
    generalize Oct.mul (Oct.conj x3) (Oct.conj z1) = q2
    cases y1; cases y2; cases y3; cases p1; cases p2; cases q1; cases q2
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj y1) (Oct.conj x2) = p1
    generalize Oct.mul (Oct.conj y1) (Oct.conj x3) = p2
    generalize Oct.mul (Oct.conj y2) (Oct.conj x1) = q1
    generalize Oct.mul (Oct.conj y3) (Oct.conj x1) = q2
    cases z1; cases z2; cases z3; cases p1; cases p2; cases q1; cases q2
    simp only [Oct.add, Oct.sub, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem jprod2_smul_right (k : Int) (A B : Albert) :
    jprod2 A (smul k B) = smul k (jprod2 A B) := by
  rcases A with ⟨α1, β1, γ1, x1, y1, z1⟩
  rcases B with ⟨α2, β2, γ2, x2, y2, z2⟩
  simp only [jprod2, smul, oct_dot_smul_right, oct_conj_smul, oct_mul_smul_right, oct_mul_smul_left,
             Albert.mk.injEq]
  refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
  · generalize Oct.mul (Oct.conj z1) (Oct.conj y2) = p
    generalize Oct.mul (Oct.conj z2) (Oct.conj y1) = q
    cases x1; cases x2; cases p; cases q
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj x1) (Oct.conj z2) = p
    generalize Oct.mul (Oct.conj x2) (Oct.conj z1) = q
    cases y1; cases y2; cases p; cases q
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  · generalize Oct.mul (Oct.conj y1) (Oct.conj x2) = p
    generalize Oct.mul (Oct.conj y2) (Oct.conj x1) = q
    cases z1; cases z2; cases p; cases q
    simp only [Oct.add, Oct.smul, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- MAIN THEOREM 2b (Universal Freudenthal-Jordan Cubic Cayley-Hamilton Theorem on J_3(O_Z)):
    For EVERY 27-dimensional octonionic Hermitian matrix X in J_3(O_Z):
      2*(X o X^2) - 2*Tr(X)*X^2 + 2*S(X)*X - 2*det(X)*I_3 = 0. -/
theorem freudenthal_cayley_hamilton (X : Albert) :
    sub (add (sub (jprod2 X (sq X)) (smul (2 * tr X) (sq X))) (smul (2 * s2 X) X))
        (smul (2 * det X) idMat) = zero := by
  have h1 := freudenthal_adjoint_identity X
  rw [adj_eq_poly, jprod2_add_right, jprod2_sub_right, jprod2_smul_right, jprod2_smul_right,
      jprod2_self, jprod2_id] at h1
  have hsmul : ∀ (a b : Int) (M : Albert), smul a (smul b M) = smul (a * b) M := by
    intro a b M; rcases M with ⟨α, β, γ, x, y, z⟩
    cases x; cases y; cases z
    simp only [smul, Oct.smul, Albert.mk.injEq, Oct.mk.injEq]
    refine ⟨by grind, by grind, by grind,
            ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
            ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩,
            ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩⟩
  rw [hsmul, hsmul] at h1
  have hcomm1 : tr X * 2 = 2 * tr X := Int.mul_comm (tr X) 2
  have hcomm2 : s2 X * 2 = 2 * s2 X := Int.mul_comm (s2 X) 2
  rw [hcomm1, hcomm2] at h1
  rw [h1]
  rcases smul (2 * det X) idMat with ⟨α, β, γ, x, y, z⟩
  cases x; cases y; cases z
  simp only [sub, zero, Oct.sub, Oct.zero, Albert.mk.injEq, Oct.mk.injEq]
  refine ⟨by omega, by omega, by omega,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

/-- MAIN THEOREM 2c (Universal E_6 Rank-1 Primitive Idempotent / Null-Cone Theorem):
    If X# = 0 and Tr(X) = 1 in J_3(O_Z), then X^2 = X, S(X) = 0, and det(X) = 0. -/
theorem rank1_primitive_idempotent (X : Albert) (hadj : adj X = zero) (htr : tr X = 1) :
    sq X = X ∧ s2 X = 0 ∧ det X = 0 := by
  have hdet : det X = 0 := by
    have h1 := freudenthal_adjoint_identity X
    rw [hadj] at h1
    have h2 : (jprod2 X zero).α = (smul (2 * det X) idMat).α := congrArg Albert.α h1
    simp only [jprod2, zero, smul, idMat, Oct.dot, Oct.zero] at h2
    omega
  have hs2 : s2 X = 0 := by
    have hα : (adj X).α = 0 := congrArg Albert.α hadj
    have hβ : (adj X).β = 0 := congrArg Albert.β hadj
    have hγ : (adj X).γ = 0 := congrArg Albert.γ hadj
    simp only [adj] at hα hβ hγ
    simp only [s2]; omega
  have hsq : sq X = X := by
    have hp := adj_eq_poly X
    rw [hadj, htr, hs2] at hp
    generalize hsq_def : sq X = S at hp ⊢
    rcases X with ⟨α, β, γ, x, y, z⟩
    rcases S with ⟨α2, β2, γ2, x2, y2, z2⟩
    cases x; cases y; cases z; cases x2; cases y2; cases z2
    simp only [zero, add, sub, smul, idMat, Oct.add, Oct.sub, Oct.smul, Oct.zero,
               Albert.mk.injEq, Oct.mk.injEq] at hp ⊢
    rcases hp with ⟨h1, h2, h3, ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩,
                    ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩,
                    ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩⟩
    refine ⟨by omega, by omega, by omega,
            ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  exact ⟨hsq, hs2, hdet⟩

end Albert

/-! ## Section 3: Exact 240-Root E_8 System, Lossless NVFP4 E2M1 Codec,
    Spherical 7-Design, and E_8 -> E_6 x SU(3) -> G_SM x U(1)_chi x U(1)_psi Branching -/

/-- Exact 8D E_8 root scaled by 2 so all coordinates lie in {-2, -1, 0, +1, +2}. -/
structure Vec8 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  v6 : Int
  v7 : Int
  deriving DecidableEq, Repr

def Vec8.dotX4 (a b : Vec8) : Int :=
  a.v0 * b.v0 + a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3 +
  a.v4 * b.v4 + a.v5 * b.v5 + a.v6 * b.v6 + a.v7 * b.v7

def Vec8.neg (a : Vec8) : Vec8 :=
  ⟨-a.v0, -a.v1, -a.v2, -a.v3, -a.v4, -a.v5, -a.v6, -a.v7⟩

def Vec8.toList (a : Vec8) : List Int :=
  [a.v0, a.v1, a.v2, a.v3, a.v4, a.v5, a.v6, a.v7]

def mkIntRoot (i j : Nat) (s : Int) : Vec8 :=
  let c (k : Nat) : Int := if k == i then 2 else if k == j then s else 0
  ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7⟩

def posIntRoots : List Vec8 :=
  (List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      if i < j then [mkIntRoot i j 2, mkIntRoot i j (-2)] else []

def mkSpinorRoot (k : Nat) : Vec8 :=
  let bit (b : Nat) : Nat := (k >>> b) &&& 1
  let s (b : Nat) : Int := if bit b == 1 then -1 else 1
  let pc : Nat := bit 0 + bit 1 + bit 2 + bit 3 + bit 4 + bit 5
  let s7 : Int := if pc % 2 == 1 then -1 else 1
  ⟨1, s 0, s 1, s 2, s 3, s 4, s 5, s7⟩

def posSpinorRoots : List Vec8 :=
  (List.range 64).map mkSpinorRoot

def posE8Roots : List Vec8 := posIntRoots ++ posSpinorRoots

/-- Exact canonical 240 roots of E_8 = 120 positive roots + 120 negative roots. -/
def e8Roots : List Vec8 := posE8Roots ++ posE8Roots.map Vec8.neg

/-- Exact lossless NVFP4 E2M1 nibble encoder/decoder for {-1, -0.5, 0, +0.5, +1} (scaled x2). -/
def e2m1FromX2 : Int → Nat
  | 2 => 2
  | 1 => 1
  | -1 => 9
  | -2 => 10
  | _ => 0

def x2FromE2m1 : Nat → Int
  | 2 => 2
  | 1 => 1
  | 9 => -1
  | 10 => -2
  | _ => 0

set_option maxRecDepth 4096 in
/-- MAIN THEOREM 3a: Exact 240 roots of E_8: count=240, all distinct, all ||v||^2 = 2,
    and 100% lossless NVFP4 E2M1 coordinate roundtrip on all 1,920 coordinates. -/
theorem e8_roots_240_distinct_norm2_and_nvfp4_lossless :
    e8Roots.length = 240 ∧
    e8Roots.eraseDups.length = 240 ∧
    e8Roots.all (fun v => Vec8.dotX4 v v == 8) = true ∧
    e8Roots.all (fun v => v.toList.all (fun c => x2FromE2m1 (e2m1FromX2 c) == c)) = true := by
  decide

/-- Compute exact E_8 root Gram inner-product histogram (+2, +1, 0, -1, -2) for a root u
    against all 240 roots by folding over the 120 positive roots using |u . v| (counting +v and -v). -/
def rootLocalHistFast (u : Vec8) : Nat × Nat × Nat × Nat × Nat :=
  posE8Roots.foldl (fun (c2, c1, c0, cm1, cm2) v =>
    match (Vec8.dotX4 u v).natAbs with
    | 8 => (c2 + 1, c1, c0, cm1, cm2 + 1)
    | 4 => (c2, c1 + 1, c0, cm1 + 1, cm2)
    | 0 => (c2, c1, c0 + 2, cm1, cm2)
    | _ => (c2, c1, c0, cm1, cm2)) (0, 0, 0, 0, 0)

private theorem dotX4_neg_left (u v : Vec8) : Vec8.dotX4 (Vec8.neg u) v = -Vec8.dotX4 u v := by
  cases u; cases v; simp only [Vec8.dotX4, Vec8.neg]; grind

private theorem rootLocalHistFast_neg (u : Vec8) :
    rootLocalHistFast (Vec8.neg u) = rootLocalHistFast u := by
  simp only [rootLocalHistFast, dotX4_neg_left, Int.natAbs_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- MAIN THEOREM 3b (Exact E_8 Gram Spectrum):
    Every root of E_8 (all 120 positive roots by kernel evaluation, and all 120 negative roots
    by rootLocalHistFast_neg) has exact local Gram histogram (1, 56, 126, 56, 1), yielding the
    exact 57,600-pair global Gram spectrum (240, 13440, 30240, 13440, 240). -/
theorem e8_gram_exact_local_and_global_spectrum :
    (∀ u ∈ e8Roots, rootLocalHistFast u = (1, 56, 126, 56, 1)) ∧
    (240 * 1, 240 * 56, 240 * 126, 240 * 56, 240 * 1) = (240, 13440, 30240, 13440, 240) := by
  have hint : posIntRoots.all (fun u => rootLocalHistFast u == (1, 56, 126, 56, 1)) = true := by
    decide
  have hsp : posSpinorRoots.all (fun u => rootLocalHistFast u == (1, 56, 126, 56, 1)) = true := by
    decide
  have hpos : ∀ u ∈ posE8Roots, rootLocalHistFast u = (1, 56, 126, 56, 1) := by
    intro u hu
    simp only [posE8Roots, List.mem_append] at hu
    rcases hu with h1 | h2
    · exact beq_iff_eq.mp (List.all_eq_true.mp hint u h1)
    · exact beq_iff_eq.mp (List.all_eq_true.mp hsp u h2)
  refine ⟨?_, rfl⟩
  intro u hu
  simp only [e8Roots, List.mem_append, List.mem_map] at hu
  rcases hu with h1 | ⟨w, hw, rfl⟩
  · exact hpos u h1
  · rw [rootLocalHistFast_neg]; exact hpos w hw

set_option maxRecDepth 4096 in
/-- MAIN THEOREM 3c (Exact E_8 Spherical 7-Design Moments & Degree-8 Anisotropy Break):
    Along e_0: sum (v.e_0)^2 = 60, sum (v.e_0)^4 = 36, sum (v.e_0)^6 = 30,
    and at degree 8: 2*sum (v.e_0)^8 = 57 ≠ 78 = 2*sum (v.(e_0+e_1)/sqrt(2))^8. -/
theorem e8_spherical_7design_and_deg8_anisotropy :
    (e8Roots.foldl (fun s v => s + v.v0 * v.v0) 0 = 60 * 4) ∧
    (e8Roots.foldl (fun s v => let q := v.v0 * v.v0; s + q * q) 0 = 36 * 16) ∧
    (e8Roots.foldl (fun s v => let q := v.v0 * v.v0; s + q * q * q) 0 = 30 * 64) ∧
    (e8Roots.foldl (fun s v => let q := v.v0 * v.v0; let q2 := q * q; s + q2 * q2) 0 = 57 * 128) ∧
    (e8Roots.foldl (fun s v => let u := v.v0 + v.v1; let q := u * u; let q2 := q * q; s + q2 * q2) 0 = 78 * 2048) ∧
    ((57 : Int) ≠ 78) := by
  decide

/-- SU(3)_fam weight (w1, w2) = (2*(v5-v6), 2*(v6-v7)) in E_8 -> E_6 x SU(3)_fam. -/
def su3Weight (v : Vec8) : Int × Int := (v.v5 - v.v6, v.v6 - v.v7)

def gen1Roots : List Vec8 := e8Roots.filter (fun v => su3Weight v == (2, 0))
def gen2Roots : List Vec8 := e8Roots.filter (fun v => su3Weight v == (-2, 2))
def gen3Roots : List Vec8 := e8Roots.filter (fun v => su3Weight v == (0, -2))
def e6AdjRoots : List Vec8 := e8Roots.filter (fun v => su3Weight v == (0, 0))
def anti81Roots : List Vec8 :=
  e8Roots.filter (fun v => su3Weight v == (-2, 0) || su3Weight v == (2, -2) || su3Weight v == (0, 2))
def su3AdjRoots : List Vec8 :=
  e8Roots.filter (fun v =>
    let w := su3Weight v
    w != (0, 0) && w != (2, 0) && w != (-2, 2) && w != (0, -2) &&
    w != (-2, 0) && w != (2, -2) && w != (0, 2))

/-- Integer-scaled U(1)_Y, U(1)_chi, U(1)_psi charges extracted directly from E_8 coordinates. -/
def qY (v : Vec8) : Int := 2 * (v.v0 + v.v1 + v.v2) - 3 * (v.v3 + v.v4)
def qChi (v : Vec8) : Int := v.v0 + v.v1 + v.v2 + v.v3 + v.v4
def qPsi (v : Vec8) : Int := v.v5 + v.v6 + v.v7

def all13AnomaliesZero (rs : List Vec8) : Bool :=
  let sY := rs.foldl (fun s v => s + qY v) 0
  let sC := rs.foldl (fun s v => s + qChi v) 0
  let sP := rs.foldl (fun s v => s + qPsi v) 0
  let sY3 := rs.foldl (fun s v => s + qY v ^ 3) 0
  let sC3 := rs.foldl (fun s v => s + qChi v ^ 3) 0
  let sP3 := rs.foldl (fun s v => s + qPsi v ^ 3) 0
  let sY2C := rs.foldl (fun s v => s + qY v ^ 2 * qChi v) 0
  let sYC2 := rs.foldl (fun s v => s + qY v * qChi v ^ 2) 0
  let sY2P := rs.foldl (fun s v => s + qY v ^ 2 * qPsi v) 0
  let sYP2 := rs.foldl (fun s v => s + qY v * qPsi v ^ 2) 0
  let sC2P := rs.foldl (fun s v => s + qChi v ^ 2 * qPsi v) 0
  let sCP2 := rs.foldl (fun s v => s + qChi v * qPsi v ^ 2) 0
  let sYCP := rs.foldl (fun s v => s + qY v * qChi v * qPsi v) 0
  sY == 0 && sC == 0 && sP == 0 &&
  sY3 == 0 && sC3 == 0 && sP3 == 0 &&
  sY2C == 0 && sYC2 == 0 && sY2P == 0 && sYP2 == 0 &&
  sC2P == 0 && sCP2 == 0 && sYCP == 0

def su2DoubletCount (rs : List Vec8) : Nat :=
  (rs.filter (fun v => v.v3 != v.v4)).length / 2

/-- MAIN THEOREM 3d (Exact E_8 -> E_6 x SU(3) -> SO(10) x U(1)_psi x SU(3) -> G_SM x U(1)^2
    3-Generation Branching & Full 13-Equation Anomaly Cancellation Theorem):
    240 = 72 (E_6 adj) + 6 (SU(3)_fam adj) + 3 x 27 (3 chiral generations: 16 + 10 + 1) + 81 (anti),
    every generation cancels all 13 U(1)_Y x U(1)_chi x U(1)_psi linear/cubic/mixed anomalies,
    and carries 6 (even) SU(2)_L doublets satisfying Witten global SU(2) anomaly parity. -/
theorem e8_branching_3gen_anomalies_and_witten :
    e6AdjRoots.length = 72 ∧
    su3AdjRoots.length = 6 ∧
    gen1Roots.length = 27 ∧
    gen2Roots.length = 27 ∧
    gen3Roots.length = 27 ∧
    anti81Roots.length = 81 ∧
    72 + 6 + 27 + 27 + 27 + 81 = 240 ∧
    (gen1Roots.filter (fun v => qPsi v == -1)).length = 16 ∧
    (gen1Roots.filter (fun v => qPsi v == 2)).length = 10 ∧
    (gen1Roots.filter (fun v => qPsi v == -4)).length = 1 ∧
    all13AnomaliesZero gen1Roots = true ∧
    all13AnomaliesZero gen2Roots = true ∧
    all13AnomaliesZero gen3Roots = true ∧
    su2DoubletCount gen1Roots = 6 ∧
    su2DoubletCount gen2Roots = 6 ∧
    su2DoubletCount gen3Roots = 6 := by
  decide

/-! ## Section 4: Four Adversarial Broken-Model Negative Controls (neg_ctrl_*) -/

/-- Negative Control 1: Flipping one Fano orientation sign in octonion multiplication breaks
    the Degen-Graves 8-square multiplicativity identity N(x*y) = N(x)*N(y). -/
theorem neg_ctrl_fano_sign_flip_breaks_8sq :
    ∃ a b : Oct, Oct.norm (Oct.mulBrokenFano a b) ≠ Oct.norm a * Oct.norm b := by
  refine ⟨⟨1, 2, -1, 3, 1, -2, 1, 2⟩, ⟨-2, 1, 3, -1, 2, 1, -3, 1⟩, by decide⟩

/-- Negative Control 2: An odd-minus-count spinor vector (-1/2, +1/2, ..., +1/2) fails E_8
    even-lattice integrality (its x4 inner product with e_0 + e_1 is 0, while with
    (+1/2,...,+1/2) is 6 = 3/2*4, NOT a multiple of 4!). -/
theorem neg_ctrl_odd_spinor_parity_breaks_e8_integrality :
    let badSpinor : Vec8 := ⟨-1, 1, 1, 1, 1, 1, 1, 1⟩
    let evenSpinor : Vec8 := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
    Vec8.dotX4 badSpinor evenSpinor % 4 ≠ 0 := by
  decide

/-- Negative Control 3: Perturbing the Freudenthal cubic determinant by +1 violates the
    Albert algebra Cayley-Hamilton identity on an explicit non-associative octonionic matrix. -/
theorem neg_ctrl_broken_albert_det_fails_cayley_hamilton :
    let X : Albert := ⟨2, -1, 3, ⟨0, 1, 0, 0, 1, 0, 0, 0⟩,
                                 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩,
                                 ⟨0, 1, 0, 1, 0, 0, 0, 0⟩⟩
    Albert.sub (Albert.add (Albert.sub (Albert.jprod2 X (Albert.sq X))
                (Albert.smul (2 * Albert.tr X) (Albert.sq X)))
                (Albert.smul (2 * Albert.s2 X) X))
               (Albert.smul (2 * (Albert.det X + 1)) Albert.idMat) ≠ Albert.zero := by
  decide

/-- Negative Control 4: Dropping the SO(10) singlet (1 state with Q_psi = -4) from a 27-root
    E_6 generation yields a 26-state multiplet that FAILS U(1)_psi anomaly cancellation. -/
theorem neg_ctrl_26root_missing_singlet_breaks_e6_anomaly :
    let brokenGen := gen1Roots.filter (fun v => qPsi v != -4)
    brokenGen.length = 26 ∧ all13AnomaliesZero brokenGen = false := by
  decide

#print axioms Oct.norm_mul
#print axioms Oct.left_alt
#print axioms Oct.right_alt
#print axioms Oct.flexible
#print axioms Oct.re_mul_assoc
#print axioms Oct.nonassociative_witness
#print axioms Albert.freudenthal_adjoint_identity
#print axioms Albert.freudenthal_cayley_hamilton
#print axioms Albert.rank1_primitive_idempotent
#print axioms e8_roots_240_distinct_norm2_and_nvfp4_lossless
#print axioms e8_gram_exact_local_and_global_spectrum
#print axioms e8_spherical_7design_and_deg8_anisotropy
#print axioms e8_branching_3gen_anomalies_and_witten
#print axioms neg_ctrl_fano_sign_flip_breaks_8sq
#print axioms neg_ctrl_odd_spinor_parity_breaks_e8_integrality
#print axioms neg_ctrl_broken_albert_det_fails_cayley_hamilton
#print axioms neg_ctrl_26root_missing_singlet_breaks_e6_anomaly

end PhysGaugeE8AlbertRoots
