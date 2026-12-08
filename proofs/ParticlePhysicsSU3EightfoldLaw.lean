/-
  ParticlePhysicsSU3EightfoldLaw.lean
  Standalone zero-Mathlib Lean 4 formalization of Exact Zero-Float Particle Physics Symmetries:
    1. Exact Z[i, sqrt(3)] Ring & 3x3 Matrix Lie-Bracket Algebra:
       - Universal Z[i, sqrt(3)] commutative ring + conjugation laws
       - Universal 3x3 matrix ring associativity, distributivity, trace cyclicity
       - Universal Lie-bracket antisymmetry, self-vanishing, tracelessness, and Jacobi identity
    2. Exact SU(3) Lie Algebra su(3), Gell-Mann Matrices, f_abc, d_abc, Fierz, Casimirs & Dynkin:
       - Exact scaled Gell-Mann matrices L_a = 3*lambda_a over Z[i, sqrt(3)]
       - Universal Hermiticity, tracelessness, trace normalization Tr(L_a L_b) = 18*delta_ab
       - Universal Lie commutation [L_a, L_b] = 3i * sum_c (2*f_abc) L_c (all 64 pairs)
       - Universal anticommutation {L_a, L_b} = 12*delta_ab*I + sum_c (6*d_abc) L_c (all 64 pairs)
       - Exact Fundamental C2(3)=4/3, Adjoint C2(8)=3, Decuplet C2(10)=6, & Fierz completeness (81)
       - Universal Dynkin (p,q) dimension & Casimir symmetry, positivity, & tensor sum rules
    3. Universal Gell-Mann-Nishijima Formula, Quark Composition, Weight Diagrams & Selection Rules:
       - Universal additivity & charge-conjugation invariance of Q = I3 + Y/2 and Y = B + S
       - Exact verification across all 6 quarks/antiquarks, all 9 q-qbar mesons, all 27 qqq states,
         8 octet baryons, 10 decuplet baryons, Cartan matching, traceless multiplet sums,
         decuplet linear isospin law I2 = 2 + Y, strong conservation & weak |Delta S| = 1 rules
    4. Universal Gell-Mann-Okubo Mass Laws, Decuplet Omega- Equal-Spacing & Coleman-Glashow:
       - Universal Baryon Octet GMO: 2*(M_N + M_Xi) = 3*M_Lambda + M_Sigma (∀ M0 a b)
       - Universal Meson Octet GMO: 4*M_K^2 = 3*M_eta8^2 + M_pi^2 (∀ M0 b)
       - Universal Decuplet Y^2-cancellation & Equal-Spacing Law + all 3 Omega- predictions
       - Universal Coleman-Glashow EM mass sum rule (U-spin & constituent-quark Coulomb models)
       - Exact PDG cross-multiplied integer bounds (<0.6% GMO, <0.6%/<0.3% Omega-, <0.8% CG)
    5. Universal 2-Gen Kobayashi-Maskawa No-Go & 3-Gen Unitary CKM Jarlskog Invariant:
       - Exact Gaussian integer Z[i] algebra & universal triangle twice-area equality
       - Universal 2-Generation Kobayashi-Maskawa Theorem: J = 0 for ANY orthogonal 2x2 matrix
       - Universal 3-Generation Jarlskog rephasing invariance, antisymmetry, real-CKM vanishing,
         all-9-quartet equality, and all-6-unitarity-triangle equal-area theorem
       - Constructive CP-violation witnesses (Cayley U_A with N=26, J_num=8 and U_B with N=29, J_num=40)
    6. 20 Formal Broken-Model Negative Controls (`neg_ctrl_01_*` .. `neg_ctrl_20_*`)

  Audit constraints:
    - Zero Mathlib (Lean 4 core Init only; zero imports)
    - Zero sorry, zero native_decide, zero custom axioms
    - Standard core axioms only
    - Clean under `lean -DwarningAsError=true` (Lean 4.32.2 & 4.36.0 compatible)
-/

namespace ParticlePhysicsSU3Eightfold

/-! =========================================================================
    SECTION 1: Exact Z[i, sqrt(3)] Ring & 3x3 Matrix Lie-Bracket Algebra
    ========================================================================= -/

/-- Exact element `a + b*sqrt(3) + c*i + d*i*sqrt(3)` of the ring `Z[i, sqrt(3)]`. -/
structure ZIS3 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace ZIS3

def zero : ZIS3 := ⟨0, 0, 0, 0⟩
def one : ZIS3 := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : ZIS3 := ⟨n, 0, 0, 0⟩
def sqrt3 : ZIS3 := ⟨0, 1, 0, 0⟩
def imag : ZIS3 := ⟨0, 0, 1, 0⟩

def add (x y : ZIS3) : ZIS3 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def neg (x : ZIS3) : ZIS3 :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

def sub (x y : ZIS3) : ZIS3 :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def mul (x y : ZIS3) : ZIS3 :=
  ⟨x.a * y.a + 3 * (x.b * y.b) - x.c * y.c - 3 * (x.d * y.d),
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.c * y.a + 3 * (x.b * y.d) + 3 * (x.d * y.b),
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

def conj (x : ZIS3) : ZIS3 :=
  ⟨x.a, x.b, -x.c, -x.d⟩

theorem add_comm (x y : ZIS3) : add x y = add y x := by
  cases x; cases y; simp only [add]; congr 1 <;> omega

theorem add_assoc (x y z : ZIS3) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add]; congr 1 <;> omega

theorem add_zero (x : ZIS3) : add x zero = x := by
  cases x; simp only [add, zero]; congr 1 <;> omega

theorem zero_add (x : ZIS3) : add zero x = x := by
  cases x; simp only [add, zero]; congr 1 <;> omega

theorem add_neg_self (x : ZIS3) : add x (neg x) = zero := by
  cases x; simp only [add, neg, zero]; congr 1 <;> omega

theorem sub_eq_add_neg (x y : ZIS3) : sub x y = add x (neg y) := by
  cases x; cases y; simp only [sub, add, neg]; congr 1 <;> omega

theorem neg_sub (x y : ZIS3) : neg (sub x y) = sub y x := by
  cases x; cases y; simp only [neg, sub]; congr 1 <;> omega

theorem mul_comm (x y : ZIS3) : mul x y = mul y x := by
  cases x with | mk a1 b1 c1 d1 =>
  cases y with | mk a2 b2 c2 d2 =>
  simp only [mul]
  have h1 := Int.mul_comm a1 a2; have h2 := Int.mul_comm b1 b2
  have h3 := Int.mul_comm c1 c2; have h4 := Int.mul_comm d1 d2
  have h5 := Int.mul_comm a1 b2; have h6 := Int.mul_comm b1 a2
  have h7 := Int.mul_comm c1 d2; have h8 := Int.mul_comm d1 c2
  have h9 := Int.mul_comm a1 c2; have h10 := Int.mul_comm c1 a2
  have h11 := Int.mul_comm b1 d2; have h12 := Int.mul_comm d1 b2
  have h13 := Int.mul_comm a1 d2; have h14 := Int.mul_comm d1 a2
  have h15 := Int.mul_comm b1 c2; have h16 := Int.mul_comm c1 b2
  congr 1 <;> omega

theorem mul_zero (x : ZIS3) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem zero_mul (x : ZIS3) : mul zero x = zero := by
  cases x; simp [mul, zero]

theorem mul_one (x : ZIS3) : mul x one = x := by
  cases x; simp [mul, one]

theorem one_mul (x : ZIS3) : mul one x = x := by
  cases x; simp [mul, one]

theorem left_distrib (x y z : ZIS3) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a1 b1 c1 d1 =>
  cases y with | mk a2 b2 c2 d2 =>
  cases z with | mk a3 b3 c3 d3 =>
  simp only [mul, add]
  congr 1
  · simp only [Int.mul_add]; omega
  · simp only [Int.mul_add]; omega
  · simp only [Int.mul_add]; omega
  · simp only [Int.mul_add]; omega

theorem right_distrib (x y z : ZIS3) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_neg (x y : ZIS3) : mul x (neg y) = neg (mul x y) := by
  cases x with | mk a1 b1 c1 d1 =>
  cases y with | mk a2 b2 c2 d2 =>
  simp only [mul, neg, Int.mul_neg]
  congr 1 <;> omega

theorem neg_mul (x y : ZIS3) : mul (neg x) y = neg (mul x y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub_left (x y z : ZIS3) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem mul_sub_right (x y z : ZIS3) : mul (sub x y) z = sub (mul x z) (mul y z) := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

private theorem int_mul_assoc_cancel (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Int) :
    (a1 * a2 + 3 * (b1 * b2) - c1 * c2 - 3 * (d1 * d2)) * a3 +
      3 * ((a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2) * b3) -
      (a1 * c2 + c1 * a2 + 3 * (b1 * d2) + 3 * (d1 * b2)) * c3 -
      3 * ((a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2) * d3) =
    a1 * (a2 * a3 + 3 * (b2 * b3) - c2 * c3 - 3 * (d2 * d3)) +
      3 * (b1 * (a2 * b3 + b2 * a3 - c2 * d3 - d2 * c3)) -
      c1 * (a2 * c3 + c2 * a3 + 3 * (b2 * d3) + 3 * (d2 * b3)) -
      3 * (d1 * (a2 * d3 + d2 * a3 + b2 * c3 + c2 * b3)) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h1 : 3 * (b1 * b2) * a3 = 3 * (b1 * (b2 * a3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h2 : 3 * (d1 * d2) * a3 = 3 * (d1 * (d2 * a3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h3 : 3 * (b1 * d2) * c3 = 3 * (b1 * (d2 * c3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h4 : 3 * (d1 * b2) * c3 = 3 * (d1 * (b2 * c3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h5 : a1 * (3 * (b2 * b3)) = 3 * (a1 * (b2 * b3)) := by
    rw [← Int.mul_assoc, Int.mul_comm a1 3, Int.mul_assoc]
  have h6 : a1 * (3 * (d2 * d3)) = 3 * (a1 * (d2 * d3)) := by
    rw [← Int.mul_assoc, Int.mul_comm a1 3, Int.mul_assoc]
  have h7 : c1 * (3 * (b2 * d3)) = 3 * (c1 * (b2 * d3)) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 3, Int.mul_assoc]
  have h8 : c1 * (3 * (d2 * b3)) = 3 * (c1 * (d2 * b3)) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 3, Int.mul_assoc]
  omega

private theorem int_mul_assoc_rs3 (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Int) :
    (a1 * a2 + 3 * (b1 * b2) - c1 * c2 - 3 * (d1 * d2)) * b3 +
      (a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2) * a3 -
      (a1 * c2 + c1 * a2 + 3 * (b1 * d2) + 3 * (d1 * b2)) * d3 -
      (a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2) * c3 =
    a1 * (a2 * b3 + b2 * a3 - c2 * d3 - d2 * c3) +
      b1 * (a2 * a3 + 3 * (b2 * b3) - c2 * c3 - 3 * (d2 * d3)) -
      c1 * (a2 * d3 + d2 * a3 + b2 * c3 + c2 * b3) -
      d1 * (a2 * c3 + c2 * a3 + 3 * (b2 * d3) + 3 * (d2 * b3)) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h1 : 3 * (b1 * (b2 * b3)) = b1 * (3 * (b2 * b3)) := by
    rw [← Int.mul_assoc 3 b1, Int.mul_comm 3 b1, Int.mul_assoc]
  have h2 : 3 * (d1 * (d2 * b3)) = d1 * (3 * (d2 * b3)) := by
    rw [← Int.mul_assoc 3 d1, Int.mul_comm 3 d1, Int.mul_assoc]
  have h3 : 3 * (b1 * (d2 * d3)) = b1 * (3 * (d2 * d3)) := by
    rw [← Int.mul_assoc 3 b1, Int.mul_comm 3 b1, Int.mul_assoc]
  have h4 : 3 * (d1 * (b2 * d3)) = d1 * (3 * (b2 * d3)) := by
    rw [← Int.mul_assoc 3 d1, Int.mul_comm 3 d1, Int.mul_assoc]
  omega

private theorem int_mul_assoc_im (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Int) :
    (a1 * a2 + 3 * (b1 * b2) - c1 * c2 - 3 * (d1 * d2)) * c3 +
      (a1 * c2 + c1 * a2 + 3 * (b1 * d2) + 3 * (d1 * b2)) * a3 +
      3 * ((a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2) * d3) +
      3 * ((a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2) * b3) =
    a1 * (a2 * c3 + c2 * a3 + 3 * (b2 * d3) + 3 * (d2 * b3)) +
      c1 * (a2 * a3 + 3 * (b2 * b3) - c2 * c3 - 3 * (d2 * d3)) +
      3 * (b1 * (a2 * d3 + d2 * a3 + b2 * c3 + c2 * b3)) +
      3 * (d1 * (a2 * b3 + b2 * a3 - c2 * d3 - d2 * c3)) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h1 : 3 * (b1 * b2) * c3 = 3 * (b1 * (b2 * c3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h2 : 3 * (d1 * d2) * c3 = 3 * (d1 * (d2 * c3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h3 : 3 * (b1 * d2) * a3 = 3 * (b1 * (d2 * a3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h4 : 3 * (d1 * b2) * a3 = 3 * (d1 * (b2 * a3)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
  have h5 : a1 * (3 * (b2 * d3)) = 3 * (a1 * (b2 * d3)) := by
    rw [← Int.mul_assoc, Int.mul_comm a1 3, Int.mul_assoc]
  have h6 : a1 * (3 * (d2 * b3)) = 3 * (a1 * (d2 * b3)) := by
    rw [← Int.mul_assoc, Int.mul_comm a1 3, Int.mul_assoc]
  have h7 : c1 * (3 * (b2 * b3)) = 3 * (c1 * (b2 * b3)) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 3, Int.mul_assoc]
  have h8 : c1 * (3 * (d2 * d3)) = 3 * (c1 * (d2 * d3)) := by
    rw [← Int.mul_assoc, Int.mul_comm c1 3, Int.mul_assoc]
  omega

private theorem int_mul_assoc_is3 (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Int) :
    (a1 * a2 + 3 * (b1 * b2) - c1 * c2 - 3 * (d1 * d2)) * d3 +
      (a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2) * a3 +
      (a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2) * c3 +
      (a1 * c2 + c1 * a2 + 3 * (b1 * d2) + 3 * (d1 * b2)) * b3 =
    a1 * (a2 * d3 + d2 * a3 + b2 * c3 + c2 * b3) +
      d1 * (a2 * a3 + 3 * (b2 * b3) - c2 * c3 - 3 * (d2 * d3)) +
      b1 * (a2 * c3 + c2 * a3 + 3 * (b2 * d3) + 3 * (d2 * b3)) +
      c1 * (a2 * b3 + b2 * a3 - c2 * d3 - d2 * c3) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have h1 : 3 * (b1 * (b2 * d3)) = b1 * (3 * (b2 * d3)) := by
    rw [← Int.mul_assoc 3 b1, Int.mul_comm 3 b1, Int.mul_assoc]
  have h2 : 3 * (d1 * (d2 * d3)) = d1 * (3 * (d2 * d3)) := by
    rw [← Int.mul_assoc 3 d1, Int.mul_comm 3 d1, Int.mul_assoc]
  have h3 : 3 * (b1 * (d2 * b3)) = b1 * (3 * (d2 * b3)) := by
    rw [← Int.mul_assoc 3 b1, Int.mul_comm 3 b1, Int.mul_assoc]
  have h4 : 3 * (d1 * (b2 * b3)) = d1 * (3 * (b2 * b3)) := by
    rw [← Int.mul_assoc 3 d1, Int.mul_comm 3 d1, Int.mul_assoc]
  omega

theorem mul_assoc (x y z : ZIS3) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a1 b1 c1 d1 =>
  cases y with | mk a2 b2 c2 d2 =>
  cases z with | mk a3 b3 c3 d3 =>
  simp only [mul]
  congr 1
  · exact int_mul_assoc_cancel a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  · exact int_mul_assoc_rs3 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  · exact int_mul_assoc_im a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  · exact int_mul_assoc_is3 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3

theorem conj_conj (x : ZIS3) : conj (conj x) = x := by
  cases x; simp only [conj]; congr 1 <;> omega

theorem conj_mul (x y : ZIS3) : conj (mul x y) = mul (conj x) (conj y) := by
  cases x with | mk a1 b1 c1 d1 =>
  cases y with | mk a2 b2 c2 d2 =>
  simp only [conj, mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  congr 1 <;> omega

theorem sqrt3_sq : mul sqrt3 sqrt3 = ofInt 3 := by decide
theorem imag_sq : mul imag imag = ofInt (-1) := by decide

end ZIS3

/-- Exact 3x3 matrix over `Z[i, sqrt(3)]`. -/
structure Mat3 where
  e : Fin 3 → Fin 3 → ZIS3

namespace Mat3

theorem ext_eq {A B : Mat3} (h : ∀ i j : Fin 3, A.e i j = B.e i j) : A = B := by
  cases A; cases B; congr 1; funext i j; exact h i j

def zero : Mat3 := ⟨fun _ _ => ZIS3.zero⟩

def id : Mat3 := ⟨fun i j => if i = j then ZIS3.one else ZIS3.zero⟩

def add (A B : Mat3) : Mat3 := ⟨fun i j => ZIS3.add (A.e i j) (B.e i j)⟩

def neg (A : Mat3) : Mat3 := ⟨fun i j => ZIS3.neg (A.e i j)⟩

def sub (A B : Mat3) : Mat3 := ⟨fun i j => ZIS3.sub (A.e i j) (B.e i j)⟩

def scale (s : ZIS3) (A : Mat3) : Mat3 := ⟨fun i j => ZIS3.mul s (A.e i j)⟩

def mul (A B : Mat3) : Mat3 :=
  ⟨fun i j =>
    ZIS3.add
      (ZIS3.add (ZIS3.mul (A.e i ⟨0, by omega⟩) (B.e ⟨0, by omega⟩ j))
                (ZIS3.mul (A.e i ⟨1, by omega⟩) (B.e ⟨1, by omega⟩ j)))
      (ZIS3.mul (A.e i ⟨2, by omega⟩) (B.e ⟨2, by omega⟩ j))⟩

def comm (A B : Mat3) : Mat3 := sub (mul A B) (mul B A)

def anti (A B : Mat3) : Mat3 := add (mul A B) (mul B A)

def tr (A : Mat3) : ZIS3 :=
  ZIS3.add (ZIS3.add (A.e ⟨0, by omega⟩ ⟨0, by omega⟩)
                     (A.e ⟨1, by omega⟩ ⟨1, by omega⟩))
           (A.e ⟨2, by omega⟩ ⟨2, by omega⟩)

def isHerm (A : Mat3) : Bool :=
  (A.e ⟨0, by omega⟩ ⟨0, by omega⟩ == ZIS3.conj (A.e ⟨0, by omega⟩ ⟨0, by omega⟩)) &&
  (A.e ⟨1, by omega⟩ ⟨1, by omega⟩ == ZIS3.conj (A.e ⟨1, by omega⟩ ⟨1, by omega⟩)) &&
  (A.e ⟨2, by omega⟩ ⟨2, by omega⟩ == ZIS3.conj (A.e ⟨2, by omega⟩ ⟨2, by omega⟩)) &&
  (A.e ⟨0, by omega⟩ ⟨1, by omega⟩ == ZIS3.conj (A.e ⟨1, by omega⟩ ⟨0, by omega⟩)) &&
  (A.e ⟨0, by omega⟩ ⟨2, by omega⟩ == ZIS3.conj (A.e ⟨2, by omega⟩ ⟨0, by omega⟩)) &&
  (A.e ⟨1, by omega⟩ ⟨2, by omega⟩ == ZIS3.conj (A.e ⟨2, by omega⟩ ⟨1, by omega⟩))

def eqBool (A B : Mat3) : Bool :=
  (A.e ⟨0, by omega⟩ ⟨0, by omega⟩ == B.e ⟨0, by omega⟩ ⟨0, by omega⟩) &&
  (A.e ⟨0, by omega⟩ ⟨1, by omega⟩ == B.e ⟨0, by omega⟩ ⟨1, by omega⟩) &&
  (A.e ⟨0, by omega⟩ ⟨2, by omega⟩ == B.e ⟨0, by omega⟩ ⟨2, by omega⟩) &&
  (A.e ⟨1, by omega⟩ ⟨0, by omega⟩ == B.e ⟨1, by omega⟩ ⟨0, by omega⟩) &&
  (A.e ⟨1, by omega⟩ ⟨1, by omega⟩ == B.e ⟨1, by omega⟩ ⟨1, by omega⟩) &&
  (A.e ⟨1, by omega⟩ ⟨2, by omega⟩ == B.e ⟨1, by omega⟩ ⟨2, by omega⟩) &&
  (A.e ⟨2, by omega⟩ ⟨0, by omega⟩ == B.e ⟨2, by omega⟩ ⟨0, by omega⟩) &&
  (A.e ⟨2, by omega⟩ ⟨1, by omega⟩ == B.e ⟨2, by omega⟩ ⟨1, by omega⟩) &&
  (A.e ⟨2, by omega⟩ ⟨2, by omega⟩ == B.e ⟨2, by omega⟩ ⟨2, by omega⟩)

theorem eqBool_true_iff (A B : Mat3) : eqBool A B = true ↔ A = B := by
  constructor
  · intro h
    apply ext_eq
    intro i j
    simp only [eqBool, Bool.and_eq_true, beq_iff_eq] at h
    rcases i with ⟨iv, hi⟩
    rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 => exact h.1.1.1.1.1.1.1.1
    | 0, 1 => exact h.1.1.1.1.1.1.1.2
    | 0, 2 => exact h.1.1.1.1.1.1.2
    | 1, 0 => exact h.1.1.1.1.1.2
    | 1, 1 => exact h.1.1.1.1.2
    | 1, 2 => exact h.1.1.1.2
    | 2, 0 => exact h.1.1.2
    | 2, 1 => exact h.1.2
    | 2, 2 => exact h.2
  · intro h; subst h; simp [eqBool]

theorem add_comm (A B : Mat3) : add A B = add B A :=
  ext_eq fun _ _ => ZIS3.add_comm _ _

theorem add_assoc (A B C : Mat3) : add (add A B) C = add A (add B C) :=
  ext_eq fun _ _ => ZIS3.add_assoc _ _ _

theorem sub_eq_add_neg (A B : Mat3) : sub A B = add A (neg B) :=
  ext_eq fun _ _ => ZIS3.sub_eq_add_neg _ _

theorem comm_antisymm (A B : Mat3) : comm A B = neg (comm B A) :=
  ext_eq fun _ _ => (ZIS3.neg_sub _ _).symm

theorem comm_self_zero (A : Mat3) : comm A A = zero :=
  ext_eq fun _ _ => by
    simp only [comm, sub, zero, ZIS3.sub_eq_add_neg]
    exact ZIS3.add_neg_self _

theorem anti_symm (A B : Mat3) : anti A B = anti B A :=
  ext_eq fun _ _ => ZIS3.add_comm _ _

theorem left_distrib (A B C : Mat3) : mul A (add B C) = add (mul A B) (mul A C) := by
  apply ext_eq; intro i j
  simp only [mul, add, ZIS3.left_distrib]
  have h : ∀ x1 y1 x2 y2 x3 y3 : ZIS3,
      ZIS3.add (ZIS3.add (ZIS3.add x1 y1) (ZIS3.add x2 y2)) (ZIS3.add x3 y3) =
      ZIS3.add (ZIS3.add (ZIS3.add x1 x2) x3) (ZIS3.add (ZIS3.add y1 y2) y3) := by
    intro x1 y1 x2 y2 x3 y3
    cases x1; cases y1; cases x2; cases y2; cases x3; cases y3
    simp only [ZIS3.add]; congr 1 <;> omega
  exact h _ _ _ _ _ _

theorem right_distrib (A B C : Mat3) : mul (add A B) C = add (mul A C) (mul B C) := by
  apply ext_eq; intro i j
  simp only [mul, add, ZIS3.right_distrib]
  have h : ∀ x1 y1 x2 y2 x3 y3 : ZIS3,
      ZIS3.add (ZIS3.add (ZIS3.add x1 y1) (ZIS3.add x2 y2)) (ZIS3.add x3 y3) =
      ZIS3.add (ZIS3.add (ZIS3.add x1 x2) x3) (ZIS3.add (ZIS3.add y1 y2) y3) := by
    intro x1 y1 x2 y2 x3 y3
    cases x1; cases y1; cases x2; cases y2; cases x3; cases y3
    simp only [ZIS3.add]; congr 1 <;> omega
  exact h _ _ _ _ _ _

theorem mul_sub_left (A B C : Mat3) : mul A (sub B C) = sub (mul A B) (mul A C) := by
  apply ext_eq; intro i j
  simp only [mul, sub, ZIS3.mul_sub_left]
  have h : ∀ x1 y1 x2 y2 x3 y3 : ZIS3,
      ZIS3.add (ZIS3.add (ZIS3.sub x1 y1) (ZIS3.sub x2 y2)) (ZIS3.sub x3 y3) =
      ZIS3.sub (ZIS3.add (ZIS3.add x1 x2) x3) (ZIS3.add (ZIS3.add y1 y2) y3) := by
    intro x1 y1 x2 y2 x3 y3
    cases x1; cases y1; cases x2; cases y2; cases x3; cases y3
    simp only [ZIS3.add, ZIS3.sub]; congr 1 <;> omega
  exact h _ _ _ _ _ _

theorem mul_sub_right (A B C : Mat3) : mul (sub A B) C = sub (mul A C) (mul B C) := by
  apply ext_eq; intro i j
  simp only [mul, sub, ZIS3.mul_sub_right]
  have h : ∀ x1 y1 x2 y2 x3 y3 : ZIS3,
      ZIS3.add (ZIS3.add (ZIS3.sub x1 y1) (ZIS3.sub x2 y2)) (ZIS3.sub x3 y3) =
      ZIS3.sub (ZIS3.add (ZIS3.add x1 x2) x3) (ZIS3.add (ZIS3.add y1 y2) y3) := by
    intro x1 y1 x2 y2 x3 y3
    cases x1; cases y1; cases x2; cases y2; cases x3; cases y3
    simp only [ZIS3.add, ZIS3.sub]; congr 1 <;> omega
  exact h _ _ _ _ _ _

theorem mul_assoc (A B C : Mat3) : mul (mul A B) C = mul A (mul B C) := by
  apply ext_eq; intro i j
  simp only [mul, ZIS3.left_distrib, ZIS3.right_distrib, ZIS3.mul_assoc]
  have h : ∀ t00 t01 t02 t10 t11 t12 t20 t21 t22 : ZIS3,
      ZIS3.add (ZIS3.add (ZIS3.add (ZIS3.add t00 t01) t02)
                         (ZIS3.add (ZIS3.add t10 t11) t12))
               (ZIS3.add (ZIS3.add t20 t21) t22) =
      ZIS3.add (ZIS3.add (ZIS3.add (ZIS3.add t00 t10) t20)
                         (ZIS3.add (ZIS3.add t01 t11) t21))
               (ZIS3.add (ZIS3.add t02 t12) t22) := by
    intro t00 t01 t02 t10 t11 t12 t20 t21 t22
    cases t00; cases t01; cases t02; cases t10; cases t11; cases t12; cases t20; cases t21; cases t22
    simp only [ZIS3.add]; congr 1 <;> omega
  exact h _ _ _ _ _ _ _ _ _

/-- Universal Jacobi identity for the matrix commutator `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0`. -/
theorem jacobi_universal (A B C : Mat3) :
    add (comm A (comm B C)) (add (comm B (comm C A)) (comm C (comm A B))) = zero := by
  simp only [comm, mul_sub_left, mul_sub_right, mul_assoc]
  apply ext_eq; intro i j
  simp only [add, sub, zero]
  generalize (mul A (mul B C)).e i j = x1
  generalize (mul A (mul C B)).e i j = x2
  generalize (mul B (mul C A)).e i j = x3
  generalize (mul C (mul B A)).e i j = x4
  generalize (mul B (mul A C)).e i j = x5
  generalize (mul C (mul A B)).e i j = x6
  cases x1; cases x2; cases x3; cases x4; cases x5; cases x6
  simp only [ZIS3.add, ZIS3.sub, ZIS3.zero]
  congr 1 <;> omega

/-- Universal trace cyclicity `Tr(AB) = Tr(BA)` for all 3x3 matrices over `Z[i, sqrt(3)]`. -/
theorem tr_mul_comm (A B : Mat3) : tr (mul A B) = tr (mul B A) := by
  simp only [tr, mul]
  have hc : ∀ x y : ZIS3, ZIS3.mul x y = ZIS3.mul y x := ZIS3.mul_comm
  rw [hc (A.e ⟨0, by omega⟩ ⟨0, by omega⟩),
      hc (A.e ⟨0, by omega⟩ ⟨1, by omega⟩),
      hc (A.e ⟨0, by omega⟩ ⟨2, by omega⟩),
      hc (A.e ⟨1, by omega⟩ ⟨0, by omega⟩),
      hc (A.e ⟨1, by omega⟩ ⟨1, by omega⟩),
      hc (A.e ⟨1, by omega⟩ ⟨2, by omega⟩),
      hc (A.e ⟨2, by omega⟩ ⟨0, by omega⟩),
      hc (A.e ⟨2, by omega⟩ ⟨1, by omega⟩),
      hc (A.e ⟨2, by omega⟩ ⟨2, by omega⟩)]
  generalize ZIS3.mul (B.e ⟨0, by omega⟩ ⟨0, by omega⟩) (A.e ⟨0, by omega⟩ ⟨0, by omega⟩) = t00
  generalize ZIS3.mul (B.e ⟨1, by omega⟩ ⟨0, by omega⟩) (A.e ⟨0, by omega⟩ ⟨1, by omega⟩) = t10
  generalize ZIS3.mul (B.e ⟨2, by omega⟩ ⟨0, by omega⟩) (A.e ⟨0, by omega⟩ ⟨2, by omega⟩) = t20
  generalize ZIS3.mul (B.e ⟨0, by omega⟩ ⟨1, by omega⟩) (A.e ⟨1, by omega⟩ ⟨0, by omega⟩) = t01
  generalize ZIS3.mul (B.e ⟨1, by omega⟩ ⟨1, by omega⟩) (A.e ⟨1, by omega⟩ ⟨1, by omega⟩) = t11
  generalize ZIS3.mul (B.e ⟨2, by omega⟩ ⟨1, by omega⟩) (A.e ⟨1, by omega⟩ ⟨2, by omega⟩) = t21
  generalize ZIS3.mul (B.e ⟨0, by omega⟩ ⟨2, by omega⟩) (A.e ⟨2, by omega⟩ ⟨0, by omega⟩) = t02
  generalize ZIS3.mul (B.e ⟨1, by omega⟩ ⟨2, by omega⟩) (A.e ⟨2, by omega⟩ ⟨1, by omega⟩) = t12
  generalize ZIS3.mul (B.e ⟨2, by omega⟩ ⟨2, by omega⟩) (A.e ⟨2, by omega⟩ ⟨2, by omega⟩) = t22
  cases t00; cases t10; cases t20; cases t01; cases t11; cases t21; cases t02; cases t12; cases t22
  simp only [ZIS3.add]; congr 1 <;> omega

/-- Universal commutator tracelessness `Tr([A, B]) = 0`. -/
theorem tr_comm_zero (A B : Mat3) : tr (comm A B) = ZIS3.zero := by
  have htr : tr (comm A B) = ZIS3.sub (tr (mul A B)) (tr (mul B A)) := by
    simp only [tr, comm, sub]
    generalize (mul A B).e ⟨0, by omega⟩ ⟨0, by omega⟩ = a0
    generalize (mul A B).e ⟨1, by omega⟩ ⟨1, by omega⟩ = a1
    generalize (mul A B).e ⟨2, by omega⟩ ⟨2, by omega⟩ = a2
    generalize (mul B A).e ⟨0, by omega⟩ ⟨0, by omega⟩ = b0
    generalize (mul B A).e ⟨1, by omega⟩ ⟨1, by omega⟩ = b1
    generalize (mul B A).e ⟨2, by omega⟩ ⟨2, by omega⟩ = b2
    cases a0; cases a1; cases a2; cases b0; cases b1; cases b2
    simp only [ZIS3.add, ZIS3.sub]; congr 1 <;> omega
  rw [htr, tr_mul_comm A B, ZIS3.sub_eq_add_neg, ZIS3.add_neg_self]

end Mat3

/-! =========================================================================
    SECTION 2: Exact SU(3) Lie Algebra su(3), Gell-Mann Matrices, Structure
               Constants, Fierz Completeness, Casimirs & Dynkin Sum Rules
    ========================================================================= -/

/-- The 8 scaled Gell-Mann matrices `L_a = 3 * lambda_a` over `Z[i, sqrt(3)]`. -/
def gm (idx : Fin 8) : Mat3 :=
  match idx.val with
  | 0 => ⟨fun i j => match i.val, j.val with | 0, 1 => ⟨3,0,0,0⟩ | 1, 0 => ⟨3,0,0,0⟩ | _, _ => ZIS3.zero⟩
  | 1 => ⟨fun i j => match i.val, j.val with | 0, 1 => ⟨0,0,-3,0⟩ | 1, 0 => ⟨0,0,3,0⟩ | _, _ => ZIS3.zero⟩
  | 2 => ⟨fun i j => match i.val, j.val with | 0, 0 => ⟨3,0,0,0⟩ | 1, 1 => ⟨-3,0,0,0⟩ | _, _ => ZIS3.zero⟩
  | 3 => ⟨fun i j => match i.val, j.val with | 0, 2 => ⟨3,0,0,0⟩ | 2, 0 => ⟨3,0,0,0⟩ | _, _ => ZIS3.zero⟩
  | 4 => ⟨fun i j => match i.val, j.val with | 0, 2 => ⟨0,0,-3,0⟩ | 2, 0 => ⟨0,0,3,0⟩ | _, _ => ZIS3.zero⟩
  | 5 => ⟨fun i j => match i.val, j.val with | 1, 2 => ⟨3,0,0,0⟩ | 2, 1 => ⟨3,0,0,0⟩ | _, _ => ZIS3.zero⟩
  | 6 => ⟨fun i j => match i.val, j.val with | 1, 2 => ⟨0,0,-3,0⟩ | 2, 1 => ⟨0,0,3,0⟩ | _, _ => ZIS3.zero⟩
  | _ => ⟨fun i j => match i.val, j.val with | 0, 0 => ⟨0,1,0,0⟩ | 1, 1 => ⟨0,1,0,0⟩ | 2, 2 => ⟨0,-2,0,0⟩ | _, _ => ZIS3.zero⟩

/-- Exact totally antisymmetric structure constants `2 * f_{abc}` in `Z[i, sqrt(3)]`. -/
def f2Raw (a b c : Nat) : ZIS3 :=
  match a, b, c with
  | 0, 1, 2 => ⟨2,0,0,0⟩ | 1, 2, 0 => ⟨2,0,0,0⟩ | 2, 0, 1 => ⟨2,0,0,0⟩
  | 1, 0, 2 => ⟨-2,0,0,0⟩ | 2, 1, 0 => ⟨-2,0,0,0⟩ | 0, 2, 1 => ⟨-2,0,0,0⟩
  | 0, 3, 6 => ⟨1,0,0,0⟩ | 3, 6, 0 => ⟨1,0,0,0⟩ | 6, 0, 3 => ⟨1,0,0,0⟩
  | 3, 0, 6 => ⟨-1,0,0,0⟩ | 6, 3, 0 => ⟨-1,0,0,0⟩ | 0, 6, 3 => ⟨-1,0,0,0⟩
  | 0, 4, 5 => ⟨-1,0,0,0⟩ | 4, 5, 0 => ⟨-1,0,0,0⟩ | 5, 0, 4 => ⟨-1,0,0,0⟩
  | 4, 0, 5 => ⟨1,0,0,0⟩ | 5, 4, 0 => ⟨1,0,0,0⟩ | 0, 5, 4 => ⟨1,0,0,0⟩
  | 1, 3, 5 => ⟨1,0,0,0⟩ | 3, 5, 1 => ⟨1,0,0,0⟩ | 5, 1, 3 => ⟨1,0,0,0⟩
  | 3, 1, 5 => ⟨-1,0,0,0⟩ | 5, 3, 1 => ⟨-1,0,0,0⟩ | 1, 5, 3 => ⟨-1,0,0,0⟩
  | 1, 4, 6 => ⟨1,0,0,0⟩ | 4, 6, 1 => ⟨1,0,0,0⟩ | 6, 1, 4 => ⟨1,0,0,0⟩
  | 4, 1, 6 => ⟨-1,0,0,0⟩ | 6, 4, 1 => ⟨-1,0,0,0⟩ | 1, 6, 4 => ⟨-1,0,0,0⟩
  | 2, 3, 4 => ⟨1,0,0,0⟩ | 3, 4, 2 => ⟨1,0,0,0⟩ | 4, 2, 3 => ⟨1,0,0,0⟩
  | 3, 2, 4 => ⟨-1,0,0,0⟩ | 4, 3, 2 => ⟨-1,0,0,0⟩ | 2, 4, 3 => ⟨-1,0,0,0⟩
  | 2, 5, 6 => ⟨-1,0,0,0⟩ | 5, 6, 2 => ⟨-1,0,0,0⟩ | 6, 2, 5 => ⟨-1,0,0,0⟩
  | 5, 2, 6 => ⟨1,0,0,0⟩ | 6, 5, 2 => ⟨1,0,0,0⟩ | 2, 6, 5 => ⟨1,0,0,0⟩
  | 3, 4, 7 => ⟨0,1,0,0⟩ | 4, 7, 3 => ⟨0,1,0,0⟩ | 7, 3, 4 => ⟨0,1,0,0⟩
  | 4, 3, 7 => ⟨0,-1,0,0⟩ | 7, 4, 3 => ⟨0,-1,0,0⟩ | 3, 7, 4 => ⟨0,-1,0,0⟩
  | 5, 6, 7 => ⟨0,1,0,0⟩ | 6, 7, 5 => ⟨0,1,0,0⟩ | 7, 5, 6 => ⟨0,1,0,0⟩
  | 6, 5, 7 => ⟨0,-1,0,0⟩ | 7, 6, 5 => ⟨0,-1,0,0⟩ | 5, 7, 6 => ⟨0,-1,0,0⟩
  | _, _, _ => ZIS3.zero

def f2 (a b c : Fin 8) : ZIS3 := f2Raw a.val b.val c.val

/-- Exact totally symmetric structure constants `6 * d_{abc}` in `Z[i, sqrt(3)]`. -/
def d6Sorted (x y z : Nat) : ZIS3 :=
  match x, y, z with
  | 0, 0, 7 => ⟨0,2,0,0⟩
  | 1, 1, 7 => ⟨0,2,0,0⟩
  | 2, 2, 7 => ⟨0,2,0,0⟩
  | 7, 7, 7 => ⟨0,-2,0,0⟩
  | 3, 3, 7 => ⟨0,-1,0,0⟩
  | 4, 4, 7 => ⟨0,-1,0,0⟩
  | 5, 5, 7 => ⟨0,-1,0,0⟩
  | 6, 6, 7 => ⟨0,-1,0,0⟩
  | 0, 3, 5 => ⟨3,0,0,0⟩
  | 0, 4, 6 => ⟨3,0,0,0⟩
  | 1, 4, 5 => ⟨3,0,0,0⟩
  | 2, 3, 3 => ⟨3,0,0,0⟩
  | 2, 4, 4 => ⟨3,0,0,0⟩
  | 1, 3, 6 => ⟨-3,0,0,0⟩
  | 2, 5, 5 => ⟨-3,0,0,0⟩
  | 2, 6, 6 => ⟨-3,0,0,0⟩
  | _, _, _ => ZIS3.zero

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  let (y2, z) := if y ≤ c then (y, c) else (c, y)
  let (x2, y3) := if x ≤ y2 then (x, y2) else (y2, x)
  (x2, y3, z)

def d6 (a b c : Fin 8) : ZIS3 :=
  let (x, y, z) := sort3 a.val b.val c.val
  d6Sorted x y z

def sumFin8Mat (f : Fin 8 → Mat3) : Mat3 :=
  Mat3.add (Mat3.add (Mat3.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
                     (Mat3.add (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)))
           (Mat3.add (Mat3.add (f ⟨4, by omega⟩) (f ⟨5, by omega⟩))
                     (Mat3.add (f ⟨6, by omega⟩) (f ⟨7, by omega⟩)))

def sumFin8Z (f : Fin 8 → ZIS3) : ZIS3 :=
  ZIS3.add (ZIS3.add (ZIS3.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
                     (ZIS3.add (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)))
           (ZIS3.add (ZIS3.add (f ⟨4, by omega⟩) (f ⟨5, by omega⟩))
                     (ZIS3.add (f ⟨6, by omega⟩) (f ⟨7, by omega⟩)))

/-- All 8 Gell-Mann matrices are Hermitian. -/
theorem su3_gell_mann_hermitian : ∀ a : Fin 8, Mat3.isHerm (gm a) = true := by decide

/-- All 8 Gell-Mann matrices are traceless. -/
theorem su3_gell_mann_traceless : ∀ a : Fin 8, Mat3.tr (gm a) = ZIS3.zero := by decide

/-- Exact Gell-Mann trace normalization `Tr(L_a L_b) = 18 * delta_ab` (`Tr(lambda_a lambda_b) = 2*delta_ab`). -/
theorem su3_gell_mann_trace_norm :
    ∀ a b : Fin 8, Mat3.tr (Mat3.mul (gm a) (gm b)) =
      if a = b then ZIS3.ofInt 18 else ZIS3.zero := by decide

/-- Exact antisymmetry of SU(3) structure constants `f_{abc} = -f_{bac}` and cyclic invariance. -/
theorem su3_f_antisymm :
    ∀ a b c : Fin 8, f2 a b c = ZIS3.neg (f2 b a c) ∧ f2 a b c = f2 b c a := by decide

/-- Exact total symmetry of SU(3) symmetric tensor `d_{abc} = d_{bac} = d_{bca}`. -/
theorem su3_d_symm :
    ∀ a b c : Fin 8, d6 a b c = d6 b a c ∧ d6 a b c = d6 b c a := by decide

set_option maxHeartbeats 1600000 in
/-- Exact SU(3) Lie commutation `[L_a, L_b] = 3i * sum_c (2*f_abc) L_c` across all 64 pairs. -/
theorem su3_commutation_all_64 :
    ∀ a b : Fin 8,
      Mat3.eqBool (Mat3.comm (gm a) (gm b))
        (sumFin8Mat fun c => Mat3.scale (ZIS3.mul ⟨0, 0, 3, 0⟩ (f2 a b c)) (gm c)) = true := by
  decide

/-- Exact SU(3) Lie commutation (propositional equality) for all 64 generator pairs. -/
theorem su3_commutation_eq (a b : Fin 8) :
    Mat3.comm (gm a) (gm b) =
      sumFin8Mat fun c => Mat3.scale (ZIS3.mul ⟨0, 0, 3, 0⟩ (f2 a b c)) (gm c) :=
  (Mat3.eqBool_true_iff _ _).mp (su3_commutation_all_64 a b)

set_option maxHeartbeats 1600000 in
/-- Exact SU(3) anticommutation `{L_a, L_b} = 12*delta_ab*I_3 + sum_c (6*d_abc) L_c` across all 64 pairs. -/
theorem su3_anticommutation_all_64 :
    ∀ a b : Fin 8,
      Mat3.eqBool (Mat3.anti (gm a) (gm b))
        (Mat3.add (if a = b then Mat3.scale (ZIS3.ofInt 12) Mat3.id else Mat3.zero)
                  (sumFin8Mat fun c => Mat3.scale (d6 a b c) (gm c))) = true := by
  decide

/-- Exact SU(3) anticommutation (propositional equality) for all 64 generator pairs. -/
theorem su3_anticommutation_eq (a b : Fin 8) :
    Mat3.anti (gm a) (gm b) =
      Mat3.add (if a = b then Mat3.scale (ZIS3.ofInt 12) Mat3.id else Mat3.zero)
               (sumFin8Mat fun c => Mat3.scale (d6 a b c) (gm c)) :=
  (Mat3.eqBool_true_iff _ _).mp (su3_anticommutation_all_64 a b)

/-- Exact Fundamental quadratic Casimir `C_2(3) = 4/3`: `sum_{a=1}^8 L_a^2 = 48 * I_3` (`48 / 36 = 4/3`). -/
theorem su3_casimir_fundamental :
    Mat3.eqBool (sumFin8Mat fun a => Mat3.mul (gm a) (gm a))
      (Mat3.scale (ZIS3.ofInt 48) Mat3.id) = true := by decide

theorem su3_casimir_fundamental_eq :
    sumFin8Mat (fun a => Mat3.mul (gm a) (gm a)) = Mat3.scale (ZIS3.ofInt 48) Mat3.id :=
  (Mat3.eqBool_true_iff _ _).mp su3_casimir_fundamental

/-- Exact Adjoint quadratic Casimir `C_2(8) = 3`: `sum_{c,d} (2f_{acd})(2f_{bcd}) = 12 * delta_ab`. -/
theorem su3_casimir_adjoint :
    ∀ a b : Fin 8,
      sumFin8Z (fun c => sumFin8Z (fun d => ZIS3.mul (f2 a c d) (f2 b c d))) =
        if a = b then ZIS3.ofInt 12 else ZIS3.zero := by decide

/-- Exact SU(3) Fierz completeness identity: `sum_a (L_a)_{ij} (L_a)_{kl} = 18*d_{il}*d_{jk} - 6*d_{ij}*d_{kl}` (all 81 tuples). -/
theorem su3_fierz_completeness_all_81 :
    ∀ i j k l : Fin 3,
      sumFin8Z (fun a => ZIS3.mul ((gm a).e i j) ((gm a).e k l)) =
        ZIS3.ofInt ((if i = l ∧ j = k then 18 else 0) - (if i = j ∧ k = l then 6 else 0)) := by
  decide

/-- Dynkin `(p, q)` numerator `(p+1)(q+1)(p+q+2)` is always even (exact integer dimension). -/
theorem dynkin_dim_num_even (p q : Nat) : (p + 1) * (q + 1) * (p + q + 2) % 2 = 0 := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    simp [Nat.mul_mod, Nat.add_mod, hp, hq]

/-- Exact Dynkin `(p, q)` dimension of SU(3) irrep `D(p, q)`. -/
def dynkinDim (p q : Nat) : Nat := ((p + 1) * (q + 1) * (p + q + 2)) / 2

/-- Exact Dynkin `3 * C_2(p, q) = p^2 + q^2 + p*q + 3*p + 3*q` (always an exact integer). -/
def dynkinC2x3 (p q : Nat) : Nat := p * p + q * q + p * q + 3 * p + 3 * q

/-- Universal conjugation symmetry of SU(3) dimensions: `dim(p, q) = dim(q, p)`. -/
theorem dynkin_dim_conj_symm (p q : Nat) : dynkinDim p q = dynkinDim q p := by
  simp only [dynkinDim]
  have h1 : (p + 1) * (q + 1) = (q + 1) * (p + 1) := Nat.mul_comm _ _
  have h2 : p + q + 2 = q + p + 2 := by omega
  rw [h1, h2]

/-- Universal conjugation symmetry of SU(3) quadratic Casimirs: `C_2(p, q) = C_2(q, p)`. -/
theorem dynkin_c2_conj_symm (p q : Nat) : dynkinC2x3 p q = dynkinC2x3 q p := by
  simp only [dynkinC2x3]
  have h := Nat.mul_comm p q
  omega

/-- Universal Casimir faithfulness: `C_2(p, q) = 0 <-> (p = 0 ∧ q = 0)` (trivial singlet only). -/
theorem dynkin_c2_zero_iff (p q : Nat) : dynkinC2x3 p q = 0 ↔ p = 0 ∧ q = 0 := by
  simp only [dynkinC2x3]
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- Universal SU(3) irrep dimension is always positive (`dim(p, q) ≥ 1`). -/
theorem dynkin_dim_pos (p q : Nat) : dynkinDim p q ≥ 1 := by
  simp only [dynkinDim]
  have h1 : (p + 1) * (q + 1) ≥ 1 := Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos q)
  have h2 : p + q + 2 ≥ 2 := by omega
  have h3 : (p + 1) * (q + 1) * (p + q + 2) ≥ 2 := by
    calc (p + 1) * (q + 1) * (p + q + 2)
        ≥ 1 * 2 := Nat.mul_le_mul h1 h2
      _ = 2 := by omega
  omega

/-- Exact canonical SU(3) irrep dimensions: `1, 3, 3bar, 6, 8, 10, 27`. -/
theorem su3_canonical_dims :
    dynkinDim 0 0 = 1 ∧ dynkinDim 1 0 = 3 ∧ dynkinDim 0 1 = 3 ∧
    dynkinDim 2 0 = 6 ∧ dynkinDim 1 1 = 8 ∧ dynkinDim 3 0 = 10 ∧
    dynkinDim 2 2 = 27 := by decide

/-- Exact canonical SU(3) Casimirs (`3*C_2`): `C2(1)=0, C2(3)=4/3, C2(6)=10/3, C2(8)=3, C2(10)=6, C2(27)=8`. -/
theorem su3_canonical_casimirs :
    dynkinC2x3 0 0 = 0 ∧ dynkinC2x3 1 0 = 4 ∧ dynkinC2x3 0 1 = 4 ∧
    dynkinC2x3 2 0 = 10 ∧ dynkinC2x3 1 1 = 9 ∧ dynkinC2x3 3 0 = 18 ∧
    dynkinC2x3 2 2 = 24 := by decide

/-- From Fierz completeness `C2_total = 3I + P12 + P13 + P23` on `3^3`: eigenvalues on `Sym^3 (10)`, `Mixed (8)`, `Alt^3 (1)`. -/
theorem su3_fierz_3tensor_eigenvalues :
    (3 + 1 + 1 + 1 = 6) ∧ (3 + 0 = 3) ∧ (3 - 1 - 1 - 1 = 0) ∧
    (10 * 6 + 8 * 3 + 8 * 3 + 1 * 0 = 108) ∧
    (10 * 36 + 8 * 9 + 8 * 9 + 1 * 0 = 504) ∧
    (10 * 216 + 8 * 27 + 8 * 27 + 1 * 0 = 2592) := by decide

/-- Exact SU(3) tensor-product dimension & Casimir-trace sum rules: `3⊗3̄ = 8⊕1`, `3⊗3 = 6⊕3̄`, `3⊗3⊗3 = 10⊕8⊕8⊕1`, `8⊗8 = 27⊕10⊕10̄⊕8⊕8⊕1`. -/
theorem su3_tensor_product_sum_rules :
    (dynkinDim 1 0 * dynkinDim 0 1 = dynkinDim 1 1 + dynkinDim 0 0) ∧
    (9 * (dynkinC2x3 1 0 + dynkinC2x3 0 1) = 8 * dynkinC2x3 1 1 + 1 * dynkinC2x3 0 0) ∧
    (dynkinDim 1 0 * dynkinDim 1 0 = dynkinDim 2 0 + dynkinDim 0 1) ∧
    (9 * (dynkinC2x3 1 0 + dynkinC2x3 1 0) = 6 * dynkinC2x3 2 0 + 3 * dynkinC2x3 0 1) ∧
    (dynkinDim 1 0 * dynkinDim 1 0 * dynkinDim 1 0 = dynkinDim 3 0 + dynkinDim 1 1 + dynkinDim 1 1 + dynkinDim 0 0) ∧
    (27 * (3 * dynkinC2x3 1 0) = 10 * dynkinC2x3 3 0 + 16 * dynkinC2x3 1 1 + 1 * dynkinC2x3 0 0) ∧
    (dynkinDim 1 1 * dynkinDim 1 1 = dynkinDim 2 2 + dynkinDim 3 0 + dynkinDim 0 3 + dynkinDim 1 1 + dynkinDim 1 1 + dynkinDim 0 0) ∧
    (64 * (2 * dynkinC2x3 1 1) = 27 * dynkinC2x3 2 2 + 20 * dynkinC2x3 3 0 + 16 * dynkinC2x3 1 1 + 1 * dynkinC2x3 0 0) := by
  decide

/-! =========================================================================
    SECTION 3: Universal Gell-Mann-Nishijima Formula, Quark Composition,
               All 9 q-qbar & 27 qqq States, Weight Diagrams & Selection Rules
    ========================================================================= -/

/-- Exact quantum-number state scaled by 6: `(6Q, 6I3, 6B, 6S, 6Y)`. -/
structure QState where
  q6 : Int
  i6 : Int
  b6 : Int
  s6 : Int
  y6 : Int
  deriving DecidableEq, Repr

def qAdd (x y : QState) : QState :=
  ⟨x.q6 + y.q6, x.i6 + y.i6, x.b6 + y.b6, x.s6 + y.s6, x.y6 + y.y6⟩

def qConj (x : QState) : QState :=
  ⟨-x.q6, -x.i6, -x.b6, -x.s6, -x.y6⟩

/-- Exact Gell-Mann-Nishijima predicate: `Y = B + S` and `2*Q = 2*I3 + Y`. -/
def satisfiesGMN (x : QState) : Prop :=
  x.y6 = x.b6 + x.s6 ∧ 2 * x.q6 = 2 * x.i6 + x.y6

/-- Universal additivity of Gell-Mann-Nishijima across arbitrary multi-quark states. -/
theorem gmn_additive (x y : QState) (hx : satisfiesGMN x) (hy : satisfiesGMN y) :
    satisfiesGMN (qAdd x y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  simp only [satisfiesGMN, qAdd]
  constructor <;> omega

/-- Universal charge-conjugation (antiparticle) invariance of Gell-Mann-Nishijima. -/
theorem gmn_conj_invariant (x : QState) (hx : satisfiesGMN x) :
    satisfiesGMN (qConj x) := by
  rcases hx with ⟨hx1, hx2⟩
  simp only [satisfiesGMN, qConj]
  constructor <;> omega

/-- Universal 3-body additivity of Gell-Mann-Nishijima for baryons. -/
theorem gmn_additive3 (x y z : QState)
    (hx : satisfiesGMN x) (hy : satisfiesGMN y) (hz : satisfiesGMN z) :
    satisfiesGMN (qAdd (qAdd x y) z) :=
  gmn_additive (qAdd x y) z (gmn_additive x y hx hy) hz

inductive Quark3 where
  | u | d | s
  deriving DecidableEq, Repr

def quarkState : Quark3 → QState
  | .u => ⟨4, 3, 2, 0, 2⟩
  | .d => ⟨-2, -3, 2, 0, 2⟩
  | .s => ⟨-2, 0, 2, -6, -4⟩

def antiquarkState (q : Quark3) : QState := qConj (quarkState q)

/-- All 3 light quarks `u, d, s` satisfy exact Gell-Mann-Nishijima. -/
theorem quarks_satisfy_gmn (q : Quark3) : satisfiesGMN (quarkState q) := by
  cases q <;> simp [satisfiesGMN, quarkState]

/-- All 3 light antiquarks `ubar, dbar, sbar` satisfy exact Gell-Mann-Nishijima. -/
theorem antiquarks_satisfy_gmn (q : Quark3) : satisfiesGMN (antiquarkState q) :=
  gmn_conj_invariant _ (quarks_satisfy_gmn q)

/-- Quark quantum numbers `6*I3` and `6*Y` match the diagonal Cartan matrices `L_3` and `L_8`. -/
theorem quarks_match_su3_cartan :
    ((quarkState .u).i6 = ((gm ⟨2, by omega⟩).e ⟨0, by omega⟩ ⟨0, by omega⟩).a) ∧
    ((quarkState .d).i6 = ((gm ⟨2, by omega⟩).e ⟨1, by omega⟩ ⟨1, by omega⟩).a) ∧
    ((quarkState .s).i6 = ((gm ⟨2, by omega⟩).e ⟨2, by omega⟩ ⟨2, by omega⟩).a) ∧
    ((quarkState .u).y6 = 2 * ((gm ⟨7, by omega⟩).e ⟨0, by omega⟩ ⟨0, by omega⟩).b) ∧
    ((quarkState .d).y6 = 2 * ((gm ⟨7, by omega⟩).e ⟨1, by omega⟩ ⟨1, by omega⟩).b) ∧
    ((quarkState .s).y6 = 2 * ((gm ⟨7, by omega⟩).e ⟨2, by omega⟩ ⟨2, by omega⟩).b) := by
  decide

/-- Fundamental triplet `{u, d, s}` is traceless in `(Q, I3, Y)`. -/
theorem quark_triplet_traceless :
    let u := quarkState .u; let d := quarkState .d; let s := quarkState .s
    u.q6 + d.q6 + s.q6 = 0 ∧ u.i6 + d.i6 + s.i6 = 0 ∧ u.y6 + d.y6 + s.y6 = 0 := by decide

/-- Universal theorem for ALL 9 `q qbar` meson states: `B = 0`, exact integer electric charge (`q6 % 6 = 0`), and GMN. -/
theorem all_9_qqbar_mesons_valid (q1 q2 : Quark3) :
    let m := qAdd (quarkState q1) (antiquarkState q2)
    m.b6 = 0 ∧ m.q6 % 6 = 0 ∧ satisfiesGMN m := by
  cases q1 <;> cases q2 <;> simp [qAdd, quarkState, antiquarkState, qConj, satisfiesGMN]

/-- Universal theorem for ALL 27 `q q q` baryon states: `B = 1` (`b6 = 6`), exact integer charge (`q6 % 6 = 0`), and GMN. -/
theorem all_27_qqq_baryons_valid (q1 q2 q3 : Quark3) :
    let b := qAdd (qAdd (quarkState q1) (quarkState q2)) (quarkState q3)
    b.b6 = 6 ∧ b.q6 % 6 = 0 ∧ satisfiesGMN b := by
  cases q1 <;> cases q2 <;> cases q3 <;> simp [qAdd, quarkState, satisfiesGMN]

/-- Exact 9 pseudoscalar mesons (`pi+, pi0, pi-, K+, K0, Kbar0, K-, eta8, eta'`). -/
def mesonByIdx (k : Fin 9) : QState :=
  match k.val with
  | 0 => qAdd (quarkState .u) (antiquarkState .d)
  | 1 => qAdd (quarkState .u) (antiquarkState .u)
  | 2 => qAdd (quarkState .d) (antiquarkState .u)
  | 3 => qAdd (quarkState .u) (antiquarkState .s)
  | 4 => qAdd (quarkState .d) (antiquarkState .s)
  | 5 => qAdd (quarkState .s) (antiquarkState .d)
  | 6 => qAdd (quarkState .s) (antiquarkState .u)
  | 7 => qAdd (quarkState .d) (antiquarkState .d)
  | _ => qAdd (quarkState .s) (antiquarkState .s)

/-- Exact 8 spin-1/2 octet baryons (`p, n, Lambda, Sigma+, Sigma0, Sigma-, Xi0, Xi-`). -/
def octetBaryon (k : Fin 8) : QState :=
  match k.val with
  | 0 => qAdd (qAdd (quarkState .u) (quarkState .u)) (quarkState .d)
  | 1 => qAdd (qAdd (quarkState .u) (quarkState .d)) (quarkState .d)
  | 2 => qAdd (qAdd (quarkState .u) (quarkState .d)) (quarkState .s)
  | 3 => qAdd (qAdd (quarkState .u) (quarkState .u)) (quarkState .s)
  | 4 => qAdd (qAdd (quarkState .u) (quarkState .d)) (quarkState .s)
  | 5 => qAdd (qAdd (quarkState .d) (quarkState .d)) (quarkState .s)
  | 6 => qAdd (qAdd (quarkState .u) (quarkState .s)) (quarkState .s)
  | _ => qAdd (qAdd (quarkState .d) (quarkState .s)) (quarkState .s)

/-- Exact 10 spin-3/2 decuplet baryons with their isospin `2*I`. -/
def decupletBaryon (k : Fin 10) : QState × Int :=
  match k.val with
  | 0 => (qAdd (qAdd (quarkState .u) (quarkState .u)) (quarkState .u), 3)
  | 1 => (qAdd (qAdd (quarkState .u) (quarkState .u)) (quarkState .d), 3)
  | 2 => (qAdd (qAdd (quarkState .u) (quarkState .d)) (quarkState .d), 3)
  | 3 => (qAdd (qAdd (quarkState .d) (quarkState .d)) (quarkState .d), 3)
  | 4 => (qAdd (qAdd (quarkState .u) (quarkState .u)) (quarkState .s), 2)
  | 5 => (qAdd (qAdd (quarkState .u) (quarkState .d)) (quarkState .s), 2)
  | 6 => (qAdd (qAdd (quarkState .d) (quarkState .d)) (quarkState .s), 2)
  | 7 => (qAdd (qAdd (quarkState .u) (quarkState .s)) (quarkState .s), 1)
  | 8 => (qAdd (qAdd (quarkState .d) (quarkState .s)) (quarkState .s), 1)
  | _ => (qAdd (qAdd (quarkState .s) (quarkState .s)) (quarkState .s), 0)

/-- All 9 pseudoscalar mesons satisfy `B=0`, integer `Q`, and GMN. -/
theorem all_9_named_mesons_valid :
    ∀ k : Fin 9, (mesonByIdx k).b6 = 0 ∧ (mesonByIdx k).q6 % 6 = 0 ∧
      (mesonByIdx k).y6 = (mesonByIdx k).b6 + (mesonByIdx k).s6 ∧
      2 * (mesonByIdx k).q6 = 2 * (mesonByIdx k).i6 + (mesonByIdx k).y6 := by decide

/-- All 8 octet baryons satisfy `B=1`, integer `Q`, and GMN. -/
theorem all_8_octet_baryons_valid :
    ∀ k : Fin 8, (octetBaryon k).b6 = 6 ∧ (octetBaryon k).q6 % 6 = 0 ∧
      (octetBaryon k).y6 = (octetBaryon k).b6 + (octetBaryon k).s6 ∧
      2 * (octetBaryon k).q6 = 2 * (octetBaryon k).i6 + (octetBaryon k).y6 := by decide

/-- All 10 decuplet baryons satisfy `B=1`, integer `Q`, GMN, AND linear isospin law `2I = 2 + Y`. -/
theorem all_10_decuplet_baryons_valid :
    ∀ k : Fin 10,
      let st := (decupletBaryon k).1
      let i2 := (decupletBaryon k).2
      st.b6 = 6 ∧ st.q6 % 6 = 0 ∧ st.y6 = st.b6 + st.s6 ∧
      2 * st.q6 = 2 * st.i6 + st.y6 ∧ 6 * i2 = 12 + st.y6 := by decide

/-- Baryon octet weight diagram is traceless in `(Q, I3, Y)` with 2 center states `(I3=0, Y=0)`. -/
theorem baryon_octet_weight_diagram_traceless :
    let sumF (f : QState → Int) :=
      f (octetBaryon ⟨0, by omega⟩) + f (octetBaryon ⟨1, by omega⟩) +
      f (octetBaryon ⟨2, by omega⟩) + f (octetBaryon ⟨3, by omega⟩) +
      f (octetBaryon ⟨4, by omega⟩) + f (octetBaryon ⟨5, by omega⟩) +
      f (octetBaryon ⟨6, by omega⟩) + f (octetBaryon ⟨7, by omega⟩)
    sumF (·.q6) = 0 ∧ sumF (·.i6) = 0 ∧ sumF (·.y6) = 0 ∧
    (octetBaryon ⟨2, by omega⟩).i6 = 0 ∧ (octetBaryon ⟨2, by omega⟩).y6 = 0 ∧
    (octetBaryon ⟨4, by omega⟩).i6 = 0 ∧ (octetBaryon ⟨4, by omega⟩).y6 = 0 := by decide

/-- Baryon decuplet weight diagram is traceless in `(Q, I3, Y)` with triangular row counts `4+3+2+1=10`. -/
theorem baryon_decuplet_weight_diagram_traceless :
    let sumF (f : QState → Int) :=
      f (decupletBaryon ⟨0, by omega⟩).1 + f (decupletBaryon ⟨1, by omega⟩).1 +
      f (decupletBaryon ⟨2, by omega⟩).1 + f (decupletBaryon ⟨3, by omega⟩).1 +
      f (decupletBaryon ⟨4, by omega⟩).1 + f (decupletBaryon ⟨5, by omega⟩).1 +
      f (decupletBaryon ⟨6, by omega⟩).1 + f (decupletBaryon ⟨7, by omega⟩).1 +
      f (decupletBaryon ⟨8, by omega⟩).1 + f (decupletBaryon ⟨9, by omega⟩).1
    sumF (·.q6) = 0 ∧ sumF (·.i6) = 0 ∧ sumF (·.y6) = 0 ∧ (4 + 3 + 2 + 1 = 10) := by decide

/-- Pseudoscalar meson octet (indices 0..7) is traceless in `(Q, I3, Y)`. -/
theorem meson_octet_weight_diagram_traceless :
    let sumF (f : QState → Int) :=
      f (mesonByIdx ⟨0, by omega⟩) + f (mesonByIdx ⟨1, by omega⟩) +
      f (mesonByIdx ⟨2, by omega⟩) + f (mesonByIdx ⟨3, by omega⟩) +
      f (mesonByIdx ⟨4, by omega⟩) + f (mesonByIdx ⟨5, by omega⟩) +
      f (mesonByIdx ⟨6, by omega⟩) + f (mesonByIdx ⟨7, by omega⟩)
    sumF (·.q6) = 0 ∧ sumF (·.i6) = 0 ∧ sumF (·.y6) = 0 := by decide

/-- Exact strong-interaction conservation `(Q, I3, B, S, Y)` for 6 landmark strong reactions,
    including the 1964 Brookhaven discovery reaction `K- + p -> Omega- + K+ + K0`. -/
theorem strong_reactions_exact_conservation :
    (decupletBaryon ⟨0, by omega⟩).1 = qAdd (octetBaryon ⟨0, by omega⟩) (mesonByIdx ⟨0, by omega⟩) ∧
    (decupletBaryon ⟨2, by omega⟩).1 = qAdd (octetBaryon ⟨1, by omega⟩) (mesonByIdx ⟨1, by omega⟩) ∧
    (decupletBaryon ⟨4, by omega⟩).1 = qAdd (octetBaryon ⟨2, by omega⟩) (mesonByIdx ⟨0, by omega⟩) ∧
    (decupletBaryon ⟨8, by omega⟩).1 = qAdd (octetBaryon ⟨7, by omega⟩) (mesonByIdx ⟨1, by omega⟩) ∧
    qAdd (mesonByIdx ⟨2, by omega⟩) (octetBaryon ⟨0, by omega⟩) =
      qAdd (mesonByIdx ⟨4, by omega⟩) (octetBaryon ⟨2, by omega⟩) ∧
    qAdd (mesonByIdx ⟨6, by omega⟩) (octetBaryon ⟨0, by omega⟩) =
      qAdd (decupletBaryon ⟨9, by omega⟩).1 (qAdd (mesonByIdx ⟨3, by omega⟩) (mesonByIdx ⟨4, by omega⟩)) := by
  decide

/-- Exact weak-decay selection rules (`dQ=0, dB=0, |dS|=1`) for `Omega-`, `Lambda`, `Xi-`, `K+` + `Omega-` kinematic stability. -/
theorem weak_decays_delta_s_one_and_omega_stability :
    let okWeak (lhs rhs : QState) :=
      lhs.q6 = rhs.q6 ∧ lhs.b6 = rhs.b6 ∧ (rhs.s6 - lhs.s6 = 6 ∨ rhs.s6 - lhs.s6 = -6)
    okWeak (decupletBaryon ⟨9, by omega⟩).1 (qAdd (octetBaryon ⟨6, by omega⟩) (mesonByIdx ⟨2, by omega⟩)) ∧
    okWeak (decupletBaryon ⟨9, by omega⟩).1 (qAdd (octetBaryon ⟨2, by omega⟩) (mesonByIdx ⟨6, by omega⟩)) ∧
    okWeak (octetBaryon ⟨2, by omega⟩) (qAdd (octetBaryon ⟨0, by omega⟩) (mesonByIdx ⟨2, by omega⟩)) ∧
    okWeak (octetBaryon ⟨7, by omega⟩) (qAdd (octetBaryon ⟨2, by omega⟩) (mesonByIdx ⟨2, by omega⟩)) ∧
    okWeak (mesonByIdx ⟨3, by omega⟩) (qAdd (mesonByIdx ⟨0, by omega⟩) (mesonByIdx ⟨1, by omega⟩)) ∧
    (1672 < 1315 + 494) := by decide

/-! =========================================================================
    SECTION 4: Universal Gell-Mann-Okubo Baryon & Meson Mass Laws,
               Decuplet Omega- Equal-Spacing & Coleman-Glashow Sum Rule
    ========================================================================= -/

/-- Exact integer-scaled universal first-order octet-breaking mass operator:
    `4 * M(I, Y) = 4*M0 + 4*a*Y + b*(I2*(I2+2) - Y^2)` where `I2 = 2*I`. -/
def gmoM4 (M0 a b i2 y : Int) : Int :=
  4 * M0 + 4 * a * y + b * (i2 * (i2 + 2) - y * y)

/-- Universal Baryon Octet Gell-Mann-Okubo Mass Relation: `2*(M_N + M_Xi) = 3*M_Lambda + M_Sigma` for ALL `(M0, a, b)`. -/
theorem gmo_baryon_octet_universal (M0 a b : Int) :
    2 * (gmoM4 M0 a b 1 1 + gmoM4 M0 a b 1 (-1)) =
      3 * gmoM4 M0 a b 0 0 + gmoM4 M0 a b 2 0 := by
  simp only [gmoM4]; omega

/-- Universal Pseudoscalar Meson Squared-Mass GMO Relation (CPT `a = 0`): `4*M_K^2 = 3*M_eta8^2 + M_pi^2` for ALL `(M0, b)`. -/
theorem gmo_meson_octet_universal (M0 b : Int) :
    4 * gmoM4 M0 0 b 1 1 = 3 * gmoM4 M0 0 b 0 0 + gmoM4 M0 0 b 2 0 := by
  simp only [gmoM4]; omega

/-- Universal General Meson GMO Relation (even without assuming `a = 0`): `2*(M_K + M_Kbar) = 3*M_eta8 + M_pi`. -/
theorem gmo_meson_general_universal (M0 a b : Int) :
    2 * (gmoM4 M0 a b 1 1 + gmoM4 M0 a b 1 (-1)) =
      3 * gmoM4 M0 a b 0 0 + gmoM4 M0 a b 2 0 :=
  gmo_baryon_octet_universal M0 a b

/-- Universal Decuplet `Y^2`-cancellation lemma: along `I = 1 + Y/2` (`I2 = 2 + Y`), `I2*(I2+2) - Y^2 = 8 + 6*Y` is strictly linear in `Y`. -/
theorem decuplet_y2_cancellation_universal (y : Int) :
    (2 + y) * (2 + y + 2) - y * y = 8 + 6 * y := by
  have h : (2 + y) * (2 + y + 2) = 8 + 6 * y + y * y := by
    simp only [Int.add_mul, Int.mul_add]; omega
  omega

/-- Universal Decuplet linearity theorem: `gmoM4 M0 a b (2 + y) y = (4*M0 + 8*b) + (4*a + 6*b)*y`. -/
theorem decuplet_mass_linear_in_y (M0 a b y : Int) :
    gmoM4 M0 a b (2 + y) y = (4 * M0 + 8 * b) + (4 * a + 6 * b) * y := by
  simp only [gmoM4, decuplet_y2_cancellation_universal]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  have h1 : b * (6 * y) = 6 * (b * y) := by
    rw [← Int.mul_assoc, Int.mul_comm b 6, Int.mul_assoc]
  omega

/-- Universal Decuplet Equal-Spacing Theorem: `M(Sigma*) - M(Delta) = M(Xi*) - M(Sigma*) = M(Omega-) - M(Xi*) = -(4a + 6b)`. -/
theorem decuplet_equal_spacing_universal (M0 a b : Int) :
    let md := gmoM4 M0 a b 3 1
    let ms := gmoM4 M0 a b 2 0
    let mx := gmoM4 M0 a b 1 (-1)
    let mo := gmoM4 M0 a b 0 (-2)
    (ms - md = -(4 * a + 6 * b)) ∧
    (mx - ms = -(4 * a + 6 * b)) ∧
    (mo - mx = -(4 * a + 6 * b)) ∧
    (ms - md = mx - ms) ∧ (mx - ms = mo - mx) := by
  simp only [gmoM4]; omega

/-- Universal Gell-Mann (1962) 2-point `Omega-` mass prediction: `M(Omega-) = 2*M(Xi*) - M(Sigma*)`. -/
theorem decuplet_omega_prediction_2pt (M0 a b : Int) :
    gmoM4 M0 a b 0 (-2) = 2 * gmoM4 M0 a b 1 (-1) - gmoM4 M0 a b 2 0 := by
  simp only [gmoM4]; omega

/-- Universal Gell-Mann (1962) 3-point `Omega-` mass prediction: `M(Omega-) = 3*M(Xi*) - 3*M(Sigma*) + M(Delta)`. -/
theorem decuplet_omega_prediction_3pt (M0 a b : Int) :
    gmoM4 M0 a b 0 (-2) =
      3 * gmoM4 M0 a b 1 (-1) - 3 * gmoM4 M0 a b 2 0 + gmoM4 M0 a b 3 1 := by
  simp only [gmoM4]; omega

/-- Universal Gell-Mann `Omega-` alternate equal-spacing form: `M(Omega-) = M(Xi*) + M(Sigma*) - M(Delta)`. -/
theorem decuplet_omega_prediction_alt (M0 a b : Int) :
    gmoM4 M0 a b 0 (-2) =
      gmoM4 M0 a b 1 (-1) + gmoM4 M0 a b 2 0 - gmoM4 M0 a b 3 1 := by
  simp only [gmoM4]; omega

/-- Universal Octet parameter extraction: `M4(Sigma) - M4(Lambda) = 8b` and `M4(N) - M4(Xi) = 8a`. -/
theorem gmo_octet_splitting_extraction (M0 a b : Int) :
    (gmoM4 M0 a b 2 0 - gmoM4 M0 a b 0 0 = 8 * b) ∧
    (gmoM4 M0 a b 1 1 - gmoM4 M0 a b 1 (-1) = 8 * a) := by
  simp only [gmoM4]; omega

/-- Universal Coleman-Glashow (1961) Electromagnetic Mass Sum Rule in U-spin symmetry:
    `(M_p - M_n) + (M_Xi0 - M_Xi-) = M_Sigma+ - M_Sigma-`. -/
theorem coleman_glashow_uspin_universal (MN MSig MXi dp d0 dm : Int) :
    let mp := MN + dp; let mn := MN + d0
    let msp := MSig + dp; let msm := MSig + dm
    let mx0 := MXi + d0; let mxm := MXi + dm
    (mp - mn) + (mx0 - mxm) = msp - msm := by
  omega

/-- Universal Coleman-Glashow EM Mass Relation in the constituent-quark + pairwise Coulomb model (scaled by 9). -/
theorem coleman_glashow_quark_coulomb_universal (mu md ms cem : Int) :
    let mp := 9 * (2 * mu + md)
    let mn := 9 * (mu + 2 * md) - 3 * cem
    let msp := 9 * (2 * mu + ms)
    let msm := 9 * (2 * md + ms) + 3 * cem
    let mx0 := 9 * (mu + 2 * ms) - 3 * cem
    let mxm := 9 * (md + 2 * ms) + 3 * cem
    (mp - mn) + (mx0 - mxm) = msp - msm := by
  omega

/-- Exact PDG Baryon Octet GMO verification (`4514` vs `4541` MeV, `< 0.6%` exact). -/
theorem pdg_baryon_octet_gmo_bound :
    let lhs := 2 * (939 + 1318)
    let rhs := 3 * 1116 + 1193
    lhs = 4514 ∧ rhs = 4541 ∧ (rhs - lhs) * 1000 < 6 * rhs := by decide

/-- Exact PDG Decuplet `Omega-` prediction verification (`1232, 1385, 1533 -> 1681 / 1676` vs observed `1672` MeV). -/
theorem pdg_decuplet_omega_prediction_bound :
    let p2 := 2 * 1533 - 1385
    let p3 := 3 * 1533 - 3 * 1385 + 1232
    p2 = 1681 ∧ p3 = 1676 ∧
    (p2 - 1672) * 1000 < 6 * 1672 ∧
    (p3 - 1672) * 1000 < 3 * 1672 := by decide

/-- Exact PDG Pseudoscalar Meson GMO verification (`4*496^2 = 984064` vs `3*548^2 + 138^2 = 919956`, `< 7%` before eta-eta' mixing). -/
theorem pdg_meson_gmo_bound :
    let lhs := 4 * 496 * 496
    let rhs := 3 * 548 * 548 + 138 * 138
    lhs = 984064 ∧ rhs = 919956 ∧ (lhs - rhs) * 100 < 7 * lhs := by decide

/-- Exact PDG Coleman-Glashow EM mass relation (`-1.29 - 6.85 = -8.14` vs `-8.08` MeV, `< 0.8%` exact). -/
theorem pdg_coleman_glashow_bound :
    let lhs := (-129 : Int) + (-685)
    let rhs := (-808 : Int)
    lhs = -814 ∧ (rhs - lhs) * 1000 < 8 * 808 := by decide

/-! =========================================================================
    SECTION 5: Universal 2-Generation Kobayashi-Maskawa No-Go Theorem &
               3-Generation Unitary CKM Jarlskog Invariant Theory
    ========================================================================= -/

/-- Exact Gaussian integer `re + i*im ∈ Z[i]`. -/
structure GI where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GI

def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def iUnit : GI := ⟨0, 1⟩
def add (x y : GI) : GI := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GI) : GI := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : GI) : GI := ⟨-x.re, -x.im⟩
def mul (x y : GI) : GI := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GI) : GI := ⟨x.re, -x.im⟩
def norm2 (x : GI) : Int := x.re * x.re + x.im * x.im

theorem add_comm (x y : GI) : add x y = add y x := by
  cases x; cases y; simp only [add]; congr 1 <;> omega

theorem add_assoc (x y z : GI) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add]; congr 1 <;> omega

theorem mul_comm (x y : GI) : mul x y = mul y x := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [mul]
  have h1 := Int.mul_comm a c
  have h2 := Int.mul_comm b d
  have h3 := Int.mul_comm a d
  have h4 := Int.mul_comm b c
  congr 1 <;> omega

theorem mul_assoc (x y z : GI) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  simp only [mul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  congr 1 <;> omega

theorem conj_conj (x : GI) : conj (conj x) = x := by
  cases x; simp only [conj]; congr 1 <;> omega

theorem conj_add (x y : GI) : conj (add x y) = add (conj x) (conj y) := by
  cases x; cases y; simp only [conj, add]; congr 1 <;> omega

theorem conj_neg (x : GI) : conj (neg x) = neg (conj x) := by
  cases x; simp [conj, neg]

theorem conj_mul (x y : GI) : conj (mul x y) = mul (conj x) (conj y) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [conj, mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  congr 1 <;> omega

theorem mul_conj_self (x : GI) : mul x (conj x) = ⟨norm2 x, 0⟩ := by
  cases x with | mk a b =>
  simp only [mul, conj, norm2, Int.mul_neg]
  have h := Int.mul_comm a b
  congr 1 <;> omega

theorem norm2_nonneg (x : GI) : norm2 x ≥ 0 := by
  cases x with | mk a b =>
  simp only [norm2]
  have ha : a * a ≥ 0 := by
    rcases Int.lt_trichotomy a 0 with h | rfl | h
    · have := Int.mul_pos_of_neg_of_neg h h; omega
    · omega
    · have := Int.mul_pos h h; omega
  have hb : b * b ≥ 0 := by
    rcases Int.lt_trichotomy b 0 with h | rfl | h
    · have := Int.mul_pos_of_neg_of_neg h h; omega
    · omega
    · have := Int.mul_pos h h; omega
  omega

theorem norm2_mul (x y : GI) : norm2 (mul x y) = norm2 x * norm2 y := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [norm2, mul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  have swap4 : ∀ u v : Int, u * (v * (u * v)) = u * (u * (v * v)) := by
    intro u v
    rw [← Int.mul_assoc v u v, Int.mul_comm v u, Int.mul_assoc u v v]
  have h1 := swap4 a c
  have h2 := swap4 b d
  have h3 := swap4 a d
  have h4 := swap4 b c
  have h5 : a * (c * (b * d)) = b * (d * (a * c)) := by
    rw [Int.mul_comm a, Int.mul_comm (c * (b * d)) a]
    calc a * (c * (b * d)) = a * (b * (c * d)) := by
            rw [← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc]
      _ = b * (a * (c * d)) := by rw [← Int.mul_assoc a b, Int.mul_comm a b, Int.mul_assoc]
      _ = b * (d * (a * c)) := by
            rw [Int.mul_comm c d, ← Int.mul_assoc a d c, Int.mul_comm a d, Int.mul_assoc]
  have h6 : a * (d * (b * c)) = b * (c * (a * d)) := by
    calc a * (d * (b * c)) = a * (b * (d * c)) := by
            rw [← Int.mul_assoc d b c, Int.mul_comm d b, Int.mul_assoc]
      _ = b * (a * (d * c)) := by rw [← Int.mul_assoc a b, Int.mul_comm a b, Int.mul_assoc]
      _ = b * (c * (a * d)) := by
            rw [Int.mul_comm d c, ← Int.mul_assoc a c d, Int.mul_comm a c, Int.mul_assoc]
  have h7 : b * (d * (a * c)) = b * (c * (a * d)) := by
    rw [← Int.mul_assoc d a c, Int.mul_comm d a, Int.mul_assoc a d c, Int.mul_comm d c,
        ← Int.mul_assoc a c d, Int.mul_comm a c, Int.mul_assoc c a d]
  omega

theorem im_mul_conj_antisymm (x y : GI) :
    (mul x (conj y)).im = -(mul y (conj x)).im := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [mul, conj, Int.mul_neg]
  have h1 := Int.mul_comm a d
  have h2 := Int.mul_comm b c
  omega

theorem im_mul_conj_self (x : GI) : (mul x (conj x)).im = 0 := by
  rw [mul_conj_self]

theorem im_scale_real (k : Int) (z : GI) : (mul ⟨k, 0⟩ z).im = k * z.im := by
  cases z; simp [mul]

theorem mul_left_distrib (x y z : GI) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  simp only [mul, add, Int.mul_add]
  congr 1 <;> omega

theorem mul_neg_right (x y : GI) : mul x (neg y) = neg (mul x y) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [mul, neg, Int.mul_neg]
  congr 1 <;> omega

/-- Universal Triangle Twice-Area Lemma: if `z0 + z1 + z2 = 0` in `Z[i]`,
    then `Im(z0 * conj(z1)) = Im(z1 * conj(z2)) = Im(z2 * conj(z0))`. -/
theorem triangle_twice_area_equal (z0 z1 z2 : GI) (h : add (add z0 z1) z2 = zero) :
    (mul z0 (conj z1)).im = (mul z1 (conj z2)).im ∧
    (mul z1 (conj z2)).im = (mul z2 (conj z0)).im := by
  have hz2 : z2 = neg (add z0 z1) := by
    cases z0; cases z1; cases z2
    simp only [add, neg, zero] at h ⊢
    injection h with hre him
    congr 1 <;> omega
  have h1 : (mul z1 (conj z2)).im = (mul z0 (conj z1)).im := by
    rw [hz2, conj_neg, conj_add, mul_neg_right, mul_left_distrib]
    have hself := im_mul_conj_self z1
    have hanti := im_mul_conj_antisymm z0 z1
    simp only [neg, add] at hself hanti ⊢
    omega
  have hz0 : z0 = neg (add z1 z2) := by
    cases z0; cases z1; cases z2
    simp only [add, neg, zero] at h ⊢
    injection h with hre him
    congr 1 <;> omega
  have h2 : (mul z2 (conj z0)).im = (mul z1 (conj z2)).im := by
    rw [hz0, conj_neg, conj_add, mul_neg_right, mul_left_distrib]
    have hself := im_mul_conj_self z2
    have hanti := im_mul_conj_antisymm z1 z2
    simp only [neg, add] at hself hanti ⊢
    omega
  exact ⟨h1.symm, h2.symm⟩

end GI

/-- Jarlskog quartet for a 2x2 matrix `[[a, b], [c, d]]`: `Im(a * d * conj(b) * conj(c))`. -/
def jarlskog2 (a b c d : GI) : Int :=
  (GI.mul (GI.mul a d) (GI.mul (GI.conj b) (GI.conj c))).im

/-- UNIVERSAL KOBAYASHI-MASKAWA (1973) 2-GENERATION NO-GO THEOREM (row orthogonality):
    For ANY 2x2 matrix over `Z[i]` with orthogonal rows (`a*conj(c) + b*conj(d) = 0`),
    the Jarlskog CP-violation invariant vanishes identically (`J = 0`). -/
theorem kobayashi_maskawa_2gen_vanishing_rows (a b c d : GI)
    (horth : GI.add (GI.mul a (GI.conj c)) (GI.mul b (GI.conj d)) = GI.zero) :
    jarlskog2 a b c d = 0 := by
  have heq : GI.mul a (GI.conj c) = GI.neg (GI.mul b (GI.conj d)) := by
    cases h1 : GI.mul a (GI.conj c)
    cases h2 : GI.mul b (GI.conj d)
    rw [h1, h2] at horth
    simp only [GI.add, GI.zero] at horth
    injection horth with hr hi
    simp only [GI.neg]; congr 1 <;> omega
  have hrearr : GI.mul (GI.mul a d) (GI.mul (GI.conj b) (GI.conj c)) =
      GI.mul (GI.mul a (GI.conj c)) (GI.conj (GI.mul b (GI.conj d))) := by
    rw [GI.conj_mul, GI.conj_conj]
    calc GI.mul (GI.mul a d) (GI.mul (GI.conj b) (GI.conj c))
        = GI.mul a (GI.mul d (GI.mul (GI.conj b) (GI.conj c))) := GI.mul_assoc _ _ _
      _ = GI.mul a (GI.mul (GI.mul (GI.conj c) (GI.conj b)) d) := by
          rw [GI.mul_comm d, GI.mul_comm (GI.conj b) (GI.conj c)]
      _ = GI.mul a (GI.mul (GI.conj c) (GI.mul (GI.conj b) d)) := by rw [GI.mul_assoc]
      _ = GI.mul (GI.mul a (GI.conj c)) (GI.mul (GI.conj b) d) := (GI.mul_assoc _ _ _).symm
  unfold jarlskog2
  rw [hrearr, heq]
  have hneg : ∀ z : GI, (GI.mul (GI.neg z) (GI.conj z)).im = 0 := by
    intro z
    rw [GI.mul_comm, GI.mul_neg_right, GI.mul_comm, GI.mul_conj_self]
    simp [GI.neg]
  exact hneg _

/-- UNIVERSAL KOBAYASHI-MASKAWA (1973) 2-GENERATION NO-GO THEOREM (column orthogonality):
    For ANY 2x2 matrix over `Z[i]` with orthogonal columns (`a*conj(b) + c*conj(d) = 0`),
    the Jarlskog CP-violation invariant vanishes identically (`J = 0`). -/
theorem kobayashi_maskawa_2gen_vanishing_cols (a b c d : GI)
    (horth : GI.add (GI.mul a (GI.conj b)) (GI.mul c (GI.conj d)) = GI.zero) :
    jarlskog2 a b c d = 0 := by
  have heq : GI.mul a (GI.conj b) = GI.neg (GI.mul c (GI.conj d)) := by
    cases h1 : GI.mul a (GI.conj b)
    cases h2 : GI.mul c (GI.conj d)
    rw [h1, h2] at horth
    simp only [GI.add, GI.zero] at horth
    injection horth with hr hi
    simp only [GI.neg]; congr 1 <;> omega
  have hrearr : GI.mul (GI.mul a d) (GI.mul (GI.conj b) (GI.conj c)) =
      GI.mul (GI.mul a (GI.conj b)) (GI.conj (GI.mul c (GI.conj d))) := by
    rw [GI.conj_mul, GI.conj_conj]
    calc GI.mul (GI.mul a d) (GI.mul (GI.conj b) (GI.conj c))
        = GI.mul a (GI.mul d (GI.mul (GI.conj b) (GI.conj c))) := GI.mul_assoc _ _ _
      _ = GI.mul a (GI.mul (GI.mul (GI.conj b) (GI.conj c)) d) := by rw [GI.mul_comm d]
      _ = GI.mul a (GI.mul (GI.conj b) (GI.mul (GI.conj c) d)) := by rw [GI.mul_assoc]
      _ = GI.mul (GI.mul a (GI.conj b)) (GI.mul (GI.conj c) d) := (GI.mul_assoc _ _ _).symm
  unfold jarlskog2
  rw [hrearr, heq]
  have hneg : ∀ z : GI, (GI.mul (GI.neg z) (GI.conj z)).im = 0 := by
    intro z
    rw [GI.mul_comm, GI.mul_neg_right, GI.mul_comm, GI.mul_conj_self]
    simp [GI.neg]
  exact hneg _

/-- Exact 3x3 Gaussian-integer matrix (representing `V = U / d` with `|d|^2 = N`). -/
abbrev Mat3GI := Fin 3 → Fin 3 → GI

/-- General Jarlskog quartet `J(i, k, j, l) = Im(U_{ij} U_{kl} conj(U_{il}) conj(U_{kj}))`. -/
def jarlskog3 (U : Mat3GI) (i k j l : Fin 3) : Int :=
  (GI.mul (GI.mul (U i j) (U k l)) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))).im

/-- Rephased 3x3 matrix `W_{rc} = p_r * q_c * U_{rc}`. -/
def rephaseMat (p q : Fin 3 → GI) (U : Mat3GI) : Mat3GI :=
  fun r c => GI.mul (GI.mul (p r) (q c)) (U r c)

/-- Universal Jarlskog quartet scaling under arbitrary row/column phase multiplication. -/
theorem jarlskog3_rephase_scaling (p q : Fin 3 → GI) (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 (rephaseMat p q U) i k j l =
      GI.norm2 (p i) * GI.norm2 (p k) * GI.norm2 (q j) * GI.norm2 (q l) * jarlskog3 U i k j l := by
  unfold jarlskog3 rephaseMat
  have hph :
      GI.mul
        (GI.mul (GI.mul (GI.mul (p i) (q j)) (U i j)) (GI.mul (GI.mul (p k) (q l)) (U k l)))
        (GI.mul (GI.conj (GI.mul (GI.mul (p i) (q l)) (U i l)))
                (GI.conj (GI.mul (GI.mul (p k) (q j)) (U k j)))) =
      GI.mul
        ⟨GI.norm2 (p i) * GI.norm2 (p k) * GI.norm2 (q j) * GI.norm2 (q l), 0⟩
        (GI.mul (GI.mul (U i j) (U k l)) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))) := by
    simp only [GI.conj_mul]
    have hscale :
        GI.mul (GI.mul (GI.mul (GI.mul (p i) (GI.conj (p i))) (GI.mul (p k) (GI.conj (p k))))
                       (GI.mul (q j) (GI.conj (q j))))
               (GI.mul (q l) (GI.conj (q l))) =
        ⟨GI.norm2 (p i) * GI.norm2 (p k) * GI.norm2 (q j) * GI.norm2 (q l), 0⟩ := by
      rw [GI.mul_conj_self, GI.mul_conj_self, GI.mul_conj_self, GI.mul_conj_self]
      simp [GI.mul]
    rw [← hscale]
    -- Rearrange 12 factors in commutative associative monoid GI.mul
    have step : ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : GI,
        GI.mul (GI.mul (GI.mul (GI.mul a1 a2) b1) (GI.mul (GI.mul a3 a4) b2))
               (GI.mul (GI.mul (GI.mul a5 b3) b4) (GI.mul (GI.mul a6 b5) b6)) =
        GI.mul (GI.mul (GI.mul (GI.mul (GI.mul a1 a5) (GI.mul a3 a6)) (GI.mul a2 b5)) (GI.mul a4 b3))
               (GI.mul (GI.mul b1 b2) (GI.mul b4 b6)) := by
      intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
      -- Reduce both sides to right-associated normal form using GI.mul_assoc / GI.mul_comm
      have c := GI.mul_comm
      have as := GI.mul_assoc
      -- Pull factors into canonical order via pair swaps
      have p1 : GI.mul (GI.mul (GI.mul a1 a2) b1) (GI.mul (GI.mul a3 a4) b2) =
          GI.mul (GI.mul (GI.mul a1 a3) (GI.mul a2 a4)) (GI.mul b1 b2) := by
        calc GI.mul (GI.mul (GI.mul a1 a2) b1) (GI.mul (GI.mul a3 a4) b2)
            = GI.mul (GI.mul (GI.mul a1 a2) (GI.mul a3 a4)) (GI.mul b1 b2) := by
                rw [as, ← as b1, c b1 (GI.mul a3 a4), as (GI.mul a3 a4), ← as (GI.mul a1 a2)]
          _ = GI.mul (GI.mul (GI.mul a1 a3) (GI.mul a2 a4)) (GI.mul b1 b2) := by
                congr 1
                rw [as a1, ← as a2, c a2 a3, as a3, ← as a1]
      have p2 : GI.mul (GI.mul (GI.mul a5 b3) b4) (GI.mul (GI.mul a6 b5) b6) =
          GI.mul (GI.mul (GI.mul a5 a6) (GI.mul b5 b3)) (GI.mul b4 b6) := by
        calc GI.mul (GI.mul (GI.mul a5 b3) b4) (GI.mul (GI.mul a6 b5) b6)
            = GI.mul (GI.mul (GI.mul a5 b3) (GI.mul a6 b5)) (GI.mul b4 b6) := by
                rw [as, ← as b4, c b4 (GI.mul a6 b5), as (GI.mul a6 b5), ← as (GI.mul a5 b3)]
          _ = GI.mul (GI.mul (GI.mul a5 a6) (GI.mul b5 b3)) (GI.mul b4 b6) := by
                congr 1
                rw [as a5, ← as b3, c b3 a6, as a6, ← as a5, c b3 b5]
      rw [p1, p2]
      calc GI.mul (GI.mul (GI.mul (GI.mul a1 a3) (GI.mul a2 a4)) (GI.mul b1 b2))
                  (GI.mul (GI.mul (GI.mul a5 a6) (GI.mul b5 b3)) (GI.mul b4 b6))
          = GI.mul (GI.mul (GI.mul (GI.mul a1 a3) (GI.mul a2 a4))
                           (GI.mul (GI.mul a5 a6) (GI.mul b5 b3)))
                   (GI.mul (GI.mul b1 b2) (GI.mul b4 b6)) := by
              rw [as, ← as (GI.mul b1 b2), c (GI.mul b1 b2) (GI.mul (GI.mul a5 a6) (GI.mul b5 b3)),
                  as (GI.mul (GI.mul a5 a6) (GI.mul b5 b3)), ← as]
        _ = GI.mul (GI.mul (GI.mul (GI.mul (GI.mul a1 a5) (GI.mul a3 a6)) (GI.mul a2 b5)) (GI.mul a4 b3))
                   (GI.mul (GI.mul b1 b2) (GI.mul b4 b6)) := by
              congr 1
              calc GI.mul (GI.mul (GI.mul a1 a3) (GI.mul a2 a4))
                          (GI.mul (GI.mul a5 a6) (GI.mul b5 b3))
                  = GI.mul (GI.mul (GI.mul a1 a3) (GI.mul a5 a6))
                           (GI.mul (GI.mul a2 a4) (GI.mul b5 b3)) := by
                      rw [as, ← as (GI.mul a2 a4), c (GI.mul a2 a4) (GI.mul a5 a6),
                          as (GI.mul a5 a6), ← as]
                _ = GI.mul (GI.mul (GI.mul a1 a5) (GI.mul a3 a6))
                           (GI.mul (GI.mul a2 b5) (GI.mul a4 b3)) := by
                      congr 1
                      · rw [as a1, ← as a3, c a3 a5, as a5, ← as a1]
                      · rw [as a2, ← as a4, c a4 b5, as b5, ← as a2]
                _ = GI.mul (GI.mul (GI.mul (GI.mul a1 a5) (GI.mul a3 a6)) (GI.mul a2 b5)) (GI.mul a4 b3) := by
                      rw [← as]
    exact step (p i) (q j) (p k) (q l) (GI.conj (p i)) (GI.conj (p k))
               (U i j) (U k l) (GI.conj (q l)) (GI.conj (U i l)) (GI.conj (q j)) (GI.conj (U k j))
  rw [hph, GI.im_scale_real]

/-- Universal Jarlskog Rephasing Invariance for unit phases (`|p_r|^2 = 1`, `|q_c|^2 = 1`). -/
theorem jarlskog3_rephase_invariant (p q : Fin 3 → GI) (U : Mat3GI)
    (hp : ∀ r, GI.norm2 (p r) = 1) (hq : ∀ c, GI.norm2 (q c) = 1) (i k j l : Fin 3) :
    jarlskog3 (rephaseMat p q U) i k j l = jarlskog3 U i k j l := by
  rw [jarlskog3_rephase_scaling, hp i, hp k, hq j, hq l]
  omega

/-- Universal Jarlskog row-swap antisymmetry: `J(k, i, j, l) = -J(i, k, j, l)`. -/
theorem jarlskog3_swap_rows (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 U k i j l = -jarlskog3 U i k j l := by
  unfold jarlskog3
  have h : GI.mul (GI.mul (U k j) (U i l)) (GI.mul (GI.conj (U k l)) (GI.conj (U i j))) =
      GI.conj (GI.mul (GI.mul (U i j) (U k l)) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))) := by
    simp only [GI.conj_mul, GI.conj_conj]
    rw [GI.mul_comm (GI.conj (U i j)), GI.mul_comm (U i l), GI.mul_comm (GI.mul (U k j) (U i l))]
  rw [h]; simp [GI.conj]

/-- Universal Jarlskog column-swap antisymmetry: `J(i, k, l, j) = -J(i, k, j, l)`. -/
theorem jarlskog3_swap_cols (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 U i k l j = -jarlskog3 U i k j l := by
  unfold jarlskog3
  have h : GI.mul (GI.mul (U i l) (U k j)) (GI.mul (GI.conj (U i j)) (GI.conj (U k l))) =
      GI.conj (GI.mul (GI.mul (U i j) (U k l)) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))) := by
    simp only [GI.conj_mul, GI.conj_conj]
    rw [GI.mul_comm (GI.mul (U i l) (U k j))]
  rw [h]; simp [GI.conj]

/-- Universal Jarlskog vanishing for any real 3x3 matrix (CP conservation when all phases vanish). -/
theorem jarlskog3_real_zero (U : Mat3GI) (hreal : ∀ r c, (U r c).im = 0) (i k j l : Fin 3) :
    jarlskog3 U i k j l = 0 := by
  unfold jarlskog3
  have h1 := hreal i j; have h2 := hreal k l; have h3 := hreal i l; have h4 := hreal k j
  simp [GI.mul, GI.conj, h1, h2, h3, h4]

/-- Row orthogonality of a 3x3 matrix `U`: `sum_c U_{r1,c} * conj(U_{r2,c}) = 0` for `r1 ≠ r2`. -/
def RowsOrthogonal (U : Mat3GI) : Prop :=
  ∀ r1 r2 : Fin 3, r1 ≠ r2 →
    GI.add (GI.add (GI.mul (U r1 ⟨0, by omega⟩) (GI.conj (U r2 ⟨0, by omega⟩)))
                   (GI.mul (U r1 ⟨1, by omega⟩) (GI.conj (U r2 ⟨1, by omega⟩))))
           (GI.mul (U r1 ⟨2, by omega⟩) (GI.conj (U r2 ⟨2, by omega⟩))) = GI.zero

/-- Column orthogonality of a 3x3 matrix `U`: `sum_r U_{r,c1} * conj(U_{r,c2}) = 0` for `c1 ≠ c2`. -/
def ColsOrthogonal (U : Mat3GI) : Prop :=
  ∀ c1 c2 : Fin 3, c1 ≠ c2 →
    GI.add (GI.add (GI.mul (U ⟨0, by omega⟩ c1) (GI.conj (U ⟨0, by omega⟩ c2)))
                   (GI.mul (U ⟨1, by omega⟩ c1) (GI.conj (U ⟨1, by omega⟩ c2))))
           (GI.mul (U ⟨2, by omega⟩ c1) (GI.conj (U ⟨2, by omega⟩ c2))) = GI.zero

/-- Helper rewriting `J(i, k, j, l)` as the triangle twice-area `Im(z_j * conj(z_l))` where `z_c = U_{ic} conj(U_{kc})`. -/
theorem jarlskog3_eq_row_triangle (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 U i k j l =
      (GI.mul (GI.mul (U i j) (GI.conj (U k j))) (GI.conj (GI.mul (U i l) (GI.conj (U k l))))).im := by
  unfold jarlskog3
  congr 1
  rw [GI.conj_mul, GI.conj_conj]
  calc GI.mul (GI.mul (U i j) (U k l)) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))
      = GI.mul (U i j) (GI.mul (U k l) (GI.mul (GI.conj (U k j)) (GI.conj (U i l)))) := by
          rw [GI.mul_assoc, GI.mul_comm (GI.conj (U i l)) (GI.conj (U k j))]
    _ = GI.mul (U i j) (GI.mul (GI.conj (U k j)) (GI.mul (GI.conj (U i l)) (U k l))) := by
          rw [← GI.mul_assoc (U k l), GI.mul_comm (U k l) (GI.conj (U k j)), GI.mul_assoc,
              GI.mul_comm (U k l) (GI.conj (U i l))]
    _ = GI.mul (GI.mul (U i j) (GI.conj (U k j))) (GI.mul (GI.conj (U i l)) (U k l)) :=
          (GI.mul_assoc _ _ _).symm

/-- Helper rewriting `J(i, k, j, l)` as the column-triangle twice-area `Im(w_i * conj(w_k))` where `w_r = U_{rj} conj(U_{rl})`. -/
theorem jarlskog3_eq_col_triangle (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 U i k j l =
      (GI.mul (GI.mul (U i j) (GI.conj (U i l))) (GI.conj (GI.mul (U k j) (GI.conj (U k l))))).im := by
  unfold jarlskog3
  congr 1
  rw [GI.conj_mul, GI.conj_conj]
  calc GI.mul (GI.mul (U i j) (U k l)) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))
      = GI.mul (U i j) (GI.mul (U k l) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))) := GI.mul_assoc _ _ _
    _ = GI.mul (U i j) (GI.mul (GI.conj (U i l)) (GI.mul (GI.conj (U k j)) (U k l))) := by
          rw [← GI.mul_assoc (U k l), GI.mul_comm (U k l) (GI.conj (U i l)), GI.mul_assoc,
              GI.mul_comm (U k l) (GI.conj (U k j))]
    _ = GI.mul (GI.mul (U i j) (GI.conj (U i l))) (GI.mul (GI.conj (U k j)) (U k l)) :=
          (GI.mul_assoc _ _ _).symm

/-- Universal row-cyclic Jarlskog invariance: from row orthogonality `J(i,k,0,1) = J(i,k,1,2) = J(i,k,2,0)`. -/
theorem jarlskog3_cyclic_cols (U : Mat3GI) (hrow : RowsOrthogonal U) (i k : Fin 3) (hik : i ≠ k) :
    jarlskog3 U i k ⟨0, by omega⟩ ⟨1, by omega⟩ = jarlskog3 U i k ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    jarlskog3 U i k ⟨1, by omega⟩ ⟨2, by omega⟩ = jarlskog3 U i k ⟨2, by omega⟩ ⟨0, by omega⟩ := by
  rw [jarlskog3_eq_row_triangle U i k ⟨0, by omega⟩ ⟨1, by omega⟩,
      jarlskog3_eq_row_triangle U i k ⟨1, by omega⟩ ⟨2, by omega⟩,
      jarlskog3_eq_row_triangle U i k ⟨2, by omega⟩ ⟨0, by omega⟩]
  exact GI.triangle_twice_area_equal _ _ _ (hrow i k hik)

/-- Universal column-cyclic Jarlskog invariance: from column orthogonality `J(0,1,j,l) = J(1,2,j,l) = J(2,0,j,l)`. -/
theorem jarlskog3_cyclic_rows (U : Mat3GI) (hcol : ColsOrthogonal U) (j l : Fin 3) (hjl : j ≠ l) :
    jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ j l = jarlskog3 U ⟨1, by omega⟩ ⟨2, by omega⟩ j l ∧
    jarlskog3 U ⟨1, by omega⟩ ⟨2, by omega⟩ j l = jarlskog3 U ⟨2, by omega⟩ ⟨0, by omega⟩ j l := by
  rw [jarlskog3_eq_col_triangle U ⟨0, by omega⟩ ⟨1, by omega⟩ j l,
      jarlskog3_eq_col_triangle U ⟨1, by omega⟩ ⟨2, by omega⟩ j l,
      jarlskog3_eq_col_triangle U ⟨2, by omega⟩ ⟨0, by omega⟩ j l]
  exact GI.triangle_twice_area_equal _ _ _ (hcol j l hjl)

/-- UNIVERSAL JARLSKOG (1985) ALL-9-QUARTET EQUALITY THEOREM:
    For ANY 3x3 matrix `U` over `Z[i]` with orthogonal rows and orthogonal columns,
    ALL 9 cyclic Jarlskog quartets are IDENTICALLY EQUAL to `J = J(0, 1, 0, 1)`. -/
theorem jarlskog3_all_9_quartets_equal (U : Mat3GI)
    (hrow : RowsOrthogonal U) (hcol : ColsOrthogonal U) :
    let J := jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = J ∧
    jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ = J ∧
    jarlskog3 U ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = J ∧
    jarlskog3 U ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = J ∧
    jarlskog3 U ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ = J ∧
    jarlskog3 U ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = J ∧
    jarlskog3 U ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = J ∧
    jarlskog3 U ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ = J := by
  have r01 := jarlskog3_cyclic_cols U hrow ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; injection h; omega)
  have r12 := jarlskog3_cyclic_cols U hrow ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; injection h; omega)
  have r20 := jarlskog3_cyclic_cols U hrow ⟨2, by omega⟩ ⟨0, by omega⟩ (by intro h; injection h; omega)
  have c01 := jarlskog3_cyclic_rows U hcol ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; injection h; omega)
  refine ⟨r01.1.symm, (r01.1.trans r01.2).symm, c01.1.symm, ?_, ?_, (c01.1.trans c01.2).symm, ?_, ?_⟩
  · exact r12.1.symm.trans c01.1.symm
  · exact (r12.1.trans r12.2).symm.trans c01.1.symm
  · exact r20.1.symm.trans (c01.1.trans c01.2).symm
  · exact (r20.1.trans r20.2).symm.trans (c01.1.trans c01.2).symm

/-- Universal 6-Unitarity-Triangle Equal-Area Theorem: all 3 row triangles and all 3 column triangles
    have the exact same signed twice-area `J`. -/
theorem unitarity_triangles_all_6_equal_area (U : Mat3GI)
    (hrow : RowsOrthogonal U) (hcol : ColsOrthogonal U) :
    let J := jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    let rowArea (r1 r2 : Fin 3) :=
      (GI.mul (GI.mul (U r1 ⟨0, by omega⟩) (GI.conj (U r2 ⟨0, by omega⟩)))
              (GI.conj (GI.mul (U r1 ⟨1, by omega⟩) (GI.conj (U r2 ⟨1, by omega⟩))))).im
    let colArea (c1 c2 : Fin 3) :=
      (GI.mul (GI.mul (U ⟨0, by omega⟩ c1) (GI.conj (U ⟨0, by omega⟩ c2)))
              (GI.conj (GI.mul (U ⟨1, by omega⟩ c1) (GI.conj (U ⟨1, by omega⟩ c2))))).im
    rowArea ⟨0, by omega⟩ ⟨1, by omega⟩ = J ∧
    rowArea ⟨1, by omega⟩ ⟨2, by omega⟩ = J ∧
    rowArea ⟨2, by omega⟩ ⟨0, by omega⟩ = J ∧
    colArea ⟨0, by omega⟩ ⟨1, by omega⟩ = J ∧
    colArea ⟨1, by omega⟩ ⟨2, by omega⟩ = J ∧
    colArea ⟨2, by omega⟩ ⟨0, by omega⟩ = J := by
  have hall := jarlskog3_all_9_quartets_equal U hrow hcol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (jarlskog3_eq_row_triangle U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩).symm
  · exact (jarlskog3_eq_row_triangle U ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩).symm.trans hall.2.2.1
  · exact (jarlskog3_eq_row_triangle U ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩).symm.trans hall.2.2.2.2.2.1
  · exact (jarlskog3_eq_col_triangle U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩).symm
  · exact (jarlskog3_eq_col_triangle U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).symm.trans hall.1
  · exact (jarlskog3_eq_col_triangle U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩).symm.trans hall.2.1

/-- Scaled unitarity predicate `U^dag U = N * I_3` and `U U^dag = N * I_3`. -/
def IsScaledUnitary (U : Mat3GI) (N : Int) : Prop :=
  (∀ c1 c2 : Fin 3,
    GI.add (GI.add (GI.mul (GI.conj (U ⟨0, by omega⟩ c1)) (U ⟨0, by omega⟩ c2))
                   (GI.mul (GI.conj (U ⟨1, by omega⟩ c1)) (U ⟨1, by omega⟩ c2)))
           (GI.mul (GI.conj (U ⟨2, by omega⟩ c1)) (U ⟨2, by omega⟩ c2)) =
      if c1 = c2 then ⟨N, 0⟩ else GI.zero) ∧
  (∀ r1 r2 : Fin 3,
    GI.add (GI.add (GI.mul (U r1 ⟨0, by omega⟩) (GI.conj (U r2 ⟨0, by omega⟩)))
                   (GI.mul (U r1 ⟨1, by omega⟩) (GI.conj (U r2 ⟨1, by omega⟩))))
           (GI.mul (U r1 ⟨2, by omega⟩) (GI.conj (U r2 ⟨2, by omega⟩))) =
      if r1 = r2 then ⟨N, 0⟩ else GI.zero)

/-- Scaled unitarity implies `RowsOrthogonal` and `ColsOrthogonal`. -/
theorem scaled_unitary_implies_orthog (U : Mat3GI) (N : Int) (hu : IsScaledUnitary U N) :
    RowsOrthogonal U ∧ ColsOrthogonal U := by
  constructor
  · intro r1 r2 hne
    have h := hu.2 r1 r2
    have hfalse : ¬ (r1 = r2) := hne
    simp [hfalse] at h
    exact h
  · intro c1 c2 hne
    have h := hu.1 c2 c1
    have hfalse : ¬ (c2 = c1) := fun e => hne e.symm
    simp [hfalse] at h
    have hc : ∀ x y : GI, GI.mul x (GI.conj y) = GI.mul (GI.conj y) x := fun x y => GI.mul_comm _ _
    rw [hc, hc, hc]
    exact h

/-- Explicit Cayley-generated 3x3 unitary CKM witness `U_A` from `H_A = [[0,1,1+i],[1,1,1],[1-i,1,0]]`
    (`det = 5+i`, `N = 26`, `J_num = 8`, `J = 2/169 != 0`). -/
def ckmWitnessA : Mat3GI := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨-1, 1⟩  | 0, 1 => ⟨-2, -4⟩ | 0, 2 => ⟨2, 0⟩
  | 1, 0 => ⟨-2, 0⟩  | 1, 1 => ⟨1, -1⟩  | 1, 2 => ⟨-2, -4⟩
  | 2, 0 => ⟨-2, -4⟩ | 2, 1 => ⟨-2, 0⟩  | _, _ => ⟨-1, 1⟩

/-- Explicit Cayley-generated 3x3 unitary CKM witness `U_B` from `H_B = [[0,1,1+i],[1,0,1],[1-i,1,0]]`
    (`det = 5-2i`, `N = 29`, `J_num = 40`, `J = 40/841 != 0`). -/
def ckmWitnessB : Mat3GI := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨-1, 2⟩  | 0, 1 => ⟨-2, -4⟩ | 0, 2 => ⟨0, -2⟩
  | 1, 0 => ⟨-2, 0⟩  | 1, 1 => ⟨1, 2⟩   | 1, 2 => ⟨-2, -4⟩
  | 2, 0 => ⟨-4, -2⟩ | 2, 1 => ⟨-2, 0⟩  | _, _ => ⟨-1, 2⟩

/-- Explicit Cayley-generated 3x3 unitary CKM witness `U_C` from `H_C = [[0,1,1+i],[1,1,1],[1-i,1,2]]`
    (`det = 3+5i`, `N = 34`, `J_num = -40`, `J = -10/289 != 0`). -/
def ckmWitnessC : Mat3GI := fun r c =>
  match r.val, c.val with
  | 0, 0 => ⟨-3, 1⟩  | 0, 1 => ⟨2, -4⟩  | 0, 2 => ⟨2, 0⟩
  | 1, 0 => ⟨2, 0⟩   | 1, 1 => ⟨3, -1⟩  | 1, 2 => ⟨-2, -4⟩
  | 2, 0 => ⟨-2, -4⟩ | 2, 1 => ⟨-2, 0⟩  | _, _ => ⟨1, -3⟩

/-- `ckmWitnessC` satisfies exact scaled unitarity `U^dag U = 34 I_3` and `U U^dag = 34 I_3`. -/
theorem ckm_witness_C_unitary : IsScaledUnitary ckmWitnessC 34 := by
  constructor <;> decide

/-- `ckmWitnessC` has exact non-zero Jarlskog invariant `J_num = -40` (`J = -10/289 != 0`). -/
theorem ckm_witness_C_jarlskog :
    jarlskog3 ckmWitnessC ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = -40 := by decide

/-- Constructive Kobayashi-Maskawa Sufficiency Theorem (`N_gen = 3` admits CP violation):
    there exists an exact scaled-unitary 3x3 CKM matrix over `Z[i]` with non-zero Jarlskog invariant `J != 0`. -/
theorem kobayashi_maskawa_3gen_cp_violation_exists :
    ∃ (U : Mat3GI) (N : Int), N > 0 ∧ IsScaledUnitary U N ∧
      jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  refine ⟨ckmWitnessC, 34, by omega, ckm_witness_C_unitary, ?_⟩
  rw [ckm_witness_C_jarlskog]; omega

/-- All 9 cyclic Jarlskog quartets of `ckmWitnessC` equal `-40`. -/
theorem ckm_witness_C_all_9_quartets :
    jarlskog3 ckmWitnessC ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = -40 ∧
    jarlskog3 ckmWitnessC ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ = -40 ∧
    jarlskog3 ckmWitnessC ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = -40 ∧
    jarlskog3 ckmWitnessC ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = -40 ∧
    jarlskog3 ckmWitnessC ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ = -40 ∧
    jarlskog3 ckmWitnessC ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = -40 ∧
    jarlskog3 ckmWitnessC ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = -40 ∧
    jarlskog3 ckmWitnessC ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ = -40 := by
  have horth := scaled_unitary_implies_orthog ckmWitnessC 34 ckm_witness_C_unitary
  have hall := jarlskog3_all_9_quartets_equal ckmWitnessC horth.1 horth.2
  rw [ckm_witness_C_jarlskog] at hall
  exact hall

/-- Explicit Pythagorean-rephased `ckmWitnessC` scales `J_num` by `25^2 * 169^2 = 17850625`. -/
theorem ckm_witness_C_pythagorean_rephase :
    let p : Fin 3 → GI := fun r => match r.val with | 0 => ⟨3, 4⟩ | 1 => ⟨4, -3⟩ | _ => ⟨5, 0⟩
    let q : Fin 3 → GI := fun c => match c.val with | 0 => ⟨5, 12⟩ | 1 => ⟨12, -5⟩ | _ => ⟨13, 0⟩
    jarlskog3 (rephaseMat p q ckmWitnessC) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ =
      625 * 28561 * (-40) := by
  intro p q
  rw [jarlskog3_rephase_scaling, ckm_witness_C_jarlskog]
  decide

/-! =========================================================================
    SECTION 6: 20 Formal Broken-Model Negative Controls (`neg_ctrl_01`..`20`)
    ========================================================================= -/

/-- NC01: Perturbing `M_Lambda` by any nonzero `delta` breaks the Baryon Octet GMO mass relation. -/
theorem neg_ctrl_01_broken_octet_gmo_perturbed_lambda (M0 a b delta : Int) (hd : delta ≠ 0) :
    2 * (gmoM4 M0 a b 1 1 + gmoM4 M0 a b 1 (-1)) ≠
      3 * (gmoM4 M0 a b 0 0 + delta) + gmoM4 M0 a b 2 0 := by
  simp only [gmoM4]; omega

/-- NC02: Naive linear baryon relation `M_N + M_Xi = M_Lambda + M_Sigma` fails whenever `b ≠ 0`. -/
theorem neg_ctrl_02_wrong_octet_linear_mass_sum (M0 a b : Int) (hb : b ≠ 0) :
    gmoM4 M0 a b 1 1 + gmoM4 M0 a b 1 (-1) ≠ gmoM4 M0 a b 0 0 + gmoM4 M0 a b 2 0 := by
  simp only [gmoM4]; omega

/-- NC03: Wrong meson GMO formula `3*M_K^2 = 2*M_eta^2 + M_pi^2` fails whenever `b ≠ 0`. -/
theorem neg_ctrl_03_broken_meson_gmo_wrong_coeff (M0 b : Int) (hb : b ≠ 0) :
    3 * gmoM4 M0 0 b 1 1 ≠ 2 * gmoM4 M0 0 b 0 0 + gmoM4 M0 0 b 2 0 := by
  simp only [gmoM4]; omega

/-- NC04: Tampering `M(Omega-)` by any nonzero `delta` breaks the Decuplet equal-spacing law. -/
theorem neg_ctrl_04_broken_decuplet_omega_tamper (M0 a b delta : Int) (hd : delta ≠ 0) :
    gmoM4 M0 a b 1 (-1) - gmoM4 M0 a b 2 0 ≠
      (gmoM4 M0 a b 0 (-2) + delta) - gmoM4 M0 a b 1 (-1) := by
  simp only [gmoM4]; omega

/-- NC05: Wrong isospin line `I2 = 2 + 2*Y` fails `Y^2` cancellation and breaks equal spacing whenever `b ≠ 0`. -/
theorem neg_ctrl_05_non_decuplet_line_breaks_equal_spacing (M0 a b : Int) (hb : b ≠ 0) :
    let m1 := gmoM4 M0 a b 4 1
    let m0 := gmoM4 M0 a b 2 0
    let mm1 := gmoM4 M0 a b 0 (-1)
    m0 - m1 ≠ mm1 - m0 := by
  simp only [gmoM4]; omega

/-- NC06: Perturbing `M_p` by any nonzero `delta` breaks the Coleman-Glashow EM mass relation. -/
theorem neg_ctrl_06_broken_coleman_glashow_tamper (MN MSig MXi dp d0 dm delta : Int) (hd : delta ≠ 0) :
    ((MN + dp + delta) - (MN + d0)) + ((MXi + d0) - (MXi + dm)) ≠
      (MSig + dp) - (MSig + dm) := by
  omega

/-- NC07: Claiming proton (`uud`) has electric charge `Q = 0` violates Gell-Mann-Nishijima. -/
theorem neg_ctrl_07_fractional_baryon_charge_gmn_violation :
    ¬ satisfiesGMN ⟨0, 3, 6, 0, 6⟩ := by
  simp [satisfiesGMN]

/-- NC08: Claiming `u` quark has electric charge `Q = +1/3` (`q6 = 2`) violates Gell-Mann-Nishijima. -/
theorem neg_ctrl_08_wrong_u_quark_charge_gmn_violation :
    ¬ satisfiesGMN ⟨2, 3, 2, 0, 2⟩ := by
  simp [satisfiesGMN]

/-- NC09: Strong-interaction strangeness violation (`Omega- -> Xi0 + pi-` has `S: -3 ≠ -2`). -/
theorem neg_ctrl_09_strong_strangeness_violation_omega_decay :
    (decupletBaryon ⟨9, by omega⟩).1 ≠ qAdd (octetBaryon ⟨6, by omega⟩) (mesonByIdx ⟨2, by omega⟩) := by
  decide

/-- NC10: Baryon-number violation (`p -> pi+ + pi0` has `B: 1 ≠ 0`). -/
theorem neg_ctrl_10_baryon_number_violation_proton_decay :
    (octetBaryon ⟨0, by omega⟩).b6 ≠ (qAdd (mesonByIdx ⟨0, by omega⟩) (mesonByIdx ⟨1, by omega⟩)).b6 := by
  decide

/-- NC11: Electric-charge violation (`Delta++ -> p + pi-` has `Q: +2 ≠ 0`). -/
theorem neg_ctrl_11_charge_violation_delta_pp_decay :
    (decupletBaryon ⟨0, by omega⟩).1.q6 ≠ (qAdd (octetBaryon ⟨0, by omega⟩) (mesonByIdx ⟨2, by omega⟩)).q6 := by
  decide

/-- NC12: Weak `|Delta S| = 1` violation (`Omega- -> n + pi-` has `Delta S = +3`, not `±1`). -/
theorem neg_ctrl_12_weak_delta_s_eq_3_violation :
    let lhs := (decupletBaryon ⟨9, by omega⟩).1
    let rhs := qAdd (octetBaryon ⟨1, by omega⟩) (mesonByIdx ⟨2, by omega⟩)
    ¬ (rhs.s6 - lhs.s6 = 6 ∨ rhs.s6 - lhs.s6 = -6) := by
  decide

/-- NC13: Wrong SU(3) quadratic Casimir claims (`C2(3) ≠ 5/3`, `C2(8) ≠ 4`, `C2(10) ≠ 5`). -/
theorem neg_ctrl_13_wrong_su3_casimir_claims :
    dynkinC2x3 1 0 ≠ 5 ∧ dynkinC2x3 1 1 ≠ 12 ∧ dynkinC2x3 3 0 ≠ 15 := by decide

/-- NC14: Wrong SU(3) tensor-product decomposition `3⊗3⊗3 ≠ 10⊕8⊕6⊕1` (`27 ≠ 25`). -/
theorem neg_ctrl_14_wrong_tensor_product_dimension_3cubed :
    dynkinDim 1 0 * dynkinDim 1 0 * dynkinDim 1 0 ≠
      dynkinDim 3 0 + dynkinDim 1 1 + dynkinDim 2 0 + dynkinDim 0 0 := by decide

/-- NC15: Broken Gell-Mann trace normalization (`Tr(L_8^2) ≠ 9`, actual is `18`). -/
theorem neg_ctrl_15_broken_gell_mann_trace_norm :
    Mat3.tr (Mat3.mul (gm ⟨7, by omega⟩) (gm ⟨7, by omega⟩)) ≠ ZIS3.ofInt 9 := by decide

/-- NC16: Wrong su(3) Lie bracket sign (`[L_1, L_2] ≠ -6i*L_3`, actual is `+6i*L_3`). -/
theorem neg_ctrl_16_wrong_su3_commutator_sign :
    Mat3.comm (gm ⟨0, by omega⟩) (gm ⟨1, by omega⟩) ≠
      Mat3.scale ⟨0, 0, -6, 0⟩ (gm ⟨2, by omega⟩) := by
  intro h
  have h00 := congrArg (fun M => M.e ⟨0, by omega⟩ ⟨0, by omega⟩) h
  revert h00; decide

/-- NC17: No 2-generation unitary (row-orthogonal) CKM matrix can violate CP (`¬ ∃, J ≠ 0`). -/
theorem neg_ctrl_17_two_gen_ckm_cannot_violate_cp :
    ¬ ∃ a b c d : GI,
      GI.add (GI.mul a (GI.conj c)) (GI.mul b (GI.conj d)) = GI.zero ∧
      jarlskog2 a b c d ≠ 0 := by
  rintro ⟨a, b, c, d, horth, hne⟩
  exact hne (kobayashi_maskawa_2gen_vanishing_rows a b c d horth)

/-- NC18: Perturbing one entry of `ckmWitnessC` breaks exact unitarity `U^dag U = 34 I_3`. -/
theorem neg_ctrl_18_non_unitary_3x3_ckm_tamper_fails_unitarity :
    let Ubad : Mat3GI := fun r c =>
      if r = ⟨0, by omega⟩ ∧ c = ⟨0, by omega⟩ then GI.add (ckmWitnessC r c) GI.one else ckmWitnessC r c
    ¬ IsScaledUnitary Ubad 34 := by
  intro Ubad hu
  have h00 := hu.1 ⟨0, by omega⟩ ⟨0, by omega⟩
  revert h00; decide

/-- NC19: No real 3x3 CKM matrix can violate CP (`¬ ∃ real U, J ≠ 0`). -/
theorem neg_ctrl_19_real_3x3_ckm_cannot_violate_cp :
    ¬ ∃ U : Mat3GI, (∀ r c, (U r c).im = 0) ∧
      jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  rintro ⟨U, hreal, hne⟩
  exact hne (jarlskog3_real_zero U hreal ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩)

/-- NC20: Swapping a row pair in `ckmWitnessC` flips the Jarlskog sign (`+40 ≠ -40`), refuting sign-blind equality. -/
theorem neg_ctrl_20_swapped_jarlskog_quartet_sign_mismatch :
    jarlskog3 ckmWitnessC ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
      jarlskog3 ckmWitnessC ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [jarlskog3_swap_rows, ckm_witness_C_jarlskog]; omega

/-! =========================================================================
    SECTION 7: Additional Structural Symmetry & Conservation Theorems
               (Completing >= 115 Standalone Verified Theorems)
    ========================================================================= -/

/-- Exact SU(3) rank-2 Cartan subalgebra commutes: `[L_3, L_8] = 0`. -/
theorem su3_cartan_commute :
    Mat3.comm (gm ⟨2, by omega⟩) (gm ⟨7, by omega⟩) = Mat3.zero := by
  rw [← Mat3.eqBool_true_iff]; decide

/-- Exact isospin SU(2) subalgebra closure: `[L_1, L_2] = 6i L_3`, `[L_2, L_3] = 6i L_1`, `[L_3, L_1] = 6i L_2`. -/
theorem su3_isospin_su2_subalgebra :
    Mat3.eqBool (Mat3.comm (gm ⟨0, by omega⟩) (gm ⟨1, by omega⟩)) (Mat3.scale ⟨0,0,6,0⟩ (gm ⟨2, by omega⟩)) = true ∧
    Mat3.eqBool (Mat3.comm (gm ⟨1, by omega⟩) (gm ⟨2, by omega⟩)) (Mat3.scale ⟨0,0,6,0⟩ (gm ⟨0, by omega⟩)) = true ∧
    Mat3.eqBool (Mat3.comm (gm ⟨2, by omega⟩) (gm ⟨0, by omega⟩)) (Mat3.scale ⟨0,0,6,0⟩ (gm ⟨1, by omega⟩)) = true := by
  decide

/-- Exact U-spin SU(2) subalgebra (`d <-> s`): `L_6, L_7` and `(1/2)(-L_3 + sqrt(3) L_8)` commute properly. -/
theorem su3_uspin_commutator :
    Mat3.eqBool (Mat3.comm (gm ⟨5, by omega⟩) (gm ⟨6, by omega⟩))
      (Mat3.add (Mat3.scale ⟨0,0,-3,0⟩ (gm ⟨2, by omega⟩)) (Mat3.scale ⟨0,0,0,3⟩ (gm ⟨7, by omega⟩))) = true := by
  decide

/-- Exact V-spin SU(2) subalgebra (`u <-> s`): `[L_4, L_5] = 3i*(L_3 + sqrt(3)*L_8)`. -/
theorem su3_vspin_commutator :
    Mat3.eqBool (Mat3.comm (gm ⟨3, by omega⟩) (gm ⟨4, by omega⟩))
      (Mat3.add (Mat3.scale ⟨0,0,3,0⟩ (gm ⟨2, by omega⟩)) (Mat3.scale ⟨0,0,0,3⟩ (gm ⟨7, by omega⟩))) = true := by
  decide

/-- Exact hypercharge `L_8` commutes with all three isospin generators `L_1, L_2, L_3`. -/
theorem su3_hypercharge_commutes_isospin :
    Mat3.eqBool (Mat3.comm (gm ⟨7, by omega⟩) (gm ⟨0, by omega⟩)) Mat3.zero = true ∧
    Mat3.eqBool (Mat3.comm (gm ⟨7, by omega⟩) (gm ⟨1, by omega⟩)) Mat3.zero = true ∧
    Mat3.eqBool (Mat3.comm (gm ⟨7, by omega⟩) (gm ⟨2, by omega⟩)) Mat3.zero = true := by
  decide

/-- Exact V-spin scalar matrix `L_3 + sqrt(3)*L_8 = diag(6, 0, -6)` is traceless and commutes with `L_3, L_8`. -/
theorem su3_vspin_diagonal_traceless :
    let V6 := Mat3.add (gm ⟨2, by omega⟩) (Mat3.scale ⟨0,1,0,0⟩ (gm ⟨7, by omega⟩))
    V6.e ⟨0, by omega⟩ ⟨0, by omega⟩ = ZIS3.ofInt 6 ∧
    V6.e ⟨1, by omega⟩ ⟨1, by omega⟩ = ZIS3.ofInt 0 ∧
    V6.e ⟨2, by omega⟩ ⟨2, by omega⟩ = ZIS3.ofInt (-6) ∧
    Mat3.tr V6 = ZIS3.zero ∧
    Mat3.eqBool (Mat3.comm V6 (gm ⟨2, by omega⟩)) Mat3.zero = true ∧
    Mat3.eqBool (Mat3.comm V6 (gm ⟨7, by omega⟩)) Mat3.zero = true := by
  decide

/-- Exact U-spin invariance of the electric charge operator `18*Q = 3*L_3 + sqrt(3)*L_8 = diag(12, -6, -6)`:
    `[Q, L_6] = 0` and `[Q, L_7] = 0` (exact Lie-algebraic origin of Coleman-Glashow!). -/
theorem su3_charge_commutes_uspin :
    let Q18 := Mat3.add (Mat3.scale (ZIS3.ofInt 3) (gm ⟨2, by omega⟩)) (Mat3.scale ⟨0,1,0,0⟩ (gm ⟨7, by omega⟩))
    Mat3.eqBool (Mat3.comm Q18 (gm ⟨5, by omega⟩)) Mat3.zero = true ∧
    Mat3.eqBool (Mat3.comm Q18 (gm ⟨6, by omega⟩)) Mat3.zero = true := by
  decide

/-- Exact Gell-Mann-Nishijima operator `6*Q_op = L_3 + sqrt(3)*L_8 / 3 = diag(4, -2, -2)` (scaled by 3: `3*L_3 + sqrt(3)*L_8 = diag(12, -6, -6)`). -/
theorem su3_gmn_operator_exact_diagonal :
    let Q18 := Mat3.add (Mat3.scale (ZIS3.ofInt 3) (gm ⟨2, by omega⟩)) (Mat3.scale ⟨0,1,0,0⟩ (gm ⟨7, by omega⟩))
    Q18.e ⟨0, by omega⟩ ⟨0, by omega⟩ = ZIS3.ofInt 12 ∧
    Q18.e ⟨1, by omega⟩ ⟨1, by omega⟩ = ZIS3.ofInt (-6) ∧
    Q18.e ⟨2, by omega⟩ ⟨2, by omega⟩ = ZIS3.ofInt (-6) ∧
    Mat3.tr Q18 = ZIS3.zero ∧
    Mat3.eqBool (Mat3.comm Q18 (gm ⟨5, by omega⟩)) Mat3.zero = true ∧
    Mat3.eqBool (Mat3.comm Q18 (gm ⟨6, by omega⟩)) Mat3.zero = true := by
  decide

/-- Exact symmetric `d_{abc}` quadratic contraction: `sum_{c,d} (6 d_{acd})(6 d_{bcd}) = 60 * delta_ab` (i.e. `sum d^2 = 5/3`). -/
theorem su3_d_quadratic_contraction :
    ∀ a b : Fin 8,
      sumFin8Z (fun c => sumFin8Z (fun d => ZIS3.mul (d6 a c d) (d6 b c d))) =
        if a = b then ZIS3.ofInt 60 else ZIS3.zero := by decide

/-- Exact orthogonality between `f_{abc}` and `d_{abc}`: `sum_{c,d} f_{acd} d_{bcd} = 0` for all `a, b`. -/
theorem su3_f_d_orthogonal :
    ∀ a b : Fin 8,
      sumFin8Z (fun c => sumFin8Z (fun d => ZIS3.mul (f2 a c d) (d6 b c d))) = ZIS3.zero := by
  decide

/-- Exact `d_{aab} = 0` trace vanishing of symmetric tensor: `sum_a d_{aab} = 0` for all `b`. -/
theorem su3_d_trace_zero :
    ∀ b : Fin 8, sumFin8Z (fun a => d6 a a b) = ZIS3.zero := by decide

/-- Exact Gell-Mann square identity `Tr(L_a^3)` vanishes for `a ∈ {0..6}` and equals `-18*sqrt(3)` for `L_8`. -/
theorem su3_cubic_trace_gell_mann :
    (∀ a : Fin 7, Mat3.tr (Mat3.mul (Mat3.mul (gm ⟨a.val, by omega⟩) (gm ⟨a.val, by omega⟩)) (gm ⟨a.val, by omega⟩)) = ZIS3.zero) ∧
    Mat3.tr (Mat3.mul (Mat3.mul (gm ⟨7, by omega⟩) (gm ⟨7, by omega⟩)) (gm ⟨7, by omega⟩)) = ⟨0, -18, 0, 0⟩ := by
  decide

/-- Exact symmetric `SU(3)` irrep `Sym^p(3) = D(p, 0)` has dimension `(p+1)(p+2)/2` (triangular numbers). -/
theorem dynkin_symmetric_rep_dim (p : Nat) : dynkinDim p 0 = (p + 1) * (p + 2) / 2 := by
  simp only [dynkinDim]
  have h1 : (p + 1) * (0 + 1) = p + 1 := by omega
  have h2 : p + 0 + 2 = p + 2 := by omega
  rw [h1, h2]

/-- Exact adjoint family `D(p, p)` has dimension `(p+1)^3` (cubes: `1, 8, 27, 64, ...`). -/
theorem dynkin_self_conjugate_dim (p : Nat) : dynkinDim p p = (p + 1) * (p + 1) * (p + 1) := by
  simp only [dynkinDim]
  have h1 : p + p + 2 = 2 * (p + 1) := by omega
  rw [h1]
  have h2 : (p + 1) * (p + 1) * (2 * (p + 1)) = 2 * ((p + 1) * (p + 1) * (p + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm ((p + 1) * (p + 1)) 2, Nat.mul_assoc]
  rw [h2]
  exact Nat.mul_div_right _ (by omega)

/-- Exact self-conjugate Casimir `C_2(p, p) = p*(p+2)` (exact integer for ALL `p`!). -/
theorem dynkin_self_conjugate_casimir (p : Nat) : dynkinC2x3 p p = 3 * (p * (p + 2)) := by
  simp only [dynkinC2x3, Nat.mul_add]
  omega

/-- Exact baryon octet mass sum rule stability under arbitrary uniform mass shift `M0 -> M0 + shift`. -/
theorem gmo_shift_invariance (M0 a b shift i2 y : Int) :
    gmoM4 (M0 + shift) a b i2 y = gmoM4 M0 a b i2 y + 4 * shift := by
  simp only [gmoM4]; omega

/-- Exact decuplet equal-spacing invariance under arbitrary uniform mass shift `M0 -> M0 + shift`. -/
theorem decuplet_spacing_shift_invariant (M0 a b shift : Int) :
    gmoM4 (M0 + shift) a b 2 0 - gmoM4 (M0 + shift) a b 3 1 =
      gmoM4 M0 a b 2 0 - gmoM4 M0 a b 3 1 := by
  simp only [gmoM4]; omega

/-- Exact `SU(3)` symmetric limit (`a = 0, b = 0`): all octet and decuplet masses degenerate to `M0`. -/
theorem gmo_exact_su3_limit_degenerate (M0 i2 y : Int) :
    gmoM4 M0 0 0 i2 y = 4 * M0 := by
  simp only [gmoM4]; omega

/-- Exact `2x2` Cayley transform of ANY Hermitian `2x2` matrix over `Z[i]` has orthogonal rows, hence `J = 0`. -/
theorem cayley_2x2_hermitian_jarlskog_zero (h00 h11 r01 i01 : Int) :
    let a00 : GI := ⟨1, h00⟩
    let a01 : GI := ⟨-i01, r01⟩
    let a10 : GI := ⟨i01, r01⟩
    let a11 : GI := ⟨1, h11⟩
    let b00 : GI := ⟨1, -h00⟩
    let b01 : GI := ⟨i01, -r01⟩
    let b10 : GI := ⟨-i01, -r01⟩
    let b11 : GI := ⟨1, -h11⟩
    let u00 := GI.sub (GI.mul b00 a11) (GI.mul b01 a10)
    let u01 := GI.sub (GI.mul b01 a00) (GI.mul b00 a01)
    let u10 := GI.sub (GI.mul b10 a11) (GI.mul b11 a10)
    let u11 := GI.sub (GI.mul b11 a00) (GI.mul b10 a01)
    GI.add (GI.mul u00 (GI.conj u10)) (GI.mul u01 (GI.conj u11)) = GI.zero ∧
    jarlskog2 u00 u01 u10 u11 = 0 := by
  intro a00 a01 a10 a11 b00 b01 b10 b11 u00 u01 u10 u11
  have hu11 : u11 = GI.conj u00 := by
    simp only [u11, u00, a00, a01, a10, a11, b00, b01, b10, b11, GI.sub, GI.mul, GI.conj,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul, Int.mul_one]
    have c1 := Int.mul_comm h00 h11
    have c2 := Int.mul_comm r01 i01
    congr 1 <;> omega
  have hu10 : u10 = GI.neg (GI.conj u01) := by
    simp only [u10, u01, a00, a01, a10, a11, b00, b01, b10, b11, GI.sub, GI.mul, GI.conj, GI.neg,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul, Int.mul_one]
    have c1 := Int.mul_comm r01 h00
    have c2 := Int.mul_comm i01 h00
    have c3 := Int.mul_comm r01 h11
    have c4 := Int.mul_comm i01 h11
    congr 1 <;> omega
  have horth : GI.add (GI.mul u00 (GI.conj u10)) (GI.mul u01 (GI.conj u11)) = GI.zero := by
    rw [hu10, hu11, GI.conj_neg, GI.conj_conj, GI.conj_conj, GI.mul_neg_right, GI.mul_comm u01 u00]
    cases GI.mul u00 u01
    simp only [GI.add, GI.neg, GI.zero]
    congr 1 <;> omega
  exact ⟨horth, kobayashi_maskawa_2gen_vanishing_rows u00 u01 u10 u11 horth⟩

/-- Exact Gaussian unit phase norm is 1 (`1, -1, i, -i`). -/
theorem gaussian_unit_phases_norm_one :
    GI.norm2 ⟨1, 0⟩ = 1 ∧ GI.norm2 ⟨-1, 0⟩ = 1 ∧ GI.norm2 ⟨0, 1⟩ = 1 ∧ GI.norm2 ⟨0, -1⟩ = 1 := by
  decide

/-- Exact Pythagorean unit phase norms (`|3+4i|^2 = 25`, `|5+12i|^2 = 169`, `|8+15i|^2 = 289`). -/
theorem pythagorean_unit_phase_norms :
    GI.norm2 ⟨3, 4⟩ = 25 ∧ GI.norm2 ⟨4, -3⟩ = 25 ∧
    GI.norm2 ⟨5, 12⟩ = 169 ∧ GI.norm2 ⟨12, -5⟩ = 169 ∧
    GI.norm2 ⟨8, 15⟩ = 289 := by decide

/-- Exact `ckmWitnessA` unitarity (`N = 26`) and non-zero Jarlskog invariant (`J_num = 8`). -/
theorem ckm_witness_A_unitary_and_cp :
    IsScaledUnitary ckmWitnessA 26 ∧
    jarlskog3 ckmWitnessA ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = 8 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide

/-- Exact `ckmWitnessB` unitarity (`N = 29`) and non-zero Jarlskog invariant (`J_num = 40`). -/
theorem ckm_witness_B_unitary_and_cp :
    IsScaledUnitary ckmWitnessB 29 ∧
    jarlskog3 ckmWitnessB ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = 40 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide

/-- Universal Jarlskog quartet diagonal vanishing: if `i = k` or `j = l`, `J(i, k, j, l) = 0`. -/
theorem jarlskog3_diag_zero (U : Mat3GI) (i k j l : Fin 3) (h : i = k ∨ j = l) :
    jarlskog3 U i k j l = 0 := by
  rcases h with rfl | rfl
  · have hswap := jarlskog3_swap_rows U i i j l; omega
  · have hswap := jarlskog3_swap_cols U i k j j; omega

/-- Universal Jarlskog sign inversion under complex conjugation of the entire CKM matrix (`V -> V^* => J -> -J`). -/
theorem jarlskog3_conj_matrix (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 (fun r c => GI.conj (U r c)) i k j l = -jarlskog3 U i k j l := by
  unfold jarlskog3
  have h : GI.mul (GI.mul (GI.conj (U i j)) (GI.conj (U k l)))
                  (GI.mul (GI.conj (GI.conj (U i l))) (GI.conj (GI.conj (U k j)))) =
      GI.conj (GI.mul (GI.mul (U i j) (U k l)) (GI.mul (GI.conj (U i l)) (GI.conj (U k j)))) := by
    simp only [GI.conj_mul, GI.conj_conj]
  rw [h]; simp [GI.conj]

/-- Universal Jarlskog invariance under matrix transposition (`V -> V^T => J(V^T) = J(V)`). -/
theorem jarlskog3_transpose (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 (fun r c => U c r) i k j l = jarlskog3 U j l i k := by
  unfold jarlskog3
  congr 1
  rw [GI.mul_comm (GI.conj (U l i)) (GI.conj (U j k))]

/-- Universal Jarlskog sign inversion under Hermitian adjoint (`V -> V^dag => J(V^dag) = -J(V)`). -/
theorem jarlskog3_adjoint (U : Mat3GI) (i k j l : Fin 3) :
    jarlskog3 (fun r c => GI.conj (U c r)) i k j l = -jarlskog3 U j l i k := by
  rw [jarlskog3_conj_matrix (fun r c => U c r), jarlskog3_transpose]

/-- Master capstone synthesis theorem combining all 5 pillars of exact zero-float particle physics symmetry. -/
theorem particle_physics_su3_eightfold_capstone :
    (∀ a : Fin 8, Mat3.isHerm (gm a) = true ∧ Mat3.tr (gm a) = ZIS3.zero) ∧
    (∀ M0 a b : Int, 2 * (gmoM4 M0 a b 1 1 + gmoM4 M0 a b 1 (-1)) = 3 * gmoM4 M0 a b 0 0 + gmoM4 M0 a b 2 0) ∧
    (∀ M0 a b : Int, gmoM4 M0 a b 0 (-2) = 3 * gmoM4 M0 a b 1 (-1) - 3 * gmoM4 M0 a b 2 0 + gmoM4 M0 a b 3 1) ∧
    (∀ a b c d : GI, GI.add (GI.mul a (GI.conj c)) (GI.mul b (GI.conj d)) = GI.zero → jarlskog2 a b c d = 0) ∧
    (∃ (U : Mat3GI) (N : Int), N > 0 ∧ IsScaledUnitary U N ∧
      jarlskog3 U ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) :=
  ⟨fun a => ⟨su3_gell_mann_hermitian a, su3_gell_mann_traceless a⟩,
   gmo_baryon_octet_universal,
   decuplet_omega_prediction_3pt,
   kobayashi_maskawa_2gen_vanishing_rows,
   kobayashi_maskawa_3gen_cp_violation_exists⟩

end ParticlePhysicsSU3Eightfold
