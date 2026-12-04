/-
  PhysTopoQcAnyonMtc.lean
  Exact Modular Tensor Categories (MTC) for Fault-Tolerant Topological Quantum Computing:
    1. Fibonacci Anyons (tau x tau = 1 + tau) over exact Z[zeta_10, phi^{-1/2}]
    2. Ising / Majorana Anyons (sigma x sigma = 1 + psi) over exact Z[zeta_16]
  Zero Mathlib, zero sorry, zero native_decide, standard core axioms only.

  Formally proves:
    - Exact fusion ring associativity & Fibonacci Hilbert-space dimension recursion
    - Exact F-matrix unitarity & ALL Pentagon equations (Fibonacci: all 512 tuples; Ising: all 19,683 tuples)
    - Exact R-matrix unitarity, ribbon balancing & ALL Hexagon equations (H+ and H-)
    - Exact Verlinde modular S-matrix unitarity, Verlinde formula, Ribbon-Verlinde trace, & SL(2,Z) (S T)^3
    - Exact non-Abelian Yang-Baxter / Artin braid representation (B1 B2 B1 = B2 B1 B2, B1 B2 != B2 B1)
    - Exact Clifford Closure of Ising/Majorana braiding (Pauli conjugation closure, projective S_4 order)
      vs Non-Clifford universality separation of Fibonacci braiding (projective order 10, outside Clifford)
    - 4 structural broken-model negative controls (neg_ctrl_*)
-/

namespace PhysTopoQcAnyonMtc

-- ============================================================================
-- SECTION 1: Exact Cyclotomic Ring Z[zeta_10] and Fibonacci Ring Z[zeta_10, alpha]
--   zeta = exp(i pi / 5), zeta^5 = -1, zeta^4 = zeta^3 - zeta^2 + zeta - 1
--   phi = (1 + sqrt(5))/2 = 1 + zeta^2 - zeta^3, phi^{-1} = phi - 1 = zeta^2 - zeta^3
--   alpha = phi^{-1/2} > 0, alpha^2 = phi^{-1}
-- ============================================================================

structure Z10 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Z10

def zero : Z10 := ⟨0, 0, 0, 0⟩
def one  : Z10 := ⟨1, 0, 0, 0⟩
def ofInt (k : Int) : Z10 := ⟨k, 0, 0, 0⟩
def zeta : Z10 := ⟨0, 1, 0, 0⟩

def add (x y : Z10) : Z10 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Z10) : Z10 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Z10) : Z10 := add x (neg y)

def mul (x y : Z10) : Z10 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨p0 - p4 - p5, p1 + p4 - p6, p2 - p4, p3 + p4⟩

def conj (x : Z10) : Z10 :=
  ⟨x.c0 + x.c1, -x.c1, x.c1 - x.c3, -x.c1 - x.c2⟩

instance : Add Z10 := ⟨add⟩
instance : Neg Z10 := ⟨neg⟩
instance : Sub Z10 := ⟨sub⟩
instance : Mul Z10 := ⟨mul⟩

def pow (x : Z10) : Nat → Z10
  | 0 => one
  | n + 1 => mul x (pow x n)

def phi    : Z10 := ⟨1, 0, 1, -1⟩
def phiInv : Z10 := ⟨0, 0, 1, -1⟩
def d2Fib  : Z10 := ⟨3, 0, 1, -1⟩   -- D^2 = 1 + phi^2 = 2 + phi
def r1Fib  : Z10 := ⟨0, -1, 0, 0⟩   -- exp(-4 pi i / 5) = -zeta
def rTauFib : Z10 := ⟨0, 0, 0, 1⟩   -- exp(3 pi i / 5) = zeta^3
def thTauFib : Z10 := ⟨-1, 1, -1, 1⟩ -- exp(4 pi i / 5) = zeta^4

end Z10

structure FibRing where
  re : Z10
  al : Z10
  deriving DecidableEq, Repr

namespace FibRing

def zero : FibRing := ⟨Z10.zero, Z10.zero⟩
def one  : FibRing := ⟨Z10.one, Z10.zero⟩
def ofZ10 (z : Z10) : FibRing := ⟨z, Z10.zero⟩
def alpha : FibRing := ⟨Z10.zero, Z10.one⟩

def add (x y : FibRing) : FibRing := ⟨x.re + y.re, x.al + y.al⟩
def neg (x : FibRing) : FibRing := ⟨-x.re, -x.al⟩
def sub (x y : FibRing) : FibRing := ⟨x.re - y.re, x.al - y.al⟩
def mul (x y : FibRing) : FibRing :=
  ⟨x.re * y.re + Z10.phiInv * (x.al * y.al), x.re * y.al + x.al * y.re⟩
def conj (x : FibRing) : FibRing := ⟨x.re.conj, x.al.conj⟩

instance : Add FibRing := ⟨add⟩
instance : Neg FibRing := ⟨neg⟩
instance : Sub FibRing := ⟨sub⟩
instance : Mul FibRing := ⟨mul⟩

end FibRing

/-- Exact ring identities for `Z[zeta_10]` and `Z[zeta_10, phi^{-1/2}]`. -/
theorem z10_and_fibring_exact_identities :
    Z10.pow Z10.zeta 5 = Z10.ofInt (-1) ∧
    Z10.pow Z10.zeta 10 = Z10.one ∧
    Z10.phi * Z10.phi = Z10.phi + Z10.one ∧
    Z10.phi * Z10.phiInv = Z10.one ∧
    Z10.phi.conj = Z10.phi ∧
    Z10.r1Fib * Z10.r1Fib.conj = Z10.one ∧
    Z10.rTauFib * Z10.rTauFib.conj = Z10.one ∧
    Z10.thTauFib * Z10.thTauFib.conj = Z10.one ∧
    FibRing.alpha * FibRing.alpha = FibRing.ofZ10 Z10.phiInv ∧
    Z10.d2Fib = Z10.one + Z10.phi * Z10.phi := by
  decide

-- ============================================================================
-- SECTION 2: Fibonacci Anyon MTC (tau x tau = 1 + tau)
--   All 512 Pentagon equations, all 64+64 Hexagon equations, F/R unitarity,
--   Verlinde modular S/T matrices, SL(2,Z) relation, Yang-Baxter braid group,
--   and non-Clifford universality witness.
-- ============================================================================

inductive FibObj where
  | vac
  | tau
  deriving DecidableEq, Repr

def fibAll : List FibObj := [.vac, .tau]

def fibN (a b c : FibObj) : Nat :=
  match a, b, c with
  | .vac, .vac, .vac => 1
  | .vac, .tau, .tau => 1
  | .tau, .vac, .tau => 1
  | .tau, .tau, .vac => 1
  | .tau, .tau, .tau => 1
  | _, _, _ => 0

def fibAdm (a b c : FibObj) : Bool := fibN a b c == 1

/-- Exact fusion associativity for Fibonacci anyons across all 16 labelings. -/
theorem fib_fusion_associative :
    fibAll.all (fun a => fibAll.all (fun b => fibAll.all (fun c => fibAll.all (fun d =>
      let lhs := fibAll.foldl (fun acc e => acc + fibN a b e * fibN e c d) 0
      let rhs := fibAll.foldl (fun acc f => acc + fibN b c f * fibN a f d) 0
      lhs == rhs)))) = true := by
  decide

/-- Fibonacci Hilbert-space dimension recursion: fusing `n` tau-anyons yields
    `dim(V^1_{tau^n}) = F_{n-1}` and `dim(V^tau_{tau^n}) = F_n`. -/
def fibNum : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNum (n + 1) + fibNum n

def fibFusionDim : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 =>
    let (d1, dt) := fibFusionDim n
    (dt, d1 + dt)

theorem fib_fusion_hilbert_dim_exact (n : Nat) :
    fibFusionDim (n + 1) = (fibNum n, fibNum (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : fibFusionDim (k + 2) =
        let p := fibFusionDim (k + 1)
        (p.2, p.1 + p.2) := rfl
    rw [hstep, ih]
    simp only [fibNum, Nat.add_comm]

/-- Exact Fibonacci F-symbol `[F^{a b c}_d]_{e f}` in `FibRing`. -/
def fibF (a b c d e f : FibObj) : FibRing :=
  if !(fibAdm a b e && fibAdm e c d && fibAdm b c f && fibAdm a f d) then
    FibRing.zero
  else
    match a, b, c, d, e, f with
    | .tau, .tau, .tau, .tau, .vac, .vac => FibRing.ofZ10 Z10.phiInv
    | .tau, .tau, .tau, .tau, .vac, .tau => FibRing.alpha
    | .tau, .tau, .tau, .tau, .tau, .vac => FibRing.alpha
    | .tau, .tau, .tau, .tau, .tau, .tau => -FibRing.ofZ10 Z10.phiInv
    | _, _, _, _, _, _ => FibRing.one

/-- Exact Fibonacci R-symbol `R^{a b}_c` in `FibRing`. -/
def fibR (a b c : FibObj) : FibRing :=
  if !(fibAdm a b c) then FibRing.zero
  else
    match a, b, c with
    | .tau, .tau, .vac => FibRing.ofZ10 Z10.r1Fib
    | .tau, .tau, .tau => FibRing.ofZ10 Z10.rTauFib
    | _, _, _ => FibRing.one

def fibRInv (a b c : FibObj) : FibRing := (fibR a b c).conj

def fibTheta (a : FibObj) : Z10 :=
  match a with
  | .vac => Z10.one
  | .tau => Z10.thTauFib

def fibDim (a : FibObj) : Z10 :=
  match a with
  | .vac => Z10.one
  | .tau => Z10.phi

/-- Exact unitarity of ALL Fibonacci F-matrices (`F^dagger F = I` on every admissible sector)
    and ALL R-symbols (`R R^dagger = 1` on every admissible fusion channel) plus exact
    ribbon balancing `R^{a b}_c R^{b a}_c = theta_c / (theta_a theta_b)`. -/
theorem fib_f_r_unitarity_and_ribbon_balancing :
    fibAll.all (fun a => fibAll.all (fun b => fibAll.all (fun c => fibAll.all (fun d =>
      fibAll.all (fun e1 => fibAll.all (fun e2 =>
        let lhs := fibAll.foldl (fun acc f => acc + (fibF a b c d e1 f) * (fibF a b c d e2 f).conj) FibRing.zero
        let rhs := if e1 == e2 && fibAdm a b e1 && fibAdm e1 c d then FibRing.one else FibRing.zero
        lhs == rhs)))))) = true ∧
    fibAll.all (fun a => fibAll.all (fun b => fibAll.all (fun c =>
      if fibAdm a b c then
        fibR a b c * fibRInv a b c == FibRing.one &&
        fibR a b c * fibR b a c ==
          FibRing.ofZ10 (fibTheta c * (fibTheta a).conj * (fibTheta b).conj)
      else true))) = true := by
  decide

def fibPentagonCheck (a b c d e f g h k : FibObj) : Bool :=
  let lhs := fibF f c d e g h * fibF a b h e f k
  let rhs := fibAll.foldl (fun acc l =>
    acc + fibF a b c g f l * fibF a l d e g k * fibF b c d k l h) FibRing.zero
  lhs == rhs

private def fibOuterAdm (a b c d e f g h k : FibObj) : Bool :=
  fibAdm a b f && fibAdm f c g && fibAdm g d e &&
  fibAdm c d h && fibAdm b h k && fibAdm a k e

private theorem fib_zero_mul (x : FibRing) : FibRing.zero * x = FibRing.zero := by
  cases x with | mk re al =>
  cases re; cases al
  change FibRing.mul FibRing.zero _ = FibRing.zero
  simp only [FibRing.mul, FibRing.zero, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add,
             Z10.mul, Z10.add, Z10.zero, Z10.phiInv]
  grind

private theorem fib_mul_zero (x : FibRing) : x * FibRing.zero = FibRing.zero := by
  cases x with | mk re al =>
  cases re; cases al
  change FibRing.mul _ FibRing.zero = FibRing.zero
  simp only [FibRing.mul, FibRing.zero, HMul.hMul, Mul.mul, HAdd.hAdd, Add.add,
             Z10.mul, Z10.add, Z10.zero, Z10.phiInv]
  grind

private theorem fib_pentagon_admissible :
    fibAll.all (fun a => fibAll.all (fun b => fibAll.all (fun c => fibAll.all (fun d =>
      fibAll.all (fun e => fibAll.all (fun f => fibAll.all (fun g => fibAll.all (fun h =>
        fibAll.all (fun k =>
          if fibOuterAdm a b c d e f g h k then fibPentagonCheck a b c d e f g h k else true))))))))) = true := by
  decide

/-- UNIVERSAL FIBONACCI PENTAGON EQUATION across ALL `2^9 = 512` labelings `(a,b,c,d,e,f,g,h,k)`:
    `[F^{f c d}_e]_{g h} * [F^{a b h}_e]_{f k} = sum_l [F^{a b c}_g]_{f l} * [F^{a l d}_e]_{g k} * [F^{b c d}_k]_{l h}`. -/
theorem fib_pentagon_all_512 (a b c d e f g h k : FibObj) :
    fibPentagonCheck a b c d e f g h k = true := by
  by_cases hadm : fibOuterAdm a b c d e f g h k = true
  · have h_all := fib_pentagon_admissible
    have hm : ∀ x : FibObj, x ∈ fibAll := by intro x; cases x <;> simp [fibAll]
    simp only [List.all_eq_true] at h_all
    have h1 := h_all a (hm a) b (hm b) c (hm c) d (hm d) e (hm e) f (hm f) g (hm g) h (hm h) k (hm k)
    rw [hadm] at h1
    exact h1
  · have hf : fibOuterAdm a b c d e f g h k = false := by
      cases hval : fibOuterAdm a b c d e f g h k
      · rfl
      · exact absurd hval hadm
    simp only [fibOuterAdm, Bool.and_eq_false_iff] at hf
    have hAddZ : FibRing.zero + FibRing.zero = FibRing.zero := by decide
    simp only [fibPentagonCheck, fibAll, List.foldl]
    rcases hf with ((((h1 | h2) | h3) | h4) | h5) | h6
    · simp [fibF, h1, fib_zero_mul, fib_mul_zero, hAddZ]
    · simp [fibF, h2, fib_zero_mul, hAddZ]
    · simp [fibF, h3, fib_zero_mul, fib_mul_zero, hAddZ]
    · simp [fibF, h4, fib_zero_mul, fib_mul_zero, hAddZ]
    · simp [fibF, h5, fib_mul_zero, hAddZ]
    · simp [fibF, h6, fib_zero_mul, fib_mul_zero, hAddZ]

private def fibHexOuterAdm (a b c d e g : FibObj) : Bool :=
  fibAdm a c e && fibAdm e b d && fibAdm b c g && fibAdm a g d

private theorem fib_hexagon_admissible :
    fibAll.all (fun a => fibAll.all (fun b => fibAll.all (fun c => fibAll.all (fun d =>
      fibAll.all (fun e => fibAll.all (fun g =>
        if fibHexOuterAdm a b c d e g then
          let lhsP := fibR a c e * fibF a c b d e g * fibR b c g
          let rhsP := fibAll.foldl (fun acc f =>
            acc + fibF c a b d e f * fibR f c d * fibF a b c d f g) FibRing.zero
          let lhsM := fibRInv a c e * fibF a c b d e g * fibRInv b c g
          let rhsM := fibAll.foldl (fun acc f =>
            acc + fibF c a b d e f * fibRInv f c d * fibF a b c d f g) FibRing.zero
          (lhsP == rhsP) && (lhsM == rhsM)
        else true)))))) = true := by
  decide

/-- UNIVERSAL FIBONACCI HEXAGON EQUATIONS (`H+` with `R` and `H-` with `R^{-1}`)
    across ALL `2^6 = 64` labelings `(a,b,c,d,e,g)`. -/
theorem fib_hexagon_both_all_64 :
    fibAll.all (fun a => fibAll.all (fun b => fibAll.all (fun c => fibAll.all (fun d =>
      fibAll.all (fun e => fibAll.all (fun g =>
        let lhsP := fibR a c e * fibF a c b d e g * fibR b c g
        let rhsP := fibAll.foldl (fun acc f =>
          acc + fibF c a b d e f * fibR f c d * fibF a b c d f g) FibRing.zero
        let lhsM := fibRInv a c e * fibF a c b d e g * fibRInv b c g
        let rhsM := fibAll.foldl (fun acc f =>
          acc + fibF c a b d e f * fibRInv f c d * fibF a b c d f g) FibRing.zero
        (lhsP == rhsP) && (lhsM == rhsM))))))) = true := by
  have hadm := fib_hexagon_admissible
  simp only [List.all_eq_true] at hadm ⊢
  intro a ha b hb c hc d hd e he g hg
  by_cases h : fibHexOuterAdm a b c d e g = true
  · have h1 := hadm a ha b hb c hc d hd e he g hg
    rw [h] at h1
    exact h1
  · have hf : fibHexOuterAdm a b c d e g = false := by
      cases hval : fibHexOuterAdm a b c d e g
      · rfl
      · exact absurd hval h
    simp only [fibHexOuterAdm, Bool.and_eq_false_iff] at hf
    have hAddZ : FibRing.zero + FibRing.zero = FibRing.zero := by decide
    have hConjZ : FibRing.zero.conj = FibRing.zero := by decide
    have hCommAdm : ∀ x y z, fibAdm x y z = fibAdm y x z := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    simp only [fibAll, List.foldl]
    rcases hf with ((h1 | h2) | h3) | h4
    · have h1' : fibAdm c a e = false := by rw [hCommAdm]; exact h1
      simp [fibF, fibR, fibRInv, h1, h1', hConjZ, fib_zero_mul, fib_mul_zero, hAddZ]
    · simp [fibF, fibR, fibRInv, h2, fib_zero_mul, fib_mul_zero, hAddZ]
    · simp [fibF, fibR, fibRInv, h3, hConjZ, fib_mul_zero, hAddZ]
    · simp [fibF, fibR, fibRInv, h4, fib_zero_mul, fib_mul_zero, hAddZ]

/-- Exact Fibonacci modular S-matrix `S_tilde = D * S` and T-matrix in `Z10`:
    1. Ribbon-Verlinde trace identity `S_tilde_{a b} = sum_c N_{a b}^c d_c theta_c / (theta_a theta_b)`
    2. Unitarity `S_tilde^2 = D^2 * I`
    3. Exact Verlinde formula `S_tilde_{a 1} S_tilde_{b 1} S_tilde_{c 1} phi + S_tilde_{a tau} S_tilde_{b tau} S_tilde_{c tau} = D^2 phi N_{a b}^c`
    4. Exact modular `SL(2, Z)` relation `(S_tilde T)^3 = D^2 * p_+ * I` where `p_+ = 1 + phi^2 theta_tau`. -/
def fibSTilde (a b : FibObj) : Z10 :=
  match a, b with
  | .vac, .vac => Z10.one
  | .vac, .tau => Z10.phi
  | .tau, .vac => Z10.phi
  | .tau, .tau => -Z10.one

theorem fib_modular_verlinde_and_sl2z :
    -- (1) Ribbon-Verlinde trace
    fibAll.all (fun a => fibAll.all (fun b =>
      let rhs := fibAll.foldl (fun acc c =>
        if fibAdm a b c then
          acc + fibDim c * fibTheta c * (fibTheta a).conj * (fibTheta b).conj
        else acc) Z10.zero
      fibSTilde a b == rhs)) = true ∧
    -- (2) S^2 = D^2 I
    fibAll.all (fun a => fibAll.all (fun b =>
      let s2 := fibAll.foldl (fun acc x => acc + fibSTilde a x * fibSTilde x b) Z10.zero
      s2 == (if a == b then Z10.d2Fib else Z10.zero))) = true ∧
    -- (3) Verlinde formula for all 8 triples (a,b,c)
    fibAll.all (fun a => fibAll.all (fun b => fibAll.all (fun c =>
      let lhs := fibSTilde a .vac * fibSTilde b .vac * fibSTilde c .vac * Z10.phi +
                 fibSTilde a .tau * fibSTilde b .tau * fibSTilde c .tau
      let rhs := if fibAdm a b c then Z10.d2Fib * Z10.phi else Z10.zero
      lhs == rhs))) = true ∧
    -- (4) (S_tilde * T)^3 = D^2 * p_+ * I
    (let st (a b : FibObj) : Z10 := fibSTilde a b * fibTheta b
     let st2 (a b : FibObj) : Z10 := fibAll.foldl (fun acc x => acc + st a x * st x b) Z10.zero
     let st3 (a b : FibObj) : Z10 := fibAll.foldl (fun acc x => acc + st2 a x * st x b) Z10.zero
     let pPlus := Z10.one + Z10.phi * Z10.phi * Z10.thTauFib
     fibAll.all (fun a => fibAll.all (fun b =>
       st3 a b == (if a == b then Z10.d2Fib * pPlus else Z10.zero)))) = true := by
  decide

-- 2x2 Matrix Algebra over FibRing for 3-anyon Fibonacci Braid Group Representation
structure Mat2Fib where
  a00 : FibRing
  a01 : FibRing
  a10 : FibRing
  a11 : FibRing
  deriving DecidableEq, Repr

namespace Mat2Fib

def id : Mat2Fib := ⟨FibRing.one, FibRing.zero, FibRing.zero, FibRing.one⟩

def mul (x y : Mat2Fib) : Mat2Fib :=
  ⟨x.a00 * y.a00 + x.a01 * y.a10, x.a00 * y.a01 + x.a01 * y.a11,
   x.a10 * y.a00 + x.a11 * y.a10, x.a10 * y.a01 + x.a11 * y.a11⟩

def dagger (x : Mat2Fib) : Mat2Fib :=
  ⟨x.a00.conj, x.a10.conj, x.a01.conj, x.a11.conj⟩

def pow (x : Mat2Fib) : Nat → Mat2Fib
  | 0 => id
  | n + 1 => mul x (pow x n)

def isScalar (x : Mat2Fib) : Bool :=
  (x.a01 == FibRing.zero) && (x.a10 == FibRing.zero) && (x.a00 == x.a11)

end Mat2Fib

def fibFMat : Mat2Fib :=
  ⟨FibRing.ofZ10 Z10.phiInv, FibRing.alpha, FibRing.alpha, -FibRing.ofZ10 Z10.phiInv⟩

def fibB1 : Mat2Fib :=
  ⟨FibRing.ofZ10 Z10.r1Fib, FibRing.zero, FibRing.zero, FibRing.ofZ10 Z10.rTauFib⟩

def fibB2 : Mat2Fib :=
  Mat2Fib.mul (Mat2Fib.mul fibFMat fibB1) fibFMat

/-- Exact closed-form simplification of `fibB2 = F B1 F` in `FibRing`. -/
def fibB2Lit : Mat2Fib :=
  ⟨FibRing.ofZ10 ⟨0, -1, 1, 0⟩, ⟨Z10.zero, ⟨0, 0, -1, 0⟩⟩,
   ⟨Z10.zero, ⟨0, 0, -1, 0⟩⟩, FibRing.ofZ10 ⟨0, 0, -1, 1⟩⟩

theorem fib_b2_closed_form : fibB2 = fibB2Lit := by
  decide

def fibB1B2Lit : Mat2Fib :=
  ⟨FibRing.ofZ10 ⟨0, 0, 1, -1⟩, ⟨Z10.zero, ⟨0, 0, 0, 1⟩⟩,
   ⟨Z10.zero, ⟨1, 0, 0, 0⟩⟩, FibRing.ofZ10 ⟨1, -1, 0, 0⟩⟩

def fibB2B1Lit : Mat2Fib :=
  ⟨FibRing.ofZ10 ⟨0, 0, 1, -1⟩, ⟨Z10.zero, ⟨1, 0, 0, 0⟩⟩,
   ⟨Z10.zero, ⟨0, 0, 0, 1⟩⟩, FibRing.ofZ10 ⟨1, -1, 0, 0⟩⟩

def fibW1Lit : Mat2Fib :=
  ⟨FibRing.ofZ10 ⟨0, 1, -1, 1⟩, ⟨Z10.zero, ⟨1, -1, 1, -1⟩⟩,
   ⟨Z10.zero, ⟨0, -1, 0, 0⟩⟩, FibRing.ofZ10 ⟨1, -1, 0, 0⟩⟩

private theorem fib_prod_lits :
    fibB1.mul fibB2Lit = fibB1B2Lit ∧
    fibB2Lit.mul fibB1 = fibB2B1Lit ∧
    fibB1.mul fibB2Lit.dagger = fibW1Lit := by
  refine ⟨by decide, by decide, by decide⟩

/-- Exact 3-anyon Fibonacci Braid Group Representation:
    Unitarity (`B1^† B1 = B2^† B2 = I`), Artin / Yang-Baxter braid relation `B1 B2 B1 = B2 B1 B2`,
    and strict non-Abelian braiding (`B1 B2 != B2 B1`). -/
theorem fib_braid_yang_baxter :
    Mat2Fib.mul fibB1 fibB1.dagger = Mat2Fib.id ∧
    Mat2Fib.mul fibB2 fibB2.dagger = Mat2Fib.id ∧
    Mat2Fib.mul (Mat2Fib.mul fibB1 fibB2) fibB1 =
      Mat2Fib.mul (Mat2Fib.mul fibB2 fibB1) fibB2 ∧
    Mat2Fib.mul fibB1 fibB2 ≠ Mat2Fib.mul fibB2 fibB1 := by
  rcases fib_prod_lits with ⟨h12, h21, _⟩
  rw [fib_b2_closed_form, h12, h21]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Exact Fibonacci Non-Clifford Separation Witness:
    Every element of the 1-qubit Clifford group modulo global phase (`S_4`, order 24) has
    projective order in `{1, 2, 3, 4}`. In contrast, Fibonacci `B1` has exact projective
    order `10` (`r1^k != rTau^k` for `1 <= k <= 9`, `r1^10 = rTau^10 = 1`), the `B_3` center
    `(B1 B2)^3` is scalar (Schur's lemma), and `w = B1 B2^{-1}` has `w`, `w^2` non-scalar. -/
theorem fib_braid_non_clifford_separation :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9].all (fun k =>
      Z10.pow Z10.r1Fib k != Z10.pow Z10.rTauFib k)) = true ∧
    Z10.pow Z10.r1Fib 10 = Z10.one ∧
    Z10.pow Z10.rTauFib 10 = Z10.one ∧
    !(fibB1.mul fibB2.dagger).isScalar = true ∧
    !((fibB1.mul fibB2.dagger).mul (fibB1.mul fibB2.dagger)).isScalar = true := by
  rcases fib_prod_lits with ⟨_, _, hw⟩
  rw [fib_b2_closed_form, hw]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exact Fibonacci `B_3` Central Full-Twist Identity (`(B1 B2)^3` is scalar by Schur's lemma). -/
theorem fib_braid_center_full_twist_scalar :
    (Mat2Fib.mul (Mat2Fib.mul (fibB1.mul fibB2) (fibB1.mul fibB2)) (fibB1.mul fibB2)).isScalar = true := by
  rcases fib_prod_lits with ⟨h12, _, _⟩
  rw [fib_b2_closed_form, h12]
  have hsq : fibB1B2Lit.mul fibB1B2Lit =
      ⟨FibRing.ofZ10 ⟨0, 1, -1, 1⟩, ⟨Z10.zero, ⟨0, 0, 1, 0⟩⟩,
       ⟨Z10.zero, ⟨1, -1, 1, -1⟩⟩, FibRing.ofZ10 ⟨0, -1, 1, 0⟩⟩ := by decide
  rw [hsq]
  decide

-- ============================================================================
-- SECTION 3: Exact Cyclotomic Ring Z[zeta_16] and Ising / Majorana Anyon MTC
--   zeta = exp(i pi / 8), zeta^8 = -1, i = zeta^4, sqrt(2) = zeta^2 - zeta^6
--   sigma x sigma = 1 + psi, psi x psi = 1, psi x sigma = sigma
-- ============================================================================

structure Z16 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  deriving DecidableEq, Repr

namespace Z16

def zero : Z16 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one  : Z16 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def ofInt (k : Int) : Z16 := ⟨k, 0, 0, 0, 0, 0, 0, 0⟩
def zeta : Z16 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def iUnit : Z16 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩      -- zeta^4 = i
def sqrt2 : Z16 := ⟨0, 0, 1, 0, 0, 0, -1, 0⟩     -- zeta^2 - zeta^6 = sqrt(2)

def add (x y : Z16) : Z16 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

def neg (x : Z16) : Z16 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

def sub (x y : Z16) : Z16 := add x (neg y)

def mul (x y : Z16) : Z16 :=
  ⟨ x.c0*y.c0 - x.c1*y.c7 - x.c2*y.c6 - x.c3*y.c5 - x.c4*y.c4 - x.c5*y.c3 - x.c6*y.c2 - x.c7*y.c1,
    x.c0*y.c1 + x.c1*y.c0 - x.c2*y.c7 - x.c3*y.c6 - x.c4*y.c5 - x.c5*y.c4 - x.c6*y.c3 - x.c7*y.c2,
    x.c0*y.c2 + x.c1*y.c1 + x.c2*y.c0 - x.c3*y.c7 - x.c4*y.c6 - x.c5*y.c5 - x.c6*y.c4 - x.c7*y.c3,
    x.c0*y.c3 + x.c1*y.c2 + x.c2*y.c1 + x.c3*y.c0 - x.c4*y.c7 - x.c5*y.c6 - x.c6*y.c5 - x.c7*y.c4,
    x.c0*y.c4 + x.c1*y.c3 + x.c2*y.c2 + x.c3*y.c1 + x.c4*y.c0 - x.c5*y.c7 - x.c6*y.c6 - x.c7*y.c5,
    x.c0*y.c5 + x.c1*y.c4 + x.c2*y.c3 + x.c3*y.c2 + x.c4*y.c1 + x.c5*y.c0 - x.c6*y.c7 - x.c7*y.c6,
    x.c0*y.c6 + x.c1*y.c5 + x.c2*y.c4 + x.c3*y.c3 + x.c4*y.c2 + x.c5*y.c1 + x.c6*y.c0 - x.c7*y.c7,
    x.c0*y.c7 + x.c1*y.c6 + x.c2*y.c5 + x.c3*y.c4 + x.c4*y.c3 + x.c5*y.c2 + x.c6*y.c1 + x.c7*y.c0 ⟩

def conj (x : Z16) : Z16 :=
  ⟨x.c0, -x.c7, -x.c6, -x.c5, -x.c4, -x.c3, -x.c2, -x.c1⟩

instance : Add Z16 := ⟨add⟩
instance : Neg Z16 := ⟨neg⟩
instance : Sub Z16 := ⟨sub⟩
instance : Mul Z16 := ⟨mul⟩

def pow (x : Z16) : Nat → Z16
  | 0 => one
  | n + 1 => mul x (pow x n)

def rSS1 : Z16 := ⟨0, 0, 0, 0, 0, 0, 0, -1⟩ -- exp(-i pi / 8) = -zeta^7
def rSSP : Z16 := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩  -- exp(3 i pi / 8) = zeta^3

end Z16

/-- Exact ring identities for `Z[zeta_16]`. -/
theorem z16_exact_identities :
    (let z2 := Z16.zeta * Z16.zeta
     let z4 := z2 * z2
     let z8 := z4 * z4
     z8 == Z16.ofInt (-1) && z8 * z8 == Z16.one) = true ∧
    Z16.iUnit * Z16.iUnit = Z16.ofInt (-1) ∧
    Z16.sqrt2 * Z16.sqrt2 = Z16.ofInt 2 ∧
    Z16.sqrt2.conj = Z16.sqrt2 ∧
    Z16.rSS1 * Z16.rSS1.conj = Z16.one ∧
    Z16.rSSP * Z16.rSSP.conj = Z16.one := by
  decide

inductive IsingObj where
  | vac
  | psi
  | sig
  deriving DecidableEq, Repr

def isingAll : List IsingObj := [.vac, .psi, .sig]
def isingNonVac : List IsingObj := [.psi, .sig]

def isingN (a b c : IsingObj) : Nat :=
  match a, b, c with
  | .vac, x, y => if x == y then 1 else 0
  | x, .vac, y => if x == y then 1 else 0
  | .psi, .psi, .vac => 1
  | .psi, .sig, .sig => 1
  | .sig, .psi, .sig => 1
  | .sig, .sig, .vac => 1
  | .sig, .sig, .psi => 1
  | _, _, _ => 0

def isingAdm (a b c : IsingObj) : Bool := isingN a b c == 1

/-- Exact fusion associativity for Ising/Majorana anyons across all `3^4 = 81` labelings. -/
theorem ising_fusion_associative :
    isingAll.all (fun a => isingAll.all (fun b => isingAll.all (fun c => isingAll.all (fun d =>
      let lhs := isingAll.foldl (fun acc e => acc + isingN a b e * isingN e c d) 0
      let rhs := isingAll.foldl (fun acc f => acc + isingN b c f * isingN a f d) 0
      lhs == rhs)))) = true := by
  decide

-- Exact Z[sqrt(2)] subring for fast Ising F-symbol Pentagon verification across all 19,683 tuples
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2
def zero : ZSqrt2 := ⟨0, 0⟩
def ofInt (k : Int) : ZSqrt2 := ⟨k, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def toZ16 (x : ZSqrt2) : Z16 := Z16.ofInt x.a + Z16.ofInt x.b * Z16.sqrt2
instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Mul ZSqrt2 := ⟨mul⟩
end ZSqrt2

/-- Exact scaled Ising F-symbol `2 * [F^{a b c}_d]_{e f}` in `Z[sqrt(2)]`
    (since `2 / sqrt(2) = sqrt(2)`, every entry is exact with zero fractions). -/
def isingF2 (a b c d e f : IsingObj) : ZSqrt2 :=
  if !(isingAdm a b e && isingAdm e c d && isingAdm b c f && isingAdm a f d) then
    ZSqrt2.zero
  else
    match a, b, c, d, e, f with
    | .sig, .sig, .sig, .sig, .vac, .vac => ZSqrt2.sqrt2
    | .sig, .sig, .sig, .sig, .vac, .psi => ZSqrt2.sqrt2
    | .sig, .sig, .sig, .sig, .psi, .vac => ZSqrt2.sqrt2
    | .sig, .sig, .sig, .sig, .psi, .psi => -ZSqrt2.sqrt2
    | .sig, .psi, .sig, .psi, .sig, .sig => ZSqrt2.ofInt (-2)
    | .psi, .sig, .psi, .sig, .sig, .sig => ZSqrt2.ofInt (-2)
    | _, _, _, _, _, _ => ZSqrt2.ofInt 2

def isingF2Z16 (a b c d e f : IsingObj) : Z16 := (isingF2 a b c d e f).toZ16

/-- Exact Ising R-symbol `R^{a b}_c` in `Z[zeta_16]`. -/
def isingR (a b c : IsingObj) : Z16 :=
  if !(isingAdm a b c) then Z16.zero
  else
    match a, b, c with
    | .psi, .psi, .vac => Z16.ofInt (-1)
    | .psi, .sig, .sig => -Z16.iUnit
    | .sig, .psi, .sig => -Z16.iUnit
    | .sig, .sig, .vac => Z16.rSS1
    | .sig, .sig, .psi => Z16.rSSP
    | _, _, _ => Z16.one

def isingRInv (a b c : IsingObj) : Z16 := (isingR a b c).conj

def isingTheta (a : IsingObj) : Z16 :=
  match a with
  | .vac => Z16.one
  | .psi => Z16.ofInt (-1)
  | .sig => Z16.zeta

def isingDim (a : IsingObj) : Z16 :=
  match a with
  | .vac => Z16.one
  | .psi => Z16.one
  | .sig => Z16.sqrt2

/-- Exact Ising F-matrix unitarity (`(2F)(2F)^T = 4 I`), R-unitarity, and ribbon balancing. -/
theorem ising_f_r_unitarity_and_ribbon_balancing :
    isingAll.all (fun a => isingAll.all (fun b => isingAll.all (fun c => isingAll.all (fun d =>
      isingAll.all (fun e1 => isingAll.all (fun e2 =>
        let lhs := isingAll.foldl (fun acc f => acc + isingF2 a b c d e1 f * isingF2 a b c d e2 f) ZSqrt2.zero
        let rhs := if e1 == e2 && isingAdm a b e1 && isingAdm e1 c d then ZSqrt2.ofInt 4 else ZSqrt2.zero
        lhs == rhs)))))) = true ∧
    isingAll.all (fun a => isingAll.all (fun b => isingAll.all (fun c =>
      if isingAdm a b c then
        isingR a b c * isingRInv a b c == Z16.one &&
        isingR a b c * isingR b a c ==
          isingTheta c * (isingTheta a).conj * (isingTheta b).conj
      else true))) = true := by
  decide

/-- Helper: admissibility-filtered Pentagon check over `ZSqrt2` for any outer `(a,b,c,d)`:
    `2 * (2F)^{f c d}_{e;g h} * (2F)^{a b h}_{e;f k} = sum_l (2F)^{a b c}_{g;f l} * (2F)^{a l d}_{e;g k} * (2F)^{b c d}_{k;l h}`.
    Note both sides are zero whenever any outer fusion fails, and when `a,b,c,d` are arbitrary
    we prove the exact equality for ALL `3^9 = 19,683` tuples `(a,b,c,d,e,f,g,h,k)`! -/
def isingPentagonCheck (a b c d e f g h k : IsingObj) : Bool :=
  let lhs := ZSqrt2.ofInt 2 * (isingF2 f c d e g h * isingF2 a b h e f k)
  let rhs := isingAll.foldl (fun acc l =>
    acc + isingF2 a b c g f l * isingF2 a l d e g k * isingF2 b c d k l h) ZSqrt2.zero
  lhs == rhs

private def isingOuterAdm (a b c d e f g h k : IsingObj) : Bool :=
  isingAdm a b f && isingAdm f c g && isingAdm g d e &&
  isingAdm c d h && isingAdm b h k && isingAdm a k e

private theorem zsqrt2_zero_mul (x : ZSqrt2) : ZSqrt2.zero * x = ZSqrt2.zero := by
  cases x
  change ZSqrt2.mul ZSqrt2.zero _ = ZSqrt2.zero
  simp only [ZSqrt2.mul, ZSqrt2.zero]
  grind

private theorem zsqrt2_mul_zero (x : ZSqrt2) : x * ZSqrt2.zero = ZSqrt2.zero := by
  cases x
  change ZSqrt2.mul _ ZSqrt2.zero = ZSqrt2.zero
  simp only [ZSqrt2.mul, ZSqrt2.zero]
  grind

private theorem ising_pentagon_admissible :
    isingAll.all (fun a => isingAll.all (fun b => isingAll.all (fun c => isingAll.all (fun d =>
      isingAll.all (fun e => isingAll.all (fun f => isingAll.all (fun g => isingAll.all (fun h =>
        isingAll.all (fun k =>
          if isingOuterAdm a b c d e f g h k then isingPentagonCheck a b c d e f g h k else true))))))))) = true := by
  decide

/-- UNIVERSAL ISING PENTAGON EQUATION across ALL `3^9 = 19,683` tuples `(a,b,c,d,e,f,g,h,k)`. -/
theorem ising_pentagon_all_19683 :
    ∀ a b c d e f g h k : IsingObj, isingPentagonCheck a b c d e f g h k = true := by
  intro a b c d e f g h k
  by_cases hadm : isingOuterAdm a b c d e f g h k = true
  · have h_all := ising_pentagon_admissible
    have hm : ∀ x : IsingObj, x ∈ isingAll := by intro x; cases x <;> simp [isingAll]
    simp only [List.all_eq_true] at h_all
    have h1 := h_all a (hm a) b (hm b) c (hm c) d (hm d) e (hm e) f (hm f) g (hm g) h (hm h) k (hm k)
    rw [hadm] at h1
    exact h1
  · have hf : isingOuterAdm a b c d e f g h k = false := by
      cases hval : isingOuterAdm a b c d e f g h k
      · rfl
      · exact absurd hval hadm
    simp only [isingOuterAdm, Bool.and_eq_false_iff] at hf
    have hAddZ : ZSqrt2.zero + ZSqrt2.zero = ZSqrt2.zero := by decide
    simp only [isingPentagonCheck, isingAll, List.foldl]
    rcases hf with ((((h1 | h2) | h3) | h4) | h5) | h6
    · simp [isingF2, h1, zsqrt2_zero_mul, zsqrt2_mul_zero, hAddZ]
    · simp [isingF2, h2, zsqrt2_zero_mul, zsqrt2_mul_zero, hAddZ]
    · simp [isingF2, h3, zsqrt2_zero_mul, zsqrt2_mul_zero, hAddZ]
    · simp [isingF2, h4, zsqrt2_zero_mul, zsqrt2_mul_zero, hAddZ]
    · simp [isingF2, h5, zsqrt2_mul_zero, hAddZ]
    · simp [isingF2, h6, zsqrt2_zero_mul, zsqrt2_mul_zero, hAddZ]

private def isingHexOuterAdm (a b c d e g : IsingObj) : Bool :=
  isingAdm a c e && isingAdm e b d && isingAdm b c g && isingAdm a g d

private theorem z16_zero_mul (x : Z16) : Z16.zero * x = Z16.zero := by
  cases x
  change Z16.mul Z16.zero _ = Z16.zero
  simp only [Z16.mul, Z16.zero]
  grind

private theorem z16_mul_zero (x : Z16) : x * Z16.zero = Z16.zero := by
  cases x
  change Z16.mul _ Z16.zero = Z16.zero
  simp only [Z16.mul, Z16.zero]
  grind

private theorem ising_hexagon_admissible :
    isingAll.all (fun a => isingAll.all (fun b => isingAll.all (fun c => isingAll.all (fun d =>
      isingAll.all (fun e => isingAll.all (fun g =>
        if isingHexOuterAdm a b c d e g then
          let lhsP := Z16.ofInt 2 * (isingR a c e * isingF2Z16 a c b d e g * isingR b c g)
          let rhsP := isingAll.foldl (fun acc f =>
            acc + isingF2Z16 c a b d e f * isingR f c d * isingF2Z16 a b c d f g) Z16.zero
          let lhsM := Z16.ofInt 2 * (isingRInv a c e * isingF2Z16 a c b d e g * isingRInv b c g)
          let rhsM := isingAll.foldl (fun acc f =>
            acc + isingF2Z16 c a b d e f * isingRInv f c d * isingF2Z16 a b c d f g) Z16.zero
          (lhsP == rhsP) && (lhsM == rhsM)
        else true)))))) = true := by
  decide

/-- UNIVERSAL ISING HEXAGON EQUATIONS (`H+` and `H-`) across ALL `3^6 = 729` tuples `(a,b,c,d,e,g)`:
    `2 * R^{a c}_e * (2F)^{a c b}_{d;e g} * R^{b c}_g = sum_f (2F)^{c a b}_{d;e f} * R^{f c}_d * (2F)^{a b c}_{d;f g}`. -/
theorem ising_hexagon_both_all_729 :
    isingAll.all (fun a => isingAll.all (fun b => isingAll.all (fun c => isingAll.all (fun d =>
      isingAll.all (fun e => isingAll.all (fun g =>
        let lhsP := Z16.ofInt 2 * (isingR a c e * isingF2Z16 a c b d e g * isingR b c g)
        let rhsP := isingAll.foldl (fun acc f =>
          acc + isingF2Z16 c a b d e f * isingR f c d * isingF2Z16 a b c d f g) Z16.zero
        let lhsM := Z16.ofInt 2 * (isingRInv a c e * isingF2Z16 a c b d e g * isingRInv b c g)
        let rhsM := isingAll.foldl (fun acc f =>
          acc + isingF2Z16 c a b d e f * isingRInv f c d * isingF2Z16 a b c d f g) Z16.zero
        (lhsP == rhsP) && (lhsM == rhsM))))))) = true := by
  have hadm := ising_hexagon_admissible
  simp only [List.all_eq_true] at hadm ⊢
  intro a ha b hb c hc d hd e he g hg
  by_cases h : isingHexOuterAdm a b c d e g = true
  · have h1 := hadm a ha b hb c hc d hd e he g hg
    rw [h] at h1
    exact h1
  · have hf : isingHexOuterAdm a b c d e g = false := by
      cases hval : isingHexOuterAdm a b c d e g
      · rfl
      · exact absurd hval h
    simp only [isingHexOuterAdm, Bool.and_eq_false_iff] at hf
    have hAddZ : Z16.zero + Z16.zero = Z16.zero := by decide
    have hConjZ : Z16.zero.conj = Z16.zero := by decide
    have hToZ16Z : ZSqrt2.zero.toZ16 = Z16.zero := by decide
    have hCommAdm : ∀ x y z, isingAdm x y z = isingAdm y x z := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    simp only [isingAll, List.foldl]
    rcases hf with ((h1 | h2) | h3) | h4
    · have h1' : isingAdm c a e = false := by rw [hCommAdm]; exact h1
      simp [isingF2Z16, isingF2, isingR, isingRInv, h1, h1', hConjZ, hToZ16Z, z16_zero_mul, z16_mul_zero, hAddZ]
    · simp [isingF2Z16, isingF2, isingR, isingRInv, h2, hToZ16Z, z16_zero_mul, z16_mul_zero, hAddZ]
    · simp [isingF2Z16, isingF2, isingR, isingRInv, h3, hConjZ, hToZ16Z, z16_mul_zero, hAddZ]
    · simp [isingF2Z16, isingF2, isingR, isingRInv, h4, hToZ16Z, z16_zero_mul, z16_mul_zero, hAddZ]

/-- Exact Ising modular S-matrix `S_tilde = 2 * S` (`D = 2`, `D^2 = 4`) and T-matrix in `Z16`:
    1. Ribbon-Verlinde trace identity
    2. Unitarity `S_tilde^2 = 4 * I`
    3. Exact Verlinde formula across all 27 triples `(a,b,c)` (multiplied by `sqrt(2)` to clear denominator)
    4. Exact modular `SL(2, Z)` relation `(S_tilde T)^3 = 4 * p_+ * I = 8 * zeta * I`. -/
def isingSTilde (a b : IsingObj) : Z16 :=
  match a, b with
  | .vac, .vac => Z16.one
  | .vac, .psi => Z16.one
  | .vac, .sig => Z16.sqrt2
  | .psi, .vac => Z16.one
  | .psi, .psi => Z16.one
  | .psi, .sig => -Z16.sqrt2
  | .sig, .vac => Z16.sqrt2
  | .sig, .psi => -Z16.sqrt2
  | .sig, .sig => Z16.zero

theorem ising_modular_verlinde_and_sl2z :
    -- (1) Ribbon-Verlinde trace
    isingAll.all (fun a => isingAll.all (fun b =>
      let rhs := isingAll.foldl (fun acc c =>
        if isingAdm a b c then
          acc + isingDim c * isingTheta c * (isingTheta a).conj * (isingTheta b).conj
        else acc) Z16.zero
      isingSTilde a b == rhs)) = true ∧
    -- (2) S_tilde^2 = 4 I
    isingAll.all (fun a => isingAll.all (fun b =>
      let s2 := isingAll.foldl (fun acc x => acc + isingSTilde a x * isingSTilde x b) Z16.zero
      s2 == (if a == b then Z16.ofInt 4 else Z16.zero))) = true ∧
    -- (3) Exact Verlinde formula for all 27 triples (a,b,c)
    isingAll.all (fun a => isingAll.all (fun b => isingAll.all (fun c =>
      let tVac := isingSTilde a .vac * isingSTilde b .vac * isingSTilde c .vac * Z16.sqrt2
      let tPsi := isingSTilde a .psi * isingSTilde b .psi * isingSTilde c .psi * Z16.sqrt2
      let tSig := isingSTilde a .sig * isingSTilde b .sig * isingSTilde c .sig
      let lhs := tVac + tPsi + tSig
      let rhs := if isingAdm a b c then Z16.ofInt 4 * Z16.sqrt2 else Z16.zero
      lhs == rhs))) = true ∧
    -- (4) (S_tilde * T)^3 = 4 * p_+ * I = 8 * zeta * I
    (let st (a b : IsingObj) : Z16 := isingSTilde a b * isingTheta b
     let st2 (a b : IsingObj) : Z16 := isingAll.foldl (fun acc x => acc + st a x * st x b) Z16.zero
     let st3 (a b : IsingObj) : Z16 := isingAll.foldl (fun acc x => acc + st2 a x * st x b) Z16.zero
     let pPlus := Z16.one + Z16.ofInt (-1) + Z16.ofInt 2 * Z16.zeta
     pPlus == Z16.ofInt 2 * Z16.zeta &&
     isingAll.all (fun a => isingAll.all (fun b =>
       st3 a b == (if a == b then Z16.ofInt 4 * pPlus else Z16.zero)))) = true := by
  decide

-- 2x2 Matrix Algebra over Z16 for 3-sigma Ising/Majorana Braid Group & Clifford Closure
structure Mat2Z16 where
  a00 : Z16
  a01 : Z16
  a10 : Z16
  a11 : Z16
  deriving DecidableEq, Repr

namespace Mat2Z16

def id : Mat2Z16 := ⟨Z16.one, Z16.zero, Z16.zero, Z16.one⟩
def scale (s : Z16) (m : Mat2Z16) : Mat2Z16 :=
  ⟨s * m.a00, s * m.a01, s * m.a10, s * m.a11⟩
def mul (x y : Mat2Z16) : Mat2Z16 :=
  ⟨x.a00 * y.a00 + x.a01 * y.a10, x.a00 * y.a01 + x.a01 * y.a11,
   x.a10 * y.a00 + x.a11 * y.a10, x.a10 * y.a01 + x.a11 * y.a11⟩
def dagger (x : Mat2Z16) : Mat2Z16 :=
  ⟨x.a00.conj, x.a10.conj, x.a01.conj, x.a11.conj⟩
def pow (x : Mat2Z16) : Nat → Mat2Z16
  | 0 => id
  | n + 1 => mul x (pow x n)

def pauliX : Mat2Z16 := ⟨Z16.zero, Z16.one, Z16.one, Z16.zero⟩
def pauliY : Mat2Z16 := ⟨Z16.zero, -Z16.iUnit, Z16.iUnit, Z16.zero⟩
def pauliZ : Mat2Z16 := ⟨Z16.one, Z16.zero, Z16.zero, Z16.ofInt (-1)⟩

end Mat2Z16

-- Exact scaled Ising braid generators: `isingB1_2 = 2 * B1`, `isingB2_2 = 2 * B2`
-- (since `B2 = F R F = (1/2) [[R1+Rpsi, R1-Rpsi], [R1-Rpsi, R1+Rpsi]]`)
def isingB1_2 : Mat2Z16 :=
  ⟨Z16.ofInt 2 * Z16.rSS1, Z16.zero, Z16.zero, Z16.ofInt 2 * Z16.rSSP⟩

def isingB2_2 : Mat2Z16 :=
  ⟨Z16.rSS1 + Z16.rSSP, Z16.rSS1 - Z16.rSSP,
   Z16.rSS1 - Z16.rSSP, Z16.rSS1 + Z16.rSSP⟩

def isingP1Lit : Mat2Z16 :=
  ⟨⟨0, 0, 2, 0, 0, 0, -2, 0⟩, ⟨0, 0, -2, 0, 0, 0, -2, 0⟩,
   ⟨0, 0, 2, 0, 0, 0, -2, 0⟩, ⟨0, 0, 2, 0, 0, 0, 2, 0⟩⟩

private theorem ising_p1_eq : isingB1_2.mul isingB2_2 = isingP1Lit := by
  decide

/-- Exact 3-Majorana Ising Braid Group Representation & Finite Projective `S_4` Order:
    Unitarity, Artin / Yang-Baxter relation `B1 B2 B1 = B2 B1 B2`, non-Abelian `B1 B2 != B2 B1`,
    and finite projective `S_4` Clifford presentation `B1^4 = B2^4 = -i I`, `(B1 B2)^3 = -zeta^6 I`. -/
theorem ising_braid_yang_baxter_and_s4_order :
    Mat2Z16.mul isingB1_2 isingB1_2.dagger = Mat2Z16.scale (Z16.ofInt 4) Mat2Z16.id ∧
    Mat2Z16.mul isingB2_2 isingB2_2.dagger = Mat2Z16.scale (Z16.ofInt 4) Mat2Z16.id ∧
    Mat2Z16.mul (Mat2Z16.mul isingB1_2 isingB2_2) isingB1_2 =
      Mat2Z16.mul (Mat2Z16.mul isingB2_2 isingB1_2) isingB2_2 ∧
    Mat2Z16.mul isingB1_2 isingB2_2 ≠ Mat2Z16.mul isingB2_2 isingB1_2 ∧
    (let b1_2 := isingB1_2.mul isingB1_2
     let b2_2 := isingB2_2.mul isingB2_2
     let p := isingB1_2.mul isingB2_2
     let p2 := p.mul p
     let z6 : Z16 := ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
     b1_2.mul b1_2 == Mat2Z16.scale (Z16.ofInt (-16) * Z16.iUnit) Mat2Z16.id &&
     b2_2.mul b2_2 == Mat2Z16.scale (Z16.ofInt (-16) * Z16.iUnit) Mat2Z16.id &&
     p2.mul p == Mat2Z16.scale (Z16.ofInt (-64) * z6) Mat2Z16.id) = true := by
  rw [ising_p1_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Exact Ising / Majorana Pauli-Group Conjugation Closure:
    Both `B1` and `B2` conjugate `{X, Y, Z}` strictly into `{±X, ±Y, ±Z}` (`B1 X B1^† = +Y`,
    `B1 Y B1^† = -X`, `B1 Z B1^† = Z`; `B2 X B2^† = X`, `B2 Y B2^† = Z`, `B2 Z B2^† = -Y`) —
    proving Ising/Majorana braiding alone is strictly Clifford (in sharp contrast to
    `fib_braid_non_clifford_separation`). -/
theorem ising_braid_pauli_clifford_closure :
    Mat2Z16.mul (Mat2Z16.mul isingB1_2 Mat2Z16.pauliX) isingB1_2.dagger =
      Mat2Z16.scale (Z16.ofInt 4) Mat2Z16.pauliY ∧
    Mat2Z16.mul (Mat2Z16.mul isingB1_2 Mat2Z16.pauliY) isingB1_2.dagger =
      Mat2Z16.scale (Z16.ofInt (-4)) Mat2Z16.pauliX ∧
    Mat2Z16.mul (Mat2Z16.mul isingB1_2 Mat2Z16.pauliZ) isingB1_2.dagger =
      Mat2Z16.scale (Z16.ofInt 4) Mat2Z16.pauliZ ∧
    Mat2Z16.mul (Mat2Z16.mul isingB2_2 Mat2Z16.pauliX) isingB2_2.dagger =
      Mat2Z16.scale (Z16.ofInt 4) Mat2Z16.pauliX ∧
    Mat2Z16.mul (Mat2Z16.mul isingB2_2 Mat2Z16.pauliY) isingB2_2.dagger =
      Mat2Z16.scale (Z16.ofInt 4) Mat2Z16.pauliZ ∧
    Mat2Z16.mul (Mat2Z16.mul isingB2_2 Mat2Z16.pauliZ) isingB2_2.dagger =
      Mat2Z16.scale (Z16.ofInt (-4)) Mat2Z16.pauliY := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- SECTION 4: Structural Broken-Model Negative Controls (4 neg_ctrl_* theorems)
-- ============================================================================

/-- Negative Control 1: Flipping the minus sign on `[F^{tau tau tau}_tau]_{tau tau}`
    destroys BOTH unitarity and the Fibonacci Pentagon equation. -/
def brokenFibF (a b c d e f : FibObj) : FibRing :=
  match a, b, c, d, e, f with
  | .tau, .tau, .tau, .tau, .tau, .tau => FibRing.ofZ10 Z10.phiInv
  | _, _, _, _, _, _ => fibF a b c d e f

theorem neg_ctrl_fib_wrong_f_sign_breaks_pentagon :
    let lhs := brokenFibF .tau .tau .tau .tau .tau .tau * brokenFibF .tau .tau .tau .tau .tau .tau
    let rhs := fibAll.foldl (fun acc l =>
      acc + brokenFibF .tau .tau .tau .tau .tau l *
            brokenFibF .tau l .tau .tau .tau .tau *
            brokenFibF .tau .tau .tau .tau l .tau) FibRing.zero
    lhs ≠ rhs := by
  decide

/-- Negative Control 2: Flipping the sign of `R^{tau tau}_tau -> -R^{tau tau}_tau`
    breaks BOTH the Hexagon equation AND the Yang-Baxter braid relation `B1 B2 B1 = B2 B1 B2`. -/
def brokenFibB1 : Mat2Fib :=
  ⟨FibRing.ofZ10 Z10.r1Fib, FibRing.zero, FibRing.zero, -FibRing.ofZ10 Z10.rTauFib⟩

def brokenFibB2 : Mat2Fib :=
  Mat2Fib.mul (Mat2Fib.mul fibFMat brokenFibB1) fibFMat

theorem neg_ctrl_fib_flipped_r_breaks_hexagon_and_yang_baxter :
    let lhsHex := FibRing.ofZ10 Z10.r1Fib * fibF .tau .tau .tau .tau .vac .vac * FibRing.ofZ10 Z10.r1Fib
    let rhsHex := fibF .tau .tau .tau .tau .vac .vac * FibRing.one * fibF .tau .tau .tau .tau .vac .vac +
                  fibF .tau .tau .tau .tau .vac .tau * (-FibRing.ofZ10 Z10.rTauFib) * fibF .tau .tau .tau .tau .tau .vac
    lhsHex ≠ rhsHex ∧
    Mat2Fib.mul (Mat2Fib.mul brokenFibB1 brokenFibB2) brokenFibB1 ≠
      Mat2Fib.mul (Mat2Fib.mul brokenFibB2 brokenFibB1) brokenFibB2 := by
  decide

/-- Negative Control 3: Removing the fermionic sign `F^{psi sigma psi}_sigma = -1 -> +1`
    breaks the Ising Pentagon equation at `(psi, sigma, psi, sigma, vac, sig, sig, sig, psi)`. -/
def brokenIsingF2 (a b c d e f : IsingObj) : ZSqrt2 :=
  match a, b, c, d, e, f with
  | .psi, .sig, .psi, .sig, .sig, .sig => ZSqrt2.ofInt 2
  | _, _, _, _, _, _ => isingF2 a b c d e f

theorem neg_ctrl_ising_positive_fermion_f_breaks_pentagon :
    let lhs := ZSqrt2.ofInt 2 * (brokenIsingF2 .sig .psi .sig .vac .sig .sig * brokenIsingF2 .psi .sig .sig .vac .sig .psi)
    let rhs := isingAll.foldl (fun acc l =>
      acc + brokenIsingF2 .psi .sig .psi .sig .sig l *
            brokenIsingF2 .psi l .sig .vac .sig .psi *
            brokenIsingF2 .sig .psi .sig .psi l .sig) ZSqrt2.zero
    lhs ≠ rhs := by
  decide

/-- Negative Control 4: Treating the Majorana fermion `psi` as a boson (`R^{psi psi}_1 = +1`
    instead of `-1`) breaks the Ising Hexagon equation at `(sig, sig, psi, psi, psi, sig)`. -/
def brokenIsingR (a b c : IsingObj) : Z16 :=
  match a, b, c with
  | .psi, .psi, .vac => Z16.one
  | _, _, _ => isingR a b c

theorem neg_ctrl_ising_bosonic_psi_breaks_hexagon :
    let lhs := Z16.ofInt 2 * (brokenIsingR .psi .psi .vac * isingF2Z16 .psi .psi .sig .sig .vac .sig * brokenIsingR .sig .psi .sig)
    let rhs := isingAll.foldl (fun acc f =>
      acc + isingF2Z16 .psi .psi .sig .sig .vac f * brokenIsingR f .psi .sig * isingF2Z16 .psi .sig .psi .sig f .sig) Z16.zero
    lhs ≠ rhs := by
  decide

-- Axiom audit checks for all exported theorems
#print axioms z10_and_fibring_exact_identities
#print axioms fib_fusion_associative
#print axioms fib_fusion_hilbert_dim_exact
#print axioms fib_f_r_unitarity_and_ribbon_balancing
#print axioms fib_pentagon_all_512
#print axioms fib_hexagon_both_all_64
#print axioms fib_modular_verlinde_and_sl2z
#print axioms fib_b2_closed_form
#print axioms fib_braid_yang_baxter
#print axioms fib_braid_non_clifford_separation
#print axioms fib_braid_center_full_twist_scalar
#print axioms z16_exact_identities
#print axioms ising_fusion_associative
#print axioms ising_f_r_unitarity_and_ribbon_balancing
#print axioms ising_pentagon_all_19683
#print axioms ising_hexagon_both_all_729
#print axioms ising_modular_verlinde_and_sl2z
#print axioms ising_braid_yang_baxter_and_s4_order
#print axioms ising_braid_pauli_clifford_closure
#print axioms neg_ctrl_fib_wrong_f_sign_breaks_pentagon
#print axioms neg_ctrl_fib_flipped_r_breaks_hexagon_and_yang_baxter
#print axioms neg_ctrl_ising_positive_fermion_f_breaks_pentagon
#print axioms neg_ctrl_ising_bosonic_psi_breaks_hexagon

end PhysTopoQcAnyonMtc
