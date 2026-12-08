/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/ym4d_abelian_probe_discovery/proofs/Ym4dAbelianProbeLaw.lean

  Standalone zero-Mathlib (Init-only) Lean 4 formalization for 4D Massive Abelian (Proca)
  Continuum Probe Discovery:
    Section 1: Paper 7 Continuation-Equivalence & ContinuumProca4dModel (explicit I-1..I-4
               continuum imports; zero custom `axiom` declarations).
    Section 2: Exact Univariate & Bivariate Gaussian-Hermite Polynomial Algebra
               (E[H2]=0, E[H2^2]=2, E[H4]=0, E[H4^2]=24, E[H6]=0, E[H6^2]=720,
               pairwise orthogonality, bivariate Mehler identities E[H2(X)H2(Y)] = 2*rho^2,
               E[H4(X)H4(Y)] = 24*rho^4, E[H2(X)H4(Y)] = 0, and non-orthogonal basis H2 recovery).
    Section 3: Ordered Commutative Ring Layer (covering R and Q), Log-Ratio Rate Halving,
               Arbitrary-Degree Reflection-Positive Even Spectral Dominance (H2 unique minimizer),
               and GEVP Variational Rayleigh Bound.
    Section 4: Five Broken-Model Negative Controls (neg_ctrl_*).
    Section 5: Mandatory `#print axioms` audit for every theorem.

  Verification floor: 0 sorry, 0 native_decide, 0 warnings under -DwarningAsError=true,
  standard Lean core axioms only, compatible with Lean 4.32.2 and Lean 4.36.0.
-/

namespace Ym4dAbelianProbeLaw

-- =========================================================================
-- SECTION 1: Paper 7 Continuation-Equivalence & ContinuumProca4dModel (I-1..I-4)
-- =========================================================================

def ContEquiv {H C Y : Type} (obs : H → C → Y) (h1 h2 : H) : Prop :=
  ∀ c : C, obs h1 c = obs h2 c

def SummaryAgree {H S : Type} (Pi : H → S) (h1 h2 : H) : Prop :=
  Pi h1 = Pi h2

def IsMDC {H C Y : Type} (obs : H → C → Y) (h1 h2 : H) (c : C) : Prop :=
  obs h1 c ≠ obs h2 c

structure MinimalDistinguishingContinuation {H C S Y : Type}
    (Pi : H → S) (obs : H → C → Y) (h1 h2 : H) where
  summaryEq : SummaryAgree Pi h1 h2
  witness : C
  distinguishes : IsMDC obs h1 h2 witness

theorem cont_equiv_refl {H C Y : Type} (obs : H → C → Y) (h : H) :
    ContEquiv obs h h := by
  intro _
  rfl

theorem cont_equiv_symm {H C Y : Type} (obs : H → C → Y) {h1 h2 : H}
    (h12 : ContEquiv obs h1 h2) : ContEquiv obs h2 h1 := by
  intro c
  exact (h12 c).symm

theorem cont_equiv_trans {H C Y : Type} (obs : H → C → Y) {h1 h2 h3 : H}
    (h12 : ContEquiv obs h1 h2) (h23 : ContEquiv obs h2 h3) :
    ContEquiv obs h1 h3 := by
  intro c
  exact (h12 c).trans (h23 c)

theorem mdc_refutes_cont_equiv {H C Y : Type} {obs : H → C → Y} {h1 h2 : H} {c : C}
    (hmdc : IsMDC obs h1 h2 c) : ¬ ContEquiv obs h1 h2 := by
  intro hce
  exact hmdc (hce c)

theorem mdc_breaks_summary_tie {H C S Y : Type} {Pi : H → S} {obs : H → C → Y}
    {h1 h2 : H} (w : MinimalDistinguishingContinuation Pi obs h1 h2) :
    Pi h1 = Pi h2 ∧ ¬ ContEquiv obs h1 h2 := by
  exact ⟨w.summaryEq, mdc_refutes_cont_equiv w.distinguishes⟩

/-- Explicit interface recording all **IMPORTED** continuum 4D Euclidean Proca
    assumptions (I-1..I-4) as structure hypotheses rather than global axioms. -/
structure ContinuumProca4dModel where
  Scalar : Type
  zero : Scalar
  two : Scalar
  four : Scalar
  add : Scalar → Scalar → Scalar
  mul : Scalar → Scalar → Scalar
  lt : Scalar → Scalar → Prop
  lt_irrefl : ∀ x : Scalar, ¬ lt x x
  lt_trans : ∀ {a b c : Scalar}, lt a b → lt b c → lt a c
  two_def : ∀ x : Scalar, mul two x = add x x
  add_pos : ∀ {a b : Scalar}, lt zero a → lt zero b → lt zero (add a b)
  lt_add_pos_right : ∀ a {b : Scalar}, lt zero b → lt a (add a b)
  Probe : Type
  startH4 : Probe
  targetH2 : Probe
  onePtSummary : Probe → Scalar × Scalar
  meff : Probe → Nat → Scalar
  asympRate : Probe → Scalar
  -- (I-1..I-2) Normalized even probes tie on centered 1-point summary (mean=0, var=1)
  i2_onept_tie : onePtSummary startH4 = onePtSummary targetH2
  -- (I-3) Continuum Proca propagator + Mehler law gives m_eff(H4,t) = 2 * m_eff(H2,t) > 0
  i3_meff_pos : ∀ (p : Probe) (t : Nat), lt zero (meff p t)
  i3_meff_rate_halved : ∀ t : Nat, meff startH4 t = mul two (meff targetH2 t)
  -- (I-4) Asymptotic rates in 4D continuum massive Abelian theory
  i4_asymp_h4 : asympRate startH4 = four
  i4_asymp_h2 : asympRate targetH2 = two

theorem proca4d_lt_ne (M : ContinuumProca4dModel) {a b : M.Scalar}
    (h : M.lt a b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact M.lt_irrefl b h

theorem proca4d_unit_var_tie_broken_by_time_corr (M : ContinuumProca4dModel) (t : Nat) :
    SummaryAgree M.onePtSummary M.startH4 M.targetH2 ∧
    M.lt (M.meff M.targetH2 t) (M.meff M.startH4 t) ∧
    IsMDC M.meff M.startH4 M.targetH2 t ∧
    ¬ ContEquiv M.meff M.startH4 M.targetH2 := by
  have hpos := M.i3_meff_pos M.targetH2 t
  have hlt_add := M.lt_add_pos_right (M.meff M.targetH2 t) hpos
  have hlt : M.lt (M.meff M.targetH2 t) (M.meff M.startH4 t) := by
    rw [M.i3_meff_rate_halved t, M.two_def]
    exact hlt_add
  have hne : M.meff M.startH4 t ≠ M.meff M.targetH2 t :=
    (proca4d_lt_ne M hlt).symm
  exact ⟨M.i2_onept_tie, hlt, hne, mdc_refutes_cont_equiv hne⟩

def proca4d_mdc_witness (M : ContinuumProca4dModel) (t : Nat) :
    MinimalDistinguishingContinuation M.onePtSummary M.meff M.startH4 M.targetH2 where
  summaryEq := M.i2_onept_tie
  witness := t
  distinguishes := (proca4d_unit_var_tie_broken_by_time_corr M t).2.2.1


-- =========================================================================
-- SECTION 2: Exact Univariate & Bivariate Gaussian-Hermite Polynomial Algebra
-- =========================================================================

/-- Exact standard Gaussian moment E[X^n] for n <= 12 (0 for odd n). -/
def gaussMom : Nat → Int
  | 0  => 1
  | 2  => 1
  | 4  => 3
  | 6  => 15
  | 8  => 105
  | 10 => 945
  | 12 => 10395
  | _  => 0

/-- Exact binomial coefficient C(n, k). -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- Sparse univariate polynomial operations over Int (`List Int`, index = degree). -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyShift (k : Nat) (p : List Int) : List Int :=
  match k with
  | 0 => p
  | k' + 1 => 0 :: polyShift k' p

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (polyShift 1 (polyMul xs ys))

def polyTrimAux : List Int → List Int
  | [] => []
  | x :: xs =>
    let r := polyTrimAux xs
    if x == 0 && r.isEmpty then [] else x :: r

/-- Evaluate univariate Gaussian expectation E[P(X)]. -/
def evalUnivAux (deg : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * gaussMom deg + evalUnivAux (deg + 1) cs

def evalUnivProd (p q : List Int) : Int :=
  evalUnivAux 0 (polyMul p q)

/-- Exact polynomial in rho for (1 - rho^2)^j. -/
def oneMinusRho2Pow : Nat → List Int
  | 0 => [1]
  | j + 1 => polyMul [1, 0, -1] (oneMinusRho2Pow j)

/-- Exact polynomial in rho for bivariate Gaussian moment E[X^a Y^b]:
    sum_{j=0}^{b/2} C(b, 2j) * (2j-1)!! * E[X^{a+b-2j}] * rho^{b-2j} * (1-rho^2)^j. -/
def bivMonomTerm (a b j : Nat) : List Int :=
  let k := 2 * j
  let coef : Int := Int.ofNat (binomNat b k) * gaussMom k * gaussMom (a + b - k)
  polyScale coef (polyShift (b - k) (oneMinusRho2Pow j))

def bivMonomAux (a b : Nat) : Nat → List Int
  | 0 => bivMonomTerm a b 0
  | j + 1 => polyAdd (bivMonomTerm a b (j + 1)) (bivMonomAux a b j)

def bivMonomSum (a b : Nat) : List Int :=
  bivMonomAux a b (b / 2)

/-- Exact polynomial in rho for E[P(X) Q(Y)] for standard normal (X, Y) with Corr(X,Y)=rho. -/
def bivExpectB (a : Nat) (ca : Int) (b : Nat) : List Int → List Int
  | [] => []
  | cb :: qrest =>
    polyAdd (polyScale (ca * cb) (bivMonomSum a b)) (bivExpectB a ca (b + 1) qrest)

def bivExpectA (a : Nat) (p q : List Int) : List Int :=
  match p with
  | [] => []
  | ca :: prest => polyAdd (bivExpectB a ca 0 q) (bivExpectA (a + 1) prest q)

def bivExpect (p q : List Int) : List Int :=
  polyTrimAux (bivExpectA 0 p q)

def polyOne : List Int := [1]
def polyX   : List Int := [0, 1]
def polyH2  : List Int := [-1, 0, 1]
def polyH4  : List Int := [3, 0, -6, 0, 1]
def polyH6  : List Int := [-15, 0, 45, 0, -15, 0, 1]

theorem hermite2_mean_var :
    evalUnivProd polyH2 polyOne = 0 ∧ evalUnivProd polyH2 polyH2 = 2 := by
  decide

theorem hermite4_mean_var :
    evalUnivProd polyH4 polyOne = 0 ∧ evalUnivProd polyH4 polyH4 = 24 := by
  decide

theorem hermite6_mean_var :
    evalUnivProd polyH6 polyOne = 0 ∧ evalUnivProd polyH6 polyH6 = 720 := by
  decide

theorem hermite_pairwise_orthogonal :
    evalUnivProd polyH2 polyH4 = 0 ∧
    evalUnivProd polyH2 polyH6 = 0 ∧
    evalUnivProd polyH4 polyH6 = 0 := by
  decide

theorem even_odd_orthogonal :
    evalUnivProd polyH2 polyX = 0 ∧
    evalUnivProd polyH4 polyX = 0 ∧
    evalUnivProd polyH6 polyX = 0 := by
  decide

theorem biv_corr_H2 : bivExpect polyH2 polyH2 = [0, 0, 2] := by
  decide

theorem biv_corr_H4 : bivExpect polyH4 polyH4 = [0, 0, 0, 0, 24] := by
  decide

theorem biv_corr_H6 : bivExpect polyH6 polyH6 = [0, 0, 0, 0, 0, 0, 720] := by
  decide

theorem biv_cross_H2_H4_zero : bivExpect polyH2 polyH4 = [] := by
  decide

theorem biv_cross_H2_H6_zero : bivExpect polyH2 polyH6 = [] := by
  decide

theorem biv_cross_H4_H6_zero : bivExpect polyH4 polyH6 = [] := by
  decide

/-- Non-orthogonal basis {B0, B1} algebraic witness: B1 - B0 = (X^4 - 4X^2 + 1) - (X^4 - 6X^2 + 3) = 2*H2. -/
theorem nonorth_basis_poly_diff_is_two_H2 :
    let B0 : List Int := [3, 0, -6, 0, 1]
    let B1 : List Int := [1, 0, -4, 0, 1]
    polyTrimAux (polyAdd B1 (polyScale (-1) B0)) = polyScale 2 polyH2 := by
  decide


-- =========================================================================
-- SECTION 3: Ordered Commutative Ring Layer (covering R and Q), Log Rate Halving,
--            Arbitrary-Degree RP Spectral Dominance, & GEVP Rayleigh Bound
-- =========================================================================

structure CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  neg : R → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_zero : ∀ a : R, mul a zero = zero
  add_mul : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  sub_def : ∀ a b : R, sub a b = add a (neg b)
  neg_mul : ∀ a b : R, mul (neg a) b = neg (mul a b)
  mul_neg : ∀ a b : R, mul a (neg b) = neg (mul a b)
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  neg_neg : ∀ a : R, neg (neg a) = a

def rTwo {R : Type} (cr : CommRing R) : R := cr.add cr.one cr.one
def rThree {R : Type} (cr : CommRing R) : R := cr.add (rTwo cr) cr.one
def rFour {R : Type} (cr : CommRing R) : R := cr.add (rThree cr) cr.one
def rSix {R : Type} (cr : CommRing R) : R := cr.add (rFour cr) (rTwo cr)
def rSq {R : Type} (cr : CommRing R) (x : R) : R := cr.mul x x

def rPow {R : Type} (cr : CommRing R) (x : R) : Nat → R
  | 0 => cr.one
  | n + 1 => cr.mul (rPow cr x n) x

structure OrderedCommRing (K : Type) where
  cr : CommRing K
  le : K → K → Prop
  lt : K → K → Prop
  le_refl : ∀ a : K, le a a
  le_trans : ∀ {a b c : K}, le a b → le b c → le a c
  le_of_lt : ∀ {a b : K}, lt a b → le a b
  lt_of_lt_of_le : ∀ {a b c : K}, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ {a b c : K}, le a b → lt b c → lt a c
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_or_ge : ∀ a b : K, lt a b ∨ le b a
  add_le_add_left : ∀ {a b : K} (c : K), le a b → le (cr.add c a) (cr.add c b)
  add_lt_add_left : ∀ {a b : K} (c : K), lt a b → lt (cr.add c a) (cr.add c b)
  mul_nonneg : ∀ {a b : K}, le cr.zero a → le cr.zero b → le cr.zero (cr.mul a b)
  mul_pos : ∀ {a b : K}, lt cr.zero a → lt cr.zero b → lt cr.zero (cr.mul a b)
  zero_lt_one : lt cr.zero cr.one

namespace OCR

theorem add_zero {K : Type} (cr : CommRing K) (a : K) : cr.add a cr.zero = a := by
  rw [cr.add_comm, cr.zero_add]

theorem zero_mul {K : Type} (cr : CommRing K) (a : K) : cr.mul cr.zero a = cr.zero := by
  rw [cr.mul_comm, cr.mul_zero]

theorem neg_add_cancel {K : Type} (cr : CommRing K) (a : K) :
    cr.add (cr.neg a) a = cr.zero := by
  rw [cr.add_comm, cr.add_neg_cancel]

theorem add_sub_cancel {K : Type} (cr : CommRing K) (a b : K) :
    cr.add (cr.sub a b) b = a := by
  rw [cr.sub_def, cr.add_assoc, neg_add_cancel cr b, add_zero cr a]

theorem ring_four_assoc {R : Type} (cr : CommRing R) (w x y z : R) :
    cr.add (cr.add w x) (cr.add y z) = cr.add (cr.add w y) (cr.add x z) := by
  rw [cr.add_assoc w x (cr.add y z), ← cr.add_assoc x y z, cr.add_comm x y,
      cr.add_assoc y x z, ← cr.add_assoc w y (cr.add x z)]

theorem ring_mul_four_pair {K : Type} (cr : CommRing K) (a b c d : K) :
    cr.mul (cr.mul a b) (cr.mul c d) = cr.mul (cr.mul a c) (cr.mul b d) := by
  rw [cr.mul_assoc a b (cr.mul c d), ← cr.mul_assoc b c d, cr.mul_comm b c,
      cr.mul_assoc c b d, ← cr.mul_assoc a c (cr.mul b d)]

theorem neg_mul_neg {K : Type} (cr : CommRing K) (a b : K) :
    cr.mul (cr.neg a) (cr.neg b) = cr.mul a b := by
  rw [cr.neg_mul, cr.mul_neg, cr.neg_neg]

theorem add_le_add_right {K : Type} (O : OrderedCommRing K) {a b : K} (c : K)
    (h : O.le a b) : O.le (O.cr.add a c) (O.cr.add b c) := by
  rw [O.cr.add_comm a c, O.cr.add_comm b c]
  exact O.add_le_add_left c h

theorem add_lt_add_right {K : Type} (O : OrderedCommRing K) {a b : K} (c : K)
    (h : O.lt a b) : O.lt (O.cr.add a c) (O.cr.add b c) := by
  rw [O.cr.add_comm a c, O.cr.add_comm b c]
  exact O.add_lt_add_left c h

theorem add_le_add {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.le a b) (h2 : O.le c d) : O.le (O.cr.add a c) (O.cr.add b d) :=
  O.le_trans (add_le_add_right O c h1) (O.add_le_add_left b h2)

theorem add_lt_add_of_le_of_lt {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.le a b) (h2 : O.lt c d) : O.lt (O.cr.add a c) (O.cr.add b d) :=
  O.lt_of_le_of_lt (add_le_add_right O c h1) (O.add_lt_add_left b h2)

theorem add_lt_add_of_lt_of_le {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.lt a b) (h2 : O.le c d) : O.lt (O.cr.add a c) (O.cr.add b d) :=
  O.lt_of_lt_of_le (add_lt_add_right O c h1) (O.add_le_add_left b h2)

theorem add_lt_add {K : Type} (O : OrderedCommRing K) {a b c d : K}
    (h1 : O.lt a b) (h2 : O.lt c d) : O.lt (O.cr.add a c) (O.cr.add b d) :=
  add_lt_add_of_lt_of_le O h1 (O.le_of_lt h2)

theorem sub_nonneg_of_le {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.le a b) : O.le O.cr.zero (O.cr.sub b a) := by
  have h1 := add_le_add_right O (O.cr.neg a) h
  rw [O.cr.add_neg_cancel a, ← O.cr.sub_def] at h1
  exact h1

theorem sub_pos_of_lt {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.lt a b) : O.lt O.cr.zero (O.cr.sub b a) := by
  have h1 := add_lt_add_right O (O.cr.neg a) h
  rw [O.cr.add_neg_cancel a, ← O.cr.sub_def] at h1
  exact h1

theorem le_of_sub_nonneg {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.le O.cr.zero (O.cr.sub b a)) : O.le a b := by
  have h1 := add_le_add_right O a h
  rw [O.cr.zero_add, add_sub_cancel O.cr] at h1
  exact h1

theorem lt_of_sub_pos {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.lt O.cr.zero (O.cr.sub b a)) : O.lt a b := by
  have h1 := add_lt_add_right O a h
  rw [O.cr.zero_add, add_sub_cancel O.cr] at h1
  exact h1

theorem neg_nonneg_of_nonpos {K : Type} (O : OrderedCommRing K) {a : K}
    (h : O.le a O.cr.zero) : O.le O.cr.zero (O.cr.neg a) := by
  have h1 := sub_nonneg_of_le O h
  rw [O.cr.sub_def, O.cr.zero_add] at h1
  exact h1

theorem sq_nonneg {K : Type} (O : OrderedCommRing K) (a : K) :
    O.le O.cr.zero (rSq O.cr a) := by
  cases O.lt_or_ge O.cr.zero a with
  | inl hp => exact O.le_of_lt (O.mul_pos hp hp)
  | inr hn =>
    have hneg : O.le O.cr.zero (O.cr.neg a) := neg_nonneg_of_nonpos O hn
    have hmul : O.le O.cr.zero (O.cr.mul (O.cr.neg a) (O.cr.neg a)) := O.mul_nonneg hneg hneg
    rw [neg_mul_neg O.cr] at hmul
    exact hmul

theorem mul_le_mul_of_nonneg_left {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.le a b) (hc : O.le O.cr.zero c) : O.le (O.cr.mul c a) (O.cr.mul c b) := by
  apply le_of_sub_nonneg O
  have hsub : O.le O.cr.zero (O.cr.sub b a) := sub_nonneg_of_le O h
  have hmul : O.le O.cr.zero (O.cr.mul c (O.cr.sub b a)) := O.mul_nonneg hc hsub
  rwa [O.cr.sub_def, O.cr.mul_add, O.cr.mul_neg, ← O.cr.sub_def] at hmul

theorem mul_le_mul_of_nonneg_right {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.le a b) (hc : O.le O.cr.zero c) : O.le (O.cr.mul a c) (O.cr.mul b c) := by
  rw [O.cr.mul_comm a c, O.cr.mul_comm b c]
  exact mul_le_mul_of_nonneg_left O h hc

theorem mul_lt_mul_of_pos_left {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.lt a b) (hc : O.lt O.cr.zero c) : O.lt (O.cr.mul c a) (O.cr.mul c b) := by
  apply lt_of_sub_pos O
  have hsub : O.lt O.cr.zero (O.cr.sub b a) := sub_pos_of_lt O h
  have hmul : O.lt O.cr.zero (O.cr.mul c (O.cr.sub b a)) := O.mul_pos hc hsub
  rwa [O.cr.sub_def, O.cr.mul_add, O.cr.mul_neg, ← O.cr.sub_def] at hmul

theorem mul_lt_mul_of_pos_right {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.lt a b) (hc : O.lt O.cr.zero c) : O.lt (O.cr.mul a c) (O.cr.mul b c) := by
  rw [O.cr.mul_comm a c, O.cr.mul_comm b c]
  exact mul_lt_mul_of_pos_left O h hc

theorem pow_pos {K : Type} (O : OrderedCommRing K) {x : K} (hx : O.lt O.cr.zero x) :
    ∀ n : Nat, O.lt O.cr.zero (rPow O.cr x n)
  | 0 => O.zero_lt_one
  | n + 1 => O.mul_pos (pow_pos O hx n) hx

theorem pow_nonneg {K : Type} (O : OrderedCommRing K) {x : K} (hx : O.le O.cr.zero x) :
    ∀ n : Nat, O.le O.cr.zero (rPow O.cr x n)
  | 0 => O.le_of_lt O.zero_lt_one
  | n + 1 => O.mul_nonneg (pow_nonneg O hx n) hx

theorem lt_trans {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h1 : O.lt a b) (h2 : O.lt b c) : O.lt a c :=
  O.lt_of_lt_of_le h1 (O.le_of_lt h2)

theorem pow_lt_pow_of_lt {K : Type} (O : OrderedCommRing K) {a b : K}
    (ha : O.lt O.cr.zero a) (hab : O.lt a b) :
    ∀ n : Nat, O.lt (rPow O.cr a (n + 1)) (rPow O.cr b (n + 1))
  | 0 => by
    dsimp only [rPow]
    rw [O.cr.one_mul, O.cr.one_mul]
    exact hab
  | n + 1 => by
    have ih := pow_lt_pow_of_lt O ha hab n
    have hb : O.lt O.cr.zero b := lt_trans O ha hab
    have h1 : O.lt (O.cr.mul (rPow O.cr a (n + 1)) a) (O.cr.mul (rPow O.cr b (n + 1)) a) :=
      mul_lt_mul_of_pos_right O ih ha
    have h2 : O.lt (O.cr.mul (rPow O.cr b (n + 1)) a) (O.cr.mul (rPow O.cr b (n + 1)) b) :=
      mul_lt_mul_of_pos_left O hab (pow_pos O hb (n + 1))
    exact lt_trans O h1 h2

theorem pow_le_pow_of_lt {K : Type} (O : OrderedCommRing K) {a b : K}
    (ha : O.lt O.cr.zero a) (hab : O.lt a b) :
    ∀ n : Nat, O.le (rPow O.cr a n) (rPow O.cr b n)
  | 0 => O.le_refl O.cr.one
  | n + 1 => O.le_of_lt (pow_lt_pow_of_lt O ha hab n)

theorem pow_add {K : Type} (cr : CommRing K) (x : K) (m : Nat) :
    ∀ n : Nat, rPow cr x (m + n) = cr.mul (rPow cr x m) (rPow cr x n)
  | 0 => by
    change rPow cr x m = cr.mul (rPow cr x m) cr.one
    rw [cr.mul_one]
  | n + 1 => by
    have h : m + (n + 1) = (m + n) + 1 := rfl
    rw [h]
    dsimp only [rPow]
    rw [pow_add cr x m n, cr.mul_assoc]

end OCR

/-- Non-orthogonal basis recovery over ANY CommRing `K`:
    (x^4 - 4x^2 + 1) - (x^4 - 6x^2 + 3) = 2 * (x^2 - 1). -/
theorem nonorth_basis_recovers_H2 {K : Type} (cr : CommRing K) (x : K) :
    let x2 := rSq cr x
    let x4 := rSq cr x2
    let b0 := cr.add (cr.sub x4 (cr.mul (rSix cr) x2)) (rThree cr)
    let b1 := cr.add (cr.sub x4 (cr.mul (rFour cr) x2)) cr.one
    cr.sub b1 b0 = cr.mul (rTwo cr) (cr.sub x2 cr.one) := by
  dsimp only
  let x2 := rSq cr x
  let x4 := rSq cr x2
  have h2x2 : cr.mul (rTwo cr) x2 = cr.add x2 x2 := by rw [rTwo, cr.add_mul, cr.one_mul]
  have h4x2 : cr.mul (rFour cr) x2 = cr.add (cr.add x2 x2) (cr.add x2 x2) := by
    rw [rFour, rThree, rTwo, cr.add_mul, cr.add_mul, cr.add_mul, cr.one_mul, cr.add_assoc (cr.add x2 x2) x2 x2]
  have h6x2 : cr.mul (rSix cr) x2 = cr.add (cr.mul (rFour cr) x2) (cr.add x2 x2) := by
    rw [rSix, cr.add_mul, h2x2]
  have neg_add : ∀ a b : K, cr.neg (cr.add a b) = cr.add (cr.neg a) (cr.neg b) := by
    intro a b
    have h0 : cr.add (cr.add a b) (cr.add (cr.neg a) (cr.neg b)) = cr.zero := by
      rw [OCR.ring_four_assoc cr a b (cr.neg a) (cr.neg b),
          cr.add_neg_cancel a, cr.add_neg_cancel b, cr.zero_add]
    have h1 := congrArg (cr.add (cr.neg (cr.add a b))) h0
    rw [← cr.add_assoc, OCR.neg_add_cancel cr, cr.zero_add, OCR.add_zero cr] at h1
    exact h1.symm
  have h3m1 : cr.add cr.one (cr.neg (rThree cr)) = cr.neg (rTwo cr) := by
    rw [rThree, neg_add, ← cr.add_assoc, cr.add_comm cr.one (cr.neg (rTwo cr)),
        rTwo, neg_add, cr.add_assoc (cr.neg cr.one), OCR.neg_add_cancel cr,
        OCR.add_zero cr, cr.add_comm (cr.neg cr.one), ← neg_add, ← rTwo]
  have hx4 : cr.add x4 (cr.neg x4) = cr.zero := cr.add_neg_cancel x4
  have hrhs : cr.mul (rTwo cr) (cr.sub x2 cr.one) = cr.add (cr.add x2 x2) (cr.neg (rTwo cr)) := by
    rw [cr.sub_def, cr.mul_add, cr.mul_neg, h2x2, cr.mul_one]
  rw [hrhs, ← h3m1]
  conv => lhs; simp only [cr.sub_def, neg_add, cr.neg_neg]; rw [h6x2, h4x2]
  let F := cr.add (cr.add x2 x2) (cr.add x2 x2)
  let T := cr.add x2 x2
  change cr.add (cr.add (cr.add x4 (cr.neg F)) cr.one)
                (cr.add (cr.add (cr.neg x4) (cr.add F T)) (cr.neg (rThree cr))) =
         cr.add T (cr.add cr.one (cr.neg (rThree cr)))
  rw [OCR.ring_four_assoc cr (cr.add x4 (cr.neg F)) cr.one (cr.add (cr.neg x4) (cr.add F T)) (cr.neg (rThree cr)),
      OCR.ring_four_assoc cr x4 (cr.neg F) (cr.neg x4) (cr.add F T),
      hx4, cr.zero_add, ← cr.add_assoc (cr.neg F) F T,
      OCR.neg_add_cancel cr F, cr.zero_add]

/-- Abstract logarithmic homomorphism on positive elements of an OrderedCommRing. -/
structure LogHom {K : Type} (O : OrderedCommRing K) where
  negLog : K → K
  negLog_mul : ∀ {a b : K}, O.lt O.cr.zero a → O.lt O.cr.zero b →
    negLog (O.cr.mul a b) = O.cr.add (negLog a) (negLog b)
  negLog_ratio : ∀ {a b : K}, O.lt O.cr.zero a → O.lt O.cr.zero b → K
  negLog_ratio_def : ∀ {a b : K} (ha : O.lt O.cr.zero a) (hb : O.lt O.cr.zero b),
    negLog_ratio ha hb = O.cr.sub (negLog b) (negLog a)

theorem rate_halving_log_identity {K : Type} {O : OrderedCommRing K} (L : LogHom O)
    {r0 r1 : K} (hr0 : O.lt O.cr.zero r0) (hr1 : O.lt O.cr.zero r1) :
    let cr := O.cr
    let c2_0 := rSq cr r0
    let c2_1 := rSq cr r1
    let c4_0 := rSq cr c2_0
    let c4_1 := rSq cr c2_1
    have hc2_0 : O.lt cr.zero c2_0 := O.mul_pos hr0 hr0
    have hc2_1 : O.lt cr.zero c2_1 := O.mul_pos hr1 hr1
    have hc4_0 : O.lt cr.zero c4_0 := O.mul_pos hc2_0 hc2_0
    have hc4_1 : O.lt cr.zero c4_1 := O.mul_pos hc2_1 hc2_1
    L.negLog_ratio hc4_0 hc4_1 = cr.mul (rTwo cr) (L.negLog_ratio hc2_0 hc2_1) := by
  intro cr c2_0 c2_1 c4_0 c4_1 hc2_0 hc2_1 hc4_0 hc4_1
  rw [L.negLog_ratio_def hc4_0 hc4_1, L.negLog_ratio_def hc2_0 hc2_1]
  have hlog0 : L.negLog c4_0 = cr.add (L.negLog c2_0) (L.negLog c2_0) :=
    L.negLog_mul hc2_0 hc2_0
  have hlog1 : L.negLog c4_1 = cr.add (L.negLog c2_1) (L.negLog c2_1) :=
    L.negLog_mul hc2_1 hc2_1
  rw [hlog0, hlog1]
  have neg_add : ∀ a b : K, cr.neg (cr.add a b) = cr.add (cr.neg a) (cr.neg b) := by
    intro a b
    have h0 : cr.add (cr.add a b) (cr.add (cr.neg a) (cr.neg b)) = cr.zero := by
      rw [OCR.ring_four_assoc cr a b (cr.neg a) (cr.neg b),
          cr.add_neg_cancel a, cr.add_neg_cancel b, cr.zero_add]
    have h1 := congrArg (cr.add (cr.neg (cr.add a b))) h0
    rw [← cr.add_assoc, OCR.neg_add_cancel cr, cr.zero_add, OCR.add_zero cr] at h1
    exact h1.symm
  rw [cr.sub_def, cr.sub_def, neg_add,
      OCR.ring_four_assoc cr (L.negLog c2_1) (L.negLog c2_1) (cr.neg (L.negLog c2_0)) (cr.neg (L.negLog c2_0)),
      rTwo, cr.add_mul, cr.one_mul]

/-- Reflection-positive even correlator expansion: sum_{(w, k) in ws} w * r^(2 + 2*k). -/
def rpEval {K : Type} (cr : CommRing K) (r : K) : List (K × Nat) → K
  | [] => cr.zero
  | (w, k) :: rest => cr.add (cr.mul w (rPow cr r (2 + 2 * k))) (rpEval cr r rest)

def AllNonneg {K : Type} (O : OrderedCommRing K) : List (K × Nat) → Prop
  | [] => True
  | (w, _) :: rest => O.le O.cr.zero w ∧ AllNonneg O rest

def HasHigherPos {K : Type} (O : OrderedCommRing K) : List (K × Nat) → Prop
  | [] => False
  | (w, k) :: rest => (O.lt O.cr.zero w ∧ 1 ≤ k) ∨ HasHigherPos O rest

theorem rp_single_term_le {K : Type} (O : OrderedCommRing K)
    {r0 r1 w : K} (hr1 : O.lt O.cr.zero r1) (hr10 : O.lt r1 r0)
    (hw : O.le O.cr.zero w) (k : Nat) :
    O.le (O.cr.mul (rPow O.cr r0 2) (O.cr.mul w (rPow O.cr r1 (2 + 2 * k))))
         (O.cr.mul (rPow O.cr r1 2) (O.cr.mul w (rPow O.cr r0 (2 + 2 * k)))) := by
  have hr0 : O.lt O.cr.zero r0 := OCR.lt_trans O hr1 hr10
  have h12 : O.le (rPow O.cr r1 (2 * k)) (rPow O.cr r0 (2 * k)) :=
    OCR.pow_le_pow_of_lt O hr1 hr10 (2 * k)
  have hp2 : O.lt O.cr.zero (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) :=
    O.mul_pos (OCR.pow_pos O hr0 2) (OCR.pow_pos O hr1 2)
  have hcore : O.le (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r1 (2 * k)))
                    (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r0 (2 * k))) :=
    OCR.mul_le_mul_of_nonneg_left O h12 (O.le_of_lt hp2)
  have hw_le := OCR.mul_le_mul_of_nonneg_left O hcore hw
  have hl : O.cr.mul (rPow O.cr r0 2) (O.cr.mul w (rPow O.cr r1 (2 + 2 * k))) =
      O.cr.mul w (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r1 (2 * k))) := by
    rw [OCR.pow_add O.cr r1 2 (2 * k),
        ← O.cr.mul_assoc (rPow O.cr r0 2) w, O.cr.mul_comm (rPow O.cr r0 2) w,
        O.cr.mul_assoc w (rPow O.cr r0 2),
        ← O.cr.mul_assoc (rPow O.cr r0 2) (rPow O.cr r1 2) (rPow O.cr r1 (2 * k))]
  have hr : O.cr.mul (rPow O.cr r1 2) (O.cr.mul w (rPow O.cr r0 (2 + 2 * k))) =
      O.cr.mul w (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r0 (2 * k))) := by
    rw [OCR.pow_add O.cr r0 2 (2 * k),
        ← O.cr.mul_assoc (rPow O.cr r1 2) w, O.cr.mul_comm (rPow O.cr r1 2) w,
        O.cr.mul_assoc w (rPow O.cr r1 2),
        ← O.cr.mul_assoc (rPow O.cr r1 2) (rPow O.cr r0 2) (rPow O.cr r0 (2 * k)),
        O.cr.mul_comm (rPow O.cr r1 2) (rPow O.cr r0 2)]
  rw [hl, hr]
  exact hw_le

theorem rp_single_term_lt {K : Type} (O : OrderedCommRing K)
    {r0 r1 w : K} (hr1 : O.lt O.cr.zero r1) (hr10 : O.lt r1 r0)
    (hw : O.lt O.cr.zero w) {k : Nat} (hk : 1 ≤ k) :
    O.lt (O.cr.mul (rPow O.cr r0 2) (O.cr.mul w (rPow O.cr r1 (2 + 2 * k))))
         (O.cr.mul (rPow O.cr r1 2) (O.cr.mul w (rPow O.cr r0 (2 + 2 * k)))) := by
  have hr0 : O.lt O.cr.zero r0 := OCR.lt_trans O hr1 hr10
  obtain ⟨m, hm⟩ : ∃ m : Nat, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  have h12 : O.lt (rPow O.cr r1 (2 * k)) (rPow O.cr r0 (2 * k)) := by
    rw [hm]
    exact OCR.pow_lt_pow_of_lt O hr1 hr10 m
  have hp2 : O.lt O.cr.zero (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) :=
    O.mul_pos (OCR.pow_pos O hr0 2) (OCR.pow_pos O hr1 2)
  have hcore : O.lt (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r1 (2 * k)))
                    (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r0 (2 * k))) :=
    OCR.mul_lt_mul_of_pos_left O h12 hp2
  have hw_lt := OCR.mul_lt_mul_of_pos_left O hcore hw
  have hl : O.cr.mul (rPow O.cr r0 2) (O.cr.mul w (rPow O.cr r1 (2 + 2 * k))) =
      O.cr.mul w (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r1 (2 * k))) := by
    rw [OCR.pow_add O.cr r1 2 (2 * k),
        ← O.cr.mul_assoc (rPow O.cr r0 2) w, O.cr.mul_comm (rPow O.cr r0 2) w,
        O.cr.mul_assoc w (rPow O.cr r0 2),
        ← O.cr.mul_assoc (rPow O.cr r0 2) (rPow O.cr r1 2) (rPow O.cr r1 (2 * k))]
  have hr : O.cr.mul (rPow O.cr r1 2) (O.cr.mul w (rPow O.cr r0 (2 + 2 * k))) =
      O.cr.mul w (O.cr.mul (O.cr.mul (rPow O.cr r0 2) (rPow O.cr r1 2)) (rPow O.cr r0 (2 * k))) := by
    rw [OCR.pow_add O.cr r0 2 (2 * k),
        ← O.cr.mul_assoc (rPow O.cr r1 2) w, O.cr.mul_comm (rPow O.cr r1 2) w,
        O.cr.mul_assoc w (rPow O.cr r1 2),
        ← O.cr.mul_assoc (rPow O.cr r1 2) (rPow O.cr r0 2) (rPow O.cr r0 (2 * k)),
        O.cr.mul_comm (rPow O.cr r1 2) (rPow O.cr r0 2)]
  rw [hl, hr]
  exact hw_lt

/-- Arbitrary-degree reflection-positive even spectral dominance over ANY OrderedCommRing `K`:
    for 0 < r1 < r0 and non-negative weights w_k >= 0,
      r0^2 * C(r1) <= r1^2 * C(r0),
    and strictly (<) whenever any higher mode k >= 1 has positive weight. -/
theorem rp_even_spectral_dominance_le {K : Type} (O : OrderedCommRing K)
    {r0 r1 : K} (hr1 : O.lt O.cr.zero r1) (hr10 : O.lt r1 r0) :
    ∀ (ws : List (K × Nat)), AllNonneg O ws →
      O.le (O.cr.mul (rPow O.cr r0 2) (rpEval O.cr r1 ws))
           (O.cr.mul (rPow O.cr r1 2) (rpEval O.cr r0 ws))
  | [], _ => by
    dsimp only [rpEval]
    rw [O.cr.mul_zero, O.cr.mul_zero]
    exact O.le_refl O.cr.zero
  | (w, k) :: rest, ⟨hw, hrest⟩ => by
    dsimp only [rpEval]
    rw [O.cr.mul_add, O.cr.mul_add]
    exact OCR.add_le_add O
      (rp_single_term_le O hr1 hr10 hw k)
      (rp_even_spectral_dominance_le O hr1 hr10 rest hrest)

theorem rp_even_spectral_dominance_strict {K : Type} (O : OrderedCommRing K)
    {r0 r1 : K} (hr1 : O.lt O.cr.zero r1) (hr10 : O.lt r1 r0) :
    ∀ (ws : List (K × Nat)), AllNonneg O ws → HasHigherPos O ws →
      O.lt (O.cr.mul (rPow O.cr r0 2) (rpEval O.cr r1 ws))
           (O.cr.mul (rPow O.cr r1 2) (rpEval O.cr r0 ws))
  | [], _, hhi => False.elim hhi
  | (w, k) :: rest, ⟨hw, hrest⟩, hhi => by
    dsimp only [rpEval]
    rw [O.cr.mul_add, O.cr.mul_add]
    cases hhi with
    | inl hhead =>
      exact OCR.add_lt_add_of_lt_of_le O
        (rp_single_term_lt O hr1 hr10 hhead.1 hhead.2)
        (rp_even_spectral_dominance_le O hr1 hr10 rest hrest)
    | inr htail =>
      exact OCR.add_lt_add_of_le_of_lt O
        (rp_single_term_le O hr1 hr10 hw k)
        (rp_even_spectral_dominance_strict O hr1 hr10 rest hrest htail)

/-- GEVP Variational Rayleigh Bound over ANY OrderedCommRing `K` (covering R and Q):
    for d1, d2, d3 > 0 and 0 < r < 1,
      d1*v1^2*r^2 + d2*v2^2*r^4 + d3*v3^2*r^6 <= r^2 * (d1*v1^2 + d2*v2^2 + d3*v3^2),
    with strict `<` whenever v2^2 > 0 or v3^2 > 0. -/
theorem gevp_variational_rayleigh_bound {K : Type} (O : OrderedCommRing K)
    (d1 d2 d3 r v1 v2 v3 : K)
    (_hd1 : O.lt O.cr.zero d1) (hd2 : O.lt O.cr.zero d2) (hd3 : O.lt O.cr.zero d3)
    (hr0 : O.lt O.cr.zero r) (hr1 : O.lt r O.cr.one) :
    let r2 := rSq O.cr r
    let r4 := rSq O.cr r2
    let r6 := O.cr.mul r4 r2
    let t1 := O.cr.mul (O.cr.mul d1 (rSq O.cr v1)) r2
    let t2 := O.cr.mul (O.cr.mul d2 (rSq O.cr v2)) r4
    let t3 := O.cr.mul (O.cr.mul d3 (rSq O.cr v3)) r6
    let den := O.cr.add (O.cr.add (O.cr.mul d1 (rSq O.cr v1)) (O.cr.mul d2 (rSq O.cr v2)))
                        (O.cr.mul d3 (rSq O.cr v3))
    O.le (O.cr.add (O.cr.add t1 t2) t3) (O.cr.mul r2 den) ∧
    ((O.lt O.cr.zero (rSq O.cr v2) ∨ O.lt O.cr.zero (rSq O.cr v3)) →
      O.lt (O.cr.add (O.cr.add t1 t2) t3) (O.cr.mul r2 den)) := by
  dsimp only
  let r2 := rSq O.cr r
  let r4 := rSq O.cr r2
  let r6 := O.cr.mul r4 r2
  let a1 := O.cr.mul d1 (rSq O.cr v1)
  let a2 := O.cr.mul d2 (rSq O.cr v2)
  let a3 := O.cr.mul d3 (rSq O.cr v3)
  have hr2_pos : O.lt O.cr.zero r2 := O.mul_pos hr0 hr0
  have hr2_lt1 : O.lt r2 O.cr.one := by
    have h1 : O.lt (O.cr.mul r r) (O.cr.mul r O.cr.one) := OCR.mul_lt_mul_of_pos_left O hr1 hr0
    rw [O.cr.mul_one] at h1
    exact OCR.lt_trans O h1 hr1
  have hr4_lt_r2 : O.lt r4 r2 := by
    have h1 : O.lt (O.cr.mul r2 r2) (O.cr.mul r2 O.cr.one) := OCR.mul_lt_mul_of_pos_left O hr2_lt1 hr2_pos
    rw [O.cr.mul_one] at h1
    exact h1
  have hr4_pos : O.lt O.cr.zero r4 := O.mul_pos hr2_pos hr2_pos
  have hr6_lt_r2 : O.lt r6 r2 := by
    have h1 : O.lt (O.cr.mul r4 r2) (O.cr.mul r2 r2) := OCR.mul_lt_mul_of_pos_right O hr4_lt_r2 hr2_pos
    exact OCR.lt_trans O h1 hr4_lt_r2
  have ha2_nn : O.le O.cr.zero a2 := O.mul_nonneg (O.le_of_lt hd2) (OCR.sq_nonneg O v2)
  have ha3_nn : O.le O.cr.zero a3 := O.mul_nonneg (O.le_of_lt hd3) (OCR.sq_nonneg O v3)
  have h1_le : O.le (O.cr.mul a1 r2) (O.cr.mul r2 a1) := by rw [O.cr.mul_comm]; exact O.le_refl _
  have h2_le : O.le (O.cr.mul a2 r4) (O.cr.mul r2 a2) := by
    rw [O.cr.mul_comm r2 a2]
    exact OCR.mul_le_mul_of_nonneg_left O (O.le_of_lt hr4_lt_r2) ha2_nn
  have h3_le : O.le (O.cr.mul a3 r6) (O.cr.mul r2 a3) := by
    rw [O.cr.mul_comm r2 a3]
    exact OCR.mul_le_mul_of_nonneg_left O (O.le_of_lt hr6_lt_r2) ha3_nn
  have hrhs : O.cr.mul r2 (O.cr.add (O.cr.add a1 a2) a3) =
      O.cr.add (O.cr.add (O.cr.mul r2 a1) (O.cr.mul r2 a2)) (O.cr.mul r2 a3) := by
    rw [O.cr.mul_add, O.cr.mul_add]
  refine ⟨?_, ?_⟩
  · rw [hrhs]
    exact OCR.add_le_add O (OCR.add_le_add O h1_le h2_le) h3_le
  · intro hv
    rw [hrhs]
    cases hv with
    | inl hv2 =>
      have ha2_pos : O.lt O.cr.zero a2 := O.mul_pos hd2 hv2
      have h2_lt : O.lt (O.cr.mul a2 r4) (O.cr.mul r2 a2) := by
        rw [O.cr.mul_comm r2 a2]
        exact OCR.mul_lt_mul_of_pos_left O hr4_lt_r2 ha2_pos
      exact OCR.add_lt_add_of_lt_of_le O (OCR.add_lt_add_of_le_of_lt O h1_le h2_lt) h3_le
    | inr hv3 =>
      have ha3_pos : O.lt O.cr.zero a3 := O.mul_pos hd3 hv3
      have h3_lt : O.lt (O.cr.mul a3 r6) (O.cr.mul r2 a3) := by
        rw [O.cr.mul_comm r2 a3]
        exact OCR.mul_lt_mul_of_pos_left O hr6_lt_r2 ha3_pos
      exact OCR.add_lt_add_of_le_of_lt O (OCR.add_le_add O h1_le h2_le) h3_lt


-- =========================================================================
-- SECTION 4: Five Broken-Model Negative Controls (neg_ctrl_*)
-- =========================================================================

/-- Negative Control 1: Without reflection positivity (w1 = 1, w2 = -2 at r0=1/2, r1=1/4),
    C(t) remains strictly positive at t=0,1 yet C(1)/C(0) > r1^2/r0^2, breaking the spectral floor! -/
theorem neg_ctrl_nonpositive_weight_beats_spectral_floor :
    let r0_num : Int := 1
    let r0_den : Int := 2
    let r1_num : Int := 1
    let r1_den : Int := 4
    -- Exact C(r) = r^2 - 2*r^4: C(1/2) = 1/4 - 2/16 = 1/8 > 0; C(1/4) = 1/16 - 2/256 = 7/128 > 0
    -- Yet C(1/4)/C(1/2) = 7/16 > 1/4 = (1/4)^2/(1/2)^2 !
    let c0_num : Int := 1
    let c0_den : Int := 8
    let c1_num : Int := 7
    let c1_den : Int := 128
    0 < c0_num ∧ 0 < c1_num ∧
    c0_num * (r1_num * r1_num) * (r0_den * r0_den) * c1_den <
    c1_num * (r0_num * r0_num) * (r1_den * r1_den) * c0_den := by
  decide

/-- Negative Control 2: Inside an H2-free subspace (w1 = 0, w2 > 0, w3 >= 0),
    no probe can beat rate 4: r0^4 * C(r1) <= r1^4 * C(r0) for all 0 < r1 < r0. -/
theorem neg_ctrl_h2_free_subspace_cannot_beat_4 {K : Type} (O : OrderedCommRing K)
    {r0 r1 w2 w3 : K} (hr1 : O.lt O.cr.zero r1) (hr10 : O.lt r1 r0)
    (hw2 : O.lt O.cr.zero w2) (hw3 : O.le O.cr.zero w3) :
    let c0 := O.cr.add (O.cr.mul w2 (rPow O.cr r0 4)) (O.cr.mul w3 (rPow O.cr r0 6))
    let c1 := O.cr.add (O.cr.mul w2 (rPow O.cr r1 4)) (O.cr.mul w3 (rPow O.cr r1 6))
    O.le (O.cr.mul (rPow O.cr r0 4) c1) (O.cr.mul (rPow O.cr r1 4) c0) := by
  dsimp only
  have hr0 : O.lt O.cr.zero r0 := OCR.lt_trans O hr1 hr10
  have h12 : O.le (rPow O.cr r1 2) (rPow O.cr r0 2) := OCR.pow_le_pow_of_lt O hr1 hr10 2
  have hp4 : O.lt O.cr.zero (O.cr.mul (rPow O.cr r0 4) (rPow O.cr r1 4)) :=
    O.mul_pos (OCR.pow_pos O hr0 4) (OCR.pow_pos O hr1 4)
  have h_w2 : O.cr.mul (rPow O.cr r0 4) (O.cr.mul w2 (rPow O.cr r1 4)) =
              O.cr.mul (rPow O.cr r1 4) (O.cr.mul w2 (rPow O.cr r0 4)) := by
    rw [← O.cr.mul_assoc (rPow O.cr r0 4) w2, O.cr.mul_comm (rPow O.cr r0 4) w2,
        O.cr.mul_assoc w2 (rPow O.cr r0 4) (rPow O.cr r1 4),
        O.cr.mul_comm (rPow O.cr r0 4) (rPow O.cr r1 4),
        ← O.cr.mul_assoc w2 (rPow O.cr r1 4) (rPow O.cr r0 4),
        O.cr.mul_comm w2 (rPow O.cr r1 4), O.cr.mul_assoc]
  have h_w3 : O.le (O.cr.mul (rPow O.cr r0 4) (O.cr.mul w3 (rPow O.cr r1 6)))
                   (O.cr.mul (rPow O.cr r1 4) (O.cr.mul w3 (rPow O.cr r0 6))) := by
    have hcore := OCR.mul_le_mul_of_nonneg_left O h12 (O.le_of_lt hp4)
    have hwl := OCR.mul_le_mul_of_nonneg_left O hcore hw3
    have hl : O.cr.mul (rPow O.cr r0 4) (O.cr.mul w3 (rPow O.cr r1 6)) =
        O.cr.mul w3 (O.cr.mul (O.cr.mul (rPow O.cr r0 4) (rPow O.cr r1 4)) (rPow O.cr r1 2)) := by
      have h6 : (6 : Nat) = 4 + 2 := rfl
      rw [h6, OCR.pow_add O.cr r1 4 2,
          ← O.cr.mul_assoc (rPow O.cr r0 4) w3, O.cr.mul_comm (rPow O.cr r0 4) w3,
          O.cr.mul_assoc w3 (rPow O.cr r0 4),
          ← O.cr.mul_assoc (rPow O.cr r0 4) (rPow O.cr r1 4) (rPow O.cr r1 2)]
    have hr : O.cr.mul (rPow O.cr r1 4) (O.cr.mul w3 (rPow O.cr r0 6)) =
        O.cr.mul w3 (O.cr.mul (O.cr.mul (rPow O.cr r0 4) (rPow O.cr r1 4)) (rPow O.cr r0 2)) := by
      have h6 : (6 : Nat) = 4 + 2 := rfl
      rw [h6, OCR.pow_add O.cr r0 4 2,
          ← O.cr.mul_assoc (rPow O.cr r1 4) w3, O.cr.mul_comm (rPow O.cr r1 4) w3,
          O.cr.mul_assoc w3 (rPow O.cr r1 4),
          ← O.cr.mul_assoc (rPow O.cr r1 4) (rPow O.cr r0 4) (rPow O.cr r0 2),
          O.cr.mul_comm (rPow O.cr r1 4) (rPow O.cr r0 4)]
    rw [hl, hr]
    exact hwl
  have _ := hw2
  rw [O.cr.mul_add, O.cr.mul_add, h_w2]
  exact OCR.add_le_add O (O.le_refl _) h_w3

/-- Negative Control 3: Omitting mean subtraction (constant vacuum term c0 = 1)
    breaks the rate-2 floor: (1 + r1^2)/(1 + r0^2) > r1^2/r0^2 (here 17/20 > 1/4). -/
theorem neg_ctrl_uncentered_constant_spoils_decay :
    let c0_num : Int := 5
    let c0_den : Int := 4
    let c1_num : Int := 17
    let c1_den : Int := 16
    -- (1 + 1/16) / (1 + 1/4) = 17/20 > 1/4
    c0_num * 1 * 4 * c1_den < c1_num * 1 * 16 * c0_den := by
  decide

/-- Negative Control 4: Dropping the X |-> -X parity-even constraint admits odd mode X,
    whose correlation r1/r0 = 1/2 > 1/4 = r1^2/r0^2 artificially halves rate 2 to rate 1. -/
theorem neg_ctrl_odd_parity_breaks_even_floor :
    let r0_num : Int := 1
    let r0_den : Int := 2
    let r1_num : Int := 1
    let r1_den : Int := 4
    r0_num * (r1_num * r1_num) * (r0_den * r0_den) * r1_den <
    r1_num * (r0_num * r0_num) * (r1_den * r1_den) * r0_den := by
  decide

/-- Negative Control 5: At zero propagator correlation (rho = 0), both H2 and H4
    correlators collapse identically to 0, leaving the probes tied. -/
def evalPolyAtZero : List Int → Int
  | [] => 0
  | c0 :: _ => c0

theorem neg_ctrl_zero_corr_collapse :
    evalPolyAtZero (bivExpect polyH2 polyH2) = 0 ∧
    evalPolyAtZero (bivExpect polyH4 polyH4) = 0 := by
  decide

end Ym4dAbelianProbeLaw

-- =========================================================================
-- SECTION 5: MANDATORY AXIOM AUDIT (#print axioms for EVERY theorem)
-- =========================================================================

#print axioms Ym4dAbelianProbeLaw.cont_equiv_refl
#print axioms Ym4dAbelianProbeLaw.cont_equiv_symm
#print axioms Ym4dAbelianProbeLaw.cont_equiv_trans
#print axioms Ym4dAbelianProbeLaw.mdc_refutes_cont_equiv
#print axioms Ym4dAbelianProbeLaw.mdc_breaks_summary_tie
#print axioms Ym4dAbelianProbeLaw.proca4d_lt_ne
#print axioms Ym4dAbelianProbeLaw.proca4d_unit_var_tie_broken_by_time_corr
#print axioms Ym4dAbelianProbeLaw.hermite2_mean_var
#print axioms Ym4dAbelianProbeLaw.hermite4_mean_var
#print axioms Ym4dAbelianProbeLaw.hermite6_mean_var
#print axioms Ym4dAbelianProbeLaw.hermite_pairwise_orthogonal
#print axioms Ym4dAbelianProbeLaw.even_odd_orthogonal
#print axioms Ym4dAbelianProbeLaw.biv_corr_H2
#print axioms Ym4dAbelianProbeLaw.biv_corr_H4
#print axioms Ym4dAbelianProbeLaw.biv_corr_H6
#print axioms Ym4dAbelianProbeLaw.biv_cross_H2_H4_zero
#print axioms Ym4dAbelianProbeLaw.biv_cross_H2_H6_zero
#print axioms Ym4dAbelianProbeLaw.biv_cross_H4_H6_zero
#print axioms Ym4dAbelianProbeLaw.nonorth_basis_poly_diff_is_two_H2
#print axioms Ym4dAbelianProbeLaw.OCR.add_zero
#print axioms Ym4dAbelianProbeLaw.OCR.zero_mul
#print axioms Ym4dAbelianProbeLaw.OCR.neg_add_cancel
#print axioms Ym4dAbelianProbeLaw.OCR.add_sub_cancel
#print axioms Ym4dAbelianProbeLaw.OCR.ring_four_assoc
#print axioms Ym4dAbelianProbeLaw.OCR.ring_mul_four_pair
#print axioms Ym4dAbelianProbeLaw.OCR.neg_mul_neg
#print axioms Ym4dAbelianProbeLaw.OCR.add_le_add_right
#print axioms Ym4dAbelianProbeLaw.OCR.add_lt_add_right
#print axioms Ym4dAbelianProbeLaw.OCR.add_le_add
#print axioms Ym4dAbelianProbeLaw.OCR.add_lt_add_of_le_of_lt
#print axioms Ym4dAbelianProbeLaw.OCR.add_lt_add_of_lt_of_le
#print axioms Ym4dAbelianProbeLaw.OCR.add_lt_add
#print axioms Ym4dAbelianProbeLaw.OCR.sub_nonneg_of_le
#print axioms Ym4dAbelianProbeLaw.OCR.sub_pos_of_lt
#print axioms Ym4dAbelianProbeLaw.OCR.le_of_sub_nonneg
#print axioms Ym4dAbelianProbeLaw.OCR.lt_of_sub_pos
#print axioms Ym4dAbelianProbeLaw.OCR.neg_nonneg_of_nonpos
#print axioms Ym4dAbelianProbeLaw.OCR.sq_nonneg
#print axioms Ym4dAbelianProbeLaw.OCR.mul_le_mul_of_nonneg_left
#print axioms Ym4dAbelianProbeLaw.OCR.mul_le_mul_of_nonneg_right
#print axioms Ym4dAbelianProbeLaw.OCR.mul_lt_mul_of_pos_left
#print axioms Ym4dAbelianProbeLaw.OCR.mul_lt_mul_of_pos_right
#print axioms Ym4dAbelianProbeLaw.OCR.lt_trans
#print axioms Ym4dAbelianProbeLaw.OCR.pow_pos
#print axioms Ym4dAbelianProbeLaw.OCR.pow_nonneg
#print axioms Ym4dAbelianProbeLaw.OCR.pow_lt_pow_of_lt
#print axioms Ym4dAbelianProbeLaw.OCR.pow_le_pow_of_lt
#print axioms Ym4dAbelianProbeLaw.OCR.pow_add
#print axioms Ym4dAbelianProbeLaw.nonorth_basis_recovers_H2
#print axioms Ym4dAbelianProbeLaw.rate_halving_log_identity
#print axioms Ym4dAbelianProbeLaw.rp_single_term_le
#print axioms Ym4dAbelianProbeLaw.rp_single_term_lt
#print axioms Ym4dAbelianProbeLaw.rp_even_spectral_dominance_le
#print axioms Ym4dAbelianProbeLaw.rp_even_spectral_dominance_strict
#print axioms Ym4dAbelianProbeLaw.gevp_variational_rayleigh_bound
#print axioms Ym4dAbelianProbeLaw.neg_ctrl_nonpositive_weight_beats_spectral_floor
#print axioms Ym4dAbelianProbeLaw.neg_ctrl_h2_free_subspace_cannot_beat_4
#print axioms Ym4dAbelianProbeLaw.neg_ctrl_uncentered_constant_spoils_decay
#print axioms Ym4dAbelianProbeLaw.neg_ctrl_odd_parity_breaks_even_floor
#print axioms Ym4dAbelianProbeLaw.neg_ctrl_zero_corr_collapse

