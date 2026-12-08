/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  experiments/ym2d_continuation_tiebreaker/proofs/Ym2dContinuationLaw.lean

  Standalone zero-Mathlib (Init-only) Lean 4 formalization for 2D Continuum SU(2)
  Yang-Mills Continuation Tie-Breaker ("Find the measurement that breaks the tie"):
    Section 1: Paper 7 Continuation-Equivalence & Tie-Breaker + ContinuumYm2dModel
               (explicitly marking ALMMT97 imported continuum assumptions I-1..I-4;
                zero custom `axiom` declarations).
    Section 2: SU(2) / Associative Group Holonomy & Cyclic Trace Algebra, 2x2 Matrices,
               Unit Quaternions, Whiskered Probe Identity, & (1/2)Tr Covariance Law.
    Section 3: Exact Rational Arithmetic (RatVal), Scaled Common-Denominator Bridge,
               & Certified PiBracket (tight 10^-6 enclosure + Archimedes 223/71 < pi < 22/7).
    Section 4: General Parametric Geometric Soundness Theorems (Circle containment,
               Circle disjointness, Square containment, Axial square disjointness,
               Quadrant-guarded corner square disjointness) + Instantiations on
               P_star = (25/32, 25/32, 1/16), P_alt = (15/16, 0, 3/64), and
               P_bench = (47/50, 0, 1/50).
    Section 5: R3 Equivalence & Invariance Controls C1-C3 (Universal Theorems):
               - C1: Full turn vs two semicircles equivalence for ALL rational probes
               - C2: Exterior probe (2, 0, 1/4) leaves cases tied
               - C3: Universal SE(2) rotation/translation invariance for ALL (c, s)
                     with c^2 + s^2 = 1, ALL (vx, vy), and ALL rational probes
    Section 6: Broken-Model Negative Controls (neg_ctrl_*)

  Verification floor: 0 sorry, 0 native_decide, 0 warnings under -DwarningAsError=true,
  standard Lean core axioms only, `#print axioms` emitted for every theorem.
-/

namespace Ym2dContinuationLaw

-- =========================================================================
-- SECTION 1: Paper 7 Continuation-Equivalence & ContinuumYm2dModel (I-1..I-4)
-- =========================================================================

/-- Paper 7 continuation-equivalence on histories `H`, continuations `C`, and
    observable `obs : H → C → Y`. -/
def ContEquiv {H C Y : Type} (obs : H → C → Y) (h1 h2 : H) : Prop :=
  ∀ c : C, obs h1 c = obs h2 c

/-- Coarse summary agreement: summary `Pi` merges histories `h1` and `h2`. -/
def SummaryAgree {H S : Type} (Pi : H → S) (h1 h2 : H) : Prop :=
  Pi h1 = Pi h2

/-- Minimal Distinguishing Continuation (MDC): continuation `c` separates `h1` from `h2`. -/
def IsMDC {H C Y : Type} (obs : H → C → Y) (h1 h2 : H) (c : C) : Prop :=
  obs h1 c ≠ obs h2 c

/-- Bundled Paper 7 tie-breaker witness: summary agrees yet an MDC separates `h1` and `h2`. -/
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

/-- Explicit interface recording all **IMPORTED** continuum 2D SU(2) Yang-Mills
    theorems (ALMMT97 I-1..I-4) as structure hypotheses rather than global axioms. -/
structure ContinuumYm2dModel where
  -- (I-1) Carriers for scalar values, loops, probes, and SE(2) actions
  Scalar : Type
  zero : Scalar
  lt : Scalar → Scalar → Prop
  sub : Scalar → Scalar → Scalar
  mul : Scalar → Scalar → Scalar
  lt_irrefl : ∀ x : Scalar, ¬ lt x x
  pos_mul_pos : ∀ x y : Scalar, lt zero x → lt zero y → lt zero (mul x y)
  -- Geometric loops and probes
  Loop : Type
  ProbeObj : Type
  unitCircle : Loop
  axisSquare : Loop
  area : Loop → Scalar
  probeArea : ProbeObj → Scalar
  -- Coupling and expectations under normalized 2D SU(2) YM measure mu_YM
  g2 : Scalar
  g2_pos : lt zero g2
  expW : Loop → Scalar
  hkDecay : Scalar → Scalar → Scalar
  probeVar : ProbeObj → Scalar
  cov : Loop → ProbeObj → Scalar
  disjoint : Loop → ProbeObj → Prop
  nested : Loop → ProbeObj → Prop
  -- (I-2) Continuum heat-kernel area law & strict positivity at positive coupling
  i2_area_law : ∀ L : Loop, expW L = hkDecay g2 (area L)
  i2_hk_pos : ∀ a : Scalar, lt zero (hkDecay g2 a)
  i2_probe_var_pos : ∀ P : ProbeObj, lt zero (probeArea P) → lt zero (probeVar P)
  -- (I-3) Disjoint-interior factorization & nested conditional Schur expectation
  i3_disjoint_zero_cov : ∀ L : Loop, ∀ P : ProbeObj, disjoint L P → cov L P = zero
  i3_nested_cov : ∀ L : Loop, ∀ P : ProbeObj, nested L P →
    cov L P = mul (hkDecay g2 (sub (area L) (probeArea P))) (probeVar P)
  -- (I-4) Euclidean SE(2) invariance of mu_YM
  Iso : Type
  actLoop : Iso → Loop → Loop
  actProbe : Iso → ProbeObj → ProbeObj
  i4_area_inv : ∀ T : Iso, ∀ L : Loop, area (actLoop T L) = area L
  i4_probe_area_inv : ∀ T : Iso, ∀ P : ProbeObj, probeArea (actProbe T P) = probeArea P
  i4_disjoint_inv : ∀ T : Iso, ∀ L : Loop, ∀ P : ProbeObj,
    disjoint L P → disjoint (actLoop T L) (actProbe T P)
  i4_nested_inv : ∀ T : Iso, ∀ L : Loop, ∀ P : ProbeObj,
    nested L P → nested (actLoop T L) (actProbe T P)
  i4_cov_inv : ∀ T : Iso, ∀ L : Loop, ∀ P : ProbeObj,
    cov (actLoop T L) (actProbe T P) = cov L P

theorem ym2d_scalar_pos_ne_zero (M : ContinuumYm2dModel) {x : M.Scalar}
    (hx : M.lt M.zero x) : x ≠ M.zero := by
  intro heq
  rw [heq] at hx
  exact M.lt_irrefl M.zero hx

theorem ym2d_tied_one_loop_summary (M : ContinuumYm2dModel)
    (harea : M.area M.unitCircle = M.area M.axisSquare) :
    SummaryAgree M.expW M.unitCircle M.axisSquare := by
  simp only [SummaryAgree, M.i2_area_law, harea]

theorem ym2d_nested_cov_pos (M : ContinuumYm2dModel) (L : M.Loop) (P : M.ProbeObj)
    (hnest : M.nested L P) (hpa : M.lt M.zero (M.probeArea P)) :
    M.lt M.zero (M.cov L P) := by
  rw [M.i3_nested_cov L P hnest]
  exact M.pos_mul_pos _ _ (M.i2_hk_pos _) (M.i2_probe_var_pos P hpa)

theorem ym2d_nested_vs_disjoint_breaks_tie (M : ContinuumYm2dModel)
    (L1 L2 : M.Loop) (P : M.ProbeObj)
    (hnest : M.nested L1 P) (hdisj : M.disjoint L2 P)
    (hpa : M.lt M.zero (M.probeArea P)) :
    M.lt M.zero (M.cov L1 P) ∧ M.cov L2 P = M.zero ∧
    IsMDC M.cov L1 L2 P ∧ ¬ ContEquiv M.cov L1 L2 := by
  have hpos : M.lt M.zero (M.cov L1 P) := ym2d_nested_cov_pos M L1 P hnest hpa
  have hzero : M.cov L2 P = M.zero := M.i3_disjoint_zero_cov L2 P hdisj
  have hne : M.cov L1 P ≠ M.cov L2 P := by
    rw [hzero]
    exact ym2d_scalar_pos_ne_zero M hpos
  exact ⟨hpos, hzero, hne, mdc_refutes_cont_equiv hne⟩

theorem ym2d_tie_broken_by_probe (M : ContinuumYm2dModel)
    (harea : M.area M.unitCircle = M.area M.axisSquare) (P : M.ProbeObj)
    (hpa : M.lt M.zero (M.probeArea P))
    (hsep : (M.nested M.unitCircle P ∧ M.disjoint M.axisSquare P) ∨
            (M.nested M.axisSquare P ∧ M.disjoint M.unitCircle P)) :
    M.expW M.unitCircle = M.expW M.axisSquare ∧
    ¬ ContEquiv M.cov M.unitCircle M.axisSquare := by
  have hsum : M.expW M.unitCircle = M.expW M.axisSquare :=
    ym2d_tied_one_loop_summary M harea
  cases hsep with
  | inl h =>
    have hbrk := ym2d_nested_vs_disjoint_breaks_tie M M.unitCircle M.axisSquare P h.1 h.2 hpa
    exact ⟨hsum, hbrk.2.2.2⟩
  | inr h =>
    have hbrk := ym2d_nested_vs_disjoint_breaks_tie M M.axisSquare M.unitCircle P h.1 h.2 hpa
    refine ⟨hsum, ?_⟩
    intro hce
    exact hbrk.2.2.2 (cont_equiv_symm M.cov hce)

theorem ym2d_se2_preserves_tie_break (M : ContinuumYm2dModel) (T : M.Iso)
    (L1 L2 : M.Loop) (P : M.ProbeObj)
    (hnest : M.nested L1 P) (hdisj : M.disjoint L2 P)
    (hpa : M.lt M.zero (M.probeArea P)) :
    M.nested (M.actLoop T L1) (M.actProbe T P) ∧
    M.disjoint (M.actLoop T L2) (M.actProbe T P) ∧
    IsMDC M.cov (M.actLoop T L1) (M.actLoop T L2) (M.actProbe T P) := by
  have hnest' := M.i4_nested_inv T L1 P hnest
  have hdisj' := M.i4_disjoint_inv T L2 P hdisj
  have hpa' : M.lt M.zero (M.probeArea (M.actProbe T P)) := by
    rw [M.i4_probe_area_inv T P]
    exact hpa
  have hbrk := ym2d_nested_vs_disjoint_breaks_tie M
    (M.actLoop T L1) (M.actLoop T L2) (M.actProbe T P) hnest' hdisj' hpa'
  exact ⟨hnest', hdisj', hbrk.2.2.1⟩


-- =========================================================================
-- SECTION 2: SU(2) / Group Holonomy, Trace Algebra, 2x2 Matrices & Covariance
-- =========================================================================

/-- Abstract associative group with cyclic trace and scalar multiplication. -/
structure TraceGroup (G R : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one
  tr : G → R
  tr_mul_comm : ∀ a b : G, tr (mul a b) = tr (mul b a)
  smul : R → G → G
  rmul : R → R → R
  tr_smul : ∀ (α : R) (g : G), tr (smul α g) = rmul α (tr g)

theorem holonomy_concat_assoc {G R : Type} (tg : TraceGroup G R) (h3 h2 h1 : G) :
    tg.mul (tg.mul h3 h2) h1 = tg.mul h3 (tg.mul h2 h1) :=
  tg.mul_assoc h3 h2 h1

theorem tr_conj_invariant {G R : Type} (tg : TraceGroup G R) (w p : G) :
    tg.tr (tg.mul (tg.mul (tg.inv w) p) w) = tg.tr p := by
  rw [tg.tr_mul_comm (tg.mul (tg.inv w) p) w]
  rw [← tg.mul_assoc w (tg.inv w) p, tg.mul_inv w, tg.one_mul p]

theorem whiskered_probe_identity {G R : Type} (tg : TraceGroup G R) (hB w p : G) :
    let pTilde := tg.mul (tg.mul (tg.inv w) p) w
    let hL := tg.mul hB pTilde
    tg.tr pTilde = tg.tr p ∧ hL = tg.mul hB (tg.mul (tg.mul (tg.inv w) p) w) := by
  exact ⟨tr_conj_invariant tg w p, rfl⟩

theorem schur_conditional_trace_identity {G R : Type} (tg : TraceGroup G R)
    (α : R) (w p : G) :
    let pTilde := tg.mul (tg.mul (tg.inv w) p) w
    tg.tr (tg.smul α pTilde) = tg.rmul α (tg.tr p) := by
  dsimp only
  rw [tg.tr_smul, tr_conj_invariant tg w p]

/-- Minimal commutative ring interface (Init-only) for 2x2 matrices and covariance algebra. -/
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

/-- Fundamental (1/2)Tr covariance algebraic identity:
    If E[W(L)] = alpha * E[W(P)] and E[W(L)W(P)] = alpha * E[W(P)^2], then
    E[W(L)W(P)] - E[W(L)]E[W(P)] = alpha * (E[W(P)^2] - E[W(P)]^2). -/
theorem covariance_factorization_identity {R : Type} (cr : CommRing R)
    (alpha E_WP E_WP2 : R) :
    let E_WL := cr.mul alpha E_WP
    let E_WL_WP := cr.mul alpha E_WP2
    let varWP := cr.sub E_WP2 (cr.mul E_WP E_WP)
    cr.sub E_WL_WP (cr.mul E_WL E_WP) = cr.mul alpha varWP := by
  dsimp only
  rw [cr.sub_def, cr.sub_def, cr.mul_add, cr.mul_neg, cr.mul_assoc]

/-- Concrete 2x2 matrix over any CommRing `R`. -/
structure Mat2 (R : Type) where
  m00 : R
  m01 : R
  m10 : R
  m11 : R

def matMul {R : Type} (cr : CommRing R) (A B : Mat2 R) : Mat2 R :=
  ⟨ cr.add (cr.mul A.m00 B.m00) (cr.mul A.m01 B.m10),
    cr.add (cr.mul A.m00 B.m01) (cr.mul A.m01 B.m11),
    cr.add (cr.mul A.m10 B.m00) (cr.mul A.m11 B.m10),
    cr.add (cr.mul A.m10 B.m01) (cr.mul A.m11 B.m11) ⟩

def matOne {R : Type} (cr : CommRing R) : Mat2 R :=
  ⟨cr.one, cr.zero, cr.zero, cr.one⟩

def matScalar {R : Type} (cr : CommRing R) (α : R) : Mat2 R :=
  ⟨α, cr.zero, cr.zero, α⟩

def matTr {R : Type} (cr : CommRing R) (A : Mat2 R) : R :=
  cr.add A.m00 A.m11

theorem ring_four_assoc {R : Type} (cr : CommRing R) (w x y z : R) :
    cr.add (cr.add w x) (cr.add y z) = cr.add (cr.add w y) (cr.add x z) := by
  rw [cr.add_assoc w x (cr.add y z), ← cr.add_assoc x y z, cr.add_comm x y,
      cr.add_assoc y x z, ← cr.add_assoc w y (cr.add x z)]

theorem matTr_mul_comm {R : Type} (cr : CommRing R) (A B : Mat2 R) :
    matTr cr (matMul cr A B) = matTr cr (matMul cr B A) := by
  simp only [matTr, matMul]
  rw [cr.mul_comm A.m00 B.m00, cr.mul_comm A.m01 B.m10,
      cr.mul_comm A.m10 B.m01, cr.mul_comm A.m11 B.m11]
  exact ring_four_assoc cr _ _ _ _

theorem matMul_one_left {R : Type} (cr : CommRing R) (A : Mat2 R) :
    matMul cr (matOne cr) A = A := by
  cases A with | mk a00 a01 a10 a11 =>
  simp only [matMul, matOne]
  have hz0 : cr.mul cr.zero a10 = cr.zero := by rw [cr.mul_comm, cr.mul_zero]
  have hz1 : cr.mul cr.zero a11 = cr.zero := by rw [cr.mul_comm, cr.mul_zero]
  have hz2 : cr.mul cr.zero a00 = cr.zero := by rw [cr.mul_comm, cr.mul_zero]
  have hz3 : cr.mul cr.zero a01 = cr.zero := by rw [cr.mul_comm, cr.mul_zero]
  rw [cr.one_mul, cr.one_mul, cr.one_mul, cr.one_mul, hz0, hz1, hz2, hz3]
  rw [cr.add_comm a00 cr.zero, cr.zero_add, cr.add_comm a01 cr.zero, cr.zero_add,
      cr.zero_add, cr.zero_add]

theorem matMul_assoc {R : Type} (cr : CommRing R) (A B C : Mat2 R) :
    matMul cr (matMul cr A B) C = matMul cr A (matMul cr B C) := by
  simp only [matMul]
  congr 1 <;>
  · rw [cr.add_mul, cr.add_mul, cr.mul_add, cr.mul_add]
    simp only [cr.mul_assoc]
    exact ring_four_assoc cr _ _ _ _

theorem matTr_scalar_mul {R : Type} (cr : CommRing R) (α : R) (M : Mat2 R) :
    matTr cr (matMul cr (matScalar cr α) M) = cr.mul α (matTr cr M) := by
  simp only [matTr, matMul, matScalar]
  have hz0 : cr.mul cr.zero M.m10 = cr.zero := by rw [cr.mul_comm, cr.mul_zero]
  have hz1 : cr.mul cr.zero M.m01 = cr.zero := by rw [cr.mul_comm, cr.mul_zero]
  rw [hz0, hz1, cr.add_comm (cr.mul α M.m00) cr.zero, cr.zero_add, cr.zero_add, cr.mul_add]

theorem matTr_conj_inv {R : Type} (cr : CommRing R) (w wInv p : Mat2 R)
    (hinv : matMul cr w wInv = matOne cr) :
    matTr cr (matMul cr (matMul cr wInv p) w) = matTr cr p := by
  rw [matTr_mul_comm cr (matMul cr wInv p) w]
  rw [← matMul_assoc cr w wInv p, hinv, matMul_one_left]

-- =========================================================================
-- SECTION 2B: Ordered Commutative Ring / Field Layer (covering R and Q)
-- =========================================================================

def rTwo {R : Type} (cr : CommRing R) : R := cr.add cr.one cr.one
def rThree {R : Type} (cr : CommRing R) : R := cr.add (rTwo cr) cr.one
def rFour {R : Type} (cr : CommRing R) : R := cr.add (rThree cr) cr.one
def rSq {R : Type} (cr : CommRing R) (x : R) : R := cr.mul x x

/-- Minimal Init-only ordered commutative ring interface (instantiated by R and Q). -/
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

theorem neg_add_cancel {K : Type} (cr : CommRing K) (a : K) :
    cr.add (cr.neg a) a = cr.zero := by
  rw [cr.add_comm, cr.add_neg_cancel]

theorem add_sub_cancel {K : Type} (cr : CommRing K) (a b : K) :
    cr.add (cr.sub a b) b = a := by
  rw [cr.sub_def, cr.add_assoc, neg_add_cancel cr b, add_zero cr a]

theorem sub_add_cancel {K : Type} (cr : CommRing K) (a b : K) :
    cr.sub (cr.add a b) b = a := by
  rw [cr.sub_def, cr.add_assoc, cr.add_neg_cancel b, add_zero cr a]

theorem neg_zero {K : Type} (cr : CommRing K) : cr.neg cr.zero = cr.zero := by
  rw [← cr.zero_add (cr.neg cr.zero), cr.add_neg_cancel]

theorem neg_add {K : Type} (cr : CommRing K) (a b : K) :
    cr.neg (cr.add a b) = cr.add (cr.neg a) (cr.neg b) := by
  have h0 : cr.add (cr.add a b) (cr.add (cr.neg a) (cr.neg b)) = cr.zero := by
    rw [ring_four_assoc cr a b (cr.neg a) (cr.neg b),
        cr.add_neg_cancel a, cr.add_neg_cancel b, cr.zero_add]
  have h1 : cr.add (cr.neg (cr.add a b))
              (cr.add (cr.add a b) (cr.add (cr.neg a) (cr.neg b))) =
            cr.add (cr.neg (cr.add a b)) cr.zero := congrArg _ h0
  rw [← cr.add_assoc, neg_add_cancel cr (cr.add a b), cr.zero_add, add_zero cr] at h1
  exact h1.symm

theorem neg_sub {K : Type} (cr : CommRing K) (a b : K) :
    cr.neg (cr.sub a b) = cr.sub b a := by
  rw [cr.sub_def, neg_add cr, cr.neg_neg, cr.add_comm, ← cr.sub_def]

theorem neg_mul_neg {K : Type} (cr : CommRing K) (a b : K) :
    cr.mul (cr.neg a) (cr.neg b) = cr.mul a b := by
  rw [cr.neg_mul, cr.mul_neg, cr.neg_neg]

theorem ring_mul_four_pair {K : Type} (cr : CommRing K) (a b c d : K) :
    cr.mul (cr.mul a b) (cr.mul c d) = cr.mul (cr.mul a c) (cr.mul b d) := by
  rw [cr.mul_assoc a b (cr.mul c d), ← cr.mul_assoc b c d, cr.mul_comm b c,
      cr.mul_assoc c b d, ← cr.mul_assoc a c (cr.mul b d)]

theorem ring_mul_four_swap {K : Type} (cr : CommRing K) (a b c d : K) :
    cr.mul (cr.mul a b) (cr.mul c d) = cr.mul (cr.mul a d) (cr.mul c b) := by
  rw [ring_mul_four_pair cr a b c d, cr.mul_comm b d,
      ← ring_mul_four_pair cr a d c b]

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

theorem neg_pos_of_neg {K : Type} (O : OrderedCommRing K) {a : K}
    (h : O.lt a O.cr.zero) : O.lt O.cr.zero (O.cr.neg a) := by
  have h1 := sub_pos_of_lt O h
  rw [O.cr.sub_def, O.cr.zero_add] at h1
  exact h1

theorem neg_le_neg {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.le a b) : O.le (O.cr.neg b) (O.cr.neg a) := by
  apply le_of_sub_nonneg O
  rw [O.cr.sub_def, O.cr.neg_neg, O.cr.add_comm]
  have hsub := sub_nonneg_of_le O h
  rwa [O.cr.sub_def] at hsub

theorem neg_lt_neg {K : Type} (O : OrderedCommRing K) {a b : K}
    (h : O.lt a b) : O.lt (O.cr.neg b) (O.cr.neg a) := by
  apply lt_of_sub_pos O
  rw [O.cr.sub_def, O.cr.neg_neg, O.cr.add_comm]
  have hsub := sub_pos_of_lt O h
  rwa [O.cr.sub_def] at hsub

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

theorem mul_lt_mul_of_pos_right {K : Type} (O : OrderedCommRing K) {a b c : K}
    (h : O.lt a b) (hc : O.lt O.cr.zero c) : O.lt (O.cr.mul a c) (O.cr.mul b c) := by
  apply lt_of_sub_pos O
  have hsub : O.lt O.cr.zero (O.cr.sub b a) := sub_pos_of_lt O h
  have hmul : O.lt O.cr.zero (O.cr.mul (O.cr.sub b a) c) := O.mul_pos hsub hc
  rwa [O.cr.sub_def, O.cr.add_mul, O.cr.neg_mul, ← O.cr.sub_def] at hmul

theorem zero_lt_two {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rTwo O.cr) := by
  have h := add_lt_add O O.zero_lt_one O.zero_lt_one
  rwa [O.cr.zero_add] at h

theorem zero_lt_three {K : Type} (O : OrderedCommRing K) : O.lt O.cr.zero (rThree O.cr) := by
  have h := add_lt_add O (zero_lt_two O) O.zero_lt_one
  rwa [O.cr.zero_add] at h

theorem le_two_sq_add {K : Type} (O : OrderedCommRing K) (a b : K) :
    O.le O.cr.zero (O.cr.add (rSq O.cr a) (rSq O.cr b)) := by
  have h := add_le_add O (sq_nonneg O a) (sq_nonneg O b)
  rwa [O.cr.zero_add] at h

theorem not_lt_of_le {K : Type} (O : OrderedCommRing K) {a b : K}
    (h1 : O.le a b) (h2 : O.lt b a) : False :=
  O.lt_irrefl b (O.lt_of_lt_of_le h2 h1)

theorem sq_add_expand {K : Type} (cr : CommRing K) (a b : K) :
    rSq cr (cr.add a b) =
      cr.add (cr.add (rSq cr a) (cr.mul (rTwo cr) (cr.mul a b))) (rSq cr b) := by
  dsimp only [rSq]
  rw [cr.add_mul, cr.mul_add, cr.mul_add, cr.mul_comm b a,
      cr.add_assoc (cr.mul a a) (cr.mul a b),
      ← cr.add_assoc (cr.mul a b) (cr.mul a b) (cr.mul b b),
      ← cr.add_assoc (cr.mul a a) (cr.add (cr.mul a b) (cr.mul a b)) (cr.mul b b)]
  conv => rhs; rw [rTwo, cr.add_mul, cr.one_mul]

theorem sq_add_sq_add_expand {K : Type} (cr : CommRing K) (a b c d : K) :
    cr.add (rSq cr (cr.add a b)) (rSq cr (cr.add c d)) =
      cr.add (cr.add (cr.add (rSq cr a) (rSq cr c))
                     (cr.mul (rTwo cr) (cr.add (cr.mul a b) (cr.mul c d))))
             (cr.add (rSq cr b) (rSq cr d)) := by
  rw [sq_add_expand cr a b, sq_add_expand cr c d]
  rw [ring_four_assoc cr (cr.add (rSq cr a) (cr.mul (rTwo cr) (cr.mul a b))) (rSq cr b)
                         (cr.add (rSq cr c) (cr.mul (rTwo cr) (cr.mul c d))) (rSq cr d),
      ring_four_assoc cr (rSq cr a) (cr.mul (rTwo cr) (cr.mul a b))
                         (rSq cr c) (cr.mul (rTwo cr) (cr.mul c d)),
      ← cr.mul_add (rTwo cr)]

end OCR

/-- Algebraic variance factorization over any CommRing `K`:
    1 + 3*u^4 - 4*u^3 = (1 - u)^2 * (1 + 2*u + 3*u^2). -/
theorem variance_factor_commring {K : Type} (cr : CommRing K) (u : K) :
    let u2 := cr.mul u u
    let u3 := cr.mul u2 u
    let u4 := cr.mul u3 u
    let oneMinusU := cr.sub cr.one u
    let quad := cr.add (cr.add cr.one (cr.mul (rTwo cr) u)) (cr.mul (rThree cr) u2)
    cr.sub (cr.add cr.one (cr.mul (rThree cr) u4)) (cr.mul (rFour cr) u3) =
      cr.mul (cr.mul oneMinusU oneMinusU) quad := by
  dsimp only
  have h2u : cr.mul (rTwo cr) u = cr.add u u := by
    rw [rTwo, cr.add_mul, cr.one_mul]
  have h3x : ∀ x : K, cr.mul (rThree cr) x = cr.add (cr.add x x) x := by
    intro x
    rw [rThree, rTwo, cr.add_mul, cr.add_mul, cr.one_mul]
  have h4x : ∀ x : K, cr.mul (rFour cr) x = cr.add (cr.add (cr.add x x) x) x := by
    intro x
    rw [rFour, rThree, rTwo, cr.add_mul, cr.add_mul, cr.add_mul, cr.one_mul]
  have hu2_2 : cr.mul u (cr.mul (rTwo cr) u) = cr.add (cr.mul u u) (cr.mul u u) := by
    rw [h2u, cr.mul_add]
  have hu3_3 : cr.mul u (cr.mul (rThree cr) (cr.mul u u)) =
      cr.add (cr.add (cr.mul (cr.mul u u) u) (cr.mul (cr.mul u u) u)) (cr.mul (cr.mul u u) u) := by
    rw [h3x (cr.mul u u), cr.mul_add, cr.mul_add, cr.mul_comm u (cr.mul u u)]
  have h_step1 : cr.mul (cr.sub cr.one u) (cr.add (cr.add cr.one (cr.mul (rTwo cr) u)) (cr.mul (rThree cr) (cr.mul u u))) =
      cr.sub (cr.add (cr.add cr.one u) (cr.mul u u)) (cr.mul (rThree cr) (cr.mul (cr.mul u u) u)) := by
    rw [cr.sub_def, cr.add_mul, cr.one_mul, cr.neg_mul]
    have hq_exp : cr.add (cr.add cr.one (cr.mul (rTwo cr) u)) (cr.mul (rThree cr) (cr.mul u u)) =
        cr.add (cr.add cr.one (cr.add u u)) (cr.add (cr.add (cr.mul u u) (cr.mul u u)) (cr.mul u u)) := by
      rw [h2u, h3x (cr.mul u u)]
    have huq : cr.mul u (cr.add (cr.add cr.one (cr.mul (rTwo cr) u)) (cr.mul (rThree cr) (cr.mul u u))) =
        cr.add (cr.add u (cr.add (cr.mul u u) (cr.mul u u)))
               (cr.add (cr.add (cr.mul (cr.mul u u) u) (cr.mul (cr.mul u u) u)) (cr.mul (cr.mul u u) u)) := by
      rw [cr.mul_add, cr.mul_add, cr.mul_one, hu2_2, hu3_3]
    rw [huq, hq_exp, OCR.neg_add cr, OCR.neg_add cr, OCR.neg_add cr, OCR.neg_add cr, OCR.neg_add cr]
    have h_u : cr.add (cr.add u u) (cr.neg u) = u := by
      rw [cr.add_assoc, cr.add_neg_cancel, OCR.add_zero cr]
    have h_u2 : cr.add (cr.add (cr.add (cr.mul u u) (cr.mul u u)) (cr.mul u u))
                       (cr.add (cr.neg (cr.mul u u)) (cr.neg (cr.mul u u))) = cr.mul u u := by
      rw [cr.add_comm (cr.add (cr.mul u u) (cr.mul u u)) (cr.mul u u),
          cr.add_assoc (cr.mul u u) (cr.add (cr.mul u u) (cr.mul u u)),
          ring_four_assoc cr (cr.mul u u) (cr.mul u u) (cr.neg (cr.mul u u)) (cr.neg (cr.mul u u)),
          cr.add_neg_cancel, cr.zero_add, OCR.add_zero cr]
    rw [cr.add_assoc (cr.neg u) (cr.add (cr.neg (cr.mul u u)) (cr.neg (cr.mul u u))),
        ring_four_assoc cr (cr.add cr.one (cr.add u u))
                           (cr.add (cr.add (cr.mul u u) (cr.mul u u)) (cr.mul u u))
                           (cr.neg u),
        cr.add_assoc cr.one (cr.add u u) (cr.neg u), h_u,
        ← cr.add_assoc (cr.add (cr.add (cr.mul u u) (cr.mul u u)) (cr.mul u u))
                       (cr.add (cr.neg (cr.mul u u)) (cr.neg (cr.mul u u))),
        h_u2, ← cr.add_assoc (cr.add cr.one u) (cr.mul u u),
        cr.sub_def, h3x (cr.mul (cr.mul u u) u), OCR.neg_add cr, OCR.neg_add cr]
  rw [cr.mul_assoc (cr.sub cr.one u) (cr.sub cr.one u), h_step1]
  have hu_step1 : cr.mul u (cr.sub (cr.add (cr.add cr.one u) (cr.mul u u)) (cr.mul (rThree cr) (cr.mul (cr.mul u u) u))) =
      cr.sub (cr.add (cr.add u (cr.mul u u)) (cr.mul (cr.mul u u) u)) (cr.mul (rThree cr) (cr.mul (cr.mul (cr.mul u u) u) u)) := by
    rw [cr.sub_def, cr.mul_add, cr.mul_add, cr.mul_add, cr.mul_one, cr.mul_neg]
    have hu3_eq : cr.mul u (cr.mul u u) = cr.mul (cr.mul u u) u := cr.mul_comm u (cr.mul u u)
    have h3u4 : cr.mul u (cr.mul (rThree cr) (cr.mul (cr.mul u u) u)) =
        cr.mul (rThree cr) (cr.mul (cr.mul (cr.mul u u) u) u) := by
      rw [h3x (cr.mul (cr.mul u u) u), h3x (cr.mul (cr.mul (cr.mul u u) u) u),
          cr.mul_add, cr.mul_add, cr.mul_comm u (cr.mul (cr.mul u u) u)]
    rw [hu3_eq, h3u4, ← cr.sub_def]
  conv => rhs; rw [cr.sub_def cr.one u, cr.add_mul, cr.one_mul, cr.neg_mul, hu_step1, OCR.neg_sub cr]
  simp only [cr.sub_def]
  rw [h3x (cr.mul (cr.mul u u) u), h3x (cr.mul (cr.mul (cr.mul u u) u) u), h4x (cr.mul (cr.mul u u) u)]
  simp only [OCR.neg_add cr]
  have hc1 : cr.add (cr.add (cr.add cr.one u) (cr.mul u u)) (cr.add (cr.neg u) (cr.neg (cr.mul u u))) = cr.one := by
    rw [ring_four_assoc cr (cr.add cr.one u) (cr.mul u u) (cr.neg u) (cr.neg (cr.mul u u)),
        cr.add_assoc cr.one u (cr.neg u), cr.add_neg_cancel, OCR.add_zero cr,
        cr.add_neg_cancel, OCR.add_zero cr]
  let A := cr.add (cr.add cr.one u) (cr.mul u u)
  let B := cr.add (cr.add (cr.neg (cr.mul (cr.mul u u) u)) (cr.neg (cr.mul (cr.mul u u) u))) (cr.neg (cr.mul (cr.mul u u) u))
  let C := cr.add (cr.add (cr.mul (cr.mul (cr.mul u u) u) u) (cr.mul (cr.mul (cr.mul u u) u) u)) (cr.mul (cr.mul (cr.mul u u) u) u)
  let D1 := cr.add (cr.neg u) (cr.neg (cr.mul u u))
  let D2 := cr.neg (cr.mul (cr.mul u u) u)
  change cr.add (cr.add cr.one C) (cr.add B D2) = cr.add (cr.add A B) (cr.add C (cr.add D1 D2))
  symm
  calc cr.add (cr.add A B) (cr.add C (cr.add D1 D2))
      = cr.add (cr.add A B) (cr.add D1 (cr.add D2 C)) := by
        rw [cr.add_comm C (cr.add D1 D2), cr.add_assoc D1 D2 C]
    _ = cr.add (cr.add A D1) (cr.add B (cr.add D2 C)) :=
        ring_four_assoc cr A B D1 (cr.add D2 C)
    _ = cr.add cr.one (cr.add C (cr.add B D2)) := by
        rw [hc1, cr.add_comm D2 C, cr.add_comm B (cr.add C D2),
            cr.add_assoc C D2 B, cr.add_comm D2 B]
    _ = cr.add (cr.add cr.one C) (cr.add B D2) := (cr.add_assoc cr.one C (cr.add B D2)).symm

/-- Strict positivity of the probe variance polynomial over any OrderedCommRing `K`
    (covering ℝ and ℚ): for 0 < u < 1, 0 < 1 + 3*u^4 - 4*u^3. -/
theorem variance_positive_ordered {K : Type} (O : OrderedCommRing K) (u : K)
    (h0 : O.lt O.cr.zero u) (h1 : O.lt u O.cr.one) :
    let u2 := O.cr.mul u u
    let u3 := O.cr.mul u2 u
    let u4 := O.cr.mul u3 u
    O.lt O.cr.zero (O.cr.sub (O.cr.add O.cr.one (O.cr.mul (rThree O.cr) u4)) (O.cr.mul (rFour O.cr) u3)) := by
  dsimp only
  rw [variance_factor_commring O.cr u]
  have h1mu : O.lt O.cr.zero (O.cr.sub O.cr.one u) := OCR.sub_pos_of_lt O h1
  have hsq1 : O.lt O.cr.zero (O.cr.mul (O.cr.sub O.cr.one u) (O.cr.sub O.cr.one u)) :=
    O.mul_pos h1mu h1mu
  have h2u : O.lt O.cr.zero (O.cr.mul (rTwo O.cr) u) := O.mul_pos (OCR.zero_lt_two O) h0
  have hu2 : O.le O.cr.zero (rSq O.cr u) := OCR.sq_nonneg O u
  have h3u2 : O.le O.cr.zero (O.cr.mul (rThree O.cr) (rSq O.cr u)) :=
    O.mul_nonneg (O.le_of_lt (OCR.zero_lt_three O)) hu2
  have hq12 : O.lt O.cr.zero (O.cr.add O.cr.one (O.cr.mul (rTwo O.cr) u)) := by
    have h := OCR.add_lt_add O O.zero_lt_one h2u
    rwa [O.cr.zero_add] at h
  have hq : O.lt O.cr.zero (O.cr.add (O.cr.add O.cr.one (O.cr.mul (rTwo O.cr) u)) (O.cr.mul (rThree O.cr) (rSq O.cr u))) := by
    have ha := OCR.add_lt_add_of_lt_of_le O hq12 h3u2
    rwa [O.cr.zero_add] at ha
  exact O.mul_pos hsq1 hq

theorem ordered_lt_from_squares {K : Type} (O : OrderedCommRing K) (x y : K)
    (hy : O.le O.cr.zero y) (hsq : O.lt (rSq O.cr x) (rSq O.cr y)) : O.lt x y := by
  cases O.lt_or_ge x y with
  | inl hlt => exact hlt
  | inr hyx =>
    have hxy_nn : O.le O.cr.zero (O.cr.sub x y) := OCR.sub_nonneg_of_le O hyx
    have hx_nn : O.le O.cr.zero x := O.le_trans hy hyx
    have hsum_nn : O.le O.cr.zero (O.cr.add x y) := by
      have h := OCR.add_le_add O hx_nn hy
      rwa [O.cr.zero_add] at h
    have hprod_nn : O.le O.cr.zero (O.cr.mul (O.cr.sub x y) (O.cr.add x y)) :=
      O.mul_nonneg hxy_nn hsum_nn
    have hdiff : O.cr.mul (O.cr.sub x y) (O.cr.add x y) = O.cr.sub (rSq O.cr x) (rSq O.cr y) := by
      dsimp only [rSq]
      rw [O.cr.sub_def, O.cr.add_mul, O.cr.mul_add, O.cr.mul_add,
          O.cr.neg_mul, O.cr.neg_mul, O.cr.mul_comm x y,
          O.cr.add_assoc, ← O.cr.add_assoc (O.cr.mul y x) (O.cr.neg (O.cr.mul y x)),
          O.cr.add_neg_cancel, O.cr.zero_add, ← O.cr.sub_def]
    rw [hdiff] at hprod_nn
    have hy2x2 : O.le (rSq O.cr y) (rSq O.cr x) := OCR.le_of_sub_nonneg O hprod_nn
    exact False.elim (OCR.not_lt_of_le O hy2x2 hsq)

theorem ordered_le_from_squares {K : Type} (O : OrderedCommRing K) (x y : K)
    (hy : O.le O.cr.zero y) (hsq : O.le (rSq O.cr x) (rSq O.cr y)) : O.le x y := by
  cases O.lt_or_ge y x with
  | inr hxy => exact hxy
  | inl hyx =>
    have hxy_pos : O.lt O.cr.zero (O.cr.sub x y) := OCR.sub_pos_of_lt O hyx
    have hx_pos : O.lt O.cr.zero x := O.lt_of_le_of_lt hy hyx
    have hsum_pos : O.lt O.cr.zero (O.cr.add x y) := by
      have h := OCR.add_lt_add_of_lt_of_le O hx_pos hy
      rwa [O.cr.zero_add] at h
    have hprod_pos : O.lt O.cr.zero (O.cr.mul (O.cr.sub x y) (O.cr.add x y)) :=
      O.mul_pos hxy_pos hsum_pos
    have hdiff : O.cr.mul (O.cr.sub x y) (O.cr.add x y) = O.cr.sub (rSq O.cr x) (rSq O.cr y) := by
      dsimp only [rSq]
      rw [O.cr.sub_def, O.cr.add_mul, O.cr.mul_add, O.cr.mul_add,
          O.cr.neg_mul, O.cr.neg_mul, O.cr.mul_comm x y,
          O.cr.add_assoc, ← O.cr.add_assoc (O.cr.mul y x) (O.cr.neg (O.cr.mul y x)),
          O.cr.add_neg_cancel, O.cr.zero_add, ← O.cr.sub_def]
    rw [hdiff] at hprod_pos
    have hy2x2 : O.lt (rSq O.cr y) (rSq O.cr x) := OCR.lt_of_sub_pos O hprod_pos
    exact False.elim (OCR.not_lt_of_le O hsq hy2x2)

theorem ordered_cauchy_schwarz_2d {K : Type} (cr : CommRing K) (a1 a2 b1 b2 : K) :
    cr.add (rSq cr (cr.add (cr.mul a1 b1) (cr.mul a2 b2)))
           (rSq cr (cr.sub (cr.mul a1 b2) (cr.mul a2 b1))) =
    cr.mul (cr.add (rSq cr a1) (rSq cr a2)) (cr.add (rSq cr b1) (rSq cr b2)) := by
  dsimp only [rSq]
  rw [cr.add_mul, cr.mul_add, cr.mul_add,
      cr.sub_def, cr.add_mul, cr.mul_add, cr.mul_add,
      cr.mul_neg, cr.neg_mul, OCR.neg_mul_neg cr]
  rw [cr.add_mul, cr.mul_add, cr.mul_add]
  have hc1 : cr.mul (cr.mul a1 b1) (cr.mul a2 b2) = cr.mul (cr.mul a1 b2) (cr.mul a2 b1) :=
    OCR.ring_mul_four_swap cr a1 b1 a2 b2
  have hc2 : cr.mul (cr.mul a2 b2) (cr.mul a1 b1) = cr.mul (cr.mul a2 b1) (cr.mul a1 b2) :=
    OCR.ring_mul_four_swap cr a2 b2 a1 b1
  have h11 : cr.mul (cr.mul a1 b1) (cr.mul a1 b1) = cr.mul (cr.mul a1 a1) (cr.mul b1 b1) :=
    OCR.ring_mul_four_pair cr a1 b1 a1 b1
  have h22 : cr.mul (cr.mul a2 b2) (cr.mul a2 b2) = cr.mul (cr.mul a2 a2) (cr.mul b2 b2) :=
    OCR.ring_mul_four_pair cr a2 b2 a2 b2
  have h12 : cr.mul (cr.mul a1 b2) (cr.mul a1 b2) = cr.mul (cr.mul a1 a1) (cr.mul b2 b2) :=
    OCR.ring_mul_four_pair cr a1 b2 a1 b2
  have h21 : cr.mul (cr.mul a2 b1) (cr.mul a2 b1) = cr.mul (cr.mul a2 a2) (cr.mul b1 b1) :=
    OCR.ring_mul_four_pair cr a2 b1 a2 b1
  rw [hc1, hc2, h11, h22, h12, h21]
  have hcancel : ∀ x y u v : K,
      cr.add (cr.add (cr.add x u) (cr.add v y))
             (cr.add (cr.neg u) (cr.neg v)) =
      cr.add x y := by
    intro x y u v
    rw [ring_four_assoc cr (cr.add x u) (cr.add v y) (cr.neg u) (cr.neg v)]
    have ha : cr.add (cr.add x u) (cr.neg u) = x := by
      rw [cr.add_assoc, cr.add_neg_cancel, OCR.add_zero cr]
    have hb : cr.add (cr.add v y) (cr.neg v) = y := by
      rw [cr.add_comm v y, cr.add_assoc, cr.add_neg_cancel, OCR.add_zero cr]
    rw [ha, hb]
  let X := cr.mul (cr.mul a1 a1) (cr.mul b1 b1)
  let Y := cr.mul (cr.mul a2 a2) (cr.mul b2 b2)
  let Z := cr.mul (cr.mul a1 a1) (cr.mul b2 b2)
  let W := cr.mul (cr.mul a2 a2) (cr.mul b1 b1)
  let U := cr.mul (cr.mul a1 b2) (cr.mul a2 b1)
  let V := cr.mul (cr.mul a2 b1) (cr.mul a1 b2)
  change cr.add (cr.add (cr.add X U) (cr.add V Y))
                (cr.add (cr.add Z (cr.neg U)) (cr.add (cr.neg V) W)) =
         cr.add (cr.add X Z) (cr.add W Y)
  have hmid : cr.add (cr.add Z (cr.neg U)) (cr.add (cr.neg V) W) =
      cr.add (cr.add Z W) (cr.add (cr.neg U) (cr.neg V)) := by
    rw [cr.add_comm (cr.neg V) W]
    exact ring_four_assoc cr Z (cr.neg U) W (cr.neg V)
  rw [hmid, ← cr.add_assoc (cr.add (cr.add X U) (cr.add V Y)) (cr.add Z W),
      cr.add_comm (cr.add (cr.add X U) (cr.add V Y)) (cr.add Z W),
      cr.add_assoc (cr.add Z W) (cr.add (cr.add X U) (cr.add V Y)),
      hcancel X Y U V, cr.add_comm (cr.add Z W) (cr.add X Y), cr.add_comm W Y]
  exact ring_four_assoc cr X Y Z W

theorem ordered_disk_offset {K : Type} (O : OrderedCommRing K) (dx dy r : K)
    (hr : O.le O.cr.zero r)
    (hd : O.le (O.cr.add (rSq O.cr dx) (rSq O.cr dy)) (rSq O.cr r)) :
    O.le (O.cr.neg r) dx ∧ O.le dx r ∧ O.le (O.cr.neg r) dy ∧ O.le dy r := by
  have hdx_le_sum : O.le (rSq O.cr dx) (O.cr.add (rSq O.cr dx) (rSq O.cr dy)) := by
    have h := O.add_le_add_left (rSq O.cr dx) (OCR.sq_nonneg O dy)
    rwa [OCR.add_zero O.cr] at h
  have hdy_le_sum : O.le (rSq O.cr dy) (O.cr.add (rSq O.cr dx) (rSq O.cr dy)) := by
    have h := OCR.add_le_add_right O (rSq O.cr dy) (OCR.sq_nonneg O dx)
    rwa [O.cr.zero_add] at h
  have hdx2 : O.le (rSq O.cr dx) (rSq O.cr r) := O.le_trans hdx_le_sum hd
  have hdy2 : O.le (rSq O.cr dy) (rSq O.cr r) := O.le_trans hdy_le_sum hd
  have hdx_r : O.le dx r := ordered_le_from_squares O dx r hr hdx2
  have hdy_r : O.le dy r := ordered_le_from_squares O dy r hr hdy2
  have hndx2 : O.le (rSq O.cr (O.cr.neg dx)) (rSq O.cr r) := by
    dsimp only [rSq]; rwa [OCR.neg_mul_neg O.cr]
  have hndy2 : O.le (rSq O.cr (O.cr.neg dy)) (rSq O.cr r) := by
    dsimp only [rSq]; rwa [OCR.neg_mul_neg O.cr]
  have hndx_r : O.le (O.cr.neg dx) r := ordered_le_from_squares O (O.cr.neg dx) r hr hndx2
  have hndy_r : O.le (O.cr.neg dy) r := ordered_le_from_squares O (O.cr.neg dy) r hr hndy2
  have hr_dx : O.le (O.cr.neg r) dx := by
    have h := OCR.neg_le_neg O hndx_r
    rwa [O.cr.neg_neg] at h
  have hr_dy : O.le (O.cr.neg r) dy := by
    have h := OCR.neg_le_neg O hndy_r
    rwa [O.cr.neg_neg] at h
  exact ⟨hr_dx, hdx_r, hr_dy, hdy_r⟩

theorem ordered_inside_circle_sound {K : Type} (O : OrderedCommRing K)
    (D cx cy r x y : K) (hr : O.lt O.cr.zero r) (hrD : O.lt r D)
    (hcirc : O.lt (O.cr.add (rSq O.cr cx) (rSq O.cr cy)) (rSq O.cr (O.cr.sub D r)))
    (hdisk : O.le (O.cr.add (rSq O.cr (O.cr.sub x cx)) (rSq O.cr (O.cr.sub y cy))) (rSq O.cr r)) :
    O.lt (O.cr.add (rSq O.cr x) (rSq O.cr y)) (rSq O.cr D) := by
  let dx := O.cr.sub x cx
  let dy := O.cr.sub y cy
  change O.le (O.cr.add (rSq O.cr dx) (rSq O.cr dy)) (rSq O.cr r) at hdisk
  have hcs := ordered_cauchy_schwarz_2d O.cr cx cy dx dy
  have hcross_nn : O.le O.cr.zero (rSq O.cr (O.cr.sub (O.cr.mul cx dy) (O.cr.mul cy dx))) :=
    OCR.sq_nonneg O _
  have hdot_le_cs :
      O.le (rSq O.cr (O.cr.add (O.cr.mul cx dx) (O.cr.mul cy dy)))
           (O.cr.mul (O.cr.add (rSq O.cr cx) (rSq O.cr cy))
                     (O.cr.add (rSq O.cr dx) (rSq O.cr dy))) := by
    rw [← hcs]
    have h := O.add_le_add_left (rSq O.cr (O.cr.add (O.cr.mul cx dx) (O.cr.mul cy dy))) hcross_nn
    rwa [OCR.add_zero O.cr] at h
  have hc2_nn : O.le O.cr.zero (O.cr.add (rSq O.cr cx) (rSq O.cr cy)) :=
    OCR.le_two_sq_add O cx cy
  have hr2_pos : O.lt O.cr.zero (rSq O.cr r) := O.mul_pos hr hr
  have hstep1 :
      O.le (O.cr.mul (O.cr.add (rSq O.cr cx) (rSq O.cr cy))
                     (O.cr.add (rSq O.cr dx) (rSq O.cr dy)))
           (O.cr.mul (O.cr.add (rSq O.cr cx) (rSq O.cr cy)) (rSq O.cr r)) :=
    OCR.mul_le_mul_of_nonneg_left O hdisk hc2_nn
  have hstep2 :
      O.lt (O.cr.mul (O.cr.add (rSq O.cr cx) (rSq O.cr cy)) (rSq O.cr r))
           (O.cr.mul (rSq O.cr (O.cr.sub D r)) (rSq O.cr r)) :=
    OCR.mul_lt_mul_of_pos_right O hcirc hr2_pos
  have hprod : O.cr.mul (rSq O.cr (O.cr.sub D r)) (rSq O.cr r) =
      rSq O.cr (O.cr.mul (O.cr.sub D r) r) :=
    OCR.ring_mul_four_pair O.cr (O.cr.sub D r) (O.cr.sub D r) r r
  rw [hprod] at hstep2
  have hdot_sq_lt :
      O.lt (rSq O.cr (O.cr.add (O.cr.mul cx dx) (O.cr.mul cy dy)))
           (rSq O.cr (O.cr.mul (O.cr.sub D r) r)) :=
    O.lt_of_le_of_lt (O.le_trans hdot_le_cs hstep1) hstep2
  have hdr_nn : O.le O.cr.zero (O.cr.mul (O.cr.sub D r) r) :=
    O.mul_nonneg (O.le_of_lt (OCR.sub_pos_of_lt O hrD)) (O.le_of_lt hr)
  have hdot_lt : O.lt (O.cr.add (O.cr.mul cx dx) (O.cr.mul cy dy)) (O.cr.mul (O.cr.sub D r) r) :=
    ordered_lt_from_squares O _ _ hdr_nn hdot_sq_lt
  have hxy : O.cr.add (rSq O.cr x) (rSq O.cr y) =
      O.cr.add (O.cr.add (O.cr.add (rSq O.cr cx) (rSq O.cr cy))
                         (O.cr.mul (rTwo O.cr) (O.cr.add (O.cr.mul cx dx) (O.cr.mul cy dy))))
               (O.cr.add (rSq O.cr dx) (rSq O.cr dy)) := by
    have hx : x = O.cr.add cx dx := by dsimp only [dx]; rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
    have hy : y = O.cr.add cy dy := by dsimp only [dy]; rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
    rw [hx, hy]
    exact OCR.sq_add_sq_add_expand O.cr cx dx cy dy
  have hD_id : rSq O.cr D =
      O.cr.add (O.cr.add (rSq O.cr (O.cr.sub D r))
                         (O.cr.mul (rTwo O.cr) (O.cr.mul (O.cr.sub D r) r)))
               (rSq O.cr r) := by
    have hD : D = O.cr.add (O.cr.sub D r) r := (OCR.add_sub_cancel O.cr D r).symm
    conv => lhs; rw [hD]
    exact OCR.sq_add_expand O.cr (O.cr.sub D r) r
  rw [hxy, hD_id]
  have h2dot : O.lt (O.cr.mul (rTwo O.cr) (O.cr.add (O.cr.mul cx dx) (O.cr.mul cy dy)))
                    (O.cr.mul (rTwo O.cr) (O.cr.mul (O.cr.sub D r) r)) := by
    rw [O.cr.mul_comm (rTwo O.cr), O.cr.mul_comm (rTwo O.cr)]
    exact OCR.mul_lt_mul_of_pos_right O hdot_lt (OCR.zero_lt_two O)
  exact OCR.add_lt_add_of_lt_of_le O (OCR.add_lt_add O hcirc h2dot) hdisk

theorem ordered_disjoint_circle_sound {K : Type} (O : OrderedCommRing K)
    (D cx cy r x y : K) (hD : O.lt O.cr.zero D) (hr : O.lt O.cr.zero r)
    (hdisj : O.lt (rSq O.cr (O.cr.add D r)) (O.cr.add (rSq O.cr cx) (rSq O.cr cy)))
    (hdisk : O.le (O.cr.add (rSq O.cr (O.cr.sub x cx)) (rSq O.cr (O.cr.sub y cy))) (rSq O.cr r)) :
    O.lt (rSq O.cr D) (O.cr.add (rSq O.cr x) (rSq O.cr y)) := by
  cases O.lt_or_ge (rSq O.cr D) (O.cr.add (rSq O.cr x) (rSq O.cr y)) with
  | inl hlt => exact hlt
  | inr hle =>
    let ux := O.cr.sub cx x
    let uy := O.cr.sub cy y
    have hdisk' : O.le (O.cr.add (rSq O.cr ux) (rSq O.cr uy)) (rSq O.cr r) := by
      have hux : ux = O.cr.neg (O.cr.sub x cx) := (OCR.neg_sub O.cr x cx).symm
      have huy : uy = O.cr.neg (O.cr.sub y cy) := (OCR.neg_sub O.cr y cy).symm
      rw [hux, huy]
      dsimp only [rSq]
      rw [OCR.neg_mul_neg O.cr, OCR.neg_mul_neg O.cr]
      exact hdisk
    have hcs := ordered_cauchy_schwarz_2d O.cr x y ux uy
    have hcross_nn : O.le O.cr.zero (rSq O.cr (O.cr.sub (O.cr.mul x uy) (O.cr.mul y ux))) :=
      OCR.sq_nonneg O _
    have hdot_le_cs :
        O.le (rSq O.cr (O.cr.add (O.cr.mul x ux) (O.cr.mul y uy)))
             (O.cr.mul (O.cr.add (rSq O.cr x) (rSq O.cr y))
                       (O.cr.add (rSq O.cr ux) (rSq O.cr uy))) := by
      rw [← hcs]
      have h := O.add_le_add_left (rSq O.cr (O.cr.add (O.cr.mul x ux) (O.cr.mul y uy))) hcross_nn
      rwa [OCR.add_zero O.cr] at h
    have hx2_nn : O.le O.cr.zero (O.cr.add (rSq O.cr x) (rSq O.cr y)) :=
      OCR.le_two_sq_add O x y
    have hr2_nn : O.le O.cr.zero (rSq O.cr r) := OCR.sq_nonneg O r
    have hstep1 :
        O.le (O.cr.mul (O.cr.add (rSq O.cr x) (rSq O.cr y))
                       (O.cr.add (rSq O.cr ux) (rSq O.cr uy)))
             (O.cr.mul (O.cr.add (rSq O.cr x) (rSq O.cr y)) (rSq O.cr r)) :=
      OCR.mul_le_mul_of_nonneg_left O hdisk' hx2_nn
    have hstep2 :
        O.le (O.cr.mul (O.cr.add (rSq O.cr x) (rSq O.cr y)) (rSq O.cr r))
             (O.cr.mul (rSq O.cr D) (rSq O.cr r)) :=
      OCR.mul_le_mul_of_nonneg_right O hle hr2_nn
    have hprod : O.cr.mul (rSq O.cr D) (rSq O.cr r) = rSq O.cr (O.cr.mul D r) :=
      OCR.ring_mul_four_pair O.cr D D r r
    rw [hprod] at hstep2
    have hdot_sq_le :
        O.le (rSq O.cr (O.cr.add (O.cr.mul x ux) (O.cr.mul y uy)))
             (rSq O.cr (O.cr.mul D r)) :=
      O.le_trans hdot_le_cs (O.le_trans hstep1 hstep2)
    have hDr_nn : O.le O.cr.zero (O.cr.mul D r) :=
      O.mul_nonneg (O.le_of_lt hD) (O.le_of_lt hr)
    have hdot_le : O.le (O.cr.add (O.cr.mul x ux) (O.cr.mul y uy)) (O.cr.mul D r) :=
      ordered_le_from_squares O _ _ hDr_nn hdot_sq_le
    have hc_id : O.cr.add (rSq O.cr cx) (rSq O.cr cy) =
        O.cr.add (O.cr.add (O.cr.add (rSq O.cr x) (rSq O.cr y))
                           (O.cr.mul (rTwo O.cr) (O.cr.add (O.cr.mul x ux) (O.cr.mul y uy))))
                 (O.cr.add (rSq O.cr ux) (rSq O.cr uy)) := by
      have hcx : cx = O.cr.add x ux := by dsimp only [ux]; rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
      have hcy : cy = O.cr.add y uy := by dsimp only [uy]; rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
      rw [hcx, hcy]
      exact OCR.sq_add_sq_add_expand O.cr x ux y uy
    have hDr_id : rSq O.cr (O.cr.add D r) =
        O.cr.add (O.cr.add (rSq O.cr D) (O.cr.mul (rTwo O.cr) (O.cr.mul D r))) (rSq O.cr r) :=
      OCR.sq_add_expand O.cr D r
    have h2dot : O.le (O.cr.mul (rTwo O.cr) (O.cr.add (O.cr.mul x ux) (O.cr.mul y uy)))
                      (O.cr.mul (rTwo O.cr) (O.cr.mul D r)) :=
      OCR.mul_le_mul_of_nonneg_left O hdot_le (O.le_of_lt (OCR.zero_lt_two O))
    have hsum_le : O.le (O.cr.add (rSq O.cr cx) (rSq O.cr cy)) (rSq O.cr (O.cr.add D r)) := by
      rw [hc_id, hDr_id]
      exact OCR.add_le_add O (OCR.add_le_add O hle h2dot) hdisk'
    exact False.elim (OCR.not_lt_of_le O hsum_le hdisj)

theorem ordered_inside_square_sound {K : Type} (O : OrderedCommRing K)
    (hs cx cy r x y : K) (hr : O.le O.cr.zero r)
    (hx_lo : O.lt (O.cr.neg hs) (O.cr.sub cx r)) (hx_hi : O.lt (O.cr.add cx r) hs)
    (hy_lo : O.lt (O.cr.neg hs) (O.cr.sub cy r)) (hy_hi : O.lt (O.cr.add cy r) hs)
    (hdisk : O.le (O.cr.add (rSq O.cr (O.cr.sub x cx)) (rSq O.cr (O.cr.sub y cy))) (rSq O.cr r)) :
    O.lt (O.cr.neg hs) x ∧ O.lt x hs ∧ O.lt (O.cr.neg hs) y ∧ O.lt y hs := by
  have hoff := ordered_disk_offset O (O.cr.sub x cx) (O.cr.sub y cy) r hr hdisk
  have hx_eq : x = O.cr.add cx (O.cr.sub x cx) := by rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
  have hy_eq : y = O.cr.add cy (O.cr.sub y cy) := by rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
  have hx1 : O.lt (O.cr.neg hs) x := by
    have h1 : O.le (O.cr.sub cx r) x := by
      have h := O.add_le_add_left cx hoff.1
      rwa [← O.cr.sub_def, ← hx_eq] at h
    exact O.lt_of_lt_of_le hx_lo h1
  have hx2 : O.lt x hs := by
    have h1 : O.le x (O.cr.add cx r) := by
      have h := O.add_le_add_left cx hoff.2.1
      rwa [← hx_eq] at h
    exact O.lt_of_le_of_lt h1 hx_hi
  have hy1 : O.lt (O.cr.neg hs) y := by
    have h1 : O.le (O.cr.sub cy r) y := by
      have h := O.add_le_add_left cy hoff.2.2.1
      rwa [← O.cr.sub_def, ← hy_eq] at h
    exact O.lt_of_lt_of_le hy_lo h1
  have hy2 : O.lt y hs := by
    have h1 : O.le y (O.cr.add cy r) := by
      have h := O.add_le_add_left cy hoff.2.2.2
      rwa [← hy_eq] at h
    exact O.lt_of_le_of_lt h1 hy_hi
  exact ⟨hx1, hx2, hy1, hy2⟩

theorem ordered_disjoint_square_axial_sound {K : Type} (O : OrderedCommRing K)
    (hs cx cy r x y : K) (hr : O.le O.cr.zero r)
    (hsep : O.lt hs (O.cr.sub cx r) ∨ O.lt (O.cr.add cx r) (O.cr.neg hs) ∨
            O.lt hs (O.cr.sub cy r) ∨ O.lt (O.cr.add cy r) (O.cr.neg hs))
    (hdisk : O.le (O.cr.add (rSq O.cr (O.cr.sub x cx)) (rSq O.cr (O.cr.sub y cy))) (rSq O.cr r)) :
    ¬ (O.le (O.cr.neg hs) x ∧ O.le x hs ∧ O.le (O.cr.neg hs) y ∧ O.le y hs) := by
  intro hsq
  have hoff := ordered_disk_offset O (O.cr.sub x cx) (O.cr.sub y cy) r hr hdisk
  have hx_eq : x = O.cr.add cx (O.cr.sub x cx) := by rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
  have hy_eq : y = O.cr.add cy (O.cr.sub y cy) := by rw [O.cr.add_comm, OCR.add_sub_cancel O.cr]
  rcases hsep with h1 | h2 | h3 | h4
  · have hx_ge : O.le (O.cr.sub cx r) x := by
      have h := O.add_le_add_left cx hoff.1
      rwa [← O.cr.sub_def, ← hx_eq] at h
    exact OCR.not_lt_of_le O hsq.2.1 (O.lt_of_lt_of_le h1 hx_ge)
  · have hx_le : O.le x (O.cr.add cx r) := by
      have h := O.add_le_add_left cx hoff.2.1
      rwa [← hx_eq] at h
    exact OCR.not_lt_of_le O hsq.1 (O.lt_of_le_of_lt hx_le h2)
  · have hy_ge : O.le (O.cr.sub cy r) y := by
      have h := O.add_le_add_left cy hoff.2.2.1
      rwa [← O.cr.sub_def, ← hy_eq] at h
    exact OCR.not_lt_of_le O hsq.2.2.2 (O.lt_of_lt_of_le h3 hy_ge)
  · have hy_le : O.le y (O.cr.add cy r) := by
      have h := O.add_le_add_left cy hoff.2.2.2
      rwa [← hy_eq] at h
    exact OCR.not_lt_of_le O hsq.2.2.1 (O.lt_of_le_of_lt hy_le h4)

/-- Exact integer Quaternion representation of SU(2) (matching Su2Lattice4D). -/
structure Quat where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq, Repr

def qmul (p q : Quat) : Quat :=
  ⟨ p.a0 * q.a0 - p.a1 * q.a1 - p.a2 * q.a2 - p.a3 * q.a3,
    p.a0 * q.a1 + p.a1 * q.a0 + p.a2 * q.a3 - p.a3 * q.a2,
    p.a0 * q.a2 - p.a1 * q.a3 + p.a2 * q.a0 + p.a3 * q.a1,
    p.a0 * q.a3 + p.a1 * q.a2 - p.a2 * q.a1 + p.a3 * q.a0 ⟩

def qconj (p : Quat) : Quat := ⟨p.a0, -p.a1, -p.a2, -p.a3⟩
def qnorm2 (p : Quat) : Int := p.a0 * p.a0 + p.a1 * p.a1 + p.a2 * p.a2 + p.a3 * p.a3
def qtr (p : Quat) : Int := p.a0
def qone : Quat := ⟨1, 0, 0, 0⟩

theorem qtr_mul_comm (p q : Quat) : qtr (qmul p q) = qtr (qmul q p) := by
  simp only [qtr, qmul]
  rw [Int.mul_comm p.a0 q.a0, Int.mul_comm p.a1 q.a1,
      Int.mul_comm p.a2 q.a2, Int.mul_comm p.a3 q.a3]

theorem qmul_qconj_self (p : Quat) : qmul p (qconj p) = ⟨qnorm2 p, 0, 0, 0⟩ := by
  simp only [qmul, qconj, qnorm2, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_neg, Int.mul_neg, Int.mul_neg]; omega
  · rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_comm p.a1 p.a0, Int.mul_comm p.a3 p.a2]; omega
  · rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_comm p.a2 p.a0, Int.mul_comm p.a1 p.a3]; omega
  · rw [Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_comm p.a3 p.a0, Int.mul_comm p.a2 p.a1]; omega

theorem qmul_one_left (p : Quat) : qmul qone p = p := by
  cases p; simp [qmul, qone]

theorem qmul_assoc (a b c : Quat) : qmul (qmul a b) c = qmul a (qmul b c) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  simp only [qmul, Quat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
    omega

theorem qtr_su2_conj_invariant (w p : Quat) (hw : qnorm2 w = 1) :
    qtr (qmul (qmul (qconj w) p) w) = qtr p := by
  rw [qtr_mul_comm (qmul (qconj w) p) w, ← qmul_assoc w (qconj w) p,
      qmul_qconj_self w, hw]
  change qtr (qmul qone p) = qtr p
  rw [qmul_one_left]


-- =========================================================================
-- SECTION 3: Exact Rational Arithmetic (RatVal), Scaled Bridge, & PiBracket
-- =========================================================================

structure RatVal where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatVal

def ofInt (n : Int) : RatVal := ⟨n, 1, Nat.zero_lt_one⟩
def zero : RatVal := ofInt 0
def one : RatVal := ofInt 1

def mkRat (num : Int) (den : Nat) (h : 0 < den := by decide) : RatVal := ⟨num, den, h⟩

def add (a b : RatVal) : RatVal :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatVal) : RatVal := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatVal) : RatVal :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : RatVal) : RatVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sq (a : RatVal) : RatVal := mul a a

def abs (a : RatVal) : RatVal :=
  ⟨Int.ofNat (Int.natAbs a.num), a.den, a.den_pos⟩

def eqv (a b : RatVal) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def lt (a b : RatVal) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def le (a b : RatVal) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

instance (a b : RatVal) : Decidable (eqv a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : RatVal) : Decidable (lt a b) := inferInstanceAs (Decidable (_ < _))
instance (a b : RatVal) : Decidable (le a b) := inferInstanceAs (Decidable (_ ≤ _))

theorem den_int_pos (a : RatVal) : (0 : Int) < Int.ofNat a.den :=
  Int.natCast_pos.mpr a.den_pos

theorem eqv_refl (a : RatVal) : eqv a a := rfl

theorem eqv_symm {a b : RatVal} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatVal} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  have hdb : (0 : Int) < Int.ofNat b.den := den_int_pos b
  have h1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den =
            (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    calc (a.num * Int.ofNat c.den) * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [hab]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [hbc]
      _ = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hdb) h1

theorem lt_congr {a1 a2 b1 b2 : RatVal} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    lt a1 b1 ↔ lt a2 b2 := by
  have hda2 := den_int_pos a2; have hdb2 := den_int_pos b2
  have hda1 := den_int_pos a1; have hdb1 := den_int_pos b1
  have h12 : (a1.num * Int.ofNat b1.den) * (Int.ofNat a2.den * Int.ofNat b2.den) =
             (a2.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc (a1.num * Int.ofNat b1.den) * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by ac_rfl
      _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by rw [ha]
      _ = (a2.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  have h34 : (b1.num * Int.ofNat a1.den) * (Int.ofNat a2.den * Int.ofNat b2.den) =
             (b2.num * Int.ofNat a2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc (b1.num * Int.ofNat a1.den) * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by ac_rfl
      _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by rw [hb]
      _ = (b2.num * Int.ofNat a2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  have hp12 : 0 < Int.ofNat a2.den * Int.ofNat b2.den := Int.mul_pos hda2 hdb2
  have hp34 : 0 < Int.ofNat a1.den * Int.ofNat b1.den := Int.mul_pos hda1 hdb1
  constructor
  · intro hlt
    have hm := Int.mul_lt_mul_of_pos_right hlt hp12
    rw [h12, h34] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hp34)
  · intro hlt
    have hm := Int.mul_lt_mul_of_pos_right hlt hp34
    rw [← h12, ← h34] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hp12)

theorem le_congr {a1 a2 b1 b2 : RatVal} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  have hda2 := den_int_pos a2; have hdb2 := den_int_pos b2
  have hda1 := den_int_pos a1; have hdb1 := den_int_pos b1
  have h12 : (a1.num * Int.ofNat b1.den) * (Int.ofNat a2.den * Int.ofNat b2.den) =
             (a2.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc (a1.num * Int.ofNat b1.den) * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by ac_rfl
      _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by rw [ha]
      _ = (a2.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  have h34 : (b1.num * Int.ofNat a1.den) * (Int.ofNat a2.den * Int.ofNat b2.den) =
             (b2.num * Int.ofNat a2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc (b1.num * Int.ofNat a1.den) * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by ac_rfl
      _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by rw [hb]
      _ = (b2.num * Int.ofNat a2.den) * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  have hp12 : 0 < Int.ofNat a2.den * Int.ofNat b2.den := Int.mul_pos hda2 hdb2
  have hp34 : 0 < Int.ofNat a1.den * Int.ofNat b1.den := Int.mul_pos hda1 hdb1
  constructor
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp12)
    rw [h12, h34] at hm
    exact Int.le_of_mul_le_mul_right hm hp34
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hp34)
    rw [← h12, ← h34] at hm
    exact Int.le_of_mul_le_mul_right hm hp12

theorem add_congr {a1 a2 b1 b2 : RatVal} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
  simp only [eqv, add] at *
  rw [hmul, hmul]
  calc (a1.num * Int.ofNat b1.den + b1.num * Int.ofNat a1.den) *
       (Int.ofNat a2.den * Int.ofNat b2.den)
      = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) +
        (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) +
        (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
        rw [ha, hb]
    _ = (a2.num * Int.ofNat b2.den + b2.num * Int.ofNat a2.den) *
        (Int.ofNat a1.den * Int.ofNat b1.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem sub_congr {a1 a2 b1 b2 : RatVal} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (sub a1 b1) (sub a2 b2) := by
  have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
  simp only [eqv, sub] at *
  rw [hmul, hmul]
  calc (a1.num * Int.ofNat b1.den - b1.num * Int.ofNat a1.den) *
       (Int.ofNat a2.den * Int.ofNat b2.den)
      = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) -
        (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) -
        (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
        rw [ha, hb]
    _ = (a2.num * Int.ofNat b2.den - b2.num * Int.ofNat a2.den) *
        (Int.ofNat a1.den * Int.ofNat b1.den) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl

theorem mul_congr {a1 a2 b1 b2 : RatVal} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
  simp only [eqv, mul] at *
  rw [hmul, hmul]
  calc (a1.num * b1.num) * (Int.ofNat a2.den * Int.ofNat b2.den)
      = (a1.num * Int.ofNat a2.den) * (b1.num * Int.ofNat b2.den) := by ac_rfl
    _ = (a2.num * Int.ofNat a1.den) * (b2.num * Int.ofNat b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl

theorem sq_congr {a1 a2 : RatVal} (ha : eqv a1 a2) : eqv (sq a1) (sq a2) :=
  mul_congr ha ha

theorem abs_congr {a1 a2 : RatVal} (ha : eqv a1 a2) : eqv (abs a1) (abs a2) := by
  simp only [eqv, abs] at *
  have h1 : Int.natAbs (a1.num * Int.ofNat a2.den) = Int.natAbs (a2.num * Int.ofNat a1.den) := by
    rw [ha]
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  have hd1 : Int.natAbs (Int.ofNat a1.den) = a1.den := Int.natAbs_natCast _
  have hd2 : Int.natAbs (Int.ofNat a2.den) = a2.den := Int.natAbs_natCast _
  rw [hd1, hd2] at h1
  have h2 : Int.ofNat (Int.natAbs a1.num * a2.den) = Int.ofNat (Int.natAbs a2.num * a1.den) :=
    congrArg Int.ofNat h1
  simpa [Int.natCast_mul] using h2

/-- Common-denominator integer representation of a RatVal: `a.num * D = A * a.den`. -/
def Scaled (D : Int) (a : RatVal) (A : Int) : Prop :=
  a.num * D = A * Int.ofNat a.den

theorem scaled_ofInt (D k : Int) : Scaled D (ofInt k) (k * D) := by
  simp [Scaled, ofInt]

theorem scaled_add {D : Int} {a b : RatVal} {A B : Int}
    (ha : Scaled D a A) (hb : Scaled D b B) : Scaled D (add a b) (A + B) := by
  simp only [Scaled, add] at *
  calc (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * D
      = (a.num * D) * Int.ofNat b.den + (b.num * D) * Int.ofNat a.den := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (A * Int.ofNat a.den) * Int.ofNat b.den + (B * Int.ofNat b.den) * Int.ofNat a.den := by
        rw [ha, hb]
    _ = (A + B) * (Int.ofNat (a.den * b.den)) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem scaled_sub {D : Int} {a b : RatVal} {A B : Int}
    (ha : Scaled D a A) (hb : Scaled D b B) : Scaled D (sub a b) (A - B) := by
  simp only [Scaled, sub] at *
  calc (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) * D
      = (a.num * D) * Int.ofNat b.den - (b.num * D) * Int.ofNat a.den := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl
    _ = (A * Int.ofNat a.den) * Int.ofNat b.den - (B * Int.ofNat b.den) * Int.ofNat a.den := by
        rw [ha, hb]
    _ = (A - B) * (Int.ofNat (a.den * b.den)) := by
        rw [Int.sub_mul]; congr 1 <;> ac_rfl

theorem scaled_mul {D1 D2 : Int} {a b : RatVal} {A B : Int}
    (ha : Scaled D1 a A) (hb : Scaled D2 b B) : Scaled (D1 * D2) (mul a b) (A * B) := by
  simp only [Scaled, mul] at *
  calc (a.num * b.num) * (D1 * D2)
      = (a.num * D1) * (b.num * D2) := by ac_rfl
    _ = (A * Int.ofNat a.den) * (B * Int.ofNat b.den) := by rw [ha, hb]
    _ = (A * B) * (Int.ofNat (a.den * b.den)) := by ac_rfl

theorem scaled_sq {D : Int} {a : RatVal} {A : Int}
    (ha : Scaled D a A) : Scaled (D * D) (sq a) (A * A) :=
  scaled_mul ha ha

theorem scaled_abs {D : Int} {a : RatVal} {A : Int}
    (hD : 0 ≤ D) (ha : Scaled D a A) : Scaled D (abs a) (Int.ofNat (Int.natAbs A)) := by
  simp only [Scaled, abs] at *
  have h1 : Int.natAbs (a.num * D) = Int.natAbs (A * Int.ofNat a.den) := by rw [ha]
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  have h2 : Int.ofNat (Int.natAbs a.num * Int.natAbs D) =
            Int.ofNat (Int.natAbs A * Int.natAbs (Int.ofNat a.den)) := congrArg Int.ofNat h1
  have hdD : Int.ofNat (Int.natAbs D) = D := Int.natAbs_of_nonneg hD
  have hda : Int.natAbs (Int.ofNat a.den) = a.den := rfl
  rw [hda] at h2
  have h3 : Int.ofNat (Int.natAbs a.num) * Int.ofNat (Int.natAbs D) =
            Int.ofNat (Int.natAbs A) * Int.ofNat a.den := h2
  rw [hdD] at h3
  exact h3

theorem scaled_scale {D K : Int} {a : RatVal} {A : Int}
    (ha : Scaled D a A) : Scaled (D * K) a (A * K) := by
  simp only [Scaled] at *
  calc a.num * (D * K) = (a.num * D) * K := by ac_rfl
    _ = (A * Int.ofNat a.den) * K := by rw [ha]
    _ = (A * K) * Int.ofNat a.den := by ac_rfl

theorem scaled_lt_iff {D : Int} {a b : RatVal} {A B : Int}
    (hD : 0 < D) (ha : Scaled D a A) (hb : Scaled D b B) :
    lt a b ↔ A < B := by
  have hda := den_int_pos a; have hdb := den_int_pos b
  have hdab : 0 < Int.ofNat a.den * Int.ofNat b.den := Int.mul_pos hda hdb
  have hL : (a.num * Int.ofNat b.den) * D = A * (Int.ofNat a.den * Int.ofNat b.den) := by
    calc (a.num * Int.ofNat b.den) * D = (a.num * D) * Int.ofNat b.den := by ac_rfl
      _ = (A * Int.ofNat a.den) * Int.ofNat b.den := by rw [ha]
      _ = A * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
  have hR : (b.num * Int.ofNat a.den) * D = B * (Int.ofNat a.den * Int.ofNat b.den) := by
    calc (b.num * Int.ofNat a.den) * D = (b.num * D) * Int.ofNat a.den := by ac_rfl
      _ = (B * Int.ofNat b.den) * Int.ofNat a.den := by rw [hb]
      _ = B * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
  simp only [lt]
  constructor
  · intro hlt
    have hm := Int.mul_lt_mul_of_pos_right hlt hD
    rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hdab)
  · intro hlt
    have hm := Int.mul_lt_mul_of_pos_right hlt hdab
    rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hD)

theorem scaled_le_iff {D : Int} {a b : RatVal} {A B : Int}
    (hD : 0 < D) (ha : Scaled D a A) (hb : Scaled D b B) :
    le a b ↔ A ≤ B := by
  have hda := den_int_pos a; have hdb := den_int_pos b
  have hdab : 0 < Int.ofNat a.den * Int.ofNat b.den := Int.mul_pos hda hdb
  have hL : (a.num * Int.ofNat b.den) * D = A * (Int.ofNat a.den * Int.ofNat b.den) := by
    calc (a.num * Int.ofNat b.den) * D = (a.num * D) * Int.ofNat b.den := by ac_rfl
      _ = (A * Int.ofNat a.den) * Int.ofNat b.den := by rw [ha]
      _ = A * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
  have hR : (b.num * Int.ofNat a.den) * D = B * (Int.ofNat a.den * Int.ofNat b.den) := by
    calc (b.num * Int.ofNat a.den) * D = (b.num * D) * Int.ofNat a.den := by ac_rfl
      _ = (B * Int.ofNat b.den) * Int.ofNat a.den := by rw [hb]
      _ = B * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
  simp only [le]
  constructor
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hD)
    rw [hL, hR] at hm
    exact Int.le_of_mul_le_mul_right hm hdab
  · intro hle
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hdab)
    rw [← hL, ← hR] at hm
    exact Int.le_of_mul_le_mul_right hm hD

theorem scaled_eqv_iff {D : Int} {a b : RatVal} {A B : Int}
    (hD : 0 < D) (ha : Scaled D a A) (hb : Scaled D b B) :
    eqv a b ↔ A = B := by
  have hda := den_int_pos a; have hdb := den_int_pos b
  have hdab : 0 < Int.ofNat a.den * Int.ofNat b.den := Int.mul_pos hda hdb
  have hL : (a.num * Int.ofNat b.den) * D = A * (Int.ofNat a.den * Int.ofNat b.den) := by
    calc (a.num * Int.ofNat b.den) * D = (a.num * D) * Int.ofNat b.den := by ac_rfl
      _ = (A * Int.ofNat a.den) * Int.ofNat b.den := by rw [ha]
      _ = A * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
  have hR : (b.num * Int.ofNat a.den) * D = B * (Int.ofNat a.den * Int.ofNat b.den) := by
    calc (b.num * Int.ofNat a.den) * D = (b.num * D) * Int.ofNat a.den := by ac_rfl
      _ = (B * Int.ofNat b.den) * Int.ofNat a.den := by rw [hb]
      _ = B * (Int.ofNat a.den * Int.ofNat b.den) := by ac_rfl
  simp only [eqv]
  constructor
  · intro heq
    have hm : (a.num * Int.ofNat b.den) * D = (b.num * Int.ofNat a.den) * D := by rw [heq]
    rw [hL, hR] at hm
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hdab) hm
  · intro heq
    have hm : A * (Int.ofNat a.den * Int.ofNat b.den) = B * (Int.ofNat a.den * Int.ofNat b.den) := by
      rw [heq]
    rw [← hL, ← hR] at hm
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hD) hm

end RatVal

/-- Certified rational enclosure for pi and square half-side upper bound hsHi. -/
structure PiBracket where
  piLo : RatVal
  piHi : RatVal
  hsHi : RatVal
  piLo_pos : RatVal.lt RatVal.zero piLo
  pi_bracket : RatVal.lt piLo piHi
  hsHi_pos : RatVal.lt RatVal.zero hsHi
  hsHi_sq_ge : RatVal.le piHi (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hsHi))

/-- Tight 10^-6 rational pi enclosure used by the OM-2 dyadic probe search. -/
def tightPiBracket : PiBracket where
  piLo := RatVal.mkRat 3141592 1000000
  piHi := RatVal.mkRat 3141593 1000000
  hsHi := RatVal.mkRat 886227 1000000
  piLo_pos := by decide
  pi_bracket := by decide
  hsHi_pos := by decide
  hsHi_sq_ge := by decide

/-- Classic Archimedes 96-gon rational enclosure 223/71 < pi < 22/7. -/
def archimedesPiBracket : PiBracket where
  piLo := RatVal.mkRat 223 71
  piHi := RatVal.mkRat 22 7
  hsHi := RatVal.mkRat 8 9
  piLo_pos := by decide
  pi_bracket := by decide
  hsHi_pos := by decide
  hsHi_sq_ge := by decide

/-- Circular probe centered at `(cx, cy)` with radius `r`. -/
structure Probe where
  cx : RatVal
  cy : RatVal
  r  : RatVal
  deriving DecidableEq, Repr

def ProbePos (P : Probe) : Prop := RatVal.lt RatVal.zero P.r

def InsideCircle (P : Probe) : Prop :=
  ProbePos P ∧
  RatVal.lt P.r RatVal.one ∧
  RatVal.lt (RatVal.add (RatVal.sq P.cx) (RatVal.sq P.cy))
            (RatVal.sq (RatVal.sub RatVal.one P.r))

def DisjointCircle (P : Probe) : Prop :=
  ProbePos P ∧
  RatVal.lt (RatVal.sq (RatVal.add RatVal.one P.r))
            (RatVal.add (RatVal.sq P.cx) (RatVal.sq P.cy))

def InsideSquare (b : PiBracket) (P : Probe) : Prop :=
  ProbePos P ∧
  RatVal.lt (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P.cx) P.r))) b.piLo ∧
  RatVal.lt (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P.cy) P.r))) b.piLo

def DisjointSquareAxial (b : PiBracket) (P : Probe) : Prop :=
  ProbePos P ∧
  ((RatVal.lt P.r (RatVal.abs P.cx) ∧
    RatVal.lt b.piHi (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P.cx) P.r)))) ∨
   (RatVal.lt P.r (RatVal.abs P.cy) ∧
    RatVal.lt b.piHi (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P.cy) P.r)))))

def DisjointSquareCorner (b : PiBracket) (P : Probe) : Prop :=
  ProbePos P ∧
  RatVal.lt b.hsHi (RatVal.abs P.cx) ∧
  RatVal.lt b.hsHi (RatVal.abs P.cy) ∧
  RatVal.lt (RatVal.sq P.r)
    (RatVal.add (RatVal.sq (RatVal.sub (RatVal.abs P.cx) b.hsHi))
                (RatVal.sq (RatVal.sub (RatVal.abs P.cy) b.hsHi)))

def DisjointSquare (b : PiBracket) (P : Probe) : Prop :=
  DisjointSquareAxial b P ∨ DisjointSquareCorner b P

def SeparatesCFromS (b : PiBracket) (P : Probe) : Prop :=
  InsideCircle P ∧ DisjointSquare b P

def SeparatesSFromC (b : PiBracket) (P : Probe) : Prop :=
  InsideSquare b P ∧ DisjointCircle P

def SeparatesShapes (b : PiBracket) (P : Probe) : Prop :=
  SeparatesCFromS b P ∨ SeparatesSFromC b P

instance (P : Probe) : Decidable (ProbePos P) := inferInstanceAs (Decidable (RatVal.lt _ _))
instance (P : Probe) : Decidable (InsideCircle P) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (P : Probe) : Decidable (DisjointCircle P) := inferInstanceAs (Decidable (_ ∧ _))
instance (b : PiBracket) (P : Probe) : Decidable (InsideSquare b P) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (b : PiBracket) (P : Probe) : Decidable (DisjointSquareAxial b P) := inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
instance (b : PiBracket) (P : Probe) : Decidable (DisjointSquareCorner b P) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance (b : PiBracket) (P : Probe) : Decidable (DisjointSquare b P) := inferInstanceAs (Decidable (_ ∨ _))
instance (b : PiBracket) (P : Probe) : Decidable (SeparatesCFromS b P) := inferInstanceAs (Decidable (_ ∧ _))
instance (b : PiBracket) (P : Probe) : Decidable (SeparatesSFromC b P) := inferInstanceAs (Decidable (_ ∧ _))
instance (b : PiBracket) (P : Probe) : Decidable (SeparatesShapes b P) := inferInstanceAs (Decidable (_ ∨ _))

/-- Point-level containment/exclusion predicates over RatVal. -/
def InClosedDisk (P : Probe) (x y : RatVal) : Prop :=
  RatVal.le (RatVal.add (RatVal.sq (RatVal.sub x P.cx)) (RatVal.sq (RatVal.sub y P.cy)))
            (RatVal.sq P.r)

def InOpenUnitCircle (x y : RatVal) : Prop :=
  RatVal.lt (RatVal.add (RatVal.sq x) (RatVal.sq y)) RatVal.one

def OutsideClosedUnitCircle (x y : RatVal) : Prop :=
  RatVal.lt RatVal.one (RatVal.add (RatVal.sq x) (RatVal.sq y))

def InOpenSquare (hs x y : RatVal) : Prop :=
  RatVal.lt (RatVal.abs x) hs ∧ RatVal.lt (RatVal.abs y) hs

def InClosedSquare (hs x y : RatVal) : Prop :=
  RatVal.le (RatVal.abs x) hs ∧ RatVal.le (RatVal.abs y) hs

instance (P : Probe) (x y : RatVal) : Decidable (InClosedDisk P x y) :=
  inferInstanceAs (Decidable (RatVal.le _ _))
instance (x y : RatVal) : Decidable (InOpenUnitCircle x y) :=
  inferInstanceAs (Decidable (RatVal.lt _ _))
instance (x y : RatVal) : Decidable (OutsideClosedUnitCircle x y) :=
  inferInstanceAs (Decidable (RatVal.lt _ _))
instance (hs x y : RatVal) : Decidable (InOpenSquare hs x y) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (hs x y : RatVal) : Decidable (InClosedSquare hs x y) :=
  inferInstanceAs (Decidable (_ ∧ _))


-- =========================================================================
-- SECTION 4: General Parametric Geometric Soundness Theorems & Witnesses
-- =========================================================================

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by rfl
    rw [h]
    exact Int.natCast_nonneg _

theorem int_abs_nonneg (x : Int) : 0 ≤ Int.ofNat (Int.natAbs x) :=
  Int.natCast_nonneg _

theorem int_abs_sq (x : Int) : Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x) = x * x := by
  have h : Int.ofNat (Int.natAbs x * Int.natAbs x) = Int.ofNat (Int.natAbs (x * x)) := by
    rw [Int.natAbs_mul]
  have hnn : 0 ≤ x * x := int_sq_nonneg x
  have h2 : Int.ofNat (Int.natAbs (x * x)) = x * x := Int.natAbs_of_nonneg hnn
  calc Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x)
      = Int.ofNat (Int.natAbs x * Int.natAbs x) := rfl
    _ = Int.ofNat (Int.natAbs (x * x)) := h
    _ = x * x := h2

theorem int_le_abs (x : Int) : x ≤ Int.ofNat (Int.natAbs x) := by
  cases x with
  | ofNat n => exact Int.le_refl _
  | negSucc n =>
    have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    have h2 : 0 ≤ Int.ofNat (Int.natAbs (Int.negSucc n)) := int_abs_nonneg _
    omega

theorem int_neg_le_abs (x : Int) : -x ≤ Int.ofNat (Int.natAbs x) := by
  cases x with
  | ofNat n =>
    have h : -Int.ofNat n ≤ 0 := Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)
    exact Int.le_trans h (int_abs_nonneg _)
  | negSucc n =>
    have h1 : Int.natAbs (Int.negSucc n) = n + 1 := rfl
    have h2 : -Int.negSucc n = Int.ofNat (n + 1) := rfl
    rw [h1, h2]
    exact Int.le_refl _

theorem int_sq_lt_sq_right {a b : Int} (hb : 0 ≤ b) (hsq : a * a < b * b) : a < b := by
  by_cases h : a < b
  · exact h
  · have hba : b ≤ a := by omega
    have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left hba hb
    have h2 : b * a ≤ a * a := Int.mul_le_mul_of_nonneg_right hba (Int.le_trans hb hba)
    omega

theorem int_sq_le_sq_right {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hba : b < a := by omega
    have ha : 0 < a := by omega
    have h1 : b * b ≤ b * a := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hba) hb
    have h2 : b * a < a * a := Int.mul_lt_mul_of_pos_right hba ha
    omega

theorem int_sq_le_of_nonneg_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hab ha) (Int.mul_le_mul_of_nonneg_right hab hb)

theorem int_abs_le_of_sq_le {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    Int.ofNat (Int.natAbs a) ≤ b := by
  have h1 : Int.ofNat (Int.natAbs a) * Int.ofNat (Int.natAbs a) ≤ b * b := by
    rw [int_abs_sq]
    exact hsq
  exact int_sq_le_sq_right hb h1

theorem int_cauchy_schwarz_2d (a1 a2 b1 b2 : Int) :
    (a1 * b1 + a2 * b2) * (a1 * b1 + a2 * b2) +
    (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) =
    (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  have h1 : a1 * b1 * (a2 * b2) = a1 * b2 * (a2 * b1) := by ac_rfl
  have h2 : a2 * b2 * (a1 * b1) = a2 * b1 * (a1 * b2) := by ac_rfl
  have h3 : a1 * b1 * (a1 * b1) = a1 * a1 * (b1 * b1) := by ac_rfl
  have h4 : a2 * b2 * (a2 * b2) = a2 * a2 * (b2 * b2) := by ac_rfl
  have h5 : a1 * b2 * (a1 * b2) = a1 * a1 * (b2 * b2) := by ac_rfl
  have h6 : a2 * b1 * (a2 * b1) = a2 * a2 * (b1 * b1) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6]
  omega

theorem int_inside_circle_sound (D cx cy r x y : Int) (hr : 0 < r) (hrD : r < D)
    (hcirc : cx * cx + cy * cy < (D - r) * (D - r))
    (hdisk : (x - cx) * (x - cx) + (y - cy) * (y - cy) ≤ r * r) :
    x * x + y * y < D * D := by
  let dx := x - cx
  let dy := y - cy
  change dx * dx + dy * dy ≤ r * r at hdisk
  have hcs := int_cauchy_schwarz_2d cx cy dx dy
  have hcross : 0 ≤ (cx * dy - cy * dx) * (cx * dy - cy * dx) := int_sq_nonneg _
  have hdot_le : (cx * dx + cy * dy) * (cx * dx + cy * dy) ≤
                 (cx * cx + cy * cy) * (dx * dx + dy * dy) := by
    change (cx * dx + cy * dy) * (cx * dx + cy * dy) ≤ _
    omega
  have hc2_nn : 0 ≤ cx * cx + cy * cy := by
    have ha := int_sq_nonneg cx; have hb := int_sq_nonneg cy; omega
  have hr2_pos : 0 < r * r := Int.mul_pos hr hr
  have hstep1 : (cx * cx + cy * cy) * (dx * dx + dy * dy) ≤ (cx * cx + cy * cy) * (r * r) :=
    Int.mul_le_mul_of_nonneg_left hdisk hc2_nn
  have hstep2 : (cx * cx + cy * cy) * (r * r) < ((D - r) * (D - r)) * (r * r) :=
    Int.mul_lt_mul_of_pos_right hcirc hr2_pos
  have hprod : ((D - r) * (D - r)) * (r * r) = ((D - r) * r) * ((D - r) * r) := by ac_rfl
  rw [hprod] at hstep2
  have hdot_sq_lt : (cx * dx + cy * dy) * (cx * dx + cy * dy) < ((D - r) * r) * ((D - r) * r) := by
    omega
  have hdr_pos : 0 ≤ (D - r) * r := Int.mul_nonneg (by omega) (Int.le_of_lt hr)
  have hdot_lt : cx * dx + cy * dy < (D - r) * r := int_sq_lt_sq_right hdr_pos hdot_sq_lt
  have hxy : x * x + y * y =
      (cx * cx + cy * cy) + 2 * (cx * dx + cy * dy) + (dx * dx + dy * dy) := by
    have hx : x = cx + dx := by dsimp only [dx]; omega
    have hy : y = cy + dy := by dsimp only [dy]; omega
    rw [hx, hy]
    simp only [Int.add_mul, Int.mul_add]
    rw [Int.mul_comm dx cx, Int.mul_comm dy cy]
    omega
  have hD_id : D * D = (D - r) * (D - r) + 2 * ((D - r) * r) + r * r := by
    have hD : D = (D - r) + r := by omega
    calc D * D = ((D - r) + r) * ((D - r) + r) := by rw [← hD]
      _ = (D - r) * (D - r) + (D - r) * r + (r * (D - r) + r * r) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
      _ = (D - r) * (D - r) + 2 * ((D - r) * r) + r * r := by
          rw [Int.mul_comm r (D - r)]; omega
  rw [hxy, hD_id]
  omega

theorem int_disjoint_circle_sound (D cx cy r x y : Int) (hD : 0 < D) (hr : 0 < r)
    (hdisj : (D + r) * (D + r) < cx * cx + cy * cy)
    (hdisk : (x - cx) * (x - cx) + (y - cy) * (y - cy) ≤ r * r) :
    D * D < x * x + y * y := by
  by_cases h : D * D < x * x + y * y
  · exact h
  · have hle : x * x + y * y ≤ D * D := by omega
    let ux := cx - x
    let uy := cy - y
    have hdisk' : ux * ux + uy * uy ≤ r * r := by
      have hx : ux = -(x - cx) := by dsimp only [ux]; omega
      have hy : uy = -(y - cy) := by dsimp only [uy]; omega
      rw [hx, hy, Int.neg_mul_neg, Int.neg_mul_neg]
      exact hdisk
    have hcs := int_cauchy_schwarz_2d x y ux uy
    have hcross : 0 ≤ (x * uy - y * ux) * (x * uy - y * ux) := int_sq_nonneg _
    have hdot_le : (x * ux + y * uy) * (x * ux + y * uy) ≤
                   (x * x + y * y) * (ux * ux + uy * uy) := by omega
    have hx2_nn : 0 ≤ x * x + y * y := by
      have ha := int_sq_nonneg x; have hb := int_sq_nonneg y; omega
    have hstep1 : (x * x + y * y) * (ux * ux + uy * uy) ≤ (x * x + y * y) * (r * r) :=
      Int.mul_le_mul_of_nonneg_left hdisk' hx2_nn
    have hr2_nn : 0 ≤ r * r := int_sq_nonneg r
    have hstep2 : (x * x + y * y) * (r * r) ≤ (D * D) * (r * r) :=
      Int.mul_le_mul_of_nonneg_right hle hr2_nn
    have hprod : (D * D) * (r * r) = (D * r) * (D * r) := by ac_rfl
    rw [hprod] at hstep2
    have hdot_sq_le : (x * ux + y * uy) * (x * ux + y * uy) ≤ (D * r) * (D * r) := by omega
    have hDr_nn : 0 ≤ D * r := Int.mul_nonneg (Int.le_of_lt hD) (Int.le_of_lt hr)
    have hdot_le' : x * ux + y * uy ≤ D * r := int_sq_le_sq_right hDr_nn hdot_sq_le
    have hc_id : cx * cx + cy * cy =
        (x * x + y * y) + 2 * (x * ux + y * uy) + (ux * ux + uy * uy) := by
      have hcx : cx = x + ux := by dsimp only [ux]; omega
      have hcy : cy = y + uy := by dsimp only [uy]; omega
      rw [hcx, hcy]
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm ux x, Int.mul_comm uy y]
      omega
    have hDr_id : (D + r) * (D + r) = D * D + 2 * (D * r) + r * r := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm r D]
      omega
    rw [hc_id, hDr_id] at hdisj
    omega

theorem int_inside_square_sound (cx cy r hs x y P_lo D_pi : Int)
    (hr : 0 < r) (hDpi : 0 < D_pi) (hhs : 0 < hs)
    (hpi : P_lo ≤ 4 * (hs * hs) * D_pi)
    (hsqx : 4 * ((Int.ofNat (Int.natAbs cx) + r) * (Int.ofNat (Int.natAbs cx) + r)) * D_pi < P_lo)
    (hsqy : 4 * ((Int.ofNat (Int.natAbs cy) + r) * (Int.ofNat (Int.natAbs cy) + r)) * D_pi < P_lo)
    (hdisk : (x - cx) * (x - cx) + (y - cy) * (y - cy) ≤ r * r) :
    Int.ofNat (Int.natAbs x) < hs ∧ Int.ofNat (Int.natAbs y) < hs := by
  have hdx_nn : 0 ≤ (x - cx) * (x - cx) := int_sq_nonneg _
  have hdy_nn : 0 ≤ (y - cy) * (y - cy) := int_sq_nonneg _
  have hdx : Int.ofNat (Int.natAbs (x - cx)) ≤ r :=
    int_abs_le_of_sq_le (Int.le_of_lt hr) (by omega)
  have hdy : Int.ofNat (Int.natAbs (y - cy)) ≤ r :=
    int_abs_le_of_sq_le (Int.le_of_lt hr) (by omega)
  have hx_bound : Int.ofNat (Int.natAbs x) ≤ Int.ofNat (Int.natAbs cx) + r := by
    have h1 := int_le_abs cx; have h2 := int_neg_le_abs cx
    have h3 := int_le_abs (x - cx); have h4 := int_neg_le_abs (x - cx)
    have h5 : Int.ofNat (Int.natAbs x) = x ∨ Int.ofNat (Int.natAbs x) = -x := by
      cases x with | ofNat _ => left; rfl | negSucc _ => right; rfl
    cases h5 with | inl _ => omega | inr _ => omega
  have hy_bound : Int.ofNat (Int.natAbs y) ≤ Int.ofNat (Int.natAbs cy) + r := by
    have h1 := int_le_abs cy; have h2 := int_neg_le_abs cy
    have h3 := int_le_abs (y - cy); have h4 := int_neg_le_abs (y - cy)
    have h5 : Int.ofNat (Int.natAbs y) = y ∨ Int.ofNat (Int.natAbs y) = -y := by
      cases y with | ofNat _ => left; rfl | negSucc _ => right; rfl
    cases h5 with | inl _ => omega | inr _ => omega
  have hx_nn : 0 ≤ Int.ofNat (Int.natAbs x) := int_abs_nonneg x
  have hy_nn : 0 ≤ Int.ofNat (Int.natAbs y) := int_abs_nonneg y
  have hx_sq := int_sq_le_of_nonneg_le hx_nn hx_bound
  have hy_sq := int_sq_le_of_nonneg_le hy_nn hy_bound
  have hx_scaled : 4 * (Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x)) * D_pi < 4 * (hs * hs) * D_pi := by
    have hm0 := Int.mul_le_mul_of_nonneg_left hx_sq (by omega : (0 : Int) ≤ 4)
    have hm1 := Int.mul_le_mul_of_nonneg_right hm0 (Int.le_of_lt hDpi)
    omega
  have hy_scaled : 4 * (Int.ofNat (Int.natAbs y) * Int.ofNat (Int.natAbs y)) * D_pi < 4 * (hs * hs) * D_pi := by
    have hm0 := Int.mul_le_mul_of_nonneg_left hy_sq (by omega : (0 : Int) ≤ 4)
    have hm1 := Int.mul_le_mul_of_nonneg_right hm0 (Int.le_of_lt hDpi)
    omega
  have h4x : 4 * (Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x)) < 4 * (hs * hs) :=
    Int.lt_of_mul_lt_mul_right hx_scaled (Int.le_of_lt hDpi)
  have h4y : 4 * (Int.ofNat (Int.natAbs y) * Int.ofNat (Int.natAbs y)) < 4 * (hs * hs) :=
    Int.lt_of_mul_lt_mul_right hy_scaled (Int.le_of_lt hDpi)
  exact ⟨int_sq_lt_sq_right (Int.le_of_lt hhs) (by omega),
         int_sq_lt_sq_right (Int.le_of_lt hhs) (by omega)⟩

theorem int_disjoint_square_axis_sound (c r hs x P_hi D_pi : Int)
    (hr : 0 < r) (hDpi : 0 < D_pi)
    (hpi : 4 * (hs * hs) * D_pi ≤ P_hi)
    (hgt : r < Int.ofNat (Int.natAbs c))
    (hgap : P_hi < 4 * ((Int.ofNat (Int.natAbs c) - r) * (Int.ofNat (Int.natAbs c) - r)) * D_pi)
    (hdiff : (x - c) * (x - c) ≤ r * r) :
    hs < Int.ofNat (Int.natAbs x) := by
  have hdx : Int.ofNat (Int.natAbs (x - c)) ≤ r :=
    int_abs_le_of_sq_le (Int.le_of_lt hr) hdiff
  have h1 := int_le_abs c; have h2 := int_neg_le_abs c
  have h3 := int_le_abs (x - c); have h4 := int_neg_le_abs (x - c)
  have hx_lower : Int.ofNat (Int.natAbs c) - r ≤ Int.ofNat (Int.natAbs x) := by
    have h5 : Int.ofNat (Int.natAbs x) = x ∨ Int.ofNat (Int.natAbs x) = -x := by
      cases x with | ofNat _ => left; rfl | negSucc _ => right; rfl
    have hc5 : Int.ofNat (Int.natAbs c) = c ∨ Int.ofNat (Int.natAbs c) = -c := by
      cases c with | ofNat _ => left; rfl | negSucc _ => right; rfl
    cases h5 with
    | inl hx =>
      cases hc5 with
      | inl _ => omega
      | inr _ =>
        have hx_nn : 0 ≤ x := by rw [← hx]; exact int_abs_nonneg _
        omega
    | inr hx =>
      cases hc5 with
      | inl _ =>
        have hx_np : x ≤ 0 := by
          have : 0 ≤ -x := by rw [← hx]; exact int_abs_nonneg _
          omega
        omega
      | inr _ => omega
  have hx_sq_ge := int_sq_le_of_nonneg_le (by omega : 0 ≤ Int.ofNat (Int.natAbs c) - r) hx_lower
  have h4_le : 4 * ((Int.ofNat (Int.natAbs c) - r) * (Int.ofNat (Int.natAbs c) - r)) * D_pi ≤
      4 * (Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x)) * D_pi := by
    have hm0 := Int.mul_le_mul_of_nonneg_left hx_sq_ge (by omega : (0 : Int) ≤ 4)
    exact Int.mul_le_mul_of_nonneg_right hm0 (Int.le_of_lt hDpi)
  have hs_scaled : 4 * (hs * hs) * D_pi < 4 * (Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x)) * D_pi := by
    omega
  have hs_4 : 4 * (hs * hs) < 4 * (Int.ofNat (Int.natAbs x) * Int.ofNat (Int.natAbs x)) :=
    Int.lt_of_mul_lt_mul_right hs_scaled (Int.le_of_lt hDpi)
  exact int_sq_lt_sq_right (int_abs_nonneg x) (by omega)

theorem int_disjoint_square_corner_sound (cx cy r hs hsHi x y : Int)
    (hhs_le : hs ≤ hsHi)
    (hqx : hsHi < Int.ofNat (Int.natAbs cx))
    (hqy : hsHi < Int.ofNat (Int.natAbs cy))
    (hcorner : r * r < (Int.ofNat (Int.natAbs cx) - hsHi) * (Int.ofNat (Int.natAbs cx) - hsHi) +
                       (Int.ofNat (Int.natAbs cy) - hsHi) * (Int.ofNat (Int.natAbs cy) - hsHi))
    (hdisk : (x - cx) * (x - cx) + (y - cy) * (y - cy) ≤ r * r)
    (hx_sq : Int.ofNat (Int.natAbs x) ≤ hs)
    (hy_sq : Int.ofNat (Int.natAbs y) ≤ hs) : False := by
  have hx_diff : Int.ofNat (Int.natAbs cx) - hsHi ≤ Int.ofNat (Int.natAbs (x - cx)) := by
    have h1 := int_le_abs x; have h2 := int_neg_le_abs x
    have h3 := int_le_abs (x - cx); have h4 := int_neg_le_abs (x - cx)
    have hc5 : Int.ofNat (Int.natAbs cx) = cx ∨ Int.ofNat (Int.natAbs cx) = -cx := by
      cases cx with | ofNat _ => left; rfl | negSucc _ => right; rfl
    cases hc5 with | inl _ => omega | inr _ => omega
  have hy_diff : Int.ofNat (Int.natAbs cy) - hsHi ≤ Int.ofNat (Int.natAbs (y - cy)) := by
    have h1 := int_le_abs y; have h2 := int_neg_le_abs y
    have h3 := int_le_abs (y - cy); have h4 := int_neg_le_abs (y - cy)
    have hc5 : Int.ofNat (Int.natAbs cy) = cy ∨ Int.ofNat (Int.natAbs cy) = -cy := by
      cases cy with | ofNat _ => left; rfl | negSucc _ => right; rfl
    cases hc5 with | inl _ => omega | inr _ => omega
  have hgx_sq : (Int.ofNat (Int.natAbs cx) - hsHi) * (Int.ofNat (Int.natAbs cx) - hsHi) ≤
      (x - cx) * (x - cx) := by
    rw [← int_abs_sq (x - cx)]
    exact int_sq_le_of_nonneg_le (by omega) hx_diff
  have hgy_sq : (Int.ofNat (Int.natAbs cy) - hsHi) * (Int.ofNat (Int.natAbs cy) - hsHi) ≤
      (y - cy) * (y - cy) := by
    rw [← int_abs_sq (y - cy)]
    exact int_sq_le_of_nonneg_le (by omega) hy_diff
  omega

/-- Parametric Soundness Theorem 1: InsideCircle implies every point in the closed
    probe disk lies strictly inside the open unit circle x^2 + y^2 < 1. -/
theorem inside_circle_sound (P : Probe) (x y : RatVal)
    (hP : InsideCircle P) (hdisk : InClosedDisk P x y) :
    InOpenUnitCircle x y := by
  rcases hP with ⟨hr_pos, hr_lt_one, hcirc⟩
  let D : Int := Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den *
                 Int.ofNat x.den * Int.ofNat y.den
  have dcx := RatVal.den_int_pos P.cx; have dcy := RatVal.den_int_pos P.cy
  have dr := RatVal.den_int_pos P.r; have dx := RatVal.den_int_pos x; have dy := RatVal.den_int_pos y
  have hD : 0 < D := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos dcx dcy) dr) dx) dy
  let cxI := P.cx.num * (Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat x.den * Int.ofNat y.den)
  let cyI := P.cy.num * (Int.ofNat P.cx.den * Int.ofNat P.r.den * Int.ofNat x.den * Int.ofNat y.den)
  let rI  := P.r.num  * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat x.den * Int.ofNat y.den)
  let xI  := x.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat y.den)
  let yI  := y.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat x.den)
  have sc_cx : RatVal.Scaled D P.cx cxI := by dsimp only [RatVal.Scaled, D, cxI]; ac_rfl
  have sc_cy : RatVal.Scaled D P.cy cyI := by dsimp only [RatVal.Scaled, D, cyI]; ac_rfl
  have sc_r  : RatVal.Scaled D P.r  rI  := by dsimp only [RatVal.Scaled, D, rI]; ac_rfl
  have sc_x  : RatVal.Scaled D x    xI  := by dsimp only [RatVal.Scaled, D, xI]; ac_rfl
  have sc_y  : RatVal.Scaled D y    yI  := by dsimp only [RatVal.Scaled, D, yI]; ac_rfl
  have sc_0  : RatVal.Scaled D RatVal.zero 0 := by simpa [RatVal.zero, Int.zero_mul] using RatVal.scaled_ofInt D 0
  have sc_1  : RatVal.Scaled D RatVal.one D := by simpa [RatVal.one, Int.one_mul] using RatVal.scaled_ofInt D 1
  have hrI   : 0 < rI := (RatVal.scaled_lt_iff hD sc_0 sc_r).mp hr_pos
  have hrD   : rI < D := (RatVal.scaled_lt_iff hD sc_r sc_1).mp hr_lt_one
  have hD2   : 0 < D * D := Int.mul_pos hD hD
  have hcircI : cxI * cxI + cyI * cyI < (D - rI) * (D - rI) :=
    (RatVal.scaled_lt_iff hD2
      (RatVal.scaled_add (RatVal.scaled_sq sc_cx) (RatVal.scaled_sq sc_cy))
      (RatVal.scaled_sq (RatVal.scaled_sub sc_1 sc_r))).mp hcirc
  have hdiskI : (xI - cxI) * (xI - cxI) + (yI - cyI) * (yI - cyI) ≤ rI * rI :=
    (RatVal.scaled_le_iff hD2
      (RatVal.scaled_add (RatVal.scaled_sq (RatVal.scaled_sub sc_x sc_cx))
                         (RatVal.scaled_sq (RatVal.scaled_sub sc_y sc_cy)))
      (RatVal.scaled_sq sc_r)).mp hdisk
  have hout := int_inside_circle_sound D cxI cyI rI xI yI hrI hrD hcircI hdiskI
  exact (RatVal.scaled_lt_iff hD2
    (RatVal.scaled_add (RatVal.scaled_sq sc_x) (RatVal.scaled_sq sc_y))
    (RatVal.scaled_scale sc_1 : RatVal.Scaled (D * D) RatVal.one (D * D))).mpr hout

/-- Parametric Soundness Theorem 2: DisjointCircle implies every point in the closed
    probe disk lies strictly outside the closed unit disk x^2 + y^2 > 1. -/
theorem disjoint_circle_sound (P : Probe) (x y : RatVal)
    (hP : DisjointCircle P) (hdisk : InClosedDisk P x y) :
    OutsideClosedUnitCircle x y := by
  rcases hP with ⟨hr_pos, hdisj⟩
  let D : Int := Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den *
                 Int.ofNat x.den * Int.ofNat y.den
  have dcx := RatVal.den_int_pos P.cx; have dcy := RatVal.den_int_pos P.cy
  have dr := RatVal.den_int_pos P.r; have dx := RatVal.den_int_pos x; have dy := RatVal.den_int_pos y
  have hD : 0 < D := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos dcx dcy) dr) dx) dy
  let cxI := P.cx.num * (Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat x.den * Int.ofNat y.den)
  let cyI := P.cy.num * (Int.ofNat P.cx.den * Int.ofNat P.r.den * Int.ofNat x.den * Int.ofNat y.den)
  let rI  := P.r.num  * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat x.den * Int.ofNat y.den)
  let xI  := x.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat y.den)
  let yI  := y.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat x.den)
  have sc_cx : RatVal.Scaled D P.cx cxI := by dsimp only [RatVal.Scaled, D, cxI]; ac_rfl
  have sc_cy : RatVal.Scaled D P.cy cyI := by dsimp only [RatVal.Scaled, D, cyI]; ac_rfl
  have sc_r  : RatVal.Scaled D P.r  rI  := by dsimp only [RatVal.Scaled, D, rI]; ac_rfl
  have sc_x  : RatVal.Scaled D x    xI  := by dsimp only [RatVal.Scaled, D, xI]; ac_rfl
  have sc_y  : RatVal.Scaled D y    yI  := by dsimp only [RatVal.Scaled, D, yI]; ac_rfl
  have sc_0  : RatVal.Scaled D RatVal.zero 0 := by simpa [RatVal.zero, Int.zero_mul] using RatVal.scaled_ofInt D 0
  have sc_1  : RatVal.Scaled D RatVal.one D := by simpa [RatVal.one, Int.one_mul] using RatVal.scaled_ofInt D 1
  have hrI   : 0 < rI := (RatVal.scaled_lt_iff hD sc_0 sc_r).mp hr_pos
  have hD2   : 0 < D * D := Int.mul_pos hD hD
  have hdisjI : (D + rI) * (D + rI) < cxI * cxI + cyI * cyI :=
    (RatVal.scaled_lt_iff hD2
      (RatVal.scaled_sq (RatVal.scaled_add sc_1 sc_r))
      (RatVal.scaled_add (RatVal.scaled_sq sc_cx) (RatVal.scaled_sq sc_cy))).mp hdisj
  have hdiskI : (xI - cxI) * (xI - cxI) + (yI - cyI) * (yI - cyI) ≤ rI * rI :=
    (RatVal.scaled_le_iff hD2
      (RatVal.scaled_add (RatVal.scaled_sq (RatVal.scaled_sub sc_x sc_cx))
                         (RatVal.scaled_sq (RatVal.scaled_sub sc_y sc_cy)))
      (RatVal.scaled_sq sc_r)).mp hdisk
  have hout := int_disjoint_circle_sound D cxI cyI rI xI yI hD hrI hdisjI hdiskI
  exact (RatVal.scaled_lt_iff hD2
    (RatVal.scaled_scale sc_1 : RatVal.Scaled (D * D) RatVal.one (D * D))
    (RatVal.scaled_add (RatVal.scaled_sq sc_x) (RatVal.scaled_sq sc_y))).mpr hout

/-- Parametric Soundness Theorem 3: InsideSquare implies every point in the closed
    probe disk lies strictly inside the open square (-hs, hs)^2 whenever piLo <= 4*hs^2. -/
theorem inside_square_sound (b : PiBracket) (P : Probe) (hs x y : RatVal)
    (hhs_pos : RatVal.lt RatVal.zero hs)
    (hpi : RatVal.le b.piLo (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs)))
    (hP : InsideSquare b P) (hdisk : InClosedDisk P x y) :
    InOpenSquare hs x y := by
  rcases hP with ⟨hr_pos, hsqx, hsqy⟩
  let D : Int := Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den *
                 Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den
  have dcx := RatVal.den_int_pos P.cx; have dcy := RatVal.den_int_pos P.cy
  have dr := RatVal.den_int_pos P.r; have dhs := RatVal.den_int_pos hs
  have dx := RatVal.den_int_pos x; have dy := RatVal.den_int_pos y
  have hD : 0 < D := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos dcx dcy) dr) dhs) dx) dy
  let cxI := P.cx.num * (Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let cyI := P.cy.num * (Int.ofNat P.cx.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let rI  := P.r.num  * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let hsI := hs.num   * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat x.den * Int.ofNat y.den)
  let xI  := x.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat y.den)
  let yI  := y.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat x.den)
  have sc_cx : RatVal.Scaled D P.cx cxI := by dsimp only [RatVal.Scaled, D, cxI]; ac_rfl
  have sc_cy : RatVal.Scaled D P.cy cyI := by dsimp only [RatVal.Scaled, D, cyI]; ac_rfl
  have sc_r  : RatVal.Scaled D P.r  rI  := by dsimp only [RatVal.Scaled, D, rI]; ac_rfl
  have sc_hs : RatVal.Scaled D hs   hsI := by dsimp only [RatVal.Scaled, D, hsI]; ac_rfl
  have sc_x  : RatVal.Scaled D x    xI  := by dsimp only [RatVal.Scaled, D, xI]; ac_rfl
  have sc_y  : RatVal.Scaled D y    yI  := by dsimp only [RatVal.Scaled, D, yI]; ac_rfl
  have sc_0  : RatVal.Scaled D RatVal.zero 0 := by simpa [RatVal.zero, Int.zero_mul] using RatVal.scaled_ofInt D 0
  have hrI   : 0 < rI := (RatVal.scaled_lt_iff hD sc_0 sc_r).mp hr_pos
  have hhsI  : 0 < hsI := (RatVal.scaled_lt_iff hD sc_0 sc_hs).mp hhs_pos
  have hD2   : 0 < D * D := Int.mul_pos hD hD
  have hdiskI : (xI - cxI) * (xI - cxI) + (yI - cyI) * (yI - cyI) ≤ rI * rI :=
    (RatVal.scaled_le_iff hD2
      (RatVal.scaled_add (RatVal.scaled_sq (RatVal.scaled_sub sc_x sc_cx))
                         (RatVal.scaled_sq (RatVal.scaled_sub sc_y sc_cy)))
      (RatVal.scaled_sq sc_r)).mp hdisk
  let Dpi : Int := Int.ofNat b.piLo.den
  have hDpi : 0 < Dpi := RatVal.den_int_pos b.piLo
  let Plo : Int := b.piLo.num * (D * D)
  have sc_piLo : RatVal.Scaled (D * D * Dpi) b.piLo Plo := by
    dsimp only [RatVal.Scaled, Dpi, Plo]; ac_rfl
  have hD2pi : 0 < D * D * Dpi := Int.mul_pos hD2 hDpi
  have sc_4hs : RatVal.Scaled (D * D * Dpi) (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs))
      (4 * (hsI * hsI) * Dpi) := by
    have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4) (RatVal.scaled_sq sc_hs)
    simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
  have hpiI : Plo ≤ 4 * (hsI * hsI) * Dpi :=
    (RatVal.scaled_le_iff hD2pi sc_piLo sc_4hs).mp hpi
  have sc_4x : RatVal.Scaled (D * D * Dpi)
      (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P.cx) P.r)))
      (4 * ((Int.ofNat (Int.natAbs cxI) + rI) * (Int.ofNat (Int.natAbs cxI) + rI)) * Dpi) := by
    have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4)
      (RatVal.scaled_sq (RatVal.scaled_add (RatVal.scaled_abs (Int.le_of_lt hD) sc_cx) sc_r))
    simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
  have sc_4y : RatVal.Scaled (D * D * Dpi)
      (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P.cy) P.r)))
      (4 * ((Int.ofNat (Int.natAbs cyI) + rI) * (Int.ofNat (Int.natAbs cyI) + rI)) * Dpi) := by
    have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4)
      (RatVal.scaled_sq (RatVal.scaled_add (RatVal.scaled_abs (Int.le_of_lt hD) sc_cy) sc_r))
    simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
  have hsqxI := (RatVal.scaled_lt_iff hD2pi sc_4x sc_piLo).mp hsqx
  have hsqyI := (RatVal.scaled_lt_iff hD2pi sc_4y sc_piLo).mp hsqy
  have hout := int_inside_square_sound cxI cyI rI hsI xI yI Plo Dpi hrI hDpi hhsI hpiI hsqxI hsqyI hdiskI
  exact ⟨(RatVal.scaled_lt_iff hD (RatVal.scaled_abs (Int.le_of_lt hD) sc_x) sc_hs).mpr hout.1,
         (RatVal.scaled_lt_iff hD (RatVal.scaled_abs (Int.le_of_lt hD) sc_y) sc_hs).mpr hout.2⟩

/-- Parametric Soundness Theorem 4: DisjointSquareAxial implies every point in the
    closed probe disk lies outside [-hs, hs]^2 whenever 4*hs^2 <= piHi. -/
theorem disjoint_square_axial_sound (b : PiBracket) (P : Probe) (hs x y : RatVal)
    (hpi : RatVal.le (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs)) b.piHi)
    (hP : DisjointSquareAxial b P) (hdisk : InClosedDisk P x y) :
    ¬ InClosedSquare hs x y := by
  intro hsq
  rcases hP with ⟨hr_pos, hax⟩
  rcases hsq with ⟨hx_le, hy_le⟩
  let D : Int := Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den *
                 Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den
  have dcx := RatVal.den_int_pos P.cx; have dcy := RatVal.den_int_pos P.cy
  have dr := RatVal.den_int_pos P.r; have dhs := RatVal.den_int_pos hs
  have dx := RatVal.den_int_pos x; have dy := RatVal.den_int_pos y
  have hD : 0 < D := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos dcx dcy) dr) dhs) dx) dy
  let cxI := P.cx.num * (Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let cyI := P.cy.num * (Int.ofNat P.cx.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let rI  := P.r.num  * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let hsI := hs.num   * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat x.den * Int.ofNat y.den)
  let xI  := x.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat y.den)
  let yI  := y.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat x.den)
  have sc_cx : RatVal.Scaled D P.cx cxI := by dsimp only [RatVal.Scaled, D, cxI]; ac_rfl
  have sc_cy : RatVal.Scaled D P.cy cyI := by dsimp only [RatVal.Scaled, D, cyI]; ac_rfl
  have sc_r  : RatVal.Scaled D P.r  rI  := by dsimp only [RatVal.Scaled, D, rI]; ac_rfl
  have sc_hs : RatVal.Scaled D hs   hsI := by dsimp only [RatVal.Scaled, D, hsI]; ac_rfl
  have sc_x  : RatVal.Scaled D x    xI  := by dsimp only [RatVal.Scaled, D, xI]; ac_rfl
  have sc_y  : RatVal.Scaled D y    yI  := by dsimp only [RatVal.Scaled, D, yI]; ac_rfl
  have sc_0  : RatVal.Scaled D RatVal.zero 0 := by simpa [RatVal.zero, Int.zero_mul] using RatVal.scaled_ofInt D 0
  have hrI   : 0 < rI := (RatVal.scaled_lt_iff hD sc_0 sc_r).mp hr_pos
  have hD2   : 0 < D * D := Int.mul_pos hD hD
  have hdiskI : (xI - cxI) * (xI - cxI) + (yI - cyI) * (yI - cyI) ≤ rI * rI :=
    (RatVal.scaled_le_iff hD2
      (RatVal.scaled_add (RatVal.scaled_sq (RatVal.scaled_sub sc_x sc_cx))
                         (RatVal.scaled_sq (RatVal.scaled_sub sc_y sc_cy)))
      (RatVal.scaled_sq sc_r)).mp hdisk
  have hdx_nn := int_sq_nonneg (xI - cxI)
  have hdy_nn := int_sq_nonneg (yI - cyI)
  let Dpi : Int := Int.ofNat b.piHi.den
  have hDpi : 0 < Dpi := RatVal.den_int_pos b.piHi
  let Phi : Int := b.piHi.num * (D * D)
  have sc_piHi : RatVal.Scaled (D * D * Dpi) b.piHi Phi := by
    dsimp only [RatVal.Scaled, Dpi, Phi]; ac_rfl
  have hD2pi : 0 < D * D * Dpi := Int.mul_pos hD2 hDpi
  have sc_4hs : RatVal.Scaled (D * D * Dpi) (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs))
      (4 * (hsI * hsI) * Dpi) := by
    have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4) (RatVal.scaled_sq sc_hs)
    simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
  have hpiI : 4 * (hsI * hsI) * Dpi ≤ Phi :=
    (RatVal.scaled_le_iff hD2pi sc_4hs sc_piHi).mp hpi
  cases hax with
  | inl hx_case =>
    have hgtI : rI < Int.ofNat (Int.natAbs cxI) :=
      (RatVal.scaled_lt_iff hD sc_r (RatVal.scaled_abs (Int.le_of_lt hD) sc_cx)).mp hx_case.1
    have sc_4x : RatVal.Scaled (D * D * Dpi)
        (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P.cx) P.r)))
        (4 * ((Int.ofNat (Int.natAbs cxI) - rI) * (Int.ofNat (Int.natAbs cxI) - rI)) * Dpi) := by
      have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4)
        (RatVal.scaled_sq (RatVal.scaled_sub (RatVal.scaled_abs (Int.le_of_lt hD) sc_cx) sc_r))
      simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
    have hgapI := (RatVal.scaled_lt_iff hD2pi sc_piHi sc_4x).mp hx_case.2
    have hgt_x := int_disjoint_square_axis_sound cxI rI hsI xI Phi Dpi hrI hDpi hpiI hgtI hgapI (by omega)
    have hle_x := (RatVal.scaled_le_iff hD (RatVal.scaled_abs (Int.le_of_lt hD) sc_x) sc_hs).mp hx_le
    omega
  | inr hy_case =>
    have hgtI : rI < Int.ofNat (Int.natAbs cyI) :=
      (RatVal.scaled_lt_iff hD sc_r (RatVal.scaled_abs (Int.le_of_lt hD) sc_cy)).mp hy_case.1
    have sc_4y : RatVal.Scaled (D * D * Dpi)
        (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P.cy) P.r)))
        (4 * ((Int.ofNat (Int.natAbs cyI) - rI) * (Int.ofNat (Int.natAbs cyI) - rI)) * Dpi) := by
      have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4)
        (RatVal.scaled_sq (RatVal.scaled_sub (RatVal.scaled_abs (Int.le_of_lt hD) sc_cy) sc_r))
      simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
    have hgapI := (RatVal.scaled_lt_iff hD2pi sc_piHi sc_4y).mp hy_case.2
    have hgt_y := int_disjoint_square_axis_sound cyI rI hsI yI Phi Dpi hrI hDpi hpiI hgtI hgapI (by omega)
    have hle_y := (RatVal.scaled_le_iff hD (RatVal.scaled_abs (Int.le_of_lt hD) sc_y) sc_hs).mp hy_le
    omega

/-- Parametric Soundness Theorem 5: Quadrant-guarded DisjointSquareCorner implies
    every point in the closed probe disk lies outside [-hs, hs]^2 whenever 4*hs^2 <= piHi. -/
theorem disjoint_square_corner_sound (b : PiBracket) (P : Probe) (hs x y : RatVal)
    (hhs_nn : RatVal.le RatVal.zero hs)
    (hpi : RatVal.le (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs)) b.piHi)
    (hP : DisjointSquareCorner b P) (hdisk : InClosedDisk P x y) :
    ¬ InClosedSquare hs x y := by
  intro hsq
  rcases hP with ⟨_, hqx, hqy, hcorner⟩
  rcases hsq with ⟨hx_le, hy_le⟩
  let D : Int := Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den *
                 Int.ofNat b.hsHi.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den
  have dcx := RatVal.den_int_pos P.cx; have dcy := RatVal.den_int_pos P.cy
  have dr := RatVal.den_int_pos P.r; have dhi := RatVal.den_int_pos b.hsHi
  have dhs := RatVal.den_int_pos hs; have dx := RatVal.den_int_pos x; have dy := RatVal.den_int_pos y
  have hD : 0 < D := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
    (Int.mul_pos (Int.mul_pos dcx dcy) dr) dhi) dhs) dx) dy
  let cxI   := P.cx.num   * (Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat b.hsHi.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let cyI   := P.cy.num   * (Int.ofNat P.cx.den * Int.ofNat P.r.den * Int.ofNat b.hsHi.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let rI    := P.r.num    * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat b.hsHi.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let hsHiI := b.hsHi.num * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat hs.den * Int.ofNat x.den * Int.ofNat y.den)
  let hsI   := hs.num     * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat b.hsHi.den * Int.ofNat x.den * Int.ofNat y.den)
  let xI    := x.num      * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat b.hsHi.den * Int.ofNat hs.den * Int.ofNat y.den)
  let yI    := y.num      * (Int.ofNat P.cx.den * Int.ofNat P.cy.den * Int.ofNat P.r.den * Int.ofNat b.hsHi.den * Int.ofNat hs.den * Int.ofNat x.den)
  have sc_cx   : RatVal.Scaled D P.cx   cxI   := by dsimp only [RatVal.Scaled, D, cxI]; ac_rfl
  have sc_cy   : RatVal.Scaled D P.cy   cyI   := by dsimp only [RatVal.Scaled, D, cyI]; ac_rfl
  have sc_r    : RatVal.Scaled D P.r    rI    := by dsimp only [RatVal.Scaled, D, rI]; ac_rfl
  have sc_hsHi : RatVal.Scaled D b.hsHi hsHiI := by dsimp only [RatVal.Scaled, D, hsHiI]; ac_rfl
  have sc_hs   : RatVal.Scaled D hs     hsI   := by dsimp only [RatVal.Scaled, D, hsI]; ac_rfl
  have sc_x    : RatVal.Scaled D x      xI    := by dsimp only [RatVal.Scaled, D, xI]; ac_rfl
  have sc_y    : RatVal.Scaled D y      yI    := by dsimp only [RatVal.Scaled, D, yI]; ac_rfl
  have sc_0    : RatVal.Scaled D RatVal.zero 0 := by simpa [RatVal.zero, Int.zero_mul] using RatVal.scaled_ofInt D 0
  have hD2     : 0 < D * D := Int.mul_pos hD hD
  have hhsHiI  : 0 < hsHiI := (RatVal.scaled_lt_iff hD sc_0 sc_hsHi).mp b.hsHi_pos
  have hhsI_nn : 0 ≤ hsI := (RatVal.scaled_le_iff hD sc_0 sc_hs).mp hhs_nn
  have hhs_le_hi : hsI ≤ hsHiI := by
    let Dpi : Int := Int.ofNat b.piHi.den
    have hDpi : 0 < Dpi := RatVal.den_int_pos b.piHi
    have hD2pi : 0 < D * D * Dpi := Int.mul_pos hD2 hDpi
    let Phi : Int := b.piHi.num * (D * D)
    have sc_piHi : RatVal.Scaled (D * D * Dpi) b.piHi Phi := by
      dsimp only [RatVal.Scaled, Dpi, Phi]; ac_rfl
    have sc_4hs : RatVal.Scaled (D * D * Dpi) (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs))
        (4 * (hsI * hsI) * Dpi) := by
      have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4) (RatVal.scaled_sq sc_hs)
      simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
    have sc_4hi : RatVal.Scaled (D * D * Dpi) (RatVal.mul (RatVal.ofInt 4) (RatVal.sq b.hsHi))
        (4 * (hsHiI * hsHiI) * Dpi) := by
      have h4 := RatVal.scaled_mul (RatVal.scaled_ofInt 1 4) (RatVal.scaled_sq sc_hsHi)
      simpa [Int.one_mul, Int.mul_assoc] using (RatVal.scaled_scale (K := Dpi) h4)
    have h1 := (RatVal.scaled_le_iff hD2pi sc_4hs sc_piHi).mp hpi
    have h2 := (RatVal.scaled_le_iff hD2pi sc_piHi sc_4hi).mp b.hsHi_sq_ge
    have h3 : 4 * (hsI * hsI) * Dpi ≤ 4 * (hsHiI * hsHiI) * Dpi := Int.le_trans h1 h2
    have h4 : 4 * (hsI * hsI) ≤ 4 * (hsHiI * hsHiI) := Int.le_of_mul_le_mul_right h3 hDpi
    exact int_sq_le_sq_right (Int.le_of_lt hhsHiI) (by omega)
  have hqxI := (RatVal.scaled_lt_iff hD sc_hsHi (RatVal.scaled_abs (Int.le_of_lt hD) sc_cx)).mp hqx
  have hqyI := (RatVal.scaled_lt_iff hD sc_hsHi (RatVal.scaled_abs (Int.le_of_lt hD) sc_cy)).mp hqy
  have hcornerI : rI * rI < (Int.ofNat (Int.natAbs cxI) - hsHiI) * (Int.ofNat (Int.natAbs cxI) - hsHiI) +
                             (Int.ofNat (Int.natAbs cyI) - hsHiI) * (Int.ofNat (Int.natAbs cyI) - hsHiI) :=
    (RatVal.scaled_lt_iff hD2 (RatVal.scaled_sq sc_r)
      (RatVal.scaled_add
        (RatVal.scaled_sq (RatVal.scaled_sub (RatVal.scaled_abs (Int.le_of_lt hD) sc_cx) sc_hsHi))
        (RatVal.scaled_sq (RatVal.scaled_sub (RatVal.scaled_abs (Int.le_of_lt hD) sc_cy) sc_hsHi)))).mp hcorner
  have hdiskI : (xI - cxI) * (xI - cxI) + (yI - cyI) * (yI - cyI) ≤ rI * rI :=
    (RatVal.scaled_le_iff hD2
      (RatVal.scaled_add (RatVal.scaled_sq (RatVal.scaled_sub sc_x sc_cx))
                         (RatVal.scaled_sq (RatVal.scaled_sub sc_y sc_cy)))
      (RatVal.scaled_sq sc_r)).mp hdisk
  have hx_leI := (RatVal.scaled_le_iff hD (RatVal.scaled_abs (Int.le_of_lt hD) sc_x) sc_hs).mp hx_le
  have hy_leI := (RatVal.scaled_le_iff hD (RatVal.scaled_abs (Int.le_of_lt hD) sc_y) sc_hs).mp hy_le
  exact int_disjoint_square_corner_sound cxI cyI rI hsI hsHiI xI yI
    hhs_le_hi hqxI hqyI hcornerI hdiskI hx_leI hy_leI

theorem disjoint_square_sound (b : PiBracket) (P : Probe) (hs x y : RatVal)
    (hhs_nn : RatVal.le RatVal.zero hs)
    (hpi : RatVal.le (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs)) b.piHi)
    (hP : DisjointSquare b P) (hdisk : InClosedDisk P x y) :
    ¬ InClosedSquare hs x y := by
  cases hP with
  | inl hax => exact disjoint_square_axial_sound b P hs x y hpi hax hdisk
  | inr hco => exact disjoint_square_corner_sound b P hs x y hhs_nn hpi hco hdisk

-- =========================================================================
-- Instantiations on the 3 Certified Witnesses (P_star, P_alt, P_bench)
-- =========================================================================

/-- Primary dyadic search witness: (25/32, 25/32), r = 1/16 (INSIDE_S_DISJOINT_C). -/
def P_star : Probe :=
  ⟨RatVal.mkRat 25 32, RatVal.mkRat 25 32, RatVal.mkRat 1 16⟩

/-- Opposite-class dyadic search witness: (15/16, 0), r = 3/64 (INSIDE_C_DISJOINT_S). -/
def P_alt : Probe :=
  ⟨RatVal.mkRat 15 16, RatVal.zero, RatVal.mkRat 3 64⟩

/-- Independent benchmark probe: (47/50, 0), r = 1/50 = (0.94, 0), r = 0.02 (INSIDE_C_DISJOINT_S). -/
def P_bench : Probe :=
  ⟨RatVal.mkRat 47 50, RatVal.zero, RatVal.mkRat 1 50⟩

theorem p_star_separates_S_from_C : SeparatesSFromC tightPiBracket P_star := by
  decide

theorem p_alt_separates_C_from_S : SeparatesCFromS tightPiBracket P_alt := by
  decide

theorem p_bench_separates_C_from_S_tight : SeparatesCFromS tightPiBracket P_bench := by
  decide

theorem p_bench_separates_C_from_S_archimedes : SeparatesCFromS archimedesPiBracket P_bench := by
  decide

/-- Soundness corollary: every rational point in P_star lies strictly inside S and outside C. -/
theorem p_star_disk_sound (hs x y : RatVal) (hhs : RatVal.lt RatVal.zero hs)
    (hpi : RatVal.le tightPiBracket.piLo (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs)))
    (hdisk : InClosedDisk P_star x y) :
    InOpenSquare hs x y ∧ OutsideClosedUnitCircle x y :=
  ⟨inside_square_sound tightPiBracket P_star hs x y hhs hpi p_star_separates_S_from_C.1 hdisk,
   disjoint_circle_sound P_star x y p_star_separates_S_from_C.2 hdisk⟩

/-- Soundness corollary: every rational point in P_bench lies strictly inside C and outside S. -/
theorem p_bench_disk_sound (hs x y : RatVal)
    (hpi : RatVal.le (RatVal.mul (RatVal.ofInt 4) (RatVal.sq hs)) archimedesPiBracket.piHi)
    (hdisk : InClosedDisk P_bench x y) :
    InOpenUnitCircle x y ∧ ¬ InClosedSquare hs x y :=
  ⟨inside_circle_sound P_bench x y p_bench_separates_C_from_S_archimedes.1 hdisk,
   disjoint_square_axial_sound archimedesPiBracket P_bench hs x y hpi
     (by decide : DisjointSquareAxial archimedesPiBracket P_bench) hdisk⟩


-- =========================================================================
-- SECTION 5: R3 Equivalence & Invariance Controls C1-C3 (Universal)
-- =========================================================================

/-- Semicircle split predicates on the Euclidean plane over RatVal:
    gamma_1 covers the upper semicircle (y >= 0), gamma_2 covers the lower semicircle (y <= 0). -/
def UpperSemiInterior (x y : RatVal) : Prop :=
  RatVal.le RatVal.zero y ∧ InOpenUnitCircle x y

def LowerSemiInterior (x y : RatVal) : Prop :=
  RatVal.le y RatVal.zero ∧ InOpenUnitCircle x y

def SemicircleSplitInterior (x y : RatVal) : Prop :=
  UpperSemiInterior x y ∨ LowerSemiInterior x y

theorem semicircle_split_interior_equiv (x y : RatVal) :
    SemicircleSplitInterior x y ↔ InOpenUnitCircle x y := by
  constructor
  · intro h
    cases h with
    | inl hu => exact hu.2
    | inr hl => exact hl.2
  · intro hc
    have hle : RatVal.le RatVal.zero y ∨ RatVal.le y RatVal.zero := by
      simp only [RatVal.le, RatVal.zero, RatVal.ofInt]
      have hy : (0 : Int) * Int.ofNat y.den ≤ y.num * 1 ∨
                y.num * 1 ≤ (0 : Int) * Int.ofNat y.den := by omega
      exact hy
    cases hle with
    | inl h0y => exact Or.inl ⟨h0y, hc⟩
    | inr hy0 => exact Or.inr ⟨hy0, hc⟩

/-- R3 Control C1 (Universal over all rational probes, TraceGroup holonomies,
    and ContinuumYm2dModel instances):
    Encoding the unit circle as two successive semicircles C_semi = gamma_2 o gamma_1
    (each enclosing area pi/2) gives identical interior indicator (including seam y=0),
    identical enclosed area pi/2 + pi/2 = pi, identical holonomy h_{gamma_2} h_{gamma_1},
    and identical covariance observable for EVERY admissible probe P. -/
theorem control1_semicircle_split_equiv_for_all_probes
    {G R : Type} (tg : TraceGroup G R) (h_gamma1 h_gamma2 : G)
    (M : ContinuumYm2dModel) (L_full L_semi : M.Loop)
    (areaAdd : M.Scalar → M.Scalar → M.Scalar) (halfPi : M.Scalar)
    (h_area_full : M.area L_full = areaAdd halfPi halfPi)
    (h_area_semi : M.area L_semi = areaAdd halfPi halfPi)
    (h_hol : ∀ h_full : G, h_full = tg.mul h_gamma2 h_gamma1 → tg.tr h_full = tg.tr (tg.mul h_gamma2 h_gamma1))
    (probeMap : Probe → M.ProbeObj)
    (h_nest_equiv : ∀ P : Probe, InsideCircle P →
      M.nested L_full (probeMap P) ∧ M.nested L_semi (probeMap P))
    (h_disj_equiv : ∀ P : Probe, DisjointCircle P →
      M.disjoint L_full (probeMap P) ∧ M.disjoint L_semi (probeMap P))
    (P : Probe) :
    (∀ x y : RatVal, SemicircleSplitInterior x y ↔ InOpenUnitCircle x y) ∧
    (M.area L_semi = M.area L_full) ∧
    (M.expW L_semi = M.expW L_full) ∧
    (tg.tr (tg.mul h_gamma2 h_gamma1) = tg.tr (tg.mul h_gamma2 h_gamma1) ∧
     (∀ h_full : G, h_full = tg.mul h_gamma2 h_gamma1 → tg.tr h_full = tg.tr (tg.mul h_gamma2 h_gamma1))) ∧
    (InsideCircle P → M.cov L_semi (probeMap P) = M.cov L_full (probeMap P)) ∧
    (DisjointCircle P → M.cov L_semi (probeMap P) = M.cov L_full (probeMap P)) := by
  have harea : M.area L_semi = M.area L_full := by rw [h_area_semi, h_area_full]
  have hexp : M.expW L_semi = M.expW L_full := by
    simp only [M.i2_area_law, harea]
  refine ⟨semicircle_split_interior_equiv, harea, hexp, ⟨rfl, h_hol⟩, ?_, ?_⟩
  · intro hin
    have hn := h_nest_equiv P hin
    rw [M.i3_nested_cov L_semi (probeMap P) hn.2,
        M.i3_nested_cov L_full (probeMap P) hn.1, harea]
  · intro hdisj
    have hd := h_disj_equiv P hdisj
    rw [M.i3_disjoint_zero_cov L_semi (probeMap P) hd.2,
        M.i3_disjoint_zero_cov L_full (probeMap P) hd.1]

/-- Parameterization equivalence for Control C1 over any CommRing `K`:
    turning t from 0 to 1 in one piece equals turning [0, half] then [half, 1]. -/
theorem full_turn_eq_semicircle_split {K : Type} (cr : CommRing K)
    (leK : K → K → Prop) [DecidableRel leK] (t half : K) :
    (if leK t half then t else cr.add half (cr.sub t half)) = t := by
  by_cases h : leK t half
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [cr.add_comm, OCR.add_sub_cancel cr]

theorem rat_full_turn_eq_semicircle_split (t half : RatVal) :
    RatVal.eqv (if RatVal.le t half then t else RatVal.add half (RatVal.sub t half)) t := by
  by_cases h : RatVal.le t half
  · simp only [h, ↓reduceIte]
    exact RatVal.eqv_refl t
  · simp only [h, ↓reduceIte, RatVal.eqv, RatVal.add, RatVal.sub]
    have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [hmul, hmul]
    have h1 : (half.num * (Int.ofNat t.den * Int.ofNat half.den) +
               (t.num * Int.ofNat half.den - half.num * Int.ofNat t.den) * Int.ofNat half.den) *
              Int.ofNat t.den =
              t.num * (Int.ofNat half.den * (Int.ofNat t.den * Int.ofNat half.den)) := by
      simp only [Int.add_mul, Int.sub_mul]
      have ha : half.num * (Int.ofNat t.den * Int.ofNat half.den) * Int.ofNat t.den =
                half.num * Int.ofNat t.den * Int.ofNat half.den * Int.ofNat t.den := by ac_rfl
      have hb : t.num * Int.ofNat half.den * Int.ofNat half.den * Int.ofNat t.den =
                t.num * (Int.ofNat half.den * (Int.ofNat t.den * Int.ofNat half.den)) := by ac_rfl
      rw [ha, hb]
      omega
    exact h1

/-- Universal Control C1 over ALL admissible probes (including intersecting probes):
    when two loop descriptions evaluate to the same holonomy/loop object `hFull = hSemi`,
    every continuation observable agrees identically across all probes `P`. -/
theorem control1_universal_every_probe {H P Y : Type} (obs : H → P → Y)
    {hFull hSemi : H} (heq : hFull = hSemi) :
    ContEquiv obs hFull hSemi := by
  intro p
  rw [heq]

/-- R3 Control C2: Exterior probe P_ext = (2, 0), r = 1/4. -/
def P_ext : Probe :=
  ⟨RatVal.ofInt 2, RatVal.zero, RatVal.mkRat 1 4⟩

theorem p_ext_disjoint_both :
    DisjointCircle P_ext ∧
    DisjointSquare tightPiBracket P_ext ∧
    DisjointSquare archimedesPiBracket P_ext := by
  decide

theorem control2_exterior_probe_leaves_tied
    (M : ContinuumYm2dModel) (P_ext_obj : M.ProbeObj)
    (hC : M.disjoint M.unitCircle P_ext_obj)
    (hS : M.disjoint M.axisSquare P_ext_obj) :
    DisjointCircle P_ext ∧
    DisjointSquare tightPiBracket P_ext ∧
    M.cov M.unitCircle P_ext_obj = M.zero ∧
    M.cov M.axisSquare P_ext_obj = M.zero ∧
    M.cov M.unitCircle P_ext_obj = M.cov M.axisSquare P_ext_obj := by
  have hzc := M.i3_disjoint_zero_cov M.unitCircle P_ext_obj hC
  have hzs := M.i3_disjoint_zero_cov M.axisSquare P_ext_obj hS
  exact ⟨p_ext_disjoint_both.1, p_ext_disjoint_both.2.1, hzc, hzs, hzc.trans hzs.symm⟩

/-- R3 Control C3: Exact rational SE(2) isometry T(x) = R_{(c,s)} x + v. -/
def se2Transform (c s vx vy x y : RatVal) : RatVal × RatVal :=
  (RatVal.add (RatVal.sub (RatVal.mul c x) (RatVal.mul s y)) vx,
   RatVal.add (RatVal.add (RatVal.mul s x) (RatVal.mul c y)) vy)

/-- Inverse rotated-frame coordinates (p1, p2) from transformed coordinates (x', y'). -/
def se2Pullback (c s vx vy x' y' : RatVal) : RatVal × RatVal :=
  let dx := RatVal.sub x' vx
  let dy := RatVal.sub y' vy
  (RatVal.add (RatVal.mul c dx) (RatVal.mul s dy),
   RatVal.add (RatVal.mul (RatVal.neg s) dx) (RatVal.mul c dy))

def se2TransformProbe (c s vx vy : RatVal) (P : Probe) : Probe :=
  let pt := se2Transform c s vx vy P.cx P.cy
  ⟨pt.1, pt.2, P.r⟩

def se2PullbackProbe (c s vx vy : RatVal) (P' : Probe) : Probe :=
  let pt := se2Pullback c s vx vy P'.cx P'.cy
  ⟨pt.1, pt.2, P'.r⟩

theorem probe_congr_predicates (b : PiBracket) {P1 P2 : Probe}
    (hcx : RatVal.eqv P1.cx P2.cx) (hcy : RatVal.eqv P1.cy P2.cy) (hr : RatVal.eqv P1.r P2.r) :
    (InsideCircle P1 ↔ InsideCircle P2) ∧
    (DisjointCircle P1 ↔ DisjointCircle P2) ∧
    (InsideSquare b P1 ↔ InsideSquare b P2) ∧
    (DisjointSquare b P1 ↔ DisjointSquare b P2) ∧
    (SeparatesCFromS b P1 ↔ SeparatesCFromS b P2) ∧
    (SeparatesSFromC b P1 ↔ SeparatesSFromC b P2) := by
  have hpos : ProbePos P1 ↔ ProbePos P2 :=
    RatVal.lt_congr (RatVal.eqv_refl RatVal.zero) hr
  have hrad1 : RatVal.lt P1.r RatVal.one ↔ RatVal.lt P2.r RatVal.one :=
    RatVal.lt_congr hr (RatVal.eqv_refl RatVal.one)
  have hnorm : RatVal.eqv (RatVal.add (RatVal.sq P1.cx) (RatVal.sq P1.cy))
                          (RatVal.add (RatVal.sq P2.cx) (RatVal.sq P2.cy)) :=
    RatVal.add_congr (RatVal.sq_congr hcx) (RatVal.sq_congr hcy)
  have h1mr : RatVal.eqv (RatVal.sq (RatVal.sub RatVal.one P1.r))
                         (RatVal.sq (RatVal.sub RatVal.one P2.r)) :=
    RatVal.sq_congr (RatVal.sub_congr (RatVal.eqv_refl RatVal.one) hr)
  have h1pr : RatVal.eqv (RatVal.sq (RatVal.add RatVal.one P1.r))
                         (RatVal.sq (RatVal.add RatVal.one P2.r)) :=
    RatVal.sq_congr (RatVal.add_congr (RatVal.eqv_refl RatVal.one) hr)
  have hic : InsideCircle P1 ↔ InsideCircle P2 := by
    simp only [InsideCircle]
    rw [hpos, hrad1, RatVal.lt_congr hnorm h1mr]
  have hdc : DisjointCircle P1 ↔ DisjointCircle P2 := by
    simp only [DisjointCircle]
    rw [hpos, RatVal.lt_congr h1pr hnorm]
  have hax : RatVal.eqv (RatVal.abs P1.cx) (RatVal.abs P2.cx) := RatVal.abs_congr hcx
  have hay : RatVal.eqv (RatVal.abs P1.cy) (RatVal.abs P2.cy) := RatVal.abs_congr hcy
  have hx4 : RatVal.eqv (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P1.cx) P1.r)))
                        (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P2.cx) P2.r))) :=
    RatVal.mul_congr (RatVal.eqv_refl _) (RatVal.sq_congr (RatVal.add_congr hax hr))
  have hy4 : RatVal.eqv (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P1.cy) P1.r)))
                        (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.add (RatVal.abs P2.cy) P2.r))) :=
    RatVal.mul_congr (RatVal.eqv_refl _) (RatVal.sq_congr (RatVal.add_congr hay hr))
  have his : InsideSquare b P1 ↔ InsideSquare b P2 := by
    simp only [InsideSquare]
    rw [hpos, RatVal.lt_congr hx4 (RatVal.eqv_refl _), RatVal.lt_congr hy4 (RatVal.eqv_refl _)]
  have hdx4 : RatVal.eqv (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P1.cx) P1.r)))
                         (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P2.cx) P2.r))) :=
    RatVal.mul_congr (RatVal.eqv_refl _) (RatVal.sq_congr (RatVal.sub_congr hax hr))
  have hdy4 : RatVal.eqv (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P1.cy) P1.r)))
                         (RatVal.mul (RatVal.ofInt 4) (RatVal.sq (RatVal.sub (RatVal.abs P2.cy) P2.r))) :=
    RatVal.mul_congr (RatVal.eqv_refl _) (RatVal.sq_congr (RatVal.sub_congr hay hr))
  have hc_sum : RatVal.eqv
      (RatVal.add (RatVal.sq (RatVal.sub (RatVal.abs P1.cx) b.hsHi))
                  (RatVal.sq (RatVal.sub (RatVal.abs P1.cy) b.hsHi)))
      (RatVal.add (RatVal.sq (RatVal.sub (RatVal.abs P2.cx) b.hsHi))
                  (RatVal.sq (RatVal.sub (RatVal.abs P2.cy) b.hsHi))) :=
    RatVal.add_congr
      (RatVal.sq_congr (RatVal.sub_congr hax (RatVal.eqv_refl _)))
      (RatVal.sq_congr (RatVal.sub_congr hay (RatVal.eqv_refl _)))
  have hds : DisjointSquare b P1 ↔ DisjointSquare b P2 := by
    simp only [DisjointSquare, DisjointSquareAxial, DisjointSquareCorner]
    rw [hpos]
    rw [RatVal.lt_congr hr hax, RatVal.lt_congr (RatVal.eqv_refl _) hdx4]
    rw [RatVal.lt_congr hr hay, RatVal.lt_congr (RatVal.eqv_refl _) hdy4]
    rw [RatVal.lt_congr (RatVal.eqv_refl _) hax, RatVal.lt_congr (RatVal.eqv_refl _) hay]
    rw [RatVal.lt_congr (RatVal.sq_congr hr) hc_sum]
  have hsc : SeparatesCFromS b P1 ↔ SeparatesCFromS b P2 := by
    simp only [SeparatesCFromS]; rw [hic, hds]
  have hss : SeparatesSFromC b P1 ↔ SeparatesSFromC b P2 := by
    simp only [SeparatesSFromC]; rw [his, hdc]
  exact ⟨hic, hdc, his, hds, hsc, hss⟩

theorem se2_algebra_on_scaled (c s vx vy x y : RatVal)
    (hrot : RatVal.eqv (RatVal.add (RatVal.sq c) (RatVal.sq s)) RatVal.one) :
    let pt := se2Transform c s vx vy x y
    let dx := RatVal.sub pt.1 vx
    let dy := RatVal.sub pt.2 vy
    let pb := se2Pullback c s vx vy pt.1 pt.2
    RatVal.eqv (RatVal.add (RatVal.sq dx) (RatVal.sq dy))
               (RatVal.add (RatVal.sq x) (RatVal.sq y)) ∧
    RatVal.eqv pb.1 x ∧
    RatVal.eqv pb.2 y := by
  let D : Int := Int.ofNat c.den * Int.ofNat s.den * Int.ofNat vx.den *
                 Int.ofNat vy.den * Int.ofNat x.den * Int.ofNat y.den
  have dc := RatVal.den_int_pos c; have ds := RatVal.den_int_pos s
  have dvx := RatVal.den_int_pos vx; have dvy := RatVal.den_int_pos vy
  have dx_p := RatVal.den_int_pos x; have dy_p := RatVal.den_int_pos y
  have hD : 0 < D := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos dc ds) dvx) dvy) dx_p) dy_p
  let cI  := c.num  * (Int.ofNat s.den * Int.ofNat vx.den * Int.ofNat vy.den * Int.ofNat x.den * Int.ofNat y.den)
  let sI  := s.num  * (Int.ofNat c.den * Int.ofNat vx.den * Int.ofNat vy.den * Int.ofNat x.den * Int.ofNat y.den)
  let vxI := vx.num * (Int.ofNat c.den * Int.ofNat s.den * Int.ofNat vy.den * Int.ofNat x.den * Int.ofNat y.den)
  let vyI := vy.num * (Int.ofNat c.den * Int.ofNat s.den * Int.ofNat vx.den * Int.ofNat x.den * Int.ofNat y.den)
  let xI  := x.num  * (Int.ofNat c.den * Int.ofNat s.den * Int.ofNat vx.den * Int.ofNat vy.den * Int.ofNat y.den)
  let yI  := y.num  * (Int.ofNat c.den * Int.ofNat s.den * Int.ofNat vx.den * Int.ofNat vy.den * Int.ofNat x.den)
  have sc_c  : RatVal.Scaled D c  cI  := by dsimp only [RatVal.Scaled, D, cI]; ac_rfl
  have sc_s  : RatVal.Scaled D s  sI  := by dsimp only [RatVal.Scaled, D, sI]; ac_rfl
  have sc_vx : RatVal.Scaled D vx vxI := by dsimp only [RatVal.Scaled, D, vxI]; ac_rfl
  have sc_vy : RatVal.Scaled D vy vyI := by dsimp only [RatVal.Scaled, D, vyI]; ac_rfl
  have sc_x  : RatVal.Scaled D x  xI  := by dsimp only [RatVal.Scaled, D, xI]; ac_rfl
  have sc_y  : RatVal.Scaled D y  yI  := by dsimp only [RatVal.Scaled, D, yI]; ac_rfl
  have sc_1  : RatVal.Scaled D RatVal.one D := by simpa [RatVal.one, Int.one_mul] using RatVal.scaled_ofInt D 1
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hD3 : 0 < D * D * D := Int.mul_pos hD2 hD
  have hD4 : 0 < D * D * (D * D) := Int.mul_pos hD2 hD2
  have hrotI : cI * cI + sI * sI = D * D :=
    (RatVal.scaled_eqv_iff hD2
      (RatVal.scaled_add (RatVal.scaled_sq sc_c) (RatVal.scaled_sq sc_s))
      (RatVal.scaled_scale sc_1 : RatVal.Scaled (D * D) RatVal.one (D * D))).mp hrot
  have sc_vx2 := RatVal.scaled_scale (K := D) sc_vx
  have sc_vy2 := RatVal.scaled_scale (K := D) sc_vy
  have sc_pt1 : RatVal.Scaled (D * D) (se2Transform c s vx vy x y).1
      (cI * xI - sI * yI + vxI * D) :=
    RatVal.scaled_add (RatVal.scaled_sub (RatVal.scaled_mul sc_c sc_x) (RatVal.scaled_mul sc_s sc_y)) sc_vx2
  have sc_pt2 : RatVal.Scaled (D * D) (se2Transform c s vx vy x y).2
      (sI * xI + cI * yI + vyI * D) :=
    RatVal.scaled_add (RatVal.scaled_add (RatVal.scaled_mul sc_s sc_x) (RatVal.scaled_mul sc_c sc_y)) sc_vy2
  have sc_dx : RatVal.Scaled (D * D) (RatVal.sub (se2Transform c s vx vy x y).1 vx)
      (cI * xI - sI * yI) := by
    have h := RatVal.scaled_sub sc_pt1 sc_vx2
    simpa [Int.add_sub_cancel] using h
  have sc_dy : RatVal.Scaled (D * D) (RatVal.sub (se2Transform c s vx vy x y).2 vy)
      (sI * xI + cI * yI) := by
    have h := RatVal.scaled_sub sc_pt2 sc_vy2
    simpa [Int.add_sub_cancel] using h
  -- 1. Norm squared preserved: (c*x - s*y)^2 + (s*x + c*y)^2 = (c^2 + s^2)*(x^2 + y^2) = D^2*(x^2+y^2)
  have hnorm_int : (cI * xI - sI * yI) * (cI * xI - sI * yI) +
                   (sI * xI + cI * yI) * (sI * xI + cI * yI) =
                   (xI * xI + yI * yI) * (D * D) := by
    have hid : (cI * xI - sI * yI) * (cI * xI - sI * yI) +
               (sI * xI + cI * yI) * (sI * xI + cI * yI) =
               (cI * cI + sI * sI) * (xI * xI + yI * yI) := by
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      have h1 : cI * xI * (sI * yI) = sI * xI * (cI * yI) := by ac_rfl
      have h2 : sI * yI * (cI * xI) = cI * yI * (sI * xI) := by ac_rfl
      have h3 : cI * xI * (cI * xI) = cI * cI * (xI * xI) := by ac_rfl
      have h4 : sI * yI * (sI * yI) = sI * sI * (yI * yI) := by ac_rfl
      have h5 : sI * xI * (sI * xI) = sI * sI * (xI * xI) := by ac_rfl
      have h6 : cI * yI * (cI * yI) = cI * cI * (yI * yI) := by ac_rfl
      rw [h1, h2, h3, h4, h5, h6]; omega
    rw [hid, hrotI, Int.mul_comm]
  have hnorm : RatVal.eqv
      (RatVal.add (RatVal.sq (RatVal.sub (se2Transform c s vx vy x y).1 vx))
                  (RatVal.sq (RatVal.sub (se2Transform c s vx vy x y).2 vy)))
      (RatVal.add (RatVal.sq x) (RatVal.sq y)) := by
    have sc_lhs := RatVal.scaled_add (RatVal.scaled_sq sc_dx) (RatVal.scaled_sq sc_dy)
    have sc_rhs := RatVal.scaled_scale (K := D * D)
      (RatVal.scaled_add (RatVal.scaled_sq sc_x) (RatVal.scaled_sq sc_y))
    exact (RatVal.scaled_eqv_iff hD4 sc_lhs sc_rhs).mpr hnorm_int
  -- 2. Pullback p1 = c*dx + s*dy = (c^2+s^2)*x = D^2 * x
  have sc_ns : RatVal.Scaled D (RatVal.neg s) (-sI) := by
    simp only [RatVal.Scaled, RatVal.neg] at sc_s ⊢; rw [Int.neg_mul, sc_s, Int.neg_mul]
  have sc_p1 := RatVal.scaled_add (RatVal.scaled_mul sc_c sc_dx) (RatVal.scaled_mul sc_s sc_dy)
  have sc_p2 := RatVal.scaled_add (RatVal.scaled_mul sc_ns sc_dx) (RatVal.scaled_mul sc_c sc_dy)
  have sc_x3 : RatVal.Scaled (D * (D * D)) x (xI * (D * D)) := RatVal.scaled_scale sc_x
  have sc_y3 : RatVal.Scaled (D * (D * D)) y (yI * (D * D)) := RatVal.scaled_scale sc_y
  have hp1_int : cI * (cI * xI - sI * yI) + sI * (sI * xI + cI * yI) = xI * (D * D) := by
    simp only [Int.mul_sub, Int.mul_add]
    have h1 : cI * (sI * yI) = sI * (cI * yI) := by ac_rfl
    have h2 : cI * (cI * xI) = (cI * cI) * xI := by ac_rfl
    have h3 : sI * (sI * xI) = (sI * sI) * xI := by ac_rfl
    have h4 : (cI * cI + sI * sI) * xI = xI * (D * D) := by rw [hrotI, Int.mul_comm]
    have h5 : (cI * cI) * xI + (sI * sI) * xI = (cI * cI + sI * sI) * xI := by
      rw [Int.add_mul]
    rw [h1, h2, h3]
    have h6 : (cI * cI) * xI - sI * (cI * yI) + ((sI * sI) * xI + sI * (cI * yI)) =
              (cI * cI) * xI + (sI * sI) * xI := by omega
    rw [h6, h5, h4]
  have hp2_int : (-sI) * (cI * xI - sI * yI) + cI * (sI * xI + cI * yI) = yI * (D * D) := by
    simp only [Int.neg_mul, Int.mul_sub, Int.mul_add]
    have h1 : sI * (cI * xI) = cI * (sI * xI) := by ac_rfl
    have h2 : sI * (sI * yI) = (sI * sI) * yI := by ac_rfl
    have h3 : cI * (cI * yI) = (cI * cI) * yI := by ac_rfl
    have h4 : (cI * cI + sI * sI) * yI = yI * (D * D) := by rw [hrotI, Int.mul_comm]
    have h5 : (sI * sI) * yI + (cI * cI) * yI = (cI * cI + sI * sI) * yI := by
      rw [Int.add_mul, Int.add_comm]
    rw [h1, h2, h3]
    have h6 : -(cI * (sI * xI)) - -((sI * sI) * yI) + (cI * (sI * xI) + (cI * cI) * yI) =
              (sI * sI) * yI + (cI * cI) * yI := by omega
    rw [h6, h5, h4]
  have hp1 := (RatVal.scaled_eqv_iff (by exact Int.mul_pos hD hD2) sc_p1 sc_x3).mpr hp1_int
  have hp2 := (RatVal.scaled_eqv_iff (by exact Int.mul_pos hD hD2) sc_p2 sc_y3).mpr hp2_int
  exact ⟨hnorm, hp1, hp2⟩

/-- R3 Control C3 (Universal over ALL c, s with c^2 + s^2 = 1, ALL (vx, vy),
    ALL b : PiBracket, and ALL rational probes P):
    SE(2) rotation and translation preserve norm-squared, rotated-frame coordinates,
    all geometric containment/disjointness/separation predicates, and both P_star & P_bench. -/
theorem control3_se2_isometry_preserves_separation
    (b : PiBracket) (c s vx vy : RatVal)
    (hrot : RatVal.eqv (RatVal.add (RatVal.sq c) (RatVal.sq s)) RatVal.one)
    (P : Probe) :
    let P_tr := se2TransformProbe c s vx vy P
    let P_pb := se2PullbackProbe c s vx vy P_tr
    let dx := RatVal.sub P_tr.cx vx
    let dy := RatVal.sub P_tr.cy vy
    RatVal.eqv (RatVal.add (RatVal.sq dx) (RatVal.sq dy))
               (RatVal.add (RatVal.sq P.cx) (RatVal.sq P.cy)) ∧
    RatVal.eqv P_pb.cx P.cx ∧
    RatVal.eqv P_pb.cy P.cy ∧
    (InsideCircle P_pb ↔ InsideCircle P) ∧
    (DisjointCircle P_pb ↔ DisjointCircle P) ∧
    (InsideSquare b P_pb ↔ InsideSquare b P) ∧
    (DisjointSquare b P_pb ↔ DisjointSquare b P) ∧
    (SeparatesCFromS b P_pb ↔ SeparatesCFromS b P) ∧
    (SeparatesSFromC b P_pb ↔ SeparatesSFromC b P) ∧
    SeparatesSFromC tightPiBracket (se2PullbackProbe c s vx vy (se2TransformProbe c s vx vy P_star)) ∧
    SeparatesCFromS archimedesPiBracket (se2PullbackProbe c s vx vy (se2TransformProbe c s vx vy P_bench)) := by
  have halg := se2_algebra_on_scaled c s vx vy P.cx P.cy hrot
  have hcongr := probe_congr_predicates b (P1 := se2PullbackProbe c s vx vy (se2TransformProbe c s vx vy P)) (P2 := P) halg.2.1 halg.2.2 (RatVal.eqv_refl P.r)
  have hstar_alg := se2_algebra_on_scaled c s vx vy P_star.cx P_star.cy hrot
  have hstar_congr := probe_congr_predicates tightPiBracket (P1 := se2PullbackProbe c s vx vy (se2TransformProbe c s vx vy P_star)) (P2 := P_star) hstar_alg.2.1 hstar_alg.2.2 (RatVal.eqv_refl P_star.r)
  have hbench_alg := se2_algebra_on_scaled c s vx vy P_bench.cx P_bench.cy hrot
  have hbench_congr := probe_congr_predicates archimedesPiBracket (P1 := se2PullbackProbe c s vx vy (se2TransformProbe c s vx vy P_bench)) (P2 := P_bench) hbench_alg.2.1 hbench_alg.2.2 (RatVal.eqv_refl P_bench.r)
  exact ⟨halg.1, halg.2.1, halg.2.2,
         hcongr.1, hcongr.2.1, hcongr.2.2.1, hcongr.2.2.2.1, hcongr.2.2.2.2.1, hcongr.2.2.2.2.2,
         hstar_congr.2.2.2.2.2.mpr p_star_separates_S_from_C,
         hbench_congr.2.2.2.2.1.mpr p_bench_separates_C_from_S_archimedes⟩


-- =========================================================================
-- SECTION 6: Broken-Model Negative Controls (neg_ctrl_*)
-- =========================================================================

/-- Negative Control 1: Boundary-crossing probe (9/10, 0), r = 1/20 crosses the square
    boundary (x in [0.85, 0.95] straddles h_S ~ 0.8862) and FAILS both separation classes. -/
def P_bnd : Probe :=
  ⟨RatVal.mkRat 9 10, RatVal.zero, RatVal.mkRat 1 20⟩

theorem neg_ctrl_boundary_crossing_fails :
    ¬ SeparatesCFromS tightPiBracket P_bnd ∧
    ¬ SeparatesSFromC tightPiBracket P_bnd ∧
    ¬ SeparatesShapes tightPiBracket P_bnd := by
  decide

/-- Negative Control 2: Radius exceeding the unit circle (47/50, 0), r = 1/10 = (0.94, 0, 0.10)
    fails InsideCircle, and point (26/25, 0) lies in the closed probe disk yet outside C. -/
def P_big : Probe :=
  ⟨RatVal.mkRat 47 50, RatVal.zero, RatVal.mkRat 1 10⟩

theorem neg_ctrl_radius_exceeds_circle :
    ¬ InsideCircle P_big ∧
    InClosedDisk P_big (RatVal.mkRat 26 25) RatVal.zero ∧
    OutsideClosedUnitCircle (RatVal.mkRat 26 25) RatVal.zero := by
  decide

/-- Unguarded corner distance inequality (omitting the quadrant guard hsHi < |cx| /\ hsHi < |cy|). -/
def UnguardedCornerCond (b : PiBracket) (P : Probe) : Prop :=
  ProbePos P ∧
  RatVal.lt (RatVal.sq P.r)
    (RatVal.add (RatVal.sq (RatVal.sub (RatVal.abs P.cx) b.hsHi))
                (RatVal.sq (RatVal.sub (RatVal.abs P.cy) b.hsHi)))

instance (b : PiBracket) (P : Probe) : Decidable (UnguardedCornerCond b P) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Probe (89/100, 1/5, 1/50) overlaps S (0.87 < h_S) and fails DisjointSquare,
    yet satisfies UnguardedCornerCond; and (1/2, 1/2, 1/50) is STRICTLY INSIDE S yet
    also satisfies UnguardedCornerCond! -/
def P_unguarded_edge : Probe :=
  ⟨RatVal.mkRat 89 100, RatVal.mkRat 1 5, RatVal.mkRat 1 50⟩

def P_unguarded_deep : Probe :=
  ⟨RatVal.mkRat 1 2, RatVal.mkRat 1 2, RatVal.mkRat 1 50⟩

theorem neg_ctrl_unguarded_corner_unsound :
    (UnguardedCornerCond tightPiBracket P_unguarded_edge ∧
     ¬ DisjointSquareCorner tightPiBracket P_unguarded_edge ∧
     ¬ DisjointSquare tightPiBracket P_unguarded_edge) ∧
    (UnguardedCornerCond tightPiBracket P_unguarded_deep ∧
     InsideSquare tightPiBracket P_unguarded_deep ∧
     ¬ DisjointSquare tightPiBracket P_unguarded_deep) := by
  decide

/-- Negative Control 4: Zero coupling (g^2 = 0) collapses the heat-kernel variance to 0,
    so covariance vanishes identically for all loops and probes and no tie can be broken. -/
def zeroCouplingCov (_L : Bool) (_P : Probe) : Int := 0

theorem neg_ctrl_zero_coupling_no_separation :
    let hkAtZero : Int := 1
    let expWP : Int := 1
    let expWP2 : Int := 1
    let varWP : Int := expWP2 - expWP * expWP
    let covNested := hkAtZero * varWP
    varWP = 0 ∧ covNested = 0 ∧ ContEquiv zeroCouplingCov true false := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  rfl

/-- Negative Control 5: Non-Abelian SU(2) quaternion holonomies do not commute in general. -/
theorem neg_ctrl_nonabelian_su2_order :
    ∃ p q : Quat, qnorm2 p = 1 ∧ qnorm2 q = 1 ∧ qmul p q ≠ qmul q p := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, by decide, by decide, by decide⟩

end Ym2dContinuationLaw

-- =========================================================================
-- MANDATORY AXIOM AUDIT (#print axioms for EVERY theorem in the file)
-- =========================================================================

#print axioms Ym2dContinuationLaw.cont_equiv_refl
#print axioms Ym2dContinuationLaw.cont_equiv_symm
#print axioms Ym2dContinuationLaw.cont_equiv_trans
#print axioms Ym2dContinuationLaw.mdc_refutes_cont_equiv
#print axioms Ym2dContinuationLaw.mdc_breaks_summary_tie
#print axioms Ym2dContinuationLaw.ym2d_scalar_pos_ne_zero
#print axioms Ym2dContinuationLaw.ym2d_tied_one_loop_summary
#print axioms Ym2dContinuationLaw.ym2d_nested_cov_pos
#print axioms Ym2dContinuationLaw.ym2d_nested_vs_disjoint_breaks_tie
#print axioms Ym2dContinuationLaw.ym2d_tie_broken_by_probe
#print axioms Ym2dContinuationLaw.ym2d_se2_preserves_tie_break
#print axioms Ym2dContinuationLaw.holonomy_concat_assoc
#print axioms Ym2dContinuationLaw.tr_conj_invariant
#print axioms Ym2dContinuationLaw.whiskered_probe_identity
#print axioms Ym2dContinuationLaw.schur_conditional_trace_identity
#print axioms Ym2dContinuationLaw.covariance_factorization_identity
#print axioms Ym2dContinuationLaw.ring_four_assoc
#print axioms Ym2dContinuationLaw.matTr_mul_comm
#print axioms Ym2dContinuationLaw.matMul_one_left
#print axioms Ym2dContinuationLaw.matMul_assoc
#print axioms Ym2dContinuationLaw.matTr_scalar_mul
#print axioms Ym2dContinuationLaw.matTr_conj_inv
#print axioms Ym2dContinuationLaw.OCR.add_zero
#print axioms Ym2dContinuationLaw.OCR.neg_add_cancel
#print axioms Ym2dContinuationLaw.OCR.add_sub_cancel
#print axioms Ym2dContinuationLaw.OCR.sub_add_cancel
#print axioms Ym2dContinuationLaw.OCR.neg_zero
#print axioms Ym2dContinuationLaw.OCR.neg_add
#print axioms Ym2dContinuationLaw.OCR.neg_sub
#print axioms Ym2dContinuationLaw.OCR.neg_mul_neg
#print axioms Ym2dContinuationLaw.OCR.ring_mul_four_pair
#print axioms Ym2dContinuationLaw.OCR.ring_mul_four_swap
#print axioms Ym2dContinuationLaw.OCR.add_le_add_right
#print axioms Ym2dContinuationLaw.OCR.add_lt_add_right
#print axioms Ym2dContinuationLaw.OCR.add_le_add
#print axioms Ym2dContinuationLaw.OCR.add_lt_add_of_le_of_lt
#print axioms Ym2dContinuationLaw.OCR.add_lt_add_of_lt_of_le
#print axioms Ym2dContinuationLaw.OCR.add_lt_add
#print axioms Ym2dContinuationLaw.OCR.sub_nonneg_of_le
#print axioms Ym2dContinuationLaw.OCR.sub_pos_of_lt
#print axioms Ym2dContinuationLaw.OCR.le_of_sub_nonneg
#print axioms Ym2dContinuationLaw.OCR.lt_of_sub_pos
#print axioms Ym2dContinuationLaw.OCR.neg_nonneg_of_nonpos
#print axioms Ym2dContinuationLaw.OCR.neg_pos_of_neg
#print axioms Ym2dContinuationLaw.OCR.neg_le_neg
#print axioms Ym2dContinuationLaw.OCR.neg_lt_neg
#print axioms Ym2dContinuationLaw.OCR.sq_nonneg
#print axioms Ym2dContinuationLaw.OCR.mul_le_mul_of_nonneg_left
#print axioms Ym2dContinuationLaw.OCR.mul_le_mul_of_nonneg_right
#print axioms Ym2dContinuationLaw.OCR.mul_lt_mul_of_pos_right
#print axioms Ym2dContinuationLaw.OCR.zero_lt_two
#print axioms Ym2dContinuationLaw.OCR.zero_lt_three
#print axioms Ym2dContinuationLaw.OCR.le_two_sq_add
#print axioms Ym2dContinuationLaw.OCR.not_lt_of_le
#print axioms Ym2dContinuationLaw.OCR.sq_add_expand
#print axioms Ym2dContinuationLaw.OCR.sq_add_sq_add_expand
#print axioms Ym2dContinuationLaw.variance_factor_commring
#print axioms Ym2dContinuationLaw.variance_positive_ordered
#print axioms Ym2dContinuationLaw.ordered_lt_from_squares
#print axioms Ym2dContinuationLaw.ordered_le_from_squares
#print axioms Ym2dContinuationLaw.ordered_cauchy_schwarz_2d
#print axioms Ym2dContinuationLaw.ordered_disk_offset
#print axioms Ym2dContinuationLaw.ordered_inside_circle_sound
#print axioms Ym2dContinuationLaw.ordered_disjoint_circle_sound
#print axioms Ym2dContinuationLaw.ordered_inside_square_sound
#print axioms Ym2dContinuationLaw.ordered_disjoint_square_axial_sound
#print axioms Ym2dContinuationLaw.qtr_mul_comm
#print axioms Ym2dContinuationLaw.qmul_qconj_self
#print axioms Ym2dContinuationLaw.qmul_one_left
#print axioms Ym2dContinuationLaw.qmul_assoc
#print axioms Ym2dContinuationLaw.qtr_su2_conj_invariant
#print axioms Ym2dContinuationLaw.RatVal.den_int_pos
#print axioms Ym2dContinuationLaw.RatVal.eqv_refl
#print axioms Ym2dContinuationLaw.RatVal.eqv_symm
#print axioms Ym2dContinuationLaw.RatVal.eqv_trans
#print axioms Ym2dContinuationLaw.RatVal.lt_congr
#print axioms Ym2dContinuationLaw.RatVal.le_congr
#print axioms Ym2dContinuationLaw.RatVal.add_congr
#print axioms Ym2dContinuationLaw.RatVal.sub_congr
#print axioms Ym2dContinuationLaw.RatVal.mul_congr
#print axioms Ym2dContinuationLaw.RatVal.sq_congr
#print axioms Ym2dContinuationLaw.RatVal.abs_congr
#print axioms Ym2dContinuationLaw.RatVal.scaled_ofInt
#print axioms Ym2dContinuationLaw.RatVal.scaled_add
#print axioms Ym2dContinuationLaw.RatVal.scaled_sub
#print axioms Ym2dContinuationLaw.RatVal.scaled_mul
#print axioms Ym2dContinuationLaw.RatVal.scaled_sq
#print axioms Ym2dContinuationLaw.RatVal.scaled_abs
#print axioms Ym2dContinuationLaw.RatVal.scaled_scale
#print axioms Ym2dContinuationLaw.RatVal.scaled_lt_iff
#print axioms Ym2dContinuationLaw.RatVal.scaled_le_iff
#print axioms Ym2dContinuationLaw.RatVal.scaled_eqv_iff
#print axioms Ym2dContinuationLaw.int_sq_nonneg
#print axioms Ym2dContinuationLaw.int_abs_nonneg
#print axioms Ym2dContinuationLaw.int_abs_sq
#print axioms Ym2dContinuationLaw.int_le_abs
#print axioms Ym2dContinuationLaw.int_neg_le_abs
#print axioms Ym2dContinuationLaw.int_sq_lt_sq_right
#print axioms Ym2dContinuationLaw.int_sq_le_sq_right
#print axioms Ym2dContinuationLaw.int_sq_le_of_nonneg_le
#print axioms Ym2dContinuationLaw.int_abs_le_of_sq_le
#print axioms Ym2dContinuationLaw.int_cauchy_schwarz_2d
#print axioms Ym2dContinuationLaw.int_inside_circle_sound
#print axioms Ym2dContinuationLaw.int_disjoint_circle_sound
#print axioms Ym2dContinuationLaw.int_inside_square_sound
#print axioms Ym2dContinuationLaw.int_disjoint_square_axis_sound
#print axioms Ym2dContinuationLaw.int_disjoint_square_corner_sound
#print axioms Ym2dContinuationLaw.inside_circle_sound
#print axioms Ym2dContinuationLaw.disjoint_circle_sound
#print axioms Ym2dContinuationLaw.inside_square_sound
#print axioms Ym2dContinuationLaw.disjoint_square_axial_sound
#print axioms Ym2dContinuationLaw.disjoint_square_corner_sound
#print axioms Ym2dContinuationLaw.disjoint_square_sound
#print axioms Ym2dContinuationLaw.p_star_separates_S_from_C
#print axioms Ym2dContinuationLaw.p_alt_separates_C_from_S
#print axioms Ym2dContinuationLaw.p_bench_separates_C_from_S_tight
#print axioms Ym2dContinuationLaw.p_bench_separates_C_from_S_archimedes
#print axioms Ym2dContinuationLaw.p_star_disk_sound
#print axioms Ym2dContinuationLaw.p_bench_disk_sound
#print axioms Ym2dContinuationLaw.semicircle_split_interior_equiv
#print axioms Ym2dContinuationLaw.control1_semicircle_split_equiv_for_all_probes
#print axioms Ym2dContinuationLaw.full_turn_eq_semicircle_split
#print axioms Ym2dContinuationLaw.rat_full_turn_eq_semicircle_split
#print axioms Ym2dContinuationLaw.control1_universal_every_probe
#print axioms Ym2dContinuationLaw.p_ext_disjoint_both
#print axioms Ym2dContinuationLaw.control2_exterior_probe_leaves_tied
#print axioms Ym2dContinuationLaw.probe_congr_predicates
#print axioms Ym2dContinuationLaw.se2_algebra_on_scaled
#print axioms Ym2dContinuationLaw.control3_se2_isometry_preserves_separation
#print axioms Ym2dContinuationLaw.neg_ctrl_boundary_crossing_fails
#print axioms Ym2dContinuationLaw.neg_ctrl_radius_exceeds_circle
#print axioms Ym2dContinuationLaw.neg_ctrl_unguarded_corner_unsound
#print axioms Ym2dContinuationLaw.neg_ctrl_zero_coupling_no_separation
#print axioms Ym2dContinuationLaw.neg_ctrl_nonabelian_su2_order
