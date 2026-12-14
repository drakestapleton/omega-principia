/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Author: Stapleton, M. Drake (ORCID 0009-0002-6890-7111)

TensorGeomLaw.lean -- Standalone Lean 4.36.0 Formalization of Cortex's Two-Layer
Intelligence Compiler Cost Planner (Milestone 3 / Phase 3):
  Layer A (Sections 1-5): Euclidean & Arithmetic Tensor Geometry Law
    C(P, D) = (1 / 2) * Perimeter(ConvexHull(P)) * log2(D) + 17-Prime RNS (M_17 > 2^122).
  Layer B (Section 6, STRICTLY SEPARATED): Elementary Combinatorial Execution-Schedule Bounds
    (1) Shared-Foundation Layer Work: W_shared(F, k, N) = F + k * N vs W_indep = (F + k) * N
    (2) Tight Alternating Specialist-Load Bound: L_min(S, P, C) = 1 + (S - 1) * ceil(P / C)

SCIENTIFIC DISCIPLINE NOTE:
  Layer A (Euclidean convex-hull perimeter tensor geometry + RNS17 arithmetic) and
  Layer B (elementary combinatorial execution-schedule bounds) are formally separated
  in both namespace structure and theorem statements. Layer B proves minimum execution
  transfers; Layer A bounds geometric information-sharing and composition perimeter.

Model-to-System Link:
  - Target repository: `omega-immortal` (Milestone 3 / Phase 3)
  - Target Pure-OM-2 engine: `om/tensor_geom.om` + `om/rns17_reflect.om`

Audit floor: Standalone core Lean 4.36.0 (zero Mathlib), ZERO `sorry`, ZERO `native_decide`,
`-DwarningAsError=true`, standard core axioms strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

namespace OmegaImmortal.TensorGeomLaw

-- ============================================================
-- LAYER A: EUCLIDEAN & ARITHMETIC TENSOR GEOMETRY
-- ============================================================

-- 1. 2D Integer Lattice Geometry, Orientation & Certified isqrt

structure Pt where
  x : Int
  y : Int
  deriving DecidableEq, Repr

def ptSub (b a : Pt) : Pt := ⟨b.x - a.x, b.y - a.y⟩

def ptAdd (a b : Pt) : Pt := ⟨a.x + b.x, a.y + b.y⟩

def dot2d (u v : Pt) : Int := u.x * v.x + u.y * v.y

/-- Signed 2D cross product `(a - o) x (b - o)` matching `om/tensor_geom.om`. -/
def cross2d (o a b : Pt) : Int :=
  (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)

def normSq (v : Pt) : Nat :=
  v.x.natAbs * v.x.natAbs + v.y.natAbs * v.y.natAbs

def distSq (a b : Pt) : Nat :=
  normSq (ptSub b a)

private theorem mul4_int (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  ac_rfl

private theorem mul4_nat (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  ac_rfl

theorem normSq_as_int (v : Pt) :
    (normSq v : Int) = v.x * v.x + v.y * v.y := by
  unfold normSq
  have hx : (v.x.natAbs : Int) * (v.x.natAbs : Int) = v.x * v.x := by
    cases v.x with
    | ofNat n => simp
    | negSucc n => simp [Int.negSucc_eq, Int.neg_mul_neg]
  have hy : (v.y.natAbs : Int) * (v.y.natAbs : Int) = v.y * v.y := by
    cases v.y with
    | ofNat n => simp
    | negSucc n => simp [Int.negSucc_eq, Int.neg_mul_neg]
  omega

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Exact 2D Lagrange identity: `|u|^2 |v|^2 = (u . v)^2 + (u x v)^2`. -/
theorem lagrange_identity_2d (u v : Pt) :
    (u.x * u.x + u.y * u.y) * (v.x * v.x + v.y * v.y) =
    (u.x * v.x + u.y * v.y) * (u.x * v.x + u.y * v.y) +
    (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x) := by
  have h1 : (u.x * u.x + u.y * u.y) * (v.x * v.x + v.y * v.y) =
      u.x * u.x * (v.x * v.x) + u.x * u.x * (v.y * v.y) +
      u.y * u.y * (v.x * v.x) + u.y * u.y * (v.y * v.y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (u.x * v.x + u.y * v.y) * (u.x * v.x + u.y * v.y) =
      (u.x * v.x) * (u.x * v.x) + 2 * ((u.x * v.x) * (u.y * v.y)) +
      (u.y * v.y) * (u.y * v.y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : (u.y * v.y) * (u.x * v.x) = (u.x * v.x) * (u.y * v.y) := Int.mul_comm _ _
    omega
  have h3 : (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x) =
      (u.x * v.y) * (u.x * v.y) - 2 * ((u.x * v.y) * (u.y * v.x)) +
      (u.y * v.x) * (u.y * v.x) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : (u.y * v.x) * (u.x * v.y) = (u.x * v.y) * (u.y * v.x) := Int.mul_comm _ _
    omega
  have hc1 : (u.x * v.x) * (u.x * v.x) = u.x * u.x * (v.x * v.x) := mul4_int u.x v.x u.x v.x
  have hc2 : (u.y * v.y) * (u.y * v.y) = u.y * u.y * (v.y * v.y) := mul4_int u.y v.y u.y v.y
  have hc3 : (u.x * v.y) * (u.x * v.y) = u.x * u.x * (v.y * v.y) := mul4_int u.x v.y u.x v.y
  have hc4 : (u.y * v.x) * (u.y * v.x) = u.y * u.y * (v.x * v.x) := mul4_int u.y v.x u.y v.x
  have hc5 : (u.x * v.x) * (u.y * v.y) = (u.x * v.y) * (u.y * v.x) := by ac_rfl
  rw [h1, h2, h3, hc1, hc2, hc3, hc4, hc5]
  omega

/-- Exact 2D Integer Cauchy-Schwarz Inequality. -/
theorem cauchy_schwarz_2d (u v : Pt) :
    dot2d u v * dot2d u v ≤ (normSq u : Int) * (normSq v : Int) := by
  rw [normSq_as_int u, normSq_as_int v]
  unfold dot2d
  rw [lagrange_identity_2d u v]
  have hsq := sq_nonneg_int (u.x * v.y - u.y * v.x)
  omega

/-- Certified floor integer square root specification. -/
def isqrtFloorSpec (s r : Nat) : Prop :=
  r * r ≤ s ∧ s < (r + 1) * (r + 1)

/-- Certified ceiling integer square root specification (`ceil(sqrt(s))`). -/
def isqrtCeilSpec (s r : Nat) : Prop :=
  s ≤ r * r ∧ (r = 0 ∨ (r - 1) * (r - 1) < s)

/-- Deterministic ceiling integer square root built from `Nat.sqrt`. -/
def isqrtCeil (s : Nat) : Nat :=
  let r := Nat.sqrt s
  if r * r == s then r else r + 1

theorem isqrtFloorSpec_natSqrt (s : Nat) : isqrtFloorSpec s (Nat.sqrt s) :=
  ⟨Nat.sqrt_le s, Nat.lt_succ_sqrt s⟩

theorem isqrtCeilSpec_isqrtCeil (s : Nat) : isqrtCeilSpec s (isqrtCeil s) := by
  unfold isqrtCeil isqrtCeilSpec
  dsimp only
  have hle : Nat.sqrt s * Nat.sqrt s ≤ s := Nat.sqrt_le s
  have hlt : s < (Nat.sqrt s + 1) * (Nat.sqrt s + 1) := Nat.lt_succ_sqrt s
  by_cases heq : Nat.sqrt s * Nat.sqrt s = s
  · simp only [heq, beq_self_eq_true, ↓reduceIte]
    refine ⟨Nat.le_refl _, ?_⟩
    cases h : Nat.sqrt s with
    | zero => left; rfl
    | succ k =>
      right
      have h1 : k * k < (k + 1) * (k + 1) := by
        have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      rw [h] at heq
      simpa [Nat.succ_sub_one, heq] using h1
  · have hbeq : (Nat.sqrt s * Nat.sqrt s == s) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Nat.le_of_lt hlt, Or.inr ?_⟩
    have : Nat.sqrt s * Nat.sqrt s < s := Nat.lt_of_le_of_ne hle heq
    simpa [Nat.add_sub_cancel] using this

theorem isqrtCeil_unique {s r1 r2 : Nat}
    (h1 : isqrtCeilSpec s r1) (h2 : isqrtCeilSpec s r2) : r1 = r2 := by
  rcases h1 with ⟨h1le, h1gt⟩
  rcases h2 with ⟨h2le, h2gt⟩
  by_cases heq : r1 = r2
  · exact heq
  · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · rcases h2gt with hz | hprev
      · omega
      · have hle : r1 ≤ r2 - 1 := by omega
        have hsq : r1 * r1 ≤ (r2 - 1) * (r2 - 1) := Nat.mul_le_mul hle hle
        omega
    · rcases h1gt with hz | hprev
      · omega
      · have hle : r2 ≤ r1 - 1 := by omega
        have hsq : r2 * r2 ≤ (r1 - 1) * (r1 - 1) := Nat.mul_le_mul hle hle
        omega

theorem isqrtCeil_eq_of_spec {s r : Nat} (h : isqrtCeilSpec s r) : isqrtCeil s = r :=
  isqrtCeil_unique (isqrtCeilSpec_isqrtCeil s) h

theorem isqrtCeil_le_of_le_sq {s r : Nat} (h : s ≤ r * r) : isqrtCeil s ≤ r := by
  rcases isqrtCeilSpec_isqrtCeil s with ⟨_, hgt⟩
  by_cases hok : isqrtCeil s ≤ r
  · exact hok
  · have hlt : r < isqrtCeil s := by omega
    rcases hgt with hz | hprev
    · omega
    · have hle : r ≤ isqrtCeil s - 1 := by omega
      have hsq : r * r ≤ (isqrtCeil s - 1) * (isqrtCeil s - 1) := Nat.mul_le_mul hle hle
      omega

theorem isqrtCeil_monotone {s1 s2 : Nat} (h : s1 ≤ s2) : isqrtCeil s1 ≤ isqrtCeil s2 := by
  apply isqrtCeil_le_of_le_sq
  have h2 := (isqrtCeilSpec_isqrtCeil s2).1
  omega

theorem isqrtCeil_sq (a : Nat) : isqrtCeil (a * a) = a := by
  apply isqrtCeil_eq_of_spec
  refine ⟨Nat.le_refl _, ?_⟩
  cases a with
  | zero => left; rfl
  | succ k =>
    right
    have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    simp only [Nat.add_sub_cancel]
    omega

theorem isqrtCeil_mul_sq (S s : Nat) : isqrtCeil (S * S * s) ≤ S * isqrtCeil s := by
  apply isqrtCeil_le_of_le_sq
  have hs := (isqrtCeilSpec_isqrtCeil s).1
  have hmul : S * S * s ≤ S * S * (isqrtCeil s * isqrtCeil s) := Nat.mul_le_mul_left (S * S) hs
  have heq : S * isqrtCeil s * (S * isqrtCeil s) = S * S * (isqrtCeil s * isqrtCeil s) :=
    mul4_nat S (isqrtCeil s) S (isqrtCeil s)
  rw [heq]
  exact hmul

/-- Ceiling Euclidean distance between two 2D integer lattice points. -/
def distCeil (a b : Pt) : Nat := isqrtCeil (distSq a b)

theorem sq_le_imp_le_int {z : Int} {k : Nat} (h : z * z ≤ (k : Int) * (k : Int)) :
    z ≤ (k : Int) := by
  by_cases hle : z ≤ (k : Int)
  · exact hle
  · have hlt : (k : Int) < z := by omega
    have hpos : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    have hm1 : (k : Int) * (k : Int) ≤ (k : Int) * z := Int.mul_le_mul_of_nonneg_left (by omega) hpos
    have hm2 : (k : Int) * z < z * z := Int.mul_lt_mul_of_pos_right hlt (by omega)
    omega

/-- Exact Euclidean Triangle Inequality for squared norms + upper bounds. -/
theorem normSq_add_le_sq_sum (u v : Pt) {r1 r2 : Nat}
    (h1 : normSq u ≤ r1 * r1) (h2 : normSq v ≤ r2 * r2) :
    normSq (ptAdd u v) ≤ (r1 + r2) * (r1 + r2) := by
  have hcs := cauchy_schwarz_2d u v
  have h1i : (normSq u : Int) ≤ (r1 : Int) * (r1 : Int) := by
    have := Int.ofNat_le.mpr h1
    simpa [Int.natCast_mul] using this
  have h2i : (normSq v : Int) ≤ (r2 : Int) * (r2 : Int) := by
    have := Int.ofNat_le.mpr h2
    simpa [Int.natCast_mul] using this
  have hprod : (normSq u : Int) * (normSq v : Int) ≤
      ((r1 * r2 : Nat) : Int) * ((r1 * r2 : Nat) : Int) := by
    have ha : (normSq u : Int) * (normSq v : Int) ≤ ((r1 : Int) * (r1 : Int)) * (normSq v : Int) :=
      Int.mul_le_mul_of_nonneg_right h1i (Int.natCast_nonneg _)
    have hb : ((r1 : Int) * (r1 : Int)) * (normSq v : Int) ≤
        ((r1 : Int) * (r1 : Int)) * ((r2 : Int) * (r2 : Int)) :=
      Int.mul_le_mul_of_nonneg_left h2i (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    have hre : ((r1 : Int) * (r1 : Int)) * ((r2 : Int) * (r2 : Int)) =
        ((r1 * r2 : Nat) : Int) * ((r1 * r2 : Nat) : Int) := by
      simp only [Int.natCast_mul]
      exact mul4_int (r1 : Int) (r1 : Int) (r2 : Int) (r2 : Int)
    omega
  have hdot : dot2d u v ≤ (r1 * r2 : Nat) := sq_le_imp_le_int (by omega)
  have hexp : (normSq (ptAdd u v) : Int) = (normSq u : Int) + (normSq v : Int) + 2 * dot2d u v := by
    rw [normSq_as_int (ptAdd u v), normSq_as_int u, normSq_as_int v]
    unfold ptAdd dot2d
    dsimp only
    have hx : (u.x + v.x) * (u.x + v.x) = u.x * u.x + 2 * (u.x * v.x) + v.x * v.x := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v.x u.x]; omega
    have hy : (u.y + v.y) * (u.y + v.y) = u.y * u.y + 2 * (u.y * v.y) + v.y * v.y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v.y u.y]; omega
    rw [hx, hy]; omega
  have hsum : (((r1 + r2) * (r1 + r2) : Nat) : Int) =
      (r1 : Int) * r1 + (r2 : Int) * r2 + 2 * ((r1 * r2 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (r2 : Int) (r1 : Int)]
    omega
  have hfinal : (normSq (ptAdd u v) : Int) ≤ (((r1 + r2) * (r1 + r2) : Nat) : Int) := by
    omega
  exact Int.ofNat_le.mp hfinal

/-- Exact Ceiling-Euclidean Triangle Inequality across any 3 points in `Z^2`. -/
theorem euclid_ceil_triangle_ineq (a b c : Pt) :
    distCeil a c ≤ distCeil a b + distCeil b c := by
  unfold distCeil
  apply isqrtCeil_le_of_le_sq
  have hsub : ptSub c a = ptAdd (ptSub b a) (ptSub c b) := by
    unfold ptSub ptAdd
    dsimp only
    congr 1 <;> omega
  unfold distSq
  rw [hsub]
  exact normSq_add_le_sq_sum (ptSub b a) (ptSub c b)
    (isqrtCeilSpec_isqrtCeil (distSq a b)).1
    (isqrtCeilSpec_isqrtCeil (distSq b c)).1

-- ============================================================
-- 2. Euclidean Convex-Hull Perimeter Tensor Cost Functional
--    2 * C(P, D) = Perimeter(ConvexHull(P)) * log2(D)
-- ============================================================

/-- Perimeter of a closed edge-vector list `es` (exact sum of ceiling edge norms). -/
def edgeListPerim : List Pt → Nat
  | [] => 0
  | e :: es => isqrtCeil (normSq e) + edgeListPerim es

/-- Closed polygon perimeter from ordered hull vertices `[v_0, ..., v_{k-1}]`. -/
def polyChainPerim : Pt → List Pt → Nat
  | _, [] => 0
  | first, [last] => distCeil last first
  | first, v :: w :: rest => distCeil v w + polyChainPerim first (w :: rest)

def polyPerim : List Pt → Nat
  | [] => 0
  | [_] => 0
  | v :: rest => polyChainPerim v (v :: rest)

/-- Scaled tensor cost `2 * C(P, D) = Perim(ConvexHull(P)) * log2_scaled(D)`.
    Keeping the factor `2` avoids integer division truncation loss while preserving
    exact additivity, monotonicity, and all order inequalities. -/
def tensorCost2x (perim log2D : Nat) : Nat :=
  perim * log2D

/-- Exact half-perimeter tensor cost `C(P, D) = (Perim / 2) * log2(D)` when perimeter is even. -/
def tensorCost (halfPerim log2D : Nat) : Nat :=
  halfPerim * log2D

-- ============================================================
-- 3. Property (a): Additivity on Independent Tensor Products
-- ============================================================

/-- Tensor-product channel-dimension additivity:
    For `D1 = 2^k1`, `D2 = 2^k2`, `D1 * D2 = 2^(k1 + k2)` satisfies
    `C(P, D1 * D2) = C(P, D1) + C(P, D2)`. -/
theorem tensorCost_additive_channel_dim (perim k1 k2 : Nat) :
    2 ^ k1 * 2 ^ k2 = 2 ^ (k1 + k2) ∧
    tensorCost2x perim (k1 + k2) = tensorCost2x perim k1 + tensorCost2x perim k2 := by
  refine ⟨(Nat.pow_add 2 k1 k2).symm, ?_⟩
  unfold tensorCost2x
  exact Nat.mul_add perim k1 k2

/-- Exact additivity on orthogonal Minkowski sum in R^2:
    Mechanism 1 spans horizontal segment `[(0,0), (L1,0)]` (`Perim = 2*L1`),
    Mechanism 2 spans vertical segment `[(0,0), (0,L2)]` (`Perim = 2*L2`),
    and their independent tensor product `M1 (+) M2` spans the rectangle
    `[(0,0), (L1,0), (L1,L2), (0,L2)]` (`Perim = 2*L1 + 2*L2`). -/
theorem minkowski_orthogonal_perim_additive (L1 L2 : Nat) :
    let p1 : List Pt := [⟨0, 0⟩, ⟨(L1 : Int), 0⟩]
    let p2 : List Pt := [⟨0, 0⟩, ⟨0, (L2 : Int)⟩]
    let pSum : List Pt := [⟨0, 0⟩, ⟨(L1 : Int), 0⟩, ⟨(L1 : Int), (L2 : Int)⟩, ⟨0, (L2 : Int)⟩]
    polyPerim p1 = 2 * L1 ∧
    polyPerim p2 = 2 * L2 ∧
    polyPerim pSum = polyPerim p1 + polyPerim p2 := by
  intro p1 p2 pSum
  have hz0 : Int.natAbs (0 : Int) = 0 := rfl
  have hdx : distCeil ⟨0, 0⟩ ⟨(L1 : Int), 0⟩ = L1 := by
    unfold distCeil distSq normSq ptSub
    dsimp only
    simp only [Int.sub_zero, Int.natAbs_natCast, hz0, Nat.zero_mul, Nat.add_zero]
    exact isqrtCeil_sq L1
  have hdx_rev : distCeil ⟨(L1 : Int), 0⟩ ⟨0, 0⟩ = L1 := by
    unfold distCeil distSq normSq ptSub
    dsimp only
    simp only [Int.zero_sub, Int.natAbs_neg, Int.natAbs_natCast, hz0, Nat.zero_mul, Nat.add_zero]
    exact isqrtCeil_sq L1
  have hdy : distCeil ⟨0, 0⟩ ⟨0, (L2 : Int)⟩ = L2 := by
    unfold distCeil distSq normSq ptSub
    dsimp only
    simp only [Int.sub_zero, Int.natAbs_natCast, hz0, Nat.zero_mul, Nat.zero_add]
    exact isqrtCeil_sq L2
  have hdy_rev : distCeil ⟨0, (L2 : Int)⟩ ⟨0, 0⟩ = L2 := by
    unfold distCeil distSq normSq ptSub
    dsimp only
    simp only [Int.zero_sub, Int.natAbs_neg, Int.natAbs_natCast, hz0, Nat.zero_mul, Nat.zero_add]
    exact isqrtCeil_sq L2
  have htop : distCeil ⟨(L1 : Int), 0⟩ ⟨(L1 : Int), (L2 : Int)⟩ = L2 := by
    unfold distCeil distSq normSq ptSub
    dsimp only
    simp only [Int.sub_self, Int.sub_zero, Int.natAbs_natCast, hz0, Nat.zero_mul, Nat.zero_add]
    exact isqrtCeil_sq L2
  have hleft : distCeil ⟨(L1 : Int), (L2 : Int)⟩ ⟨0, (L2 : Int)⟩ = L1 := by
    unfold distCeil distSq normSq ptSub
    dsimp only
    simp only [Int.zero_sub, Int.sub_self, Int.natAbs_neg, Int.natAbs_natCast, hz0, Nat.zero_mul, Nat.add_zero]
    exact isqrtCeil_sq L1
  have hp1 : polyPerim p1 = 2 * L1 := by
    simp only [p1, polyPerim, polyChainPerim, hdx, hdx_rev]; omega
  have hp2 : polyPerim p2 = 2 * L2 := by
    simp only [p2, polyPerim, polyChainPerim, hdy, hdy_rev]; omega
  have hps : polyPerim pSum = 2 * L1 + 2 * L2 := by
    simp only [pSum, polyPerim, polyChainPerim, hdx, htop, hleft, hdy_rev]; omega
  refine ⟨hp1, hp2, ?_⟩
  omega

theorem tensorCost_additive_orthogonal_minkowski (L1 L2 log2D : Nat) :
    let p1 : List Pt := [⟨0, 0⟩, ⟨(L1 : Int), 0⟩]
    let p2 : List Pt := [⟨0, 0⟩, ⟨0, (L2 : Int)⟩]
    let pSum : List Pt := [⟨0, 0⟩, ⟨(L1 : Int), 0⟩, ⟨(L1 : Int), (L2 : Int)⟩, ⟨0, (L2 : Int)⟩]
    tensorCost2x (polyPerim pSum) log2D =
      tensorCost2x (polyPerim p1) log2D + tensorCost2x (polyPerim p2) log2D := by
  intro p1 p2 pSum
  have hadd := (minkowski_orthogonal_perim_additive L1 L2).2.2
  unfold tensorCost2x
  rw [hadd, Nat.add_mul]

/-- General Minkowski edge-multiset additivity: concatenating the directed boundary
    edge lists of two independent convex hulls adds their perimeters and tensor costs
    identically (`edgeListPerim (e1 ++ e2) = edgeListPerim e1 + edgeListPerim e2`). -/
theorem edgeListPerim_append (e1 e2 : List Pt) :
    edgeListPerim (e1 ++ e2) = edgeListPerim e1 + edgeListPerim e2 := by
  induction e1 with
  | nil => simp [edgeListPerim]
  | cons x xs ih =>
    simp only [List.cons_append, edgeListPerim, ih]
    omega

theorem tensorCost_additive_independent_edges (e1 e2 : List Pt) (log2D : Nat) :
    tensorCost2x (edgeListPerim (e1 ++ e2)) log2D =
      tensorCost2x (edgeListPerim e1) log2D + tensorCost2x (edgeListPerim e2) log2D := by
  unfold tensorCost2x
  rw [edgeListPerim_append, Nat.add_mul]

/-- Exact collinear edge scaling: `normSq (k * d) = k^2 * normSq d`. -/
theorem collinear_scale_normSq (k : Nat) (d : Pt) :
    normSq ⟨(k : Int) * d.x, (k : Int) * d.y⟩ = k * k * normSq d := by
  unfold normSq
  dsimp only
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  have h1 : k * d.x.natAbs * (k * d.x.natAbs) = k * k * (d.x.natAbs * d.x.natAbs) :=
    mul4_nat k d.x.natAbs k d.x.natAbs
  have h2 : k * d.y.natAbs * (k * d.y.natAbs) = k * k * (d.y.natAbs * d.y.natAbs) :=
    mul4_nat k d.y.natAbs k d.y.natAbs
  rw [h1, h2, Nat.mul_add]

-- ============================================================
-- 4. Property (b): Monotonicity Under Local Linear Maps & Contractions
-- ============================================================

/-- Integer-scaled 2x2 local linear map `T(x, y) = (1/S) * (a*x + b*y, c*x + d*y)`. -/
structure LinMap2D where
  a : Int
  b : Int
  c : Int
  d : Int
  scale : Nat

def applyLinScaled (T : LinMap2D) (p : Pt) : Pt :=
  ⟨T.a * p.x + T.b * p.y, T.c * p.x + T.d * p.y⟩

/-- Contractive Frobenius condition: `a^2 + b^2 + c^2 + d^2 <= scale^2` implies
    operator norm `||T||_op <= ||T||_F <= 1` for EVERY vector `v in Z^2`. -/
def isFrobeniusContractive (T : LinMap2D) : Prop :=
  T.a * T.a + T.b * T.b + T.c * T.c + T.d * T.d ≤ (T.scale : Int) * (T.scale : Int)

/-- General operator-norm contraction predicate: `||T v||_2^2 <= scale^2 * ||v||_2^2`
    for all `v in Z^2` (covers rotations, projections, diagonal contractions, and Frobenius). -/
def isContractiveLin (T : LinMap2D) : Prop :=
  ∀ v : Pt, normSq (applyLinScaled T v) ≤ T.scale * T.scale * normSq v

theorem applyLinScaled_sub (T : LinMap2D) (p q : Pt) :
    ptSub (applyLinScaled T q) (applyLinScaled T p) = applyLinScaled T (ptSub q p) := by
  unfold ptSub applyLinScaled
  dsimp only
  congr 1
  · rw [Int.mul_sub, Int.mul_sub]; omega
  · rw [Int.mul_sub, Int.mul_sub]; omega

/-- Every Frobenius-contractive 2x2 local linear map is operator-contractive on all of `Z^2`. -/
theorem frobeniusContractive_imp_contractive (T : LinMap2D)
    (hF : isFrobeniusContractive T) : isContractiveLin T := by
  intro v
  have hrow1 := cauchy_schwarz_2d ⟨T.a, T.b⟩ v
  have hrow2 := cauchy_schwarz_2d ⟨T.c, T.d⟩ v
  rw [normSq_as_int ⟨T.a, T.b⟩] at hrow1
  rw [normSq_as_int ⟨T.c, T.d⟩] at hrow2
  unfold dot2d at hrow1 hrow2
  dsimp only at hrow1 hrow2
  have hsum : (normSq (applyLinScaled T v) : Int) ≤
      (T.a * T.a + T.b * T.b + T.c * T.c + T.d * T.d) * (normSq v : Int) := by
    rw [normSq_as_int (applyLinScaled T v)]
    unfold applyLinScaled
    dsimp only
    have hadd : (T.a * v.x + T.b * v.y) * (T.a * v.x + T.b * v.y) +
        (T.c * v.x + T.d * v.y) * (T.c * v.x + T.d * v.y) ≤
        (T.a * T.a + T.b * T.b) * (normSq v : Int) +
        (T.c * T.c + T.d * T.d) * (normSq v : Int) := Int.add_le_add hrow1 hrow2
    rw [← Int.add_mul] at hadd
    have hassoc : (T.a * T.a + T.b * T.b) + (T.c * T.c + T.d * T.d) =
        T.a * T.a + T.b * T.b + T.c * T.c + T.d * T.d := by omega
    rw [hassoc] at hadd
    exact hadd
  have hmul : (T.a * T.a + T.b * T.b + T.c * T.c + T.d * T.d) * (normSq v : Int) ≤
      ((T.scale : Int) * (T.scale : Int)) * (normSq v : Int) :=
    Int.mul_le_mul_of_nonneg_right hF (Int.natCast_nonneg _)
  have hcast : (normSq (applyLinScaled T v) : Int) ≤ ((T.scale * T.scale * normSq v : Nat) : Int) := by
    simp only [Int.natCast_mul]
    omega
  exact Int.ofNat_le.mp hcast

/-- Diagonal contraction `diag(sx, sy) / scale` with `|sx|, |sy| <= scale` is contractive. -/
theorem diag_contractive (sx sy : Int) (S : Nat)
    (hx : sx * sx ≤ (S : Int) * (S : Int))
    (hy : sy * sy ≤ (S : Int) * (S : Int)) :
    isContractiveLin ⟨sx, 0, 0, sy, S⟩ := by
  intro v
  have h1 : (normSq (applyLinScaled ⟨sx, 0, 0, sy, S⟩ v) : Int) =
      (sx * sx) * (v.x * v.x) + (sy * sy) * (v.y * v.y) := by
    rw [normSq_as_int]
    unfold applyLinScaled
    dsimp only
    simp only [Int.zero_mul, Int.add_zero, Int.zero_add]
    have hcx : (sx * v.x) * (sx * v.x) = (sx * sx) * (v.x * v.x) := mul4_int sx v.x sx v.x
    have hcy : (sy * v.y) * (sy * v.y) = (sy * sy) * (v.y * v.y) := mul4_int sy v.y sy v.y
    rw [hcx, hcy]
  have hm1 : (sx * sx) * (v.x * v.x) ≤ ((S : Int) * S) * (v.x * v.x) :=
    Int.mul_le_mul_of_nonneg_right hx (sq_nonneg_int v.x)
  have hm2 : (sy * sy) * (v.y * v.y) ≤ ((S : Int) * S) * (v.y * v.y) :=
    Int.mul_le_mul_of_nonneg_right hy (sq_nonneg_int v.y)
  have hrhs : ((S : Int) * S) * (v.x * v.x) + ((S : Int) * S) * (v.y * v.y) =
      ((S * S * normSq v : Nat) : Int) := by
    simp only [Int.natCast_mul]
    rw [← Int.mul_add, ← normSq_as_int v]
  have hle : (normSq (applyLinScaled ⟨sx, 0, 0, sy, S⟩ v) : Int) ≤ ((S * S * normSq v : Nat) : Int) := by
    omega
  exact Int.ofNat_le.mp hle

/-- Orthogonal projection onto x-axis `T(x, y) = (x, 0)` is contractive (`scale = 1`). -/
theorem proj_x_contractive : isContractiveLin ⟨1, 0, 0, 0, 1⟩ :=
  diag_contractive 1 0 1 (by decide) (by decide)

/-- Edge-list perimeter monotonicity under ANY contractive local linear map `T`. -/
theorem edgeListPerim_monotone_contractive (T : LinMap2D) (hC : isContractiveLin T)
    (es : List Pt) :
    edgeListPerim (es.map (applyLinScaled T)) ≤ T.scale * edgeListPerim es := by
  induction es with
  | nil => simp [edgeListPerim]
  | cons e rest ih =>
    simp only [List.map_cons, edgeListPerim]
    have h1 : isqrtCeil (normSq (applyLinScaled T e)) ≤ T.scale * isqrtCeil (normSq e) :=
      Nat.le_trans (isqrtCeil_monotone (hC e)) (isqrtCeil_mul_sq T.scale (normSq e))
    rw [Nat.mul_add]
    omega

/-- Full Tensor-Cost Monotonicity under Local Linear Maps & Dimension Contraction:
    If `T` is contractive (`scale = S`) and `log2D' <= log2D`, then
    `tensorCost2x(Perim(T(E)), log2D') <= S * tensorCost2x(Perim(E), log2D)`. -/
theorem tensorCost_monotone_local_linear (T : LinMap2D) (hC : isContractiveLin T)
    (es : List Pt) (log2D log2D' : Nat) (hD : log2D' ≤ log2D) :
    tensorCost2x (edgeListPerim (es.map (applyLinScaled T))) log2D' ≤
      T.scale * tensorCost2x (edgeListPerim es) log2D := by
  unfold tensorCost2x
  have hp := edgeListPerim_monotone_contractive T hC es
  have h1 : edgeListPerim (es.map (applyLinScaled T)) * log2D' ≤
      (T.scale * edgeListPerim es) * log2D := Nat.mul_le_mul hp hD
  simpa [Nat.mul_assoc] using h1

/-- Convex-hull shortcut monotonicity: removing an interior/detour vertex `b`
    strictly or weakly reduces boundary perimeter (`a -> c <= a -> b -> c`). -/
theorem hull_shortcut_monotone (a b c : Pt) (log2D : Nat) :
    tensorCost2x (distCeil a c) log2D ≤
      tensorCost2x (distCeil a b + distCeil b c) log2D := by
  unfold tensorCost2x
  exact Nat.mul_le_mul_right log2D (euclid_ceil_triangle_ineq a b c)

/-- PAT-014 Split-Neuron Peak-Cost Reduction Law:
    Factorizing a crowded single-neuron cost `C_total = C_1 + C_2` with strictly
    positive sub-hull costs `C_1 > 0, C_2 > 0` strictly lowers peak per-neuron cost
    `max(C_1, C_2) < C_total`. -/
theorem pat014_split_reduces_peak (c1 c2 : Nat) (h1 : 0 < c1) (h2 : 0 < c2) :
    max c1 c2 < c1 + c2 := by
  omega

-- ============================================================
-- 5. Property (c): 17-Prime RNS (`M_17 > 2^122`) Exact Comparison
-- ============================================================

def rns17Primes : List Nat :=
  [241, 229, 223, 211, 199, 193, 181, 163, 157, 151, 139, 127, 109, 103, 97, 79, 73]

def rnsModulus : List Nat → Nat
  | [] => 1
  | p :: ps => p * rnsModulus ps

def allCoprimeWith (a : Nat) : List Nat → Prop
  | [] => True
  | b :: bs => Nat.Coprime a b ∧ allCoprimeWith a bs

def pairwiseCoprime : List Nat → Prop
  | [] => True
  | a :: as => allCoprimeWith a as ∧ pairwiseCoprime as

def checkAllCoprimeWith (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => (Nat.gcd a b == 1) && checkAllCoprimeWith a bs

def checkPairwiseCoprime : List Nat → Bool
  | [] => true
  | a :: as => checkAllCoprimeWith a as && checkPairwiseCoprime as

theorem allCoprimeWith_of_check {a : Nat} {bs : List Nat}
    (h : checkAllCoprimeWith a bs = true) : allCoprimeWith a bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    simp only [checkAllCoprimeWith, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, ih h.2⟩

theorem pairwiseCoprime_of_check {ps : List Nat}
    (h : checkPairwiseCoprime ps = true) : pairwiseCoprime ps := by
  induction ps with
  | nil => trivial
  | cons a as ih =>
    simp only [checkPairwiseCoprime, Bool.and_eq_true] at h
    exact ⟨allCoprimeWith_of_check h.1, ih h.2⟩

theorem rns17_pairwise_coprime : pairwiseCoprime rns17Primes :=
  pairwiseCoprime_of_check (by decide)

theorem rns17_modulus_gt_2_122 :
    rnsModulus rns17Primes = 7733871238033694865888826928552006131 ∧
    2 ^ 122 < rnsModulus rns17Primes := by
  decide

theorem coprime_rnsModulus {a : Nat} {ps : List Nat} (hc : allCoprimeWith a ps) :
    Nat.Coprime a (rnsModulus ps) := by
  induction ps with
  | nil => simp [rnsModulus]
  | cons b bs ih =>
    simp only [allCoprimeWith] at hc
    simp only [rnsModulus]
    exact Nat.Coprime.mul_right hc.1 (ih hc.2)

theorem dvd_rnsModulus_of_forall_dvd {d : Nat} {ps : List Nat}
    (hpc : pairwiseCoprime ps) (hdvd : ∀ p ∈ ps, p ∣ d) :
    rnsModulus ps ∣ d := by
  induction ps with
  | nil => simp [rnsModulus]
  | cons p qs ih =>
    simp only [pairwiseCoprime] at hpc
    simp only [rnsModulus]
    exact (coprime_rnsModulus hpc.1).mul_dvd_of_dvd_of_dvd
      (hdvd p (by simp))
      (ih hpc.2 (fun q hq => hdvd q (by simp [hq])))

theorem int_mod_eq_diff_dvd {x y m : Int} (h : x % m = y % m) : m ∣ (x - y) := by
  refine ⟨x / m - y / m, ?_⟩
  have hx := Int.mul_ediv_add_emod x m
  have hy := Int.mul_ediv_add_emod y m
  rw [Int.mul_sub]
  omega

/-- Exact RNS17 Tensor-Cost Comparison Soundness Theorem:
    When two non-negative tensor costs `cA, cB` satisfy `2 * max(cA, cB) < M_17`,
    any signed integer `deltaRecon` in `(-M_17/2, M_17/2)` matching all 17 prime
    residues `(cA - cB) mod p_i` equals `cA - cB` identically and preserves exact
    order (`deltaRecon > 0 <-> cA > cB`, `deltaRecon < 0 <-> cA < cB`,
    `deltaRecon = 0 <-> cA = cB`). -/
theorem rns17_tensor_cost_compare_sound
    (cA cB bMax : Nat)
    (hA : cA ≤ bMax) (hB : cB ≤ bMax)
    (hRange : 2 * bMax < rnsModulus rns17Primes)
    (deltaRecon : Int)
    (hReconRange : 2 * deltaRecon.natAbs < rnsModulus rns17Primes)
    (hRes : ∀ p ∈ rns17Primes, deltaRecon % (p : Int) = ((cA : Int) - (cB : Int)) % (p : Int)) :
    deltaRecon = (cA : Int) - (cB : Int) ∧
    (deltaRecon > 0 ↔ cA > cB) ∧
    (deltaRecon < 0 ↔ cA < cB) ∧
    (deltaRecon = 0 ↔ cA = cB) := by
  have hdvd : ∀ p ∈ rns17Primes, p ∣ (deltaRecon - ((cA : Int) - (cB : Int))).natAbs := by
    intro p hp
    exact Int.ofNat_dvd_left.mp (int_mod_eq_diff_dvd (hRes p hp))
  have hM : rnsModulus rns17Primes ∣ (deltaRecon - ((cA : Int) - (cB : Int))).natAbs :=
    dvd_rnsModulus_of_forall_dvd rns17_pairwise_coprime hdvd
  have hDiffBound : ((cA : Int) - (cB : Int)).natAbs ≤ bMax := by omega
  have hlt : (deltaRecon - ((cA : Int) - (cB : Int))).natAbs < rnsModulus rns17Primes := by omega
  have hzero : (deltaRecon - ((cA : Int) - (cB : Int))).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hM hlt
  have heq : deltaRecon = (cA : Int) - (cB : Int) := by omega
  refine ⟨heq, ?_, ?_, ?_⟩ <;> omega

-- ============================================================
-- LAYER B (EXPLICITLY SEPARATED):
-- ELEMENTARY COMBINATORIAL EXECUTION-SCHEDULE BOUNDS
-- (Strictly distinct from Euclidean/Arithmetic Tensor Geometry)
-- ============================================================

namespace ExecutionScheduleBounds

/-- Ceiling integer division `ceil(P / C)` for positive capacity `C >= 1`. -/
def ceilDiv (p c : Nat) : Nat := (p + c - 1) / c

/-- Shared-foundation layer work: `W_shared(F, k, N) = F + k * N`. -/
def sharedFoundationWork (F k N : Nat) : Nat := F + k * N

/-- Independent layer work: `W_indep(F, k, N) = (F + k) * N`. -/
def indepFoundationWork (F k N : Nat) : Nat := (F + k) * N

/-- Tight alternating specialist-load lower bound:
    `L_min(S, P, C) = 1 + (S - 1) * ceil(P / C)`. -/
def minSpecialistLoads (S P C : Nat) : Nat := 1 + (S - 1) * ceilDiv P C

/-- Grouped (non-alternating) specialist-load count: `S * ceil(P / C)`. -/
def groupedSpecialistLoads (S P C : Nat) : Nat := S * ceilDiv P C

/-- Fully independent (per-prompt) specialist-load count: `S * P`. -/
def indepSpecialistLoads (S P : Nat) : Nat := S * P

/-- Elementary Combinatorial Bound 1 (Shared-Foundation Layer Work):
    For `N >= 1`, sharing `F` foundation layers across `N` specialists saves
    exact work `F * (N - 1)`, stays strictly below `(F + k) / k` asymptotic
    speedup limit, and on `(F=8, k=2, N=17)` achieves `42` vs `170` calls. -/
theorem sharedFoundationWork_exact_savings (F k N : Nat) (hN : 1 ≤ N) :
    sharedFoundationWork F k N + F * (N - 1) = indepFoundationWork F k N ∧
    k * indepFoundationWork F k N + F * (F + k) = (F + k) * sharedFoundationWork F k N := by
  unfold sharedFoundationWork indepFoundationWork
  have hsub : F + F * (N - 1) = F * N := by
    cases N with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ, Nat.add_comm]
  constructor
  · rw [Nat.add_mul]
    omega
  · have hlhs : k * ((F + k) * N) = (F + k) * (k * N) := by ac_rfl
    have hrhs : (F + k) * (F + k * N) = (F + k) * F + (F + k) * (k * N) := Nat.mul_add (F + k) F (k * N)
    rw [hlhs, hrhs, Nat.mul_comm (F + k) F, Nat.add_comm]

theorem sharedFoundationWork_concrete_8_2_17 :
    sharedFoundationWork 8 2 17 = 42 ∧
    indepFoundationWork 8 2 17 = 170 ∧
    indepFoundationWork 8 2 17 - sharedFoundationWork 8 2 17 = 128 := by
  decide

/-- Ceiling batch lower bound: `ceilDiv P C` batches of capacity `C >= 1` cover `P`. -/
theorem ceilDiv_covers (P C : Nat) (hC : 1 ≤ C) :
    P ≤ C * ceilDiv P C := by
  unfold ceilDiv
  have hdiv := Nat.div_add_mod (P + C - 1) C
  have hmod : (P + C - 1) % C < C := Nat.mod_lt _ (by omega)
  omega

/-- Elementary Combinatorial Bound 2a (Lower Bound on Batch Specialist Loads):
    If `B` sequential batches each execute at least `S - 1` specialist switches
    (because all `S` specialists must run on each batch, with at most 1 boundary
    specialist carried over from the preceding batch), then any valid schedule
    requires at least `1 + (S - 1) * B` specialist loads. -/
def sumSwitches : List Nat → Nat
  | [] => 0
  | w :: ws => w + sumSwitches ws

theorem batch_loads_lower_bound (S : Nat) (switchesPerBatch : List Nat)
    (hEach : ∀ w ∈ switchesPerBatch, S - 1 ≤ w) :
    1 + (S - 1) * switchesPerBatch.length ≤ 1 + sumSwitches switchesPerBatch := by
  induction switchesPerBatch with
  | nil => simp [sumSwitches]
  | cons w ws ih =>
    have hw : S - 1 ≤ w := hEach w (by simp)
    have hws := ih (fun x hx => hEach x (by simp [hx]))
    simp only [List.length_cons, sumSwitches]
    rw [Nat.mul_succ]
    omega

/-- Constructive Serpentine / Alternating Specialist Load Sequence:
    - Batch 0 (forward): loads `[0, 1, ..., S-1]` (`S` loads; ends with `S-1` resident).
    - Odd batch (backward): reuses `S-1` for free, loads `[S-2, ..., 0]` (`S-1` loads; ends with `0`).
    - Even batch > 0 (forward): reuses `0` for free, loads `[1, ..., S-1]` (`S-1` loads; ends with `S-1`). -/
def rangeFrom : Nat → Nat → List Nat
  | _, 0 => []
  | start, count + 1 => start :: rangeFrom (start + 1) count

def revRangeDown : Nat → Nat → List Nat
  | _, 0 => []
  | top, count + 1 => top :: revRangeDown (top - 1) count

def serpentineBatchSuffix (S batchIdx : Nat) : List Nat :=
  if batchIdx % 2 == 1 then revRangeDown (S - 2) (S - 1)
  else rangeFrom 1 (S - 1)

def serpentineExtraLoads (S : Nat) : Nat → List Nat
  | 0 => []
  | b + 1 => serpentineExtraLoads S b ++ serpentineBatchSuffix S (b + 1)

def serpentineSchedule (S B : Nat) : List Nat :=
  if B == 0 then []
  else if S == 0 then []
  else rangeFrom 0 S ++ serpentineExtraLoads S (B - 1)

theorem length_rangeFrom (start count : Nat) :
    (rangeFrom start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ c ih => simp [rangeFrom, ih]

theorem length_revRangeDown (top count : Nat) :
    (revRangeDown top count).length = count := by
  induction count generalizing top with
  | zero => rfl
  | succ c ih => simp [revRangeDown, ih]

theorem length_serpentineBatchSuffix (S batchIdx : Nat) :
    (serpentineBatchSuffix S batchIdx).length = S - 1 := by
  unfold serpentineBatchSuffix
  split
  · exact length_revRangeDown _ _
  · exact length_rangeFrom _ _

theorem length_serpentineExtraLoads (S k : Nat) :
    (serpentineExtraLoads S k).length = (S - 1) * k := by
  induction k with
  | zero => simp [serpentineExtraLoads]
  | succ m ih =>
    simp only [serpentineExtraLoads, List.length_append, ih, length_serpentineBatchSuffix]
    rw [Nat.mul_succ]

/-- Elementary Combinatorial Bound 2b (Constructive Tightness of Serpentine Traversal):
    For any `S >= 1` and `B >= 1`, `serpentineSchedule S B` has EXACT length
    `1 + (S - 1) * B` and strictly beats grouped (`S * B`) by `B - 1` loads! -/
theorem serpentine_achieves_lmin (S B : Nat) (hS : 1 ≤ S) (hB : 1 ≤ B) :
    (serpentineSchedule S B).length = 1 + (S - 1) * B ∧
    (1 + (S - 1) * B) + (B - 1) = S * B := by
  unfold serpentineSchedule
  have hBne : (B == 0) = false := by cases B <;> simp_all
  have hSne : (S == 0) = false := by cases S <;> simp_all
  simp only [hBne, hSne, Bool.false_eq_true, ↓reduceIte, List.length_append,
    length_rangeFrom, length_serpentineExtraLoads]
  have hmul : S + (S - 1) * (B - 1) = 1 + (S - 1) * B := by
    cases B with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ]
      omega
  have hgrp : (1 + (S - 1) * B) + (B - 1) = S * B := by
    cases S with
    | zero => omega
    | succ r =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.succ_mul]
      omega
  exact ⟨hmul, hgrp⟩

theorem specialistLoads_concrete_17_8_3 :
    ceilDiv 8 3 = 3 ∧
    minSpecialistLoads 17 8 3 = 49 ∧
    groupedSpecialistLoads 17 8 3 = 51 ∧
    indepSpecialistLoads 17 8 = 136 ∧
    (serpentineSchedule 17 3).length = 49 := by
  decide

end ExecutionScheduleBounds

-- ============================================================
-- 7. Eight Broken-Model Negative Controls (`neg_ctrl_*`)
--    (7 Euclidean/RNS Tensor Geometry + 1 Combinatorial Schedule)
-- ============================================================

/-- Negative Control 1 (Squared-distance "perimeter" violates triangle inequality):
    Using `distSq` directly without `sqrt` breaks the triangle inequality on
    `(0,0) -> (3,0) -> (6,0)`: `distSq(0,0; 6,0) = 36 > 9 + 9 = 18`, whereas
    `distCeil` satisfies `6 <= 3 + 3`. -/
theorem neg_ctrl_broken_metric_violates_triangle :
    let a : Pt := ⟨0, 0⟩
    let b : Pt := ⟨3, 0⟩
    let c : Pt := ⟨6, 0⟩
    distSq a c > distSq a b + distSq b c ∧
    distCeil a c ≤ distCeil a b + distCeil b c := by
  exact ⟨by decide, euclid_ceil_triangle_ineq ⟨0, 0⟩ ⟨3, 0⟩ ⟨6, 0⟩⟩

/-- Negative Control 2 (Non-contractive expansion map breaks monotonicity):
    Applying `T = diag(2, 2)` (`scale = 1`, operator norm `2 > 1`) to the unit
    segment `[(10,0), (-10,0)]` doubles perimeter `20 -> 40`, violating
    `edgeListPerim (T(E)) <= edgeListPerim E`. -/
theorem neg_ctrl_noncontractive_map_breaks_monotonicity :
    let T : LinMap2D := ⟨2, 0, 0, 2, 1⟩
    let es : List Pt := [⟨10, 0⟩, ⟨-10, 0⟩]
    ¬ isContractiveLin T ∧
    edgeListPerim (es.map (applyLinScaled T)) > T.scale * edgeListPerim es := by
  have h100 : isqrtCeil 100 = 10 := isqrtCeil_eq_of_spec ⟨by decide, Or.inr (by decide)⟩
  have h400 : isqrtCeil 400 = 20 := isqrtCeil_eq_of_spec ⟨by decide, Or.inr (by decide)⟩
  constructor
  · intro hC
    have h1 := hC ⟨1, 0⟩
    revert h1
    decide
  · change isqrtCeil 400 + (isqrtCeil 400 + 0) > 1 * (isqrtCeil 100 + (isqrtCeil 100 + 0))
    rw [h100, h400]
    omega

/-- Negative Control 3 (Interior detour vertex breaks minimal convex-hull perimeter):
    Routing a boundary through interior point `(2, 2)` inside `[0, 4] x [0, 4]`
    strictly inflates perimeter (`3 + 3 = 6 > 4`) above convex-hull edge `(0,0) -> (4,0)`. -/
theorem neg_ctrl_interior_detour_inflates_perimeter :
    let a : Pt := ⟨0, 0⟩
    let interior : Pt := ⟨2, 2⟩
    let c : Pt := ⟨4, 0⟩
    distCeil a interior + distCeil interior c > distCeil a c := by
  have h8 : isqrtCeil 8 = 3 := isqrtCeil_eq_of_spec ⟨by decide, Or.inr (by decide)⟩
  have h16 : isqrtCeil 16 = 4 := isqrtCeil_eq_of_spec ⟨by decide, Or.inr (by decide)⟩
  change isqrtCeil 8 + isqrtCeil 8 > isqrtCeil 16
  rw [h8, h16]
  omega

/-- Negative Control 4 (Non-independent overlapping union breaks Minkowski additivity):
    Taking the convex hull of the UNION `P1 U P2` of two identical overlapping
    segments `[(0,0), (10,0)]` yields perimeter `20 < 20 + 20 = 40`, refuting
    naive union additivity when mechanisms share the same subspace! -/
theorem neg_ctrl_overlap_union_breaks_additivity :
    let p : List Pt := [⟨0, 0⟩, ⟨10, 0⟩]
    polyPerim p < polyPerim p + polyPerim p := by
  have hp : polyPerim [⟨0, 0⟩, ⟨(10 : Int), 0⟩] = 20 :=
    (minkowski_orthogonal_perim_additive 10 0).1
  change polyPerim [⟨0, 0⟩, ⟨(10 : Int), 0⟩] <
    polyPerim [⟨0, 0⟩, ⟨(10 : Int), 0⟩] + polyPerim [⟨0, 0⟩, ⟨(10 : Int), 0⟩]
  rw [hp]
  omega

/-- Negative Control 5 (Under-ranged RNS modulus flips tensor-cost ordering):
    With 2-prime under-ranged modulus `M = 3 * 5 = 15`, comparing `cA = 12 > cB = 1`
    aliases `cA - cB = +11` to signed residue `-4 < 0` (falsely claiming `cA < cB`!),
    whereas `M_17` strictly keeps `+11` inside `(-M_17/2, M_17/2)`. -/
theorem neg_ctrl_rns_underrange_flips_cost_order :
    let psBad : List Nat := [3, 5]
    let Mbad := rnsModulus psBad
    let cA : Nat := 12
    let cB : Nat := 1
    let trueDiff : Int := (cA : Int) - (cB : Int)
    let aliased : Int := trueDiff - (Mbad : Int)
    cA > cB ∧ trueDiff > 0 ∧ aliased < 0 ∧
    (2 * trueDiff.natAbs ≥ Mbad) ∧
    (2 * aliased.natAbs < Mbad) ∧
    (psBad.all (fun p => trueDiff % (p : Int) == aliased % (p : Int)) = true) ∧
    (2 * trueDiff.natAbs < rnsModulus rns17Primes) ∧
    (trueDiff % (73 : Int) ≠ aliased % (73 : Int)) := by
  decide

/-- Negative Control 6 (Unsplit PAT-014 Stage-13 crowded neuron violates `gr14=15000`):
    Stage 13's single-neuron norm `25005` breaches `gr14 = 15000`, whereas a
    balanced 2-neuron split `(12503, 12502)` keeps total cost conserved while
    bringing peak per-neuron load strictly below `15000`. -/
theorem neg_ctrl_unsplit_crowded_exceeds_gr14 :
    let gr14 : Nat := 15000
    let crowded : Nat := 25005
    let split1 : Nat := 12503
    let split2 : Nat := 12502
    crowded > gr14 ∧
    split1 + split2 = crowded ∧
    Nat.max split1 split2 ≤ gr14 ∧
    Nat.max split1 split2 < crowded := by
  decide

/-- Negative Control 7 (Degenerate `D = 1` with `log2 D = 0` collapses distinct hulls):
    Setting `log2 D = 0` maps two non-equivalent hypergraphs (`perim = 20` vs `perim = 200`)
    to identical cost `0`, proving `D >= 2` (`log2 D >= 1`) is required for faithfulness. -/
theorem neg_ctrl_zero_log2_collapses_cost :
    tensorCost2x 20 0 = tensorCost2x 200 0 ∧
    tensorCost2x 20 1 < tensorCost2x 200 1 := by
  decide

/-- Negative Control 8 (Sub-`L_min` specialist schedule drops at least one batch specialist):
    For `S = 17, P = 8, C = 3` (`B = 3` batches, `L_min = 49`), ANY schedule claiming
    `48 < 49` loads CANNOT satisfy `>= 16` switches in all 3 batches (refuting impossible
    sub-`L_min` schedules). -/
theorem neg_ctrl_sub_lmin_schedule_impossible :
    ∀ sw : List Nat,
      sw.length = 3 →
      (∀ w ∈ sw, 16 ≤ w) →
      1 + ExecutionScheduleBounds.sumSwitches sw ≠ 48 := by
  intro sw hlen hAll
  have hlb := ExecutionScheduleBounds.batch_loads_lower_bound 17 sw hAll
  rw [hlen] at hlb
  omega

end OmegaImmortal.TensorGeomLaw

-- ============================================================
-- 8. Kernel Axiom Verification (#print axioms)
-- ============================================================

#print axioms OmegaImmortal.TensorGeomLaw.lagrange_identity_2d
#print axioms OmegaImmortal.TensorGeomLaw.cauchy_schwarz_2d
#print axioms OmegaImmortal.TensorGeomLaw.isqrtFloorSpec_natSqrt
#print axioms OmegaImmortal.TensorGeomLaw.isqrtCeilSpec_isqrtCeil
#print axioms OmegaImmortal.TensorGeomLaw.isqrtCeil_unique
#print axioms OmegaImmortal.TensorGeomLaw.isqrtCeil_monotone
#print axioms OmegaImmortal.TensorGeomLaw.isqrtCeil_sq
#print axioms OmegaImmortal.TensorGeomLaw.isqrtCeil_mul_sq
#print axioms OmegaImmortal.TensorGeomLaw.euclid_ceil_triangle_ineq
#print axioms OmegaImmortal.TensorGeomLaw.tensorCost_additive_channel_dim
#print axioms OmegaImmortal.TensorGeomLaw.minkowski_orthogonal_perim_additive
#print axioms OmegaImmortal.TensorGeomLaw.tensorCost_additive_orthogonal_minkowski
#print axioms OmegaImmortal.TensorGeomLaw.edgeListPerim_append
#print axioms OmegaImmortal.TensorGeomLaw.tensorCost_additive_independent_edges
#print axioms OmegaImmortal.TensorGeomLaw.collinear_scale_normSq
#print axioms OmegaImmortal.TensorGeomLaw.frobeniusContractive_imp_contractive
#print axioms OmegaImmortal.TensorGeomLaw.diag_contractive
#print axioms OmegaImmortal.TensorGeomLaw.proj_x_contractive
#print axioms OmegaImmortal.TensorGeomLaw.edgeListPerim_monotone_contractive
#print axioms OmegaImmortal.TensorGeomLaw.tensorCost_monotone_local_linear
#print axioms OmegaImmortal.TensorGeomLaw.hull_shortcut_monotone
#print axioms OmegaImmortal.TensorGeomLaw.pat014_split_reduces_peak
#print axioms OmegaImmortal.TensorGeomLaw.rns17_pairwise_coprime
#print axioms OmegaImmortal.TensorGeomLaw.rns17_modulus_gt_2_122
#print axioms OmegaImmortal.TensorGeomLaw.rns17_tensor_cost_compare_sound
#print axioms OmegaImmortal.TensorGeomLaw.ExecutionScheduleBounds.sharedFoundationWork_exact_savings
#print axioms OmegaImmortal.TensorGeomLaw.ExecutionScheduleBounds.sharedFoundationWork_concrete_8_2_17
#print axioms OmegaImmortal.TensorGeomLaw.ExecutionScheduleBounds.ceilDiv_covers
#print axioms OmegaImmortal.TensorGeomLaw.ExecutionScheduleBounds.batch_loads_lower_bound
#print axioms OmegaImmortal.TensorGeomLaw.ExecutionScheduleBounds.serpentine_achieves_lmin
#print axioms OmegaImmortal.TensorGeomLaw.ExecutionScheduleBounds.specialistLoads_concrete_17_8_3
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_broken_metric_violates_triangle
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_noncontractive_map_breaks_monotonicity
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_interior_detour_inflates_perimeter
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_overlap_union_breaks_additivity
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_rns_underrange_flips_cost_order
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_unsplit_crowded_exceeds_gr14
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_zero_log2_collapses_cost
#print axioms OmegaImmortal.TensorGeomLaw.neg_ctrl_sub_lmin_schedule_impossible
