-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3UnitRadial
import SU3UnitClock
import SU3OrbitFortySix
import SU3OrbitFortyTwo
import SU3Row115Payment
import SU3LinkRateLimit
import SU3OrbitGrid
import SU3UnitWindows
import SU3WilsonRate
import SU3ProbeVacuum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import SU3RingWeighted
import SU3BlockContinuity
import SU3MarginalDischarge
import SU3RingAction
import SU3PairTaylor
import SU3MarginalMean

/-!
# Uniform contraction of the periodic SU(3) Wilson transfer operator through beta = 1.1502143

Place this file next to lakefile.toml from ym-proofs.tar.gz. The archive
contains the original proof through 1.15. The following sections prove the
change of coupling estimate and its extension to the larger interval.
-/
set_option autoImplicit false
set_option format.width 2048

/-!
# Rational allowances for one step in the coupling
-/
namespace YangMills.FaceShift
noncomputable section

/-- Weighted Young inequality for the four single-link errors. -/
def toll (a ε : ℝ) := (1+1/a)*(ε/(1-ε))^2

structure Budget (σ τ a ε η : ℝ) : Prop where
  old_pos : 0 < σ
  new_pos : 0 < τ
  parameter : 0 < a
  one : ε < 1
  all : η < 1
  coeff : 0 < 1+a-toll a ε
  allow : (1+a-toll a ε) * τ + 4*toll a ε ≤ σ*(1-(η/(1-η))^2)

def step : ℝ := 1/10000000
def stop (n : ℕ) : ℝ := 115/100+n*step
def sigma (n : ℕ) : ℝ := 834901/1000000-n*(73152/100000000000)
def rho (n : ℕ) : ℝ := 201/1000+n*(9/20000000)

theorem window {n : ℕ} (h : n ≤ 2143) :
    5/6 < sigma n ∧ 0 < rho n ∧ rho n < 1 := by
  have hu : (n : ℝ) ≤ 2143 := by exact_mod_cast h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold sigma rho
  constructor
  · linarith only [hu]
  constructor <;> linarith only [hn,hu]

theorem four_cost {n : ℕ} (h : n+1 ≤ 2143) :
    Budget (sigma n) (sigma (n+1)) (438/1000000000) (9*step/4) (9*step) := by
  have hn := (window (n:=n) (by omega)).1
  have hn' := (window h).1
  refine ⟨by linarith only [hn],by linarith only [hn'],by norm_num,by norm_num [step],
    by norm_num [step],by norm_num [step,toll],?_⟩
  norm_num [step,toll,sigma]
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem two_cost {n : ℕ} (h : n+1 ≤ 2143) :
    Budget (2*(1-rho n)) (2*(1-rho (n+1))) (280/1000000000) (9*step/4) (9*step) := by
  have hn := (window (n:=n) (by omega)).2.2
  have hn' := (window h).2.2
  refine ⟨by linarith only [hn],by linarith only [hn'],by norm_num,by norm_num [step],
    by norm_num [step],by norm_num [step,toll],?_⟩
  norm_num [step,toll,rho]
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem exhausted : sigma 2144 < 5/6 := by norm_num [sigma]

end
end YangMills.FaceShift

/-!
# The four-link gap on the complement of the joint kernel
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open SU3OperatorGapBridge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P₀ : Fin 4 → E →L[ℝ] E} {s : ℝ}

lemma young {a : ℝ} (ha : 0 < a) (v w : E) :
    ‖v+w‖^2 ≤ (1+a)*‖v‖^2 + (1+1/a)*‖w‖^2 := by
  have hs := sq_nonneg ‖a • v - w‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left] at hs
  rw [norm_add_sq_real]
  field_simp
  linarith only [hs]

lemma perpendicular {x y z : E} (hi : ⟪x,y⟫_ℝ = ‖y‖^2) (hz : ⟪z,y⟫_ℝ = 0) :
    ‖x‖^2 - ‖x-z‖^2 ≤ ‖x-y‖^2 := by
  have h := sq_nonneg ‖(x-z)-y‖
  rw [norm_sub_sq_real,inner_sub_left,hi,hz] at h
  rw [norm_sub_sq_real x y,hi]
  linarith only [h]

variable [CompleteSpace E]

theorem centered (hp : ∀ i, Projection (P₀ i)) (hs : 0 < s) (hl : Ring.Local P₀ s) (x : E) :
    s * ‖x-Block.B P₀ Finset.univ x‖^2 ≤ Residual.energy P₀ x := by
  let H₀ := ∑ i, P₀ i
  have he (y : E) : ⟪y,H₀ y⟫_ℝ = Residual.energy P₀ y := by
    rw [real_inner_comm,Residual.form hp]
  have hb := knabe_range_to_orth_ker (H := H₀) (by
      intro u v
      unfold H₀
      rw [sum_apply,sum_apply,sum_inner,inner_sum]
      exact Finset.sum_congr rfl (fun i _ => (hp i).symm u v))
    (by
      intro u
      rw [he]
      change 0 ≤ Residual.energy P₀ u
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hs (by
      intro u
      rw [he]
      change s * Residual.energy P₀ u ≤ ‖(∑ i, P₀ i) u‖^2
      rw [sum_apply]
      exact hl u)
  have h := hb _ (Block.orth P₀ Finset.univ x)
  rw [he] at h
  have hk (i : Fin 4) : P₀ i (Block.B P₀ Finset.univ x) = 0 :=
    (Block.mem hp).mp (Block.range _ _ _) i (Finset.mem_univ i)
  change _ ≤ Residual.energy P₀ (x - Block.B P₀ Finset.univ x) at h
  simpa only [Residual.energy,map_sub,hk,sub_zero] using h

variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Obs I} {e : Fin 4 → I}
variable {σ τ a b ε η : ℝ}

theorem center_energy (A : Obs I) (e : Fin 4 → I) (f : Obs I) :
    Marginal.energy A e Finset.univ (f-restrictTo A e Finset.univ f) =
      Marginal.energy A e Finset.univ f := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sub,map_sub,fixed _ (restrict_away A e _ _ i hi),sub_zero]

theorem original (hs : 0 < σ) (hl : Ring.Local (Block.links A e) σ) (f : Obs I) :
    σ * ‖embed A f - embed A (restrictTo A e Finset.univ f)‖^2 ≤
      Marginal.energy A e Finset.univ f := by
  rw [← Block.continuous_projection]
  exact centered (Block.links_proj A e) hs hl _

end
end YangMills.FaceShift

/-!
# Transport an observable by the square root of a density ratio
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open SU3BlockDSW1Gap
variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Obs I} {e : Fin 4 → I}
variable {σ τ a b ε η : ℝ}

variable {R C : Obs I}

/-- R is half the difference of log densities. -/
def Match (A B R : Obs I) := ∀ x, A x + R x + R x = B x

omit [DecidableEq I] in
lemma inner_change (hr : Match A B R) (f g : Obs I) :
    ⟪embed A (density R * f),embed A (density R * g)⟫_ℝ =
      Z B / Z A * ⟪embed B f,embed B g⟫_ℝ := by
  rw [inner_eq,inner_eq,expectation,expectation]
  have he (x : ProductField.Field I) :
      density A x * ((density R * f) x * (density R * g) x) =
        density B x * (f x*g x) := by
    change exp (A x) * (exp (R x)*f x*(exp (R x)*g x)) = exp (B x) * _
    rw [← hr x,exp_add,exp_add]
    ring
  simp_rw [he]
  rw [mul_comm (Z B / Z A),← mul_div_assoc, div_mul_cancel₀ _ (Z_pos B).ne']

omit [DecidableEq I] in
lemma norm_change (hr : Match A B R) (f : Obs I) :
    ‖embed A (density R*f)‖^2 = Z B / Z A * ‖embed B f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_change hr]

lemma exp_price {r x : ℝ} (hx : |x| ≤ r) (hr : r < 1) :
    |1 - exp x| ≤ r/(1-r) := by
  have hk := (abs_le.mp hx)
  have hn := (abs_nonneg x).trans hx
  have hu := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at hu
  have hp : 0 < exp x := Real.exp_pos _
  have hm := (le_inv_comm₀ (by linarith : 0 < 1-r) hp).mp
    ((show 1-r ≤ -x+1 by linarith).trans hu)
  rw [abs_le]
  constructor
  · rw [← neg_div,div_le_iff₀ (by linarith)]
    rw [← one_div,le_div_iff₀ (by linarith : 0 < 1-r)] at hm
    linarith
  · rw [le_div_iff₀ (by linarith)]
    have hh : 1-exp x ≤ r := by linarith [Real.add_one_le_exp x]
    exact (mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ 1-r)).trans
      (by nlinarith [sq_nonneg r])

omit [DecidableEq I] in
lemma price (A R C f : Obs I) {r : ℝ} (hr : r < 1) (hd : ∀ x, |C x - R x| ≤ r) :
    ‖embed A ((density R-density C)*f)‖^2 ≤
      (r/(1-r))^2 * ‖embed A (density R*f)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_eq,inner_eq,
    ← integral_const_mul]
  refine integral_mono (b_cont_int_of _ (by fun_prop)) (b_cont_int_of _ (by fun_prop)) fun x => ?_
  have he := exp_price (hd x) hr
  have hg : (density R x-density C x)*f x =
      (1-exp (C x-R x))*(density R x*f x) := by
    change (exp (R x)-exp (C x))*f x = (1-exp (C x-R x))*(exp (R x)*f x)
    rw [exp_sub]
    field_simp
  simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,hg,← sq,mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  exact mul_le_mul_of_nonneg_right hh (by positivity)

lemma away_mul {i : I} {f g : Obs I} (hf : Away i f) (hg : Away i g) :
    Away i (density f*g) := by
  intro U x
  change Real.exp (f _) * g _ = Real.exp (f U) * g U
  rw [hf U x,hg U x]

end
end YangMills.FaceShift

/-!
# Changes of Wilson action seen by at most four links
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open Ring SU3Transfer FundamentalSU3 SU3Weingarten
variable {L : ℕ+} {N : ℕ} {δ : ℝ}

private lemma term_range (g : Face L N) (U : Config L N) :
    0 ≤ term g U ∧ term g U ≤ 3/2 := by
  let v := U (side g 0) * U (side g 1) * (U (side g 2))⁻¹ * (U (side g 3))⁻¹
  change 0 ≤ 1 - (su3Mat v).trace.re / 3 ∧ 1 - (su3Mat v).trace.re / 3 ≤ 3/2
  constructor <;> linarith only [PairTaylor.trace_cap v,
    SU3W1TightGap.su3_re_trace_ge_neg_three_halves v]

variable (e : Fin 4 → Edge L N) (S : Finset (Fin 4))

def outside (g : Face L N) : Prop := ∀ j, ∀ i ∈ S, side g j ≠ e i

open scoped Classical in
def exteriorCost : Obs (Edge L N) :=
  ⟨fun U => ∑ g, if outside e S g then term g U else 0, by
    refine continuous_finsetSum _ fun g _ => ?_
    by_cases h : outside e S g
    · simp only [if_pos h]
      exact term_cont _
    · simp only [if_neg h]
      exact continuous_const⟩

lemma exterior_fixed : AwayOn e S (exteriorCost e S) := by
  classical
  intro i hi U v
  simp only [exteriorCost,ContinuousMap.coe_mk]
  apply Finset.sum_congr rfl
  intro g _
  split
  · next h => exact off_term (fun j => h j i hi) _ _
  · rfl

/-- We charge an incident plaquette at most once in the action. Counting
its incidences instead gives the upper bound even for repeated links. -/
theorem spread (U : Config L N) :
    0 ≤ (∑ g, term g U) - exteriorCost e S U ∧
    (∑ g, term g U) - exteriorCost e S U ≤ 9*S.card := by
  classical
  let count (a : Edge L N) : ℝ := ∑ i ∈ S, if a = e i then 1 else 0
  have hn (a) : 0 ≤ count a :=
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have ht : ∑ a, count a = (S.card : ℝ) := by
    simp only [count]
    rw [Finset.sum_comm]
    simp
  simp only [exteriorCost,ContinuousMap.coe_mk,← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun g _ => by split <;> simp [(term_range g U).1]
  refine le_trans (b := 3/2 * ∑ g, ∑ j, count (side g j)) ?_ ?_
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    split
    · rw [sub_self]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hn _)
    · next h =>
      unfold outside at h
      push Not at h
      obtain ⟨j,i,hi,he⟩ := h
      have hc : 1 ≤ count (side g j) := by
        have ha := Finset.single_le_sum (s := S) (f := fun k => if side g j = e k then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) hi
        rw [if_pos he] at ha
        exact ha
      have hd : 1 ≤ ∑ k, count (side g k) :=
        hc.trans (Finset.single_le_sum (f := fun k => count (side g k))
          (fun _ _ => hn _) (Finset.mem_univ j))
      linarith only [hd,(term_range g U).2]
  · rw [Ring.six,ht]
    linarith

/-- The log of the square root of the likelihood ratio. -/
def shift (L : ℕ+) (N : ℕ) (δ : ℝ) : Obs (Edge L N) := logWeight L N (δ/2)

def outsideShift (δ : ℝ) : Obs (Edge L N) :=
  ⟨fun U => -(δ/2)*exteriorCost e S U - 9*δ*S.card/4, by fun_prop⟩

theorem outside_fixed : AwayOn e S (outsideShift e S δ) := by
  intro i hi U v
  simp only [outsideShift,ContinuousMap.coe_mk,exterior_fixed e S i hi U v]

theorem small (h : 0 ≤ δ) (U : Config L N) :
    |outsideShift e S δ U - shift L N δ U| ≤ 9*δ*S.card/4 := by
  obtain ⟨hl,hu⟩ := spread e S U
  simp only [outsideShift,shift,logWeight,ContinuousMap.coe_mk]
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl h,
    mul_le_mul_of_nonneg_left hu h]

end
end YangMills.FaceShift

/-!
# The cost of moving the joint kernel is quadratic
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open SU3BlockDSW1Gap
variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Obs I} {e : Fin 4 → I}
variable {σ τ a b ε η : ℝ}

variable {R C : Obs I}

lemma transported_orthogonal (hr : Match A B R) {f w : Obs I}
    (hc : AwayOn e Finset.univ C) (hw : AwayOn e Finset.univ w) :
    ⟪embed A (density (R+R-C)*(f-restrictTo B e Finset.univ f)),embed A w⟫_ℝ = 0 := by
  have hd : AwayOn e Finset.univ (density (-C)*w) := by
    intro i hi
    apply away_mul _ (hw i hi)
    intro x v
    simp only [ContinuousMap.neg_apply,hc i hi x v]
  have he := center_orth B hd f
  have hz := inner_change hr (f-restrictTo B e Finset.univ f) (density (-C)*w)
  rw [he,mul_zero] at hz
  rw [← hz,inner_eq,inner_eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [ContinuousMap.mul_apply,density,ContinuousMap.coe_mk,ContinuousMap.sub_apply,
      ContinuousMap.add_apply,ContinuousMap.neg_apply]
    rw [sub_eq_add_neg,exp_add,exp_add]
    ring

/-- A centered observable transported to the old law can have a small
component in the old kernel. Only its squared length is charged. -/
theorem lower (hr : Match A B R) (hs : 0 < σ) (hl : Ring.Local (Block.links A e) σ)
    (hc : AwayOn e Finset.univ C) (hh : η < 1) (hd : ∀ x, |C x-R x| ≤ η)
    (f : Obs I) :
    let g := f-restrictTo B e Finset.univ f
    σ * (1-(η/(1-η))^2) * (Z B / Z A * ‖embed B g‖^2) ≤
      Marginal.energy A e Finset.univ (density R*g) := by
  intro g
  let w := restrictTo A e Finset.univ (density R*g)
  have hi : ⟪embed A (density R*g),embed A w⟫_ℝ = ‖embed A w‖^2 := by
    simpa only [Block.continuous_projection,w] using
      Block.project_inner (Block.links A e) Finset.univ (embed A (density R*g))
  have ho := transported_orthogonal (f := f) hr hc
    (restrict_away A e Finset.univ (density R*g))
  have hsub := perpendicular hi ho
  have hp := price A R (R+R-C) g hh (fun x => by
    simp only [ContinuousMap.sub_apply,ContinuousMap.add_apply]
    rw [show R x + R x - C x - R x = R x - C x by ring,abs_sub_comm]
    exact hd x)
  rw [sub_mul,map_sub] at hp
  change ‖embed A (density R*g)‖^2 -
    ‖embed A (density R*g) - embed A (density (R+R-C)*g)‖^2 ≤
    ‖embed A (density R*g) - embed A w‖^2 at hsub
  rw [← norm_change hr]
  refine le_trans ?_ (original hs hl (density R*g))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp,hsub]) hs.le

end
end YangMills.FaceShift

/-!
# Comparing the four conditional variances separately
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open SU3BlockDSW1Gap
variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Obs I} {e : Fin 4 → I}
variable {σ τ a b ε η : ℝ}

variable {R C : Obs I}

private lemma alone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →L[ℝ] E} (hp : Projection L) (v : E) :
    ‖v-L v‖^2 = ‖v‖^2 - ‖L v‖^2 := by
  rw [norm_sub_sq_real,real_inner_comm,← hp.insert_right v v,real_inner_self_eq_norm_sq]
  ring

lemma split_mean (B f : Obs I) (i : I) :
    ‖embed B (avg B i f)‖^2 = ‖embed B f‖^2 - ‖P B i (embed B f)‖^2 := by
  have he : embed B (avg B i f) = embed B f - P B i (embed B f) := by
    rw [ProductField.action,map_sub,sub_sub_cancel]
  rw [he]
  exact alone (proj B i) _

private lemma trial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →L[ℝ] E} (hp : Projection L) {x y z w : E}
    (hy : L y = 0) (he : x-y=z+w) : ‖L x‖^2 ≤ ‖z+w‖^2 := by
  have h := hp.bound (x-y)
  rw [map_sub,hy,sub_zero,he] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private lemma distribute {D : Type*} [Ring D] (u v f m : D) :
    u*f-v*m = u*(f-m)+(u-v)*m := by
  rw [mul_sub,sub_mul,sub_add_sub_cancel]

lemma approximate (A R C f : Obs I) (i : I) (h : Away i C) :
    ‖P A i (embed A (density R*f))‖^2 ≤
      ‖embed A (density R*(f-avg B i f)) + embed A ((density R-density C)*avg B i f)‖^2 := by
  refine trial (proj A i) (ProductField.fixed A (away_mul h (avg_away B i f))) ?_
  exact (map_sub (embed A) _ _).symm.trans
    ((congrArg (embed A) (distribute (density R) (density C) f (avg B i f))).trans
      (map_add (embed A) _ _))

theorem single (hr : Match A B R) (ha : 0 < a) (he : ε < 1)
    (hb : (1+1/a)*(ε/(1-ε))^2 = b)
    (f : Obs I) (i : I) (hc : Away i C) (hd : ∀ x, |C x - R x| ≤ ε) :
    ‖P A i (embed A (density R*f))‖^2 ≤
      Z B / Z A * ((1+a-b)*‖P B i (embed B f)‖^2 + b*‖embed B f‖^2) := by
  apply (approximate (B:=B) A R C f i hc).trans
  refine (young ha _ _).trans ?_
  have hp := mul_le_mul_of_nonneg_left (price A R C (avg B i f) he hd)
    (show 0 ≤ 1+1/a by positivity)
  rw [← mul_assoc,hb,norm_change hr,split_mean] at hp
  rw [norm_change hr,← ProductField.action]
  exact (add_le_add le_rfl hp).trans (by apply le_of_eq; ring)

set_option maxHeartbeats 1000000 in
theorem upper (hr : Match A B R) (ha : 0 < a) (he : ε < 1)
    (hb : (1+1/a)*(ε/(1-ε))^2 = b)
    (hc : ∀ i, ∃ c : Obs I, Away (e i) c ∧ ∀ x, |c x - R x| ≤ ε) (f : Obs I) :
    Marginal.energy A e Finset.univ (density R*f) ≤ Z B / Z A *
      ((1+a-b)*Marginal.energy B e Finset.univ f + 4*b*‖embed B f‖^2) := by
  have hi (i : Fin 4) : ‖P A (e i) (embed A (density R*f))‖^2 ≤
      Z B / Z A * ((1+a-b)*‖P B (e i) (embed B f)‖^2 + b*‖embed B f‖^2) := by
    obtain ⟨c,hh,hd⟩ := hc i
    exact single hr ha he hb f _ hh hd
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc (↑(4:ℕ):ℝ)] at hm
  rw [Nat.cast_ofNat] at hm
  exact hm

end
end YangMills.FaceShift

/-!
# A finite change of coupling for the conditional four-link inequality
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Obs I} {e : Fin 4 → I}
variable {σ τ a b ε η : ℝ}

private lemma combine {t v w : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (h : Budget σ τ a ε η)
    (h₁ : σ * (1-(η/(1-η))^2) * (t*v) ≤ t*((1+a-toll a ε)*w + 4*toll a ε*v)) :
    τ*v ≤ w := by
  apply le_of_mul_le_mul_left _ h.coeff
  rw [mul_left_comm _ t] at h₁
  linarith only [le_of_mul_le_mul_left h₁ ht, mul_le_mul_of_nonneg_right h.allow hv]

/-- A change of law with one inexpensive approximation off each link and
a separate approximation off all four links. The edges may repeat. -/
theorem move {R C : Obs I} (hr : Match A B R) (budget : Budget σ τ a ε η)
    (hc : AwayOn e Finset.univ C) (hd : ∀ x, |C x-R x| ≤ η)
    (hi : ∀ i, ∃ c : Obs I, Away (e i) c ∧ ∀ x, |c x - R x| ≤ ε)
    (hl : Ring.Local (Block.links A e) σ) :
    Ring.Local (Block.links B e) τ := by
  suffices ho : Marginal.Good B e 4 τ from Marginal.closed ho budget.new_pos.le
  intro S hS f
  have he : S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hS])
  subst S
  let g := f - restrictTo B e Finset.univ f
  have h₁ := lower hr budget.old_pos hl hc budget.all hd f
  have h₂ := upper (b := toll a ε) hr budget.parameter budget.one rfl hi g
  rw [show g = f-restrictTo B e Finset.univ f from rfl,center_energy] at h₂
  exact combine (div_pos (Z_pos B) (Z_pos A)) (sq_nonneg _) budget (h₁.trans h₂)

open Ring
variable {L : ℕ+} {N : ℕ} {β δ t : ℝ}

/-- No dependence on the spatial size or period appears in the budget. -/
theorem change_beta (e : Fin 4 → Edge L N) (hn : 0 ≤ δ) (hu : δ ≤ t)
    (budget : Budget σ τ a (9*t/4) (9*t))
    (hl : Ring.Local (fun i => Ring.P L N β (e i)) σ) :
    Ring.Local (fun i => Ring.P L N (β+δ) (e i)) τ := by
  have hr : Match (logWeight L N β) (logWeight L N (β+δ)) (shift L N δ) := by
    intro x
    simp only [shift,logWeight,ContinuousMap.coe_mk]
    ring
  refine move hr budget (outside_fixed (δ:=δ) e Finset.univ) (fun x => ?_) (fun i => ?_) hl
  · apply (small e Finset.univ hn x).trans
    rw [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
    linarith only [hu]
  · refine ⟨outsideShift e {i} δ,outside_fixed (δ:=δ) e {i} i (by simp), fun x => ?_⟩
    apply (small e {i} hn x).trans
    rw [Finset.card_singleton,Nat.cast_one]
    linarith only [hu]

end
end YangMills.FaceShift

/-!
# Encoding the opposite pair as a repeated four-link inequality
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repeating the opposite edges doubles the gap of the two projections. -/
lemma double_pair (P Q : E →L[ℝ] E) (ρ : ℝ) :
    Ring.Local ![P,Q,P,Q] (2*(1-ρ)) ↔ Overlap.Pair P Q ρ := by
  unfold Ring.Local Overlap.Pair
  apply forall_congr'
  intro x
  rw [Residual.energy,Fin.sum_univ_four,Fin.sum_univ_four]
  change 2*(1-ρ)*(‖P x‖^2+‖Q x‖^2+‖P x‖^2+‖Q x‖^2) ≤
    ‖P x+Q x+P x+Q x‖^2 ↔ _
  rw [show P x+Q x+P x+Q x = (P x+Q x)+(P x+Q x) by abel,
    norm_add_sq_real (P x+Q x) _,real_inner_self_eq_norm_sq,norm_add_sq_real]
  constructor <;> intro h <;> linarith only [h]

open Ring SU3SlabGrid
variable {L : ℕ+} {N : ℕ} {β : ℝ}

def opposite (f : Face L N) := ![side f 0, side f 2, side f 0, side f 2]

lemma twice (f : Face L N) (β ρ : ℝ) :
    Ring.Local (fun i => Ring.P L N β (opposite f i)) (2*(1-ρ)) ↔
      Overlap.Pair (faceP β f 0) (faceP β f 2) ρ := by
  have h : (fun i => Ring.P L N β (opposite f i)) =
      ![faceP β f 0,faceP β f 2,faceP β f 0,faceP β f 2] := by
    funext i
    fin_cases i <;> rfl
  rw [h,double_pair]

theorem base (hL : 2 < L.val) (hN : 2 ≤ N) (hβ : 0 < β) (hu : β ≤ 115/100) :
    LocalData L N β (834901/1000000) (201/1000) := by
  have h := Orbit.ring_data Orbit.approved115 ((Orbit.inputs115 hL hβ hu).2 N hN)
  norm_num [Orbit.seed115,Block.double115,micro] at h ⊢
  exact h

end
end YangMills.FaceShift

/-!
# Exact arithmetic for the Omega rate search

Here the left hand side is evaluated in two pieces. Dividing the comparison
by a million before rounding avoids a machine integer overflow. The final
test at each row is exact. The search only proposes integers to this test.
-/
namespace YangMills.FaceShift

def rounded (a s : Nat) := a*(s/1000000)+(a*(s%1000000)+999999)/1000000

theorem exactCost (a s c : Nat) :
    rounded a s ≤ c ↔ a*s ≤ c*1000000 := by
  have h : a*s = a*(s/1000000)*1000000 + a*(s%1000000) := by
    have h₀ := congrArg (a*·) (Nat.div_add_mod s 1000000)
    rw [Nat.mul_add, Nat.mul_comm 1000000, ← Nat.mul_assoc] at h₀
    exact h₀.symm
  unfold rounded
  rw [h]
  omega

def accepts (n r : Nat) : Bool :=
  n ≤ 2143 && 800000 ≤ r && r ≤ 1000000 &&
    rounded (120100000000+45000*n) ((1000000-r)^2) ≤ 2*(940600000-438912*n)*r

theorem edge : accepts 2143 999562 = true ∧ accepts 2143 999561 = false ∧
    accepts 2144 1000000 = false := by decide +kernel

theorem right_test {n r : ℕ} (h : accepts n r = true) :
    n ≤ 2143 ∧ 800000 ≤ r ∧ r ≤ 1000000 ∧
    (1+rho n)*(1-r/1000000:ℝ)^2 ≤ 2*(6*sigma n-5)*(r/1000000) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,exactCost] at h
  obtain ⟨⟨⟨hn,hr⟩,ht⟩,hd⟩ := h
  refine ⟨hn,hr,ht,?_⟩
  have hx : 438912*n ≤ 940600000 := by omega
  have hw := (Nat.cast_le (α := ℝ)).mpr hd
  push_cast [Nat.cast_sub ht, Nat.cast_sub hx] at hw
  unfold sigma rho
  linarith only [hw]

end YangMills.FaceShift

/-!
# The least passing millionth at every coupling step

The search parameters and endpoints are those of su3_shift_collider.om.
-/
namespace YangMills.FaceShift

variable {n m a b k : ℕ}

theorem easier (h : accepts n a = true) (hn : m ≤ n)
    (ha : a ≤ b) (hb : b ≤ 1000000) : accepts m b = true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,exactCost] at h ⊢
  obtain ⟨⟨⟨hl,hv⟩,_⟩,hd⟩ := h
  refine ⟨⟨⟨by omega,by omega⟩,hb⟩,?_⟩
  exact le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) 2))
    (le_trans hd (Nat.mul_le_mul (Nat.mul_le_mul (by omega) ha) le_rfl))

def search (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | k+1, l, r =>
    if r ≤ l+1 then r else
      let m := (l+r)/2
      if accepts n m then search n k l m else search n k m r

lemma bracket (hl : accepts n a = false) (hr : accepts n b = true)
    (ht : a < b) (hw : b ≤ a+2^k) :
    accepts n (search n k a b) = true ∧ accepts n (search n k a b - 1) = false := by
  induction k generalizing a b with
  | zero =>
    have hh : b-1 = a := by simp only [pow_zero] at hw; omega
    simp only [search,hh,hl,hr,and_self]
  | succ k ih =>
    rw [search]
    split
    · have hh : b-1 = a := by omega
      simp only [hh,hl,hr,and_self]
    dsimp only
    rw [pow_succ] at hw
    split
    · next h => exact ih hl h (by omega) (by omega)
    · next h => exact ih (Bool.eq_false_iff.mpr h) hr (by omega) (by omega)

def microRate (n : ℕ) := search n 20 800000 1000000

theorem optimal (hn : n ≤ 2143) :
    accepts n (microRate n) = true ∧ microRate n ≤ 999562 ∧
    ∀ r, accepts n r = true → microRate n ≤ r := by
  have hl : accepts n 800000 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact (by decide +kernel : accepts 0 800000 ≠ true)
      (easier h (Nat.zero_le n) le_rfl (by decide))
  have he := easier edge.1 hn le_rfl (by decide)
  have hr : accepts n 1000000 = true := easier he le_rfl (by decide) le_rfl
  have hb : accepts n (microRate n) = true ∧ accepts n (microRate n - 1) = false :=
    bracket (k:=20) hl hr (by decide) (by decide)
  have hu := (right_test hb.1).2.2.1
  have hlo (r) (h : accepts n r = true) : microRate n ≤ r := by
    by_contra! hlt
    have hh : accepts n (microRate n - 1) = true :=
      easier h le_rfl (by omega) (by omega)
    simp [hb.2] at hh
  exact ⟨hb.1,hlo _ he,hlo⟩

end YangMills.FaceShift

/-!
# Iterating a volume independent comparison at the edge of the analytic interval
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open Ring SU3OperatorGapBridge
variable {L : ℕ+} {N n : ℕ} {β γ δ r : ℝ}

/-- One short step, both in the four-link estimate and in the overlap
test on the two opposite sides. -/
theorem advance (hs : n+1 ≤ 2143) (hd : 0 ≤ δ) (ht : δ ≤ step)
    (h : LocalData L N γ (sigma n) (rho n)) :
    LocalData L N (γ+δ) (sigma (n+1)) (rho (n+1)) := by
  constructor
  · intro f
    exact change_beta (side f) hd ht (four_cost hs) (h.1 f)
  intro f hf
  exact (twice f _ _).mp
    (change_beta (opposite f) hd ht (two_cost hs) ((twice f _ _).mpr (h.2 f hf)))

theorem data (hL : 2 < L.val) (hN : 2 ≤ N) (hn : n ≤ 2143)
    (hβ : 0 < β) (hu : β ≤ stop n) :
    LocalData L N β (sigma n) (rho n) := by
  induction n generalizing β with
  | zero =>
    simp only [sigma,rho,Nat.cast_zero,zero_mul,sub_zero,add_zero]
    exact base hL hN hβ (by simpa only [stop,Nat.cast_zero,zero_mul,add_zero] using hu)
  | succ n ih =>
    have hp : 0 < stop n := by unfold stop step; positivity
    let γ := min β (stop n)
    have hg : 0 < γ := lt_min hβ hp
    have hd : 0 ≤ β-γ := sub_nonneg.mpr (min_le_left _ _)
    have ht : β-γ ≤ step := by
      rw [sub_le_comm]
      refine le_min (by unfold step; linarith) ?_
      rw [show stop (n+1) = stop n + step by simp [stop,add_mul,add_assoc]] at hu
      linarith only [hu]
    have h := advance hn hd ht (ih (by omega) hg (min_le_right _ _))
    rwa [add_sub_cancel] at h

/-- The scalar test yields an upper bound on the full vacuum complement. -/
theorem rate (hL : 2 < L.val) (hn : n ≤ 2143) (hβ : 0 < β) (hu : β ≤ stop n)
    (hr : 0 < r) (hr' : r < 1)
    (he : (1+rho n)*(1-r)^2 ≤ 2*(6*sigma n-5)*r) :
    ‖excitedTransfer L β hβ‖ ≤ r := by
  obtain ⟨hs,hp,_⟩ := window hn
  exact (Ring.transfer hL hβ (by linarith only [hs] : 0 < sigma n) hp.le
    (fun k => ⟨k+2,by omega,data hL (by omega) hn hβ hu⟩) hr hr' he).2

end
end YangMills.FaceShift

/-!
# A uniform contraction up to coupling 1.1502143 at fixed lattice spacing
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open SU3OperatorGapBridge
variable {L : ℕ+} {n r : ℕ} {β : ℝ}

theorem certified (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ stop n)
    (h : accepts n r = true) (hr : r < 1000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ (r:ℝ)/1000000 := by
  obtain ⟨hn,hl,_,he⟩ := right_test h
  have hv : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hw : (r:ℝ) < 1000000 := by exact_mod_cast hr
  exact ⟨(Probe.nontrivial (by omega : 1 < L.val) hβ).1,
    rate hL hn hβ hu (by positivity) (by linarith only [hw]) he⟩

/-- The whole table, using the least passing integer at each step. -/
theorem staircase (hL : 2 < L.val) (hβ : 0 < β) (hn : n ≤ 2143) (hu : β ≤ stop n) :
    0 < ‖excitedTransfer L β hβ‖ ∧
      ‖excitedTransfer L β hβ‖ ≤ (microRate n:ℝ)/1000000 := by
  obtain ⟨h,hs,_⟩ := optimal hn
  exact certified hL hβ hu h (by omega)

theorem through11500000 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11500000/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 882433/1000000 := by
  exact certified (n:=0) (r:=882433) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11500001 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11500001/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 882459/1000000 := by
  exact certified (n:=1) (r:=882459) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11500010 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11500010/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 882691/1000000 := by
  exact certified (n:=10) (r:=882691) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11500500 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11500500/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 896264/1000000 := by
  exact certified (n:=500) (r:=896264) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11501000 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11501000/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 912695/1000000 := by
  exact certified (n:=1000) (r:=912695) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11502000 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11502000/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 968198/1000000 := by
  exact certified (n:=2000) (r:=968198) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11502100 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11502100/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 982430/1000000 := by
  exact certified (n:=2100) (r:=982430) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11502140 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11502140/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 995310/1000000 := by
  exact certified (n:=2140) (r:=995310) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

theorem through11502143 (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11502143/10000000) :
    0 < ‖excitedTransfer L β hβ‖ ∧ ‖excitedTransfer L β hβ‖ ≤ 999562/1000000 := by
  exact certified (n:=2143) (r:=999562) hL hβ (by norm_num [stop,step] at hu ⊢; exact hu)
    (by decide +kernel) (by decide)

/-- The unit immediately below each of the displayed rates fails this test. -/
theorem rounded_down :
    accepts 0 882432 = false ∧
    accepts 1 882458 = false ∧
    accepts 10 882690 = false ∧
    accepts 500 896263 = false ∧
    accepts 1000 912694 = false ∧
    accepts 2000 968197 = false ∧
    accepts 2100 982429 = false ∧
    accepts 2140 995309 = false ∧
    accepts 2143 999561 = false := by decide +kernel

end
end YangMills.FaceShift

/-!
# Two physical bounds from the coupling comparison
-/
namespace YangMills.FaceShift
open MeasureTheory Real ProductField PairAngle
open scoped InnerProductSpace RealInnerProductSpace BigOperators
noncomputable section

open SU3Transfer SU3TemporalGap SU3BlockDSW1Gap SU3Weingarten FundamentalSU3
open SU3Gap SU3OperatorGapBridge PlaquetteTransfer
variable {L : ℕ+} {N n k : ℕ} {β : ℝ}

/-- An explicit uniform lower bound on the mass in lattice units. -/
theorem mass (hL : 2 < L.val) (hβ : 0 < β) (hu : β ≤ 11502143/10000000) :
    438/1000000 ≤ -Real.log ‖excitedTransfer L β hβ‖ := by
  obtain ⟨hp,hh⟩ := through11502143 hL hβ hu
  linarith only [Real.log_le_sub_one_of_pos hp,hh]

/-- The same staircase controls the two images on a finite time circle. -/
theorem covariance (hL : 2 < L.val) (hN : 2 ≤ N) (hn : n ≤ 2143)
    (hβ : 0 < β) (hu : β ≤ stop n) (hk : 2*k ≤ N+1)
    (a : V (SU3Transfer.Slice L)) :
    |connectedSlice (N := Ring.period N) a (wilsonMoment (L := L) β su3Haar) k| ≤
      Ring.image ((microRate n:ℝ)/1000000) k * ‖a‖^2 := by
  obtain ⟨hs,hp,_⟩ := window hn
  obtain ⟨hc,ht,_⟩ := optimal hn
  obtain ⟨_,hl,_,he⟩ := right_test hc
  have hv : (0:ℝ) < microRate n := by exact_mod_cast (by omega : 0 < microRate n)
  have hw : (microRate n:ℝ) < 1000000 := by
    exact_mod_cast (by omega : microRate n < 1000000)
  exact Ring.periodic hL hN (by linarith only [hs] : 0 < sigma n) hp.le (data hL hN hn hβ hu)
    (by positivity) (by linarith only [hw]) he hk a

end
end YangMills.FaceShift

#check YangMills.UnitRange.rate115
#check YangMills.UnitRange.mass115
#check YangMills.UnitRange.mass_log115
#check YangMills.UnitRange.reject115
#check YangMills.UnitRange.band_tests115
#check YangMills.UnitRange.word_escape115
#check YangMills.UnitRange.rateClock
#check YangMills.UnitRange.mass_logClock
#check YangMills.Orbit.ring115
#check YangMills.Orbit.decay115
#check YangMills.Orbit.ring110
#check YangMills.Row115.corr115
#check YangMills.LinkRate.norm
#check YangMills.LinkRate.interval
#check SU3SlabGrid.Symmetric.conditional_ring
#check YangMills.UnitRange.mass_upper
#check YangMills.TemporalProfile.norm_from_partitions
#check YangMills.TemporalProfile.four_length_bracket
#check YangMills.Probe.nontrivial
#check YangMills.Orbit.approved115
#check YangMills.Orbit.inputs115
#check YangMills.FaceShift.spread
#check YangMills.FaceShift.lower
#check YangMills.FaceShift.upper
#check YangMills.FaceShift.change_beta
#check YangMills.FaceShift.data
#check YangMills.FaceShift.exactCost
#check YangMills.FaceShift.right_test
#check YangMills.FaceShift.optimal
#check YangMills.FaceShift.staircase
#check YangMills.FaceShift.through11501000
#check YangMills.FaceShift.through11502140
#check YangMills.FaceShift.through11502143
#check YangMills.FaceShift.mass
#check YangMills.FaceShift.covariance
#check YangMills.FaceShift.rounded_down
#check YangMills.FaceShift.exhausted

#print axioms YangMills.UnitRange.rate115
#print axioms YangMills.UnitRange.mass115
#print axioms YangMills.UnitRange.mass_log115
#print axioms YangMills.UnitRange.reject115
#print axioms YangMills.UnitRange.band_tests115
#print axioms YangMills.UnitRange.word_escape115
#print axioms YangMills.UnitRange.rateClock
#print axioms YangMills.UnitRange.mass_logClock
#print axioms YangMills.Orbit.ring115
#print axioms YangMills.Orbit.decay115
#print axioms YangMills.Orbit.ring110
#print axioms YangMills.Row115.corr115
#print axioms YangMills.LinkRate.norm
#print axioms YangMills.LinkRate.interval
#print axioms SU3SlabGrid.Symmetric.conditional_ring
#print axioms YangMills.UnitRange.mass_upper
#print axioms YangMills.TemporalProfile.norm_from_partitions
#print axioms YangMills.TemporalProfile.four_length_bracket
#print axioms YangMills.Probe.nontrivial
#print axioms YangMills.Orbit.approved115
#print axioms YangMills.Orbit.inputs115
#print axioms YangMills.FaceShift.spread
#print axioms YangMills.FaceShift.lower
#print axioms YangMills.FaceShift.upper
#print axioms YangMills.FaceShift.change_beta
#print axioms YangMills.FaceShift.data
#print axioms YangMills.FaceShift.exactCost
#print axioms YangMills.FaceShift.right_test
#print axioms YangMills.FaceShift.optimal
#print axioms YangMills.FaceShift.staircase
#print axioms YangMills.FaceShift.through11501000
#print axioms YangMills.FaceShift.through11502140
#print axioms YangMills.FaceShift.through11502143
#print axioms YangMills.FaceShift.mass
#print axioms YangMills.FaceShift.covariance
#print axioms YangMills.FaceShift.rounded_down
#print axioms YangMills.FaceShift.exhausted
