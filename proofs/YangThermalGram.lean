-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3DoubleGramRemainder
import SU3DoubleGramSlope
import SU3DoubleGramShape
import SU3DoubleGramBound
import SU3ThermalBoth
import SU3ThermalData
import SU3ThermalEquivalence
import SU3ThermalSchedule
import SU3ThermalStrong
import SU3ThermalUniform
import SU3LagCapSharp
import SU3LagCapPencil
import SU3LagCapApplicability
import SU3DoubleGramContrast
import SU3LagCapBounds

/-!
# Vacuum subtraction and sharp lag factors for periodic Wilson correlators

Place this file next to lakefile.toml from ym-proofs.tar.gz.
This file adds the delayed contrast proof to the imported results.
The checks print types and transitive axiom dependencies.
-/
set_option autoImplicit false
set_option format.width 2048

/-!
## A later lag can pay for an earlier four-column contrast

The zero-indexed shift n uses the remainder at k+n+1.  The proof has
no denominators involving correlations, so it also covers vanishing
vacuum and thermal signals.
-/

namespace YangMills.DoubleGram
open MeasureTheory Real UfbiBridge SU3Transfer FundamentalSU3 PlaquetteTransfer
open MovingWindow PartitionRatio Thermal Detection
open scoped Topology InnerProductSpace RealInnerProductSpace
noncomputable section

variable {v : Cutoff} {h k n : ℕ} {a t w q u : ℝ}

private lemma square_from_product {x y z : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : y^2 ≤ x*z) (a : ℝ) :
    0 ≤ z - 2*a*y + a^2*x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, zero_mul] at hy
    have he := sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg _))
    rw [he, ← h, mul_zero, mul_zero, sub_zero, add_zero]
    exact hz
  · apply nonneg_of_mul_nonneg_right _ h
    linarith only [hy,sq_nonneg (y-a*x)]

lemma delayed_square (v : Cutoff) (hh : 4 ≤ h) (hk : k+4 ≤ h) (a : ℝ) :
    0 ≤ remainder v h (k+2) - 2*a*remainder v h (k+1) + a^2*remainder v h k :=
  square_from_product (Thermal.nonnegative v hh (by omega))
    (Thermal.nonnegative v hh (by omega))
    (log_convex v hh (by omega) (by omega) (by omega)) a

/-- The difference at k has a supporting line at every nonnegative scale.
The second output carries the discrete derivative through the induction. -/
lemma delayed_line (v : Cutoff) (hh : 4 ≤ h) (hk : k+n+3 ≤ h) (ha : 0 ≤ a) :
    ((n:ℝ)+1)*a^n*remainder v h (k+1) ≤
      remainder v h (k+n+1) + (n:ℝ)*a^(n+1)*remainder v h k ∧
    a^n*(remainder v h (k+1)-a*remainder v h k) ≤
      remainder v h (k+n+1)-a*remainder v h (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h₃ := delayed_square v hh (show k+n+4 ≤ h by omega) a
    have hd := mul_le_mul_of_nonneg_left h₂ ha
    have hl := mul_le_mul_of_nonneg_left h₁ ha
    simp only [Nat.cast_succ,← Nat.add_assoc,pow_succ]
    simp only [pow_succ] at hl
    constructor
    · linarith only [hl,hd,h₃]
    · linarith only [hd,h₃]

theorem delayed (v : Cutoff) (hh : 4 ≤ h) (hk : k+n+3 ≤ h)
    (ha : 0 < a) (hw : ((n:ℝ)+1)*a^n*w ≤ 1)
    (he : 1+(n:ℝ)*a^(n+1) = ((n:ℝ)+1)*a^n*(t+w)) :
    remainder v h (k+1) - t*remainder v h k ≤ w*remainder v h (k+n+1) := by
  have mono : ∀ i : ℕ, k+i+1 ≤ h → remainder v h (k+i) ≤ remainder v h k := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc]
      exact (toward_center v hh (by omega)).trans (ih (by omega))
  have hm := mono (n+1) (by omega)
  rw [← Nat.add_assoc] at hm
  have hl := (delayed_line v hh hk ha.le).1
  have hs := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hm)
  apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)*a^n by positivity)
  linarith only [hl,hs,congrArg (fun z : ℝ => z*remainder v h k) he]

/-- The observable contrast always uses the same four consecutive columns.
Only the theoretical error is evaluated farther along the row. -/
theorem delayed_contrast (hh : 4 ≤ h) (hk : k+n+4 ≤ h)
    (hq : 0 < q) (hr : q ≤ 1) (hv : v.block ≤ q) (hc : valid v h u)
    (hs : q+q^(2*h-3-2*k) ≤ t*(1+q^(2*h-3-2*k+1)))
    (ha : 0 < a) (hw₀ : 0 ≤ w) (hw : ((n:ℝ)+1)*a^n*w ≤ 1)
    (he : 1+(n:ℝ)*a^(n+1) = ((n:ℝ)+1)*a^n*(t+w)) (c : ℝ) :
    observed v h (k+1) - t*observed v h k ≤
      w*(LagCap.price (min (k+n+1) (h-2-(k+n+1)))*q^h*‖v.a-c • 1‖^2*u) := by
  have hvac := stencil hv hr k _ hs
  rw [show k+(2*h-3-2*k) = 2*h-2-(k+1) by omega,
      show k+(2*h-3-2*k+1) = 2*h-2-k by omega] at hvac
  have hb := LagCap.balanced (show 0 < k+n+1 by omega) (by omega) hq hv hc c
  have hslope := delayed v hh (show k+n+3 ≤ h by omega) ha hw he
  have hu := hslope.trans (mul_le_mul_of_nonneg_left hb hw₀)
  rcases le_total (observed v h (k+1)-t*observed v h k) 0 with hz|hz
  · exact hz.trans (mul_nonneg hw₀
      ((Thermal.nonnegative v hh (by omega : k+n+1+2 ≤ h)).trans hb))
  have ht := le_mul_of_one_le_left hz (trace_ge_one v.L v.β v.hβ (Thermal.length v.b h))
  unfold remainder at hu
  linarith only [hvac,ht,hu]

theorem delayed_seven (hv : v.block ≤ 4/5) (hc : valid v 16 u)
    (c : ℝ) :
    observed v 16 1 - 81/100*observed v 16 0 ≤
      (1/(7*(189/200)^6))*(LagCap.price 7*(4/5)^16*‖v.a-c • 1‖^2*u) := by
  exact delayed_contrast (h:=16) (k:=0) (n:=6) (a:=189/200) (by decide)
    (by decide) (by norm_num) (by norm_num) hv hc (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) c

/-- Even a positive decreasing geometric sequence with zero log-convex
defect can break the coefficient 1-t beyond d(1-t) ≤ 1. -/
theorem delayed_control :
    ¬ ((189/200:ℝ) - 81/100 ≤ (1-81/100)*(189/200)^7) := by norm_num

end
end YangMills.DoubleGram

#check YangMills.DoubleGram.gram
#check YangMills.DoubleGram.log_convex
#check YangMills.DoubleGram.convex
#check YangMills.DoubleGram.toward_center
#check YangMills.DoubleGram.contrast
#check YangMills.DoubleGram.control
#check YangMills.Thermal.both
#check YangMills.Thermal.measured
#check YangMills.Thermal.finite_iff
#check YangMills.Thermal.schedule
#check YangMills.Thermal.alternatives
#check YangMills.Thermal.partition
#check YangMills.Thermal.from_rate115
#check YangMills.LagCap.balanced
#check YangMills.LagCap.optimal
#check YangMills.LagCap.monotone
#check YangMills.LagCap.gap
#check YangMills.DoubleGram.sharpen
#check YangMills.LagCap.bound
#check YangMills.DoubleGram.delayed_line
#check YangMills.DoubleGram.delayed
#check YangMills.DoubleGram.delayed_contrast
#check YangMills.DoubleGram.delayed_seven
#check YangMills.DoubleGram.delayed_control

#print axioms YangMills.DoubleGram.gram
#print axioms YangMills.DoubleGram.log_convex
#print axioms YangMills.DoubleGram.convex
#print axioms YangMills.DoubleGram.toward_center
#print axioms YangMills.DoubleGram.contrast
#print axioms YangMills.DoubleGram.control
#print axioms YangMills.Thermal.both
#print axioms YangMills.Thermal.measured
#print axioms YangMills.Thermal.finite_iff
#print axioms YangMills.Thermal.schedule
#print axioms YangMills.Thermal.alternatives
#print axioms YangMills.Thermal.partition
#print axioms YangMills.Thermal.from_rate115
#print axioms YangMills.LagCap.balanced
#print axioms YangMills.LagCap.optimal
#print axioms YangMills.LagCap.monotone
#print axioms YangMills.LagCap.gap
#print axioms YangMills.DoubleGram.sharpen
#print axioms YangMills.LagCap.bound
#print axioms YangMills.DoubleGram.delayed_line
#print axioms YangMills.DoubleGram.delayed
#print axioms YangMills.DoubleGram.delayed_contrast
#print axioms YangMills.DoubleGram.delayed_seven
#print axioms YangMills.DoubleGram.delayed_control
