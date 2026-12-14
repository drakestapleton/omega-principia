/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
Sign patterns and energy comparisons. Angles are in units of pi/12.
The order arguments are parametric. Measure, geometry and the exponential
estimates are inputs described in the paper.
-/
import Std
namespace PlaquetteUpdates
set_option autoImplicit false

abbrev Pattern := Fin 16
abbrev Side := Fin 4

def bit (w : Pattern) (j : Side) : Bool := w.val.testBit j.val

def piece (w : Pattern) (j : Side) (a : Int) : Int := if bit w j then a else -a

def angle (w : Pattern) : Int :=
  piece w 0 7 + piece w 1 10 + piece w 2 8 + piece w 3 9

def ground (w : Pattern) := angle w % 24 = 0

def survives (J : Pattern) (j : Side) := bit J j = false

def marked (w : Pattern) (j : Side) : Bool := bit w j == bit 3 j

theorem classify : ∀ w : Pattern, ground w ↔ w = 3 ∨ w = 12 := by
  unfold ground
  decide

theorem separation : ∀ w : Pattern, ¬ ground w →
    2 ≤ angle w % 24 ∧ angle w % 24 ≤ 22 := by
  unfold ground
  decide

theorem alignment : ∀ w : Pattern, ground w → ∀ j : Side,
    marked w j = marked w 0 := by
  unfold ground
  decide

theorem readable : ∀ J : Pattern, J ≠ 15 → ∃ j : Side, survives J j := by
  unfold survives
  decide

theorem no_switch (x y J : Pattern) (hx : ground x) (hy : ground y)
    (hj : J ≠ 15) (he : ∀ j, survives J j → bit x j = bit y j) :
    marked x 0 = marked y 0 := by
  obtain ⟨j,h⟩ := readable J hj
  rw [← alignment x hx j, ← alignment y hy j]
  unfold marked
  rw [he j h]

theorem determines (x y : Pattern) (hx : ground x) (hy : ground y)
    (h : marked x 0 = marked y 0) : x = y := by
  rcases (classify x).mp hx with rfl | rfl <;>
    rcases (classify y).mp hy with rfl | rfl <;>
    first | rfl | exact False.elim ((by decide : ¬ _) h)

theorem proper_move (x y J : Pattern) (hx : ground x) (hy : ground y)
    (hj : J ≠ 15) (he : ∀ j, survives J j → bit x j = bit y j) : x = y :=
  determines x y hx hy (no_switch x y J hx hy hj he)

theorem neg_ctrl_full : ¬ ∃ j : Side, survives 15 j := by
  unfold survives
  decide

theorem neg_ctrl_single : ¬ ground 1 := by
  unfold ground
  decide

def equalAngle (w : Pattern) : Int :=
  piece w 0 8 + piece w 1 8 + piece w 2 8 + piece w 3 8

theorem neg_ctrl_equal : equalAngle 3 % 24 = 0 ∧ equalAngle 5 % 24 = 0 ∧
    bit 3 0 = bit 5 0 ∧ (3 : Pattern) ≠ 5 := by decide

open Lean.Grind
variable {R : Type} [CommRing R]

theorem loss_squares (k q b h : R)
    (hQ : q * q + b = 2 + 2 * h) :
    2 + k*k + 2*k*q + 2*h = (q+k)*(q+k) + b := by grind

theorem predictor (v c u : R) :
    (v-6*u*c+3*u*u*(v+2*c))*(v+2*c) =
    (v-c)*(v+3*c) + 3*(u*(v+2*c)-c)*(u*(v+2*c)-c) := by grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem twist_cut (g h : R) (hg : 0 < g) (hc : 10*g < 149*h) :
    10000*g < 8329*(g+3*h) := by grind

theorem transport_cut (v e : R) (h : 2 < 5*v-6*e) (hv : v ≤ 392) :
    10000*e < 8329*v := by grind

theorem neg_ctrl_unrestricted : ¬ (∀ v e : Int, 2 < 5*v-6*e → 10000*e < 8329*v) := by
  intro bad
  have := bad 6000 4999 (by decide)
  revert this
  decide

theorem product_comparison (c r m M w v x y : R)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hd : c*M ≤ m) (hv : v ≤ M*w) (hw : 0 ≤ w)
    (hl : r*w ≤ y) (ht : m*y ≤ x) : c*r*v ≤ x := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hv (OrderedRing.mul_nonneg hc hr)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hd (OrderedRing.mul_nonneg hr hw)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left hl hm
  grind

theorem predictor_bound (a g v p t l : R)
    (ht : 0 < t) (hp : p*t ≤ v) (hg : a ≤ g)
    (he : (g-a)*v ≤ 4*l*t*t) :
    (g-a)*p ≤ 4*l*t := by
  have h0 : 0 ≤ g-a := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hp h0
  apply Classical.byContradiction
  intro h
  have hx : 4*l*t < (g-a)*p := by grind
  have := OrderedRing.mul_lt_mul_of_pos_right hx ht
  grind

theorem escape_cost (g a p t l d : R)
    (hp : 0 ≤ p) (h : (g-a)*p ≤ 4*l*t) (hd : a+d ≤ g) :
    d*p ≤ 4*l*t := by
  have ha : d ≤ g-a := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_right ha hp
  grind

theorem rate_test (a g s p e : R) (hp : 0 < p) (h : (g-a)*p ≤ 4*s)
    (he : 4*s < p*e) : g < a+e := by
  apply Classical.byContradiction
  intro hn
  have ha : e ≤ g-a := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_right ha (show 0 ≤ p by grind)
  grind

theorem switching_floor (c v b x d : R)
    (hc : c*v ≤ d) (hk : d ≤ 2*x+4*b) : c*v-4*b ≤ 2*x := by grind

theorem vanishing_excess (a g s : Nat → R) (p : R) (hp : 0 < p)
    (lo : ∀ n, a n ≤ g n) (hi : ∀ n, (g n-a n)*p ≤ 4*s n)
    (rate : ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, 4*s n < p*e) :
    ∀ e : R, 0 < e → ∃ N, ∀ n ≥ N, 0 ≤ g n - a n ∧ g n - a n < e := by
  intro e he
  obtain ⟨N,h⟩ := rate e he
  refine ⟨N, ?_⟩
  intro n hn
  have := rate_test _ _ _ _ _ hp (hi n) (h n hn)
  have := lo n
  grind

#print axioms classify
#print axioms separation
#print axioms alignment
#print axioms readable
#print axioms no_switch
#print axioms determines
#print axioms proper_move
#print axioms neg_ctrl_full
#print axioms neg_ctrl_single
#print axioms neg_ctrl_equal
#print axioms loss_squares
#print axioms predictor
#print axioms twist_cut
#print axioms transport_cut
#print axioms neg_ctrl_unrestricted
#print axioms product_comparison
#print axioms predictor_bound
#print axioms escape_cost
#print axioms rate_test
#print axioms switching_floor
#print axioms vanishing_excess
end PlaquetteUpdates
