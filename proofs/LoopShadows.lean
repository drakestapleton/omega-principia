/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
A one-cycle experiment. Identities over commutative rings, scalar
comparisons, and a certificate for the signed Bernstein coefficients.
-/
import Std
namespace LoopShadows
set_option autoImplicit false

open Lean.Grind
variable {R : Type} [CommRing R]

theorem winding (x w : R) (m r : Nat) :
    x^m * (x*w)^r = x^(m+r) * w^r := by
  induction r with
  | zero => rw [Nat.add_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ r ih =>
    change x^m * (x*w)^(r+1) = x^((m+r)+1) * w^(r+1)
    rw [Semiring.pow_succ (x*w) r, Semiring.pow_succ x (m+r), Semiring.pow_succ w r]
    grind

theorem triangle (x y w : R) (m r : Nat) (h : y*w = x) :
    x^m * y^r = y^(m+r) * w^m := by
  rw [← h,Nat.add_comm m r]
  have := winding y w r m
  grind

theorem shared_change (u v x y p q : R)
    (h : u-p = x-q) (k : v-p = y-q) : u-v = x-y := by grind

theorem center_change (a b x y u v : R) (hx : x=u) (hy : y=v) :
    (a-x*y)-(b-u*v) = a-b := by grind

def det (x y p q : R) := y*p-x*q
def proj (a b x y : R) := a*x+b*y

theorem signed_identity (a b x y p q u v : R) :
    det x y u v * proj a b p q =
    det p q u v * proj a b x y + det x y p q * proj a b u v := by
  unfold proj det
  grind

theorem error_identity (x y p q r s u v : R) :
    det (x+r) (y+s) (p+u) (q+v) - det x y p q =
    det r s (p-x) (q-y) + det (x+r) (y+s) (u-r) (v-s) := by
  unfold det
  grind

theorem common_zeros (a b x y p q : R)
    (h : proj a b x y = 0) (k : proj a b p q = 0) :
    det x y p q * a = 0 ∧ det x y p q * b = 0 := by
  unfold proj at *
  unfold det
  constructor <;> grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem cancel_positive (d a : R) (hd : 0 < d) (h : d*a = 0) : a = 0 := by
  have t : ∀ z, 0 < z → 0 < d*z := fun _ hz => OrderedRing.mul_pos hd hz
  have := t a
  have := t (-a)
  grind

theorem unique_zero (a b x y p q : R) (hd : 0 < det x y p q)
    (h : proj a b x y = 0) (k : proj a b p q = 0) : a = 0 ∧ b = 0 := by
  have e := common_zeros a b x y p q h k
  exact ⟨cancel_positive _ _ hd e.1, cancel_positive _ _ hd e.2⟩

theorem projective_order (a b x y p q u v : R)
    (h : 0 < det x y p q) (k : 0 < det p q u v) (w : 0 < det x y u v)
    (hs : proj a b x y < 0) (he : proj a b u v < 0) :
    proj a b p q < 0 := by
  have h1 := OrderedRing.mul_lt_mul_of_pos_left hs k
  have h2 := OrderedRing.mul_lt_mul_of_pos_left he h
  have := signed_identity a b x y p q u v
  apply Classical.byContradiction
  intro bad
  have hz : 0 ≤ proj a b p q := by grind
  have := OrderedRing.mul_nonneg (show 0 ≤ det x y u v by grind) hz
  grind

theorem determinant_margin (d approx actual : R) (pos : 0 < d)
    (h : 18*6000000000000000*d ≤ approx)
    (hE : approx-actual ≤ 2*(40000*5000000000 + (1100000000+40000)*1000000)*d) :
    100000000000000000*d < actual := by grind

def table : List (Int × Int) :=
  [(55806902,-251054661),(9634170,-250483329),(-35275737,-246696393),
   (-79715418,-239722972),(-124311176,-229339476),(-169646079,-215072471),
   (-216190307,-196199877),(-264267783,-171750185),(-314020512,-140499384),
   (-365370145,-100965240),(-417976184,-51398552),(-471190118,10190797),
   (-524004633,86202772),(-574996898,179238320),(-622264721,292277653),
   (-663354169,428673063),(-695176981,592186302),(-713915823,787033206),
   (-714915046,1017936537)]

def compareAfter (x : Int × Int) : List (Int × Int) → Int → Bool
  | [], _ => true
  | h :: t, n => decide (6000000000000000*n < det x.1 x.2 h.1 h.2) &&
    compareAfter x t (n+1)

def orientations : List (Int × Int) → Bool
  | [] => true
  | h::t => compareAfter h t 1 && orientations t

set_option maxRecDepth 4096 in
theorem orientation_table : table.length = 19 ∧ orientations table = true := by decide +kernel

theorem signs_28 : table.all (fun x => decide (proj 28 17 x.1 x.2 ≤ -2705335981)) = true :=
  by decide +kernel

theorem no_between (a b c d p q : Int)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : b*c = 1+a*d)
    (lo : a*q < b*p) (hi : d*p < c*q) : b+d ≤ q := by
  have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b*p-a*q by omega) hd
  have u := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c*q-d*p by omega) hb
  have e := congrArg (fun x : Int => x*q) h
  have id : d*(b*p-a*q)+b*(c*q-d*p)=q := by grind
  omega

theorem left_cut (p q : Int) (hq : q ≤ 1000000) :
    290885*p ≤ 64678*q ∨ 179423*q ≤ 806943*p := by
  apply Classical.byContradiction
  intro h
  have := no_between 64678 290885 179423 806943 p q
    (by decide) (by decide) (by decide) (by omega) (by omega)
  omega

theorem right_cut (p q : Int) (hq : q ≤ 1000000) :
    685264*p ≤ 481277*q ∨ 253878*q ≤ 361483*p := by
  apply Classical.byContradiction
  intro h
  have := no_between 481277 685264 253878 361483 p q
    (by decide) (by decide) (by decide) (by omega) (by omega)
  omega

theorem bracket_100 (p q : Int) (hq : q ≤ 100) :
    28*p ≤ 17*q ∨ 48*q ≤ 79*p := by
  apply Classical.byContradiction
  intro h
  have := no_between 17 28 48 79 p q
    (by decide) (by decide) (by decide) (by omega) (by omega)
  omega

theorem near_optimal (s best : R)
    (hs : 82582419 < s) (h : best < 82621407) :
    1999 * best < 2000 * s := by grind

theorem small_cap (s best : R) (hs : s < 81412794) (h : 82621406 < best) :
    100*s < 99*best := by grind

theorem neg_ctrl_107 : 17*107 < 28*65 ∧ 79*65 < 48*107 := by decide

theorem neg_ctrl_equal : proj (1:Int) 1 55806902 (-251054661) < 0 ∧
    0 < proj (1:Int) 1 (-714915046) 1017936537 := by decide

theorem neg_ctrl_curve :
    let f := fun t : Int => (t-1)*(t-1)
    0 < f 0 ∧ 0 < f 2 ∧ f 1 = 0 ∧ det 1 (f 0) 1 (f 2) = 0 := by decide

theorem neg_ctrl_alias : det (1:Int) 2 3 6 = 0 ∧
    proj (2:Int) (-1) 1 2 = 0 ∧ proj (2:Int) (-1) 3 6 = 0 := by decide

#print axioms winding
#print axioms triangle
#print axioms shared_change
#print axioms center_change
#print axioms signed_identity
#print axioms error_identity
#print axioms common_zeros
#print axioms cancel_positive
#print axioms unique_zero
#print axioms projective_order
#print axioms determinant_margin
#print axioms orientation_table
#print axioms signs_28
#print axioms no_between
#print axioms left_cut
#print axioms right_cut
#print axioms bracket_100
#print axioms near_optimal
#print axioms small_cap
#print axioms neg_ctrl_107
#print axioms neg_ctrl_equal
#print axioms neg_ctrl_curve
#print axioms neg_ctrl_alias
end LoopShadows
