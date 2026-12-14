-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/- Exact integer oracle for src/su3_partition_collider.om.
   The bounds below justify base-256 word multiplication. Direct Nat
   evaluation of each model is independent of the digit algorithm. -/
set_option autoImplicit false
namespace SU3PartitionGrid

theorem word_bound {f digit carry : Nat}
    (hf : f < 2^56) (hd : digit < 256) (hc : carry < 2^56) :
    digit*f+carry < 2^64 ∧ (digit*f+carry)/256 < 2^56 := by
  have h : digit*f ≤ 255 * (2^56-1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem integer_bound {a b c : Nat} (ha : a < 2^56) (hb : b < 2^29) (hc : c < 2^29)
    {k : Nat} (hk : k ≤ 13) : a^k * b * c < 256^104 := by
  have hm : a^k ≤ (2^56)^13 := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt ha) k)
    (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hm (Nat.le_of_lt hb)) (Nat.le_of_lt hc)) (by decide)

theorem upper_bound {a b k : Nat} (ha : a < 2^29) (hb : b < 2^29) (hk : k ≤ 12) :
    a^(k+1) * b^k < 256^104 := by
  have hm {x n : Nat} (hx : x < 2^29) (hn : n ≤ 13) : x^n ≤ (2^29)^13 :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hx) n) (Nat.pow_le_pow_right (by decide) hn)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (hm ha (by omega)) (hm hb (by omega))) (by decide)

/-- Local conservation equation for a digit times a word, including the
incoming carry. There are no rounding or floating point operations. -/
theorem digit_step (digit factor carry : Nat) :
    let z := digit*factor+carry
    z % 256 + 256*(z / 256) = z := Nat.mod_add_div _ _

def z (a b v w k : Nat) := 4^k + v*a^k + w*b^k
def mode (s k : Nat) := 4^k+s^k
def d (y : Nat → Nat) (m : Nat) := y m*y (m+2) - y (m+1)^2
def strong (y : Nat → Nat) (m s k : Nat) : Bool :=
  decide (d y (m+1)^k * mode s k ^ 2 ≤ (4*s*d y m)^k * y k ^ 2)
def upper (y : Nat → Nat) (s k : Nat) : Bool :=
  decide (y k ^ (k+1) * mode s (k+1) ^ k ≤ mode s k ^ (k+1) * y (k+1)^k)

def bit (b : Bool) := if b then 1 else 0

/-- Eight fields are packed with two decimal digits each. Each counts at
most 54 models. The final field also checks word sizes and positivity. -/
def sample (a b v w m : Nat) : Nat :=
  let y := z a b v w
  let u := d y m
  let t := d y (m+1)
  let l := 4*t*y (m+1)^2
  let r := b*u*y (m+2)^2
  let ok := strong y m b m && strong y m b (m+3) && !upper y (b-1) (m+2) &&
    decide (0 < u ∧ 0 < t ∧ y (m+3) < 2^29 ∧ 4*t < 2^56 ∧ 4*b*u < 2^56)
  bit (decide (r<l))*10^14 + bit (decide (l<r))*10^12 +
    bit (decide (((b-1)*u)^m * y m ^ 2 < (4*t)^m))*10^10 +
    bit (!strong y m (b-1) m)*10^8 + bit (!strong y m (b-1) (m+3))*10^6 +
    bit (upper y b (m+2))*10^4 + bit (upper y (b+1) (m+2))*10^2 + bit (!ok)

def three (f : Nat → Nat) := f 1 + f 2 + f 3
def nine (a b m : Nat) := three fun v => three fun w => sample a b v w m
def grid (m : Nat) :=
  nine 0 1 m + nine 0 2 m + nine 1 2 m + nine 0 3 m + nine 1 3 m + nine 2 3 m

theorem neg_ctrl_unscaled :
    let y := z 0 1 1 1
    strong y 1 1 1 = true ∧ 4*d y 1*y 1 < d y 2*mode 1 1^2 := by decide

set_option maxHeartbeats 5000000
theorem window_1 : grid 1 = 4113091536092500 := by decide
#print axioms window_1
theorem window_2 : grid 2 = 3915222739093200 := by decide
#print axioms window_2
theorem window_3 : grid 3 = 4113303449093500 := by decide
#print axioms window_3
theorem window_4 : grid 4 = 4311464754093600 := by decide
#print axioms window_4
theorem window_5 : grid 5 = 4509545454094400 := by decide
#print axioms window_5
theorem window_6 : grid 6 = 4509545454094500 := by decide
#print axioms window_6
theorem window_7 : grid 7 = 4509545454095400 := by decide
#print axioms window_7
theorem window_8 : grid 8 = 4608545454095400 := by decide
#print axioms window_8
theorem window_9 : grid 9 = 4608545454095400 := by decide
#print axioms window_9
theorem window_10 : grid 10 = 4608545454095400 := by decide
#print axioms window_10

#print axioms word_bound
#print axioms integer_bound
#print axioms upper_bound
#print axioms digit_step
#print axioms neg_ctrl_unscaled
end SU3PartitionGrid
