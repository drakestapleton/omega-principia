/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
An integer certificate and the moment recursion of a renewal process.
All X moments have scale 511 W. Lifted moments have scale 511 W 8^j.
-/
import Std
namespace TransferWindows
set_option autoImplicit false

def S : Nat := 5059832400
def W : Nat := 148371450176

def atoms (j : Nat) (a b c d e f g : Nat) : Nat :=
  a + b*2^j + c*3^j + d*4^j + e*5^j + f*6^j + g*7^j

def left (j : Nat) : Nat :=
  atoms j 22435585888 S 65014443600 S 39097239120 S 6644684368

def right (j : Nat) : Nat :=
  atoms j S 43866624528 S 62948578640 S 16257085008 S

def den (j : Nat) : Nat := 2^(j+2)-1
def tailMass (j : Nat) : Nat := 511*3*S / den j

theorem valid_tail : ∀ j : Fin 8, den j.val * tailMass j.val = 511*3*S ∧
    0 < den j.val := by decide +kernel

theorem total : left 0 = W ∧ right 0 + S = W ∧ 0 < S ∧ 0 < W := by decide

def first (j : Nat) : Int := ↑(511*left j)
def second (j : Nat) : Int := ↑(511*right j + tailMass j)

theorem x_moments : ∀ j : Fin 7, first j.val = second j.val := by decide +kernel

theorem first_split : first 7 - second 7 = 3870125524500480 := by decide +kernel

def lift (m : Nat → Int) : Nat → Nat → Int
  | 0, k => m k
  | j+1, k => 8*lift m j k - lift m j (k+1)

theorem affine_moment (x : Int) (j k : Nat) :
    lift (fun r => x^r) j k = (8-x)^j * x^k := by
  induction j generalizing k with
  | zero => simp [lift]
  | succ j ih =>
    rw [lift,ih,ih,Int.pow_succ,Int.pow_succ]
    grind

theorem lift_agree {m l : Nat → Int} (n : Nat) (h : ∀ k ≤ n, m k = l k)
    (i k : Nat) (hk : k+i ≤ n) : lift m i k = lift l i k := by
  induction i generalizing k with
  | zero => exact h k (by omega)
  | succ i ih =>
    rw [lift,lift,ih k (by omega),ih (k+1) (by omega)]

theorem lift_split {m l : Nat → Int} (n : Nat) (h : ∀ k < n, m k = l k)
    (i k : Nat) (hk : k+i = n) :
    lift m i k - lift l i k = (-1:Int)^i * (m n - l n) := by
  induction i generalizing k with
  | zero =>
    have : k = n := by omega
    simp [lift,this]
  | succ i ih =>
    have low := lift_agree (n-1) (m := m) (l := l)
      (fun k hk => h k (by omega)) i k (by omega)
    have next := ih (k+1) (by omega)
    rw [lift,lift,low,Int.pow_succ]
    grind

def scaled (m : Nat → Int) (j : Nat) : Int := lift m j 0

theorem agreement (k : Nat) (h : k ≤ 6) : scaled first k = scaled second k :=
  lift_agree 6 (fun j hj => x_moments ⟨j, by omega⟩) k 0 (by omega)

theorem gap_witness : scaled second 7 - scaled first 7 = 3870125524500480 := by
  have g := lift_split (m := first) (l := second) 7
    (fun j hj => x_moments ⟨j,hj⟩) 7 0 rfl
  rw [first_split] at g
  have : (-1:Int)^7 * 3870125524500480 = -3870125524500480 := by decide
  rw [this] at g
  unfold scaled
  omega

section Windows
variable {A R : Type} [Mul R] [Add R] [Sub R] [Div R]
variable (avg : (A → R) → R) (phi : Nat → A → R)

def advance (m : Nat → R) (v : Nat → A → R) (n k : Nat) (z : A) : R :=
  let c := avg (fun w => v 0 w - v 1 w) / (m 0 - m 1)
  phi (n+1) z * (v (k+1) z + (m k - m (k+1))*c)

def scan (m : Nat → R) : Nat → Nat → A → R
  | 0 => fun k z => m k * phi 0 z
  | n+1 => advance avg phi m (scan m n) n

theorem triangular {m l : Nat → R} {K : Nat} (h : ∀ k ≤ K, m k = l k)
    (n k : Nat) (hk : k+n ≤ K) :
    scan avg phi m n k = scan avg phi l n k := by
  induction n generalizing k with
  | zero => simp only [scan,h k (by omega)]
  | succ n ih =>
    funext z
    simp only [scan,advance,ih 0 (by omega),ih 1 (by omega),ih (k+1) (by omega),
      h 0 (by omega),h 1 (by omega),h k (by omega),h (k+1) (by omega)]

def word (m : Nat → R) (n : Nat) : R := avg (scan avg phi m n 0)

theorem same_word {m l : Nat → R} {K : Nat} (h : ∀ k ≤ K, m k = l k)
    (n : Nat) (hn : n ≤ K) : word avg phi m n = word avg phi l n := by
  unfold word
  rw [triangular avg phi h n 0 (by omega)]

end Windows

theorem seven_readings {A R : Type} [Mul R] [Add R] [Sub R] [Div R]
    (avg : (A → R) → R) (phi : Nat → A → R) (rescale : Nat → Int → R)
    (n : Nat) (h : n ≤ 6) :
    word avg phi (fun k => rescale k (scaled first k)) n =
    word avg phi (fun k => rescale k (scaled second k)) n :=
  same_word avg phi (K := 6) (fun k hk => congrArg (rescale k) (agreement k hk)) n h

theorem same_response {A R : Type} [Mul R] [Div R] [Sub R] (a b : (A → R) → R)
    (h : ∀ f, a f = b f) (w f : A → R) :
    a (fun x => w x * f x) / a w - a f = b (fun x => w x * f x) / b w - b f := by
  rw [h,h,h]

theorem indistinguishable {D : Type} (a b : D) (h : a = b) (test : D → Bool) :
    ¬ (test a = true ∧ test b = false) := by
  rw [h]
  simp

theorem neg_ctrl_eighth : scaled second 7 ≠ scaled first 7 := by
  have := gap_witness
  omega

theorem neg_ctrl_drop_tail : right 0 ≠ W := by decide

theorem neg_ctrl_equal_atoms : right 1 ≠ left 1 := by decide

theorem neg_ctrl_extend : ¬ ∀ k ≤ 7, scaled first k = scaled second k :=
  fun h => neg_ctrl_eighth (h 7 (by decide)).symm

#print axioms valid_tail
#print axioms total
#print axioms x_moments
#print axioms first_split
#print axioms affine_moment
#print axioms lift_agree
#print axioms lift_split
#print axioms agreement
#print axioms gap_witness
#print axioms triangular
#print axioms same_word
#print axioms seven_readings
#print axioms same_response
#print axioms indistinguishable
#print axioms neg_ctrl_eighth
#print axioms neg_ctrl_drop_tail
#print axioms neg_ctrl_equal_atoms
#print axioms neg_ctrl_extend
end TransferWindows
