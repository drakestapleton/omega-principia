-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ChannelGrid

/-!
# Integer certificates for simultaneous errors in the six entries
-/
set_option autoImplicit false
namespace YangMills.Joint
open Channel
noncomputable section

def zero : Form := ⟨0,0,0,0,0,0⟩

def sum : List Form → Form
  | [] => zero
  | y::ys => y.plus (sum ys)

def value (w y : Form) : Int :=
  w.a*y.a+w.b*y.b+w.c*y.c+w.d*y.d+w.e*y.e+w.f*y.f

def project (x y z : Int) : Form := ⟨x*x,2*x*y,2*x*z,y*y,2*y*z,z*z⟩

def atLag (k : Nat) (r : Row) : Form :=
  if k == 0 then r.d0 else if k == 1 then r.d1 else if k == 2 then r.d2 else r.d3

/-- A chain weight is linear in that chain's centered six entries. -/
structure Weights where
  den : Int
  t : Form

def centered (ys : List Form) (t y : Form) : Int :=
  (ys.length:Int)*value t y - value t (sum ys)

def squares (ys : List Form) (f : Form → Int) : Int :=
  (ys.map (fun y => f y * f y)).sum

def adjust (ys : List Form) (w : Weights) : Form :=
  sum (ys.map (fun y => y.scale (w.den + centered ys w.t y)))

/-- The same centered chain weights work for all six entries simultaneously.
The tested target is a form per configuration with common denominator d. -/
def accept (ys : List Form) (n d : Int) (target : Form) (w : Weights) : Bool :=
  let k : Int := ys.length
  let f := centered ys w.t
  decide (1 < k ∧ 0 < n ∧ 0 < d ∧ 0 < w.den ∧ (ys.map f).sum = 0 ∧
    (k-1)*100000^2*squares ys f ≤ k*(369913*w.den)^2 ∧
    (adjust ys w).scale d = target.scale (n*k*w.den))

/-- A proposed uniform radius of 3.69814 imposes this upper bound in
one direction. The direction need not itself be positive. -/
def cap (ys : List Form) (n : Int) (t : Form) (u : Int) : Bool :=
  let k : Int := ys.length
  let s := (ys.map (value t)).sum
  let h := k*n*u-s
  decide (1 < k ∧ 0 < n ∧ 0 ≤ h ∧
    369814^2*(k*squares ys (value t)-s^2) ≤ (k-1)*(100000*h)^2)

def strong (x : Form) : Bool :=
  decide (0 < x.a ∧ 0 < x.a*x.d-x.b^2 ∧
    0 < x.a*x.d*x.f + 2*x.b*x.c*x.e - x.a*x.e^2 - x.d*x.c^2 - x.f*x.b^2)

theorem singular : strong (project 1 2 3) = false := by decide +kernel

theorem correlated : strong ⟨2,1,0,2,1,2⟩ = true := by decide +kernel

theorem reject_sign : strong ⟨1,0,0,1,0,-1⟩ = false := by decide +kernel

theorem reject_biased :
    accept [project 1 2 3,project 1 3 2] 1 1 zero ⟨1,zero⟩ = false := by decide +kernel


#print axioms singular
#print axioms correlated
#print axioms reject_sign
#print axioms reject_biased
end
end YangMills.Joint
