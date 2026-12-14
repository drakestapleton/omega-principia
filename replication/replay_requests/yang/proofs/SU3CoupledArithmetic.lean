-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3SlabGrid

/-! The joint mode of su3_six_collider.om. Charges on the right of each
inequality have the same denominator as those on its left. -/
set_option autoImplicit false
namespace SU3SlabGrid

structure Witness where
  q : Int
  l : Int
  t : Int
  n : Int
  s : Int
  slab : Int
  ring : Int
  deriving Repr, DecidableEq

namespace Witness
variable (w : Witness) (r : Row)

def J := X + 3*r.rho
def F := 20000*w.q-J r
def C := 100*w.F r-(10000*w.q-J r)*w.l-3000000*w.t
def D := 10000*w.F r+J r*w.l^2-6000000*w.t*w.l-2*w.C r*w.l
def W := 2*r.rho*w.t*w.l-X*w.t^2-2*w.C r*w.l
def slope (s : Int) := (w.C r)^2+X*w.W r+10000*w.F r*s
def fixed :=
  3*(X-r.rho)*(100+w.n)*(w.l+w.t)^2*(r.p^2+r.o^2)+3*r.rho*w.t^2*10^14
def low (s : Int) :=
  100*w.D r*r.a^2 + w.fixed r - w.W r*10^14 + 100*w.slope r s*r.D
def cap (s : Int) :=
  w.n*(w.F r*(4*X-s)-10^8*w.q^2)-2*(w.n+100)*(X-r.rho)*r.G

abbrev Accept (s : Int) :=
  0 < w.n ∧ 0 < w.F r ∧ 0 ≤ w.D r ∧ 0 ≤ w.slope r s ∧
    w.low r s ≤ w.F r*10^18 ∧ 0 ≤ w.cap r s

def rates : Row := { r with shift := w.s, alt := w.s, slab := w.slab, ring := w.ring }
abbrev Correct :=
  0 < r.rho ∧ 0 < w.s ∧ r.Roots ∧ w.Accept r w.s ∧ ¬w.Accept r (w.s+1) ∧
    (w.rates r).OpenRate ∧ (w.rates r).RingRate
def checked := decide (w.Correct r)

theorem best : (w.rates r).best = w.s := by simp [rates,Row.best]
end Witness

def probe : Row :=
  ⟨43,248235,150609,25707,82335,171891,209420,
    1514390,1384681,818199,830633,832015,832318,0,0⟩
def lastTest : Witness := ⟨400,224,31,155,843327,0,734378⟩

theorem exact_last : lastTest.checked probe = true := by decide +kernel
theorem neg_ctrl_joint :
    ({lastTest with s := 843328} : Witness).checked probe = false ∧
    ({lastTest with ring := 734377} : Witness).checked probe = false ∧
    ({lastTest with n := 154} : Witness).checked probe = false ∧
    ¬lastTest.Accept probe 881729 := by decide +kernel

#print axioms Witness.best
#print axioms exact_last
#print axioms neg_ctrl_joint
end SU3SlabGrid
