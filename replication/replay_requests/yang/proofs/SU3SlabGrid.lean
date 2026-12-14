-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/- Exact integer cross-checks for su3_six_collider.om.
   All scales except the interval ID and the three parameter indices
   are millionths. The names a, p, o, d, e match Six.Inputs. -/
set_option autoImplicit false
namespace SU3SlabGrid

def X : Int := 1000000

structure Row where
  id : Nat
  rho : Int
  a : Int
  p : Int
  o : Int
  d : Int
  e : Int
  G : Int
  g : Int
  residual : Int
  overlap : Int
  shift : Int
  alt : Int
  slab : Int
  ring : Int
  deriving Repr, DecidableEq

namespace Row
variable (q : Row)
def M := 4*X-q.g
def F := 2*q.M-X-3*q.rho
def D := X+3*q.p
def U := X+q.d+2*q.o
def V := X+q.e

abbrev Gram (z : Int) := q.U ≤ z ∧ q.V ≤ z ∧ 8*q.o^2 ≤ (z-q.U)*(z-q.V)
abbrev High (z : Int) := X+3*q.rho ≤ z ∧ 2*(X-q.rho)*q.G ≤ z*(z-X-3*q.rho)
abbrev Roots := 0 < q.G ∧ q.Gram q.G ∧ ¬q.Gram (q.G-1) ∧ q.High q.M ∧ ¬q.High (q.M-1)

abbrev Rest (s : Int) :=
  2*X*q.p*(X+q.p)*q.M ≤ s*(q.g-s)*(X+2*q.p)^2 ∧
    q.M*(q.a^2*(X+2*q.p)-3*q.p^2*X) ≤ (q.g-s)*(X^2-q.a^2-s*q.D)*(X+2*q.p)

-- c is in hundredths, delta = n/m. The pair shift is always 1/20.
def alpha (c : Int) := (7000-200*c)*X+30000*q.rho
def cost (c : Int) :=
  ((200*c+25)*X-925*q.rho)*X^2+33075*(X-q.rho)*(q.p^2+q.o^2)
def coeff (c : Int) := 1000*q.rho-(25+200*c-c^2)*X
def slope (s c n m : Int) :=
  (m-n)^2*q.coeff c*X+10000*(q.g-s)*(m^2*s+n^2*q.F)

abbrev Accept (s c n m : Int) :=
  0 < s ∧ s < q.g ∧ 0 ≤ 10000*(q.g-s)*m^2+(m-n)^2*q.alpha c ∧
    0 ≤ q.slope s c n m ∧
    q.slope s c n m*q.D + (m-n)^2*q.cost c +
      (10000*(q.g-s)*m^2+(m-n)^2*q.alpha c)*q.a^2 ≤ 10000*(q.g-s)*m^2*X^2

abbrev Cut (s c n m : Int) := q.Accept s c n m ∧ ¬q.Accept (s+1) c n m
def best := if q.alt ≤ q.shift then q.shift else q.alt
abbrev OpenStep (r : Int) := q.rho*(X^2+r^2) ≤ (4*q.best-3*X)*r*X
abbrev RingStep (r : Int) := (X+q.rho)*(X-r)^2 ≤ 2*(6*q.best-5*X)*r*X
abbrev OpenRate :=
  (q.slab = 0 ∧ 4*q.best-3*X ≤ 2*q.rho) ∨
    (0 < q.slab ∧ q.slab < X ∧ 0 < 4*q.best-3*X ∧ q.OpenStep q.slab ∧ ¬q.OpenStep (q.slab-1))
abbrev RingRate :=
  (q.ring = 0 ∧ 6*q.best ≤ 5*X) ∨
    (0 < q.ring ∧ q.ring < X ∧ q.RingStep q.ring ∧ ¬q.RingStep (q.ring-1))

abbrev Correct :=
  0 < q.rho ∧ 0 < q.p ∧ q.residual < q.g ∧ q.g < 4*X ∧
  q.Roots ∧ q.Rest q.residual ∧ ¬q.Rest (q.residual+1) ∧
  q.Cut q.overlap 8 0 1 ∧ q.Cut q.shift 8 1 60 ∧ q.Cut q.alt 9 1 50 ∧
  q.OpenRate ∧ q.RingRate

set_option synthInstance.maxSize 1024 in
def checked : Bool := decide q.Correct
end Row

theorem reconstruct (x : Nat) :
    x = x%100000 + 100000*((x/100000)%100000)+10000000000*(x/10000000000) := by
  omega

theorem carry (z low : Nat) :
    (z + low) % 10000000000 + 10000000000*((z + low)/10000000000) = z + low :=
  Nat.mod_add_div _ _

def bottom (a : Nat) := a % 100000
def middle (a : Nat) := (a/100000)%100000
def lowPart (a b l : Nat) :=
  (middle a * bottom b + bottom a * middle b)*100000 + bottom a * bottom b + l
def highPart (a b : Nat) :=
  a/10000000000*b + a%10000000000*(b/10000000000) + middle a*middle b

theorem limb_bounds (a b l : Nat) (hl : l < 10000000000) :
    middle a*middle b < 10000000000 ∧ lowPart a b l < 2000020000000000 := by
  have hm (x : Nat) : middle x ≤ 99999 := by unfold middle; omega
  have hb (x : Nat) : bottom x ≤ 99999 := by unfold bottom; omega
  have h1 := Nat.mul_le_mul (hm a) (hm b)
  have h2 := Nat.mul_le_mul (hm a) (hb b)
  have h3 := Nat.mul_le_mul (hb a) (hm b)
  have h4 := Nat.mul_le_mul (hb a) (hb b)
  unfold lowPart
  omega

theorem addterm_bounds (a b hi l : Nat) (hb : b ≤ 5000000000000000)
    (hg : a/10000000000 ≤ 1500000000000000000/(b+1))
    (hh : hi ≤ 3*1506000000000000000) (hl : l < 10000000000) :
    highPart a b + lowPart a b l / 10000000000 < 1506000000000000000 ∧
      hi + (highPart a b + lowPart a b l / 10000000000) < 2^64 := by
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mp hg
  rw [Nat.mul_succ] at h
  have h1 := Nat.mul_le_mul (by omega : a%10000000000 ≤ 9999999999)
    (by omega : b/10000000000 ≤ 500000)
  obtain ⟨h2,h3⟩ := limb_bounds a b l hl
  unfold highPart
  omega

def stress : Row :=
  ⟨41,245359,149318,25370,81333,170088,206009,1507996,1391420,821532,833890,835218,835472,0,866381⟩

theorem neg_ctrl_overlap : stress.checked = true ∧
    ({stress with shift := 869073} : Row).checked = false ∧ ¬stress.Accept 869073 8 1 60 ∧
    ({stress with o := 0, G := 1206009, g := 1527686} : Row).Accept 869073 8 1 60 := by
  decide +kernel

#print axioms reconstruct
#print axioms carry
#print axioms limb_bounds
#print axioms addterm_bounds
#print axioms neg_ctrl_overlap

end SU3SlabGrid
