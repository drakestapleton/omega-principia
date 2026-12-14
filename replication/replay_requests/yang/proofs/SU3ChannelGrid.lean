-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-!
# Integer model of the 768-direction collider and chain error calculation
-/
set_option autoImplicit false
namespace YangMills.Channel
noncomputable section

/-- Upper triangle of a symmetric quadratic form, in the archive's probe order. -/
structure Form where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  deriving DecidableEq

structure Row where
  d0 : Form
  d1 : Form
  d2 : Form
  d3 : Form
  deriving DecidableEq

def Form.plus (x y : Form) : Form :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩

def Form.scale (n : Int) (x : Form) : Form :=
  ⟨n*x.a,n*x.b,n*x.c,n*x.d,n*x.e,n*x.f⟩

def Row.plus (x y : Row) : Row :=
  ⟨x.d0.plus y.d0,x.d1.plus y.d1,x.d2.plus y.d2,x.d3.plus y.d3⟩

def Row.scale (n : Int) (x : Row) : Row :=
  ⟨x.d0.scale n,x.d1.scale n,x.d2.scale n,x.d3.scale n⟩

def total (rows : List Row) : Row :=
  let z : Form := ⟨0,0,0,0,0,0⟩
  rows.foldl Row.plus ⟨z,z,z,z⟩

def exactRow (a r : Row) := (a.scale 1000000).plus r

def sq (n x y z : Int) := n*n*x-2*n*y+z

/-- The three probes, then Y-nX for 1 ≤ n ≤ 255 and XY = 12, 13, 23. -/
def form (x : Form) (i : Nat) : Int :=
  if i == 0 then x.a else if i == 1 then x.d else if i == 2 then x.f else
  let n : Int := ((i-3)%255+1 : Nat)
  if i < 258 then sq n x.a x.b x.d
  else if i < 513 then sq n x.a x.c x.f
  else sq n x.d x.e x.f

def last (x : Row) (i : Nat) := 25*form x.d3 i - 24*form x.d2 i

def gain (x : Row) (test : Bool) (i : Nat) :=
  if test then last x i else -(form x.d3 i)

def legal (x : Row) (i : Nat) : Bool :=
  let a := form x.d0 i
  let b := form x.d1 i
  let c := form x.d2 i
  let d := form x.d3 i
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    4825*b < 4044*a ∧ 337*c < 300*b ∧ 25*d < 24*c)

structure Pick where
  count : Nat
  id : Nat
  num : Int
  den : Int

/-- Independent exact comparison by cross multiplication. The Omega program
uses Euclidean division. The first maximizing index wins a tie. -/
def approved (x : Row) (test : Bool) (v : Pick) : Bool :=
  let ids := List.range 768
  let g := gain x test
  let d := form x.d0
  decide (v.id < 768 ∧ 0 < v.num ∧ g v.id = v.num ∧ d v.id = v.den) &&
    (ids.countP (fun i => decide (0 < g i)) == v.count) &&
    ids.all (fun i => decide (0 < d i ∧ g i*v.den ≤ v.num*d i ∧
      (i < v.id → g i*v.den < v.num*d i)))

/-- Squared integer check for the nearest thousandth of the signed chain
mean divided by its sample standard error. The supplied rows are chains. -/
def rounded (ys : List Int) (z : Int) : Bool :=
  let n : Int := ys.length
  let a := ys.sum
  let v := n*(ys.map (fun y => y*y)).sum - a*a
  let k := (z.natAbs : Int)
  let t := 4000000*(n-1)*a*a
  decide (1 < n ∧ 0 < v ∧ 0 < a*z ∧ (2*k-1)^2*v ≤ t ∧ t < (2*k+1)^2*v)

def report (rows : List Row) (check : Bool) (i : Nat) (z : Int) : Bool :=
  rounded (rows.map (fun r => if check then last r i else form r.d3 i)) z

theorem wrong_sign : rounded [1,2,3,4] (-3873) = false := by decide +kernel

theorem unit_score : rounded [1,2,3,4] 3873 = true := by decide +kernel

theorem reject_flat : rounded [7,7,7] 1 = false := by decide +kernel


#print axioms wrong_sign
#print axioms unit_score
#print axioms reject_flat
end
end YangMills.Channel
