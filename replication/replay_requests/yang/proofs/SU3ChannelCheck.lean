-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ChannelMatched
import SU3ChannelPath
import SU3ChannelTest

/-!
# Independent synthetic calculation and mixed-probe counterexamples
-/
set_option autoImplicit false
namespace YangMills.Channel
noncomputable section

def demo (u t : Nat) (fine : Bool) : Int :=
  let a := (t % 16 : Nat)
  if u == 0 then (if fine then 1001 else 1) * (a:Int)
  else if u == 1 then (if fine then 1999 else 2) * (a:Int) + (if fine then 7000 else 7)
  else (if fine then 1001 else 1) * ((a%3:Int) - 1)

def cyclic (u v k : Nat) (fine : Bool) :=
  ((List.range 16).map fun t => demo u t fine * demo v (t+2*k) fine +
    demo v t fine * demo u (t+2*k) fine).sum

def diff (u v k : Nat) (fine : Bool) :=
  cyclic u v k fine - 2*cyclic u v (k+1) fine + cyclic u v (k+2) fine

def demoVals (fine : Bool) :=
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)].flatMap (fun p =>
    (List.range 4).map fun k => diff p.1 p.2 k fine)

def toy : List Int := [128,128,128,128,256,256,256,256,32,-16,-16,32,512,512,512,512,64,-32,-32,64,44,2,-34,44]

def extra : List Int := [256128,256128,256128,256128,127872,127872,127872,127872,64032,-32016,-32016,64032,-511872,-511872,-511872,-511872,31968,-15984,-15984,31968,88044,4002,-68034,88044]

set_option maxHeartbeats 1000000 in
theorem checkDemo : demoVals false = toy ∧
    demoVals true = List.zipWith (fun a b => 1000000*a+b) toy extra := by decide +kernel

theorem reject_missing : 1000000*(toy.headD 0) ≠ diff 0 0 0 true := by decide +kernel

/-- The neighboring direction cannot stand in for the Path 1 winner. -/
theorem reject_neighbor :
    approved Path.exactTable false ⟨66,17,667874106046138036,59191406276099842446⟩ = false :=
  by decide +kernel

theorem no_positivity :
    form Matched.exactTable.d3 17 < 0 ∧ form Path.exactTable.d3 16 < 0 ∧
    form Test.exactTable.d3 379 < 0 := by decide +kernel

theorem path_reversal :
    form Path.exactTable.d3 16 < 0 ∧ 0 < form Test.exactTable.d3 16 := by decide +kernel


#print axioms checkDemo
#print axioms reject_missing
#print axioms reject_neighbor
#print axioms no_positivity
#print axioms path_reversal
end
end YangMills.Channel
