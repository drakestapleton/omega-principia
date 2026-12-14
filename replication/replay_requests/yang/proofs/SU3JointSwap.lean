-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3JointTable

/-!
# Exchange of positive weights preserving all first nine raw moments
-/
set_option autoImplicit false
namespace YangMills.Joint
open Channel
noncomputable section

def denom : Int := 992768074877228263604733224356875
def fraction : Int := 500000000

/-- Signed interpolation of the first nine moments of the uniform law. -/
def cost (u : Pole) : Int :=
  if u.h = 1 then 25636965739015711415869325625524224 else
  if u.h = 4096 then -182186477743187024384482126329538560 else
  if u.h = 8192 then 530821842306698052811375786242331200 else
  if u.h = 12288 then -777882100828972750298832829195929600 else
  if u.h = 16384 then 521545713907342535826374687385908250 else
  if u.h = 24576 then -169286056471468045470902365630469664 else
  if u.h = 32768 then 69847544653411672192050878658045975 else
  if u.h = 40960 then -21467034509294103401044457304220000 else
  if u.h = 49152 then 3962371021331179573195833772705050 else
  0

def whole := sum (poles.map (fun u => u.x))
def swap (u : Pole) := (u.x.scale (fraction*denom)).plus (whole.scale (-cost u))
def balances (k : Nat) : Bool :=
  decide (((k:Int)+1) * (poles.map (fun u => cost u * u.h^k)).sum = denom*base^k)

theorem traded : poles.all (fun u => strong (swap u)) = true := by decide +kernel

theorem interpolates : (List.range 9).all balances = true := by decide +kernel

/-- The exact interpolation stops before the tenth moment. -/
theorem breaks : balances 9 = false := by decide +kernel

theorem reject_full :
    strong (((poles.headD ⟨0,zero⟩).x.scale (fraction*denom)).plus
      (whole.scale (-fraction*denom))) = false := by decide +kernel


#print axioms traded
#print axioms interpolates
#print axioms breaks
#print axioms reject_full
end
end YangMills.Joint
