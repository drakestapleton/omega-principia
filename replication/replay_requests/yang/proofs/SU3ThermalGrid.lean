-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ChannelDataMatched
import SU3ChannelDataPath
import SU3ChannelDataTest

/-!
# Integer model of the paired P5 contrast
-/
set_option autoImplicit false
namespace YangMills.Thermal.Archive
open Channel
noncomputable section

abbrev Entry := Int × Int

/-- Entries are the P5 diagonal for k=0 and k=1, with all ten places
restored before forming the paired contrast. -/
def sample (ys : List Row) : List Entry := ys.map fun y => (y.d0.f,y.d1.f)

def scale (n : Int) := 32*n*10^32
def bill (ys : List Entry) (n : Int) := (ys.length : Int)*32*n*10^26
def term (x : Int) (p : Entry) := 10^12*p.2-x*p.1
def total (ys : List Entry) (x : Int) := (ys.map (term x)).sum
def dispersion (ys : List Entry) (x : Int) :=
  (ys.length : Int)*(ys.map (fun p => (term x p)^2)).sum-(total ys x)^2
def balance (ys : List Entry) (n x : Int) := total ys x - bill ys n
def score (ys : List Entry) (n x : Int) :=
  ((ys.length : Int)-1)*(balance ys n x)^2-16*dispersion ys x

def passes (ys : List Entry) (n m : Int) : Bool :=
  decide (0 < balance ys n (m^2) ∧ 0 < score ys n (m^2))

def lead (ys : List Entry) :=
  let s := (ys.map Prod.fst).sum
  let k : Int := ys.length
  (k-1)*s^2 - 16*(k*(ys.map (fun p => p.1^2)).sum-s^2)

/-- One crossing of the squared test, strictly before the balance changes
sign. The endpoint e is expressed in squared millionths. -/
def check (ys : List Entry) (n m e : Int) : Bool :=
  decide (0 < n ∧ 1 < (ys.length:Int) ∧ 0 ≤ m ∧ (m+1)^2 < e ∧
    0 < (ys.map Prod.fst).sum ∧ 0 < lead ys ∧
    0 < balance ys n (m^2) ∧ 0 < score ys n (m^2) ∧
    score ys n ((m+1)^2) < 0 ∧ balance ys n e ≤ 0 ∧ score ys n e < 0)

def checkBoth (ys : List Entry) (n m e : Int) :=
  check ys n m e && passes ys n m && !(passes ys n (m+1))

set_option maxHeartbeats 2500000 in
theorem matched_check :
    checkBoth (sample Matched.precise) 120 373416 219141955509 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem path_check :
    checkBoth (sample Path.precise) 1000 427006 206899450220 = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem test_check :
    checkBoth (sample Test.precise) 1000 435041 218833013066 = true := by decide +kernel

#print axioms matched_check
#print axioms path_check
#print axioms test_check
end
end YangMills.Thermal.Archive
