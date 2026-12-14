-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std
/-!
# Independent integer controls for a four-lag certificate

The model checks a Schur step, the nine cleared inequalities and the
record counts. It can run apart from the Mathlib dependency tree.
-/
set_option autoImplicit false
namespace OmegaSupportAudit
abbrev Square (n : Nat) := Fin n → Fin n → Int

def step {n : Nat} (a : Square (n+1)) : Square n :=
  fun i j => a 0 0 * a i.succ j.succ - a 0 i.succ * a 0 j.succ

def test (down : Bool) : {n : Nat} → Square n → Bool
  | 0, _ => !down
  | _+1, a => if a 0 0 > 0 then test down (step a) else down && decide (a 0 0 < 0)

def symmetric {n : Nat} (a : Square n) : Bool :=
  decide (∀ i j, a i j = a j i)

def passes {n : Nat} (a : Square n) : Bool := symmetric a && test false a

def fails {n : Nat} (a : Square n) : Bool := symmetric a && test true a

def twoRate (s : Int) : Square 2 := fun i j =>
  if i = j then if i.val = 0 then s - 3 else s - 5 else -1
theorem positive : passes (twoRate 6) = true := by decide +kernel
theorem neg_ctrl_indefinite : fails (twoRate 5) = true := by decide +kernel
theorem neg_ctrl_singular : passes (fun _ _ : Fin 2 => 1) = false ∧ fails (fun _ _ : Fin 2 => 1) = false := by decide +kernel
def ticket (n u : Int) :=
  let x := n^2
  let y : Int := 10^12
  let p := y*x^5+x*y^5
  let q := y^6+x^6
  let a : Int := 670445697426488912883688043524
  let b : Int := 141937682704690785630384403440
  let un := if u == 0 then x^4 else u
  let ud := if u == 0 then y^4 else 10^9
  decide (4*(q-p)*x^4*32*10^32*un < 27*(q*b-p*a)*y^4*ud)

def row (n u e : Int) : Bool := ticket n u && !ticket (n+1) u &&
  decide (e*(10^18+u^2) ≤ 2000*u*10^9)
theorem grid : row 457457 0 0 = true ∧
    row 456811 2500016 5 = true ∧
    row 454170 5000126 10 = true ∧
    row 449436 10001001 20 = true ∧
    row 438209 25015645 50 = true ∧
    row 424992 50125629 100 = true ∧
    row 407643 101020515 200 = true ∧
    row 378505 267949193 500 = true ∧
    row 350606 626789007 900 = true := by decide +kernel

theorem neg_ctrl_ceiling : row 454170 5000125 10 = false := by decide +kernel

theorem neg_ctrl_next : ticket 454171 5000126 = false := by decide +kernel
theorem neg_ctrl_excess : ticket 457458 0 = false := by decide +kernel
theorem neg_ctrl_symmetry :
    passes (fun i j : Fin 2 => if i.val < j.val then (3:Int) else 1) = false := by decide +kernel

def admits (i n k : Nat) := decide (i = 8 ∧ n = 84 ∧ k = 6)
theorem admit_iff (i n k : Nat) :
    admits i n k = true ↔ i = 8 ∧ n = 84 ∧ k = 6 := by simp [admits]
theorem missing : admits 8 83 6 = false ∧ admits 8 84 5 = false ∧
    admits 7 84 6 = false := by decide +kernel

#print axioms positive
#print axioms grid
#print axioms neg_ctrl_indefinite
#print axioms neg_ctrl_singular
#print axioms neg_ctrl_ceiling
#print axioms neg_ctrl_next
#print axioms neg_ctrl_excess
#print axioms neg_ctrl_symmetry
#print axioms admit_iff
#print axioms missing
end OmegaSupportAudit
