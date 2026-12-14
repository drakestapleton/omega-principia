-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-!
# Small arithmetic controls for six Wilson papers

These are counterexamples to proposed shortcuts, using cleared denominators.
The paper-specific Lean indices import the full operator and field arguments.
-/
set_option autoImplicit false
set_option format.width 2048
namespace YangSeries

/-- The degree four Taylor polynomial of the exponential, multiplied by 24 d^4. -/
def exp4 (n d : Nat) :=
  24*d^4 + 24*n*d^3 + 12*n^2*d^2 + 4*n^3*d + n^4

/-- Raising the lattice mass to 0.12508 fails even with a lower Taylor bound. -/
theorem neg_ctrl_11 : ¬ 882433 * exp4 12508 100000 ≤ 1000000 * (24 * 100000^4) := by decide

/-- The periodic prefactor 2r/(1+r²) exceeds r at r = 1/2. -/
theorem neg_ctrl_12 : ¬ (2 * 1 * 2) * 2 ≤ (2^2 + 1^2 : Nat) := by decide

/-- At a common threshold a second mode counts. One term cannot bound a trace sum. -/
theorem neg_ctrl_13 : ¬ ∀ n : Nat, 2*1^n ≤ 1^n := by
  intro h
  exact (by decide : ¬ (2*1^1 ≤ (1:Nat)^1)) (h 1)

/-- A Rayleigh quotient 1/4 on the first coordinate need not upper bound a second mode 3/4. -/
theorem neg_ctrl_21 : ¬ ∀ a b : Nat, a ≤ 1 → b ≤ 3 → max a b ≤ 1 := by
  intro h
  exact (by decide : ¬ max 1 3 ≤ 1) (h 1 3 (by decide) (by decide))

/-- At zero coupling the constant four-link kernel cannot separate two target values. -/
theorem neg_ctrl_22 : ¬ ∃ z : Int, -1 ≤ z ∧ z ≤ 1 ∧ 3 ≤ z ∧ z ≤ 5 := by omega

/-- The first two terms of a scalar moment sequence do not locate its upper endpoint.
Compare a unit atom at 1/2 with an equal mixture at 1/4 and 3/4. -/
theorem neg_ctrl_23 : (1+3 = 2*2) ∧ (1^2+3^2 ≠ 2*2^2) := by decide

def form (a b : Int) := a^2 + 2*a*b + b^2

/-- Positive diagonal variances alone allow perfect cancellation. -/
theorem neg_ctrl_31 : form 1 0 > 0 ∧ form 0 1 > 0 ∧ form 1 (-1) = 0 := by decide

/-- A linear control by the sum of squares is stronger than one by the squared mean. -/
theorem neg_ctrl_32 : ¬ ∀ a b : Int, a^2+b^2 ≤ (a+b)^2 := by
  intro h
  exact (by decide : ¬ (1:Int)^2+(-1)^2 ≤ (1+(-1))^2) (h 1 (-1))

/-- A single link difference retains an unwanted term. A mixed difference cancels it. -/
theorem neg_ctrl_33 (u v : Int) : (u+v)-u-v+0 = 0 ∧ (v ≠ 0 → (u+v)-u ≠ 0) := by omega

def diff (a b c : Int) := a-2*b+c

/-- Constant offsets of arbitrary size are invisible to all second differences. -/
theorem neg_ctrl_41 (a b c d : Int) : diff (a+d) (b+d) (c+d) = diff a b c := by
  unfold diff
  omega

/-- A good first ratio does not bound later ones. Equal weights at 1/4 and 3/4. -/
theorem neg_ctrl_42 : 2*(1+3) ≤ 2*4 ∧ 2*(1^2+3^2) > (1+3)*4 := by decide

/-- Identical zero measurements are compatible with every upper multiplier. -/
theorem neg_ctrl_43 : ¬ ∀ a b : Nat, a * 0 ≤ b * 0 → a ≤ b := by
  intro h
  exact (by decide : ¬ 2 ≤ 1) (h 2 1 (by decide))

/-- Reflection matters at q=1/2 and h=4. The first folded ratio exceeds 1/2. -/
theorem neg_ctrl_51 : ¬ 2*(2^5+2) ≤ (2^6+1 : Nat) := by decide

/-- At t=1/2 the value of t²(1-t)² is 1/16. -/
theorem neg_ctrl_52 : ¬ (1000000 : Nat) ≤ 62499*16 := by decide

/-- A nonnegative sequence symmetric about lag 3 can still increase from 0 to 1. -/
theorem neg_ctrl_53 : ∃ f : Nat → Nat, (∀ i ≤ 6, f i = f (6-i)) ∧ f 0 < f 1 := by
  refine ⟨fun i => min i (6-i), ?_, by decide⟩
  intro i hi
  change min i (6-i) = min (6-i) (6-(6-i))
  rw [Nat.sub_sub_self hi, Nat.min_comm]

/-- Two positive diagonal entries do not imply a positive mixed matrix. -/
theorem neg_ctrl_61 : ¬ ∀ d e c : Int, 0 < d → 0 < e → c^2 ≤ d*e := by
  intro h
  exact (by decide : ¬ (2:Int)^2 ≤ 1*1) (h 1 1 2 (by decide) (by decide))

/-- Pairing identical chain entries cancels their spread. Independent error addition does not. -/
theorem neg_ctrl_62 : ((1-1)-(3-3) : Int)^2 = 0 ∧
    ((1-3 : Int)^2+(1-3 : Int)^2) > 0 := by decide

/-- For four even lags at factor 3/4 the reflected third/second ratio is 24/25. -/
theorem neg_ctrl_63 : 25*(2*3*4) = 24*(3^2+4^2) ∧ 4*(2*3*4) > 3*(3^2+4^2) := by decide

/-- The publication witness checks a single record number and its own axiom count. -/
def admitted (i checked expected breaks : Nat) :=
  decide (1 ≤ i ∧ i ≤ 6 ∧ checked = expected ∧ 0 < expected ∧ breaks = 18)

theorem admit_iff (i checked expected breaks : Nat) :
    admitted i checked expected breaks = true ↔
      1 ≤ i ∧ i ≤ 6 ∧ checked = expected ∧ 0 < expected ∧ breaks = 18 := by
  simp [admitted]

theorem neg_ctrl_missing : admitted 1 9 10 18 = false ∧
    admitted 1 10 10 17 = false ∧ admitted 7 10 10 18 = false := by decide

#print axioms neg_ctrl_11
#print axioms neg_ctrl_12
#print axioms neg_ctrl_13
#print axioms neg_ctrl_21
#print axioms neg_ctrl_22
#print axioms neg_ctrl_23
#print axioms neg_ctrl_31
#print axioms neg_ctrl_32
#print axioms neg_ctrl_33
#print axioms neg_ctrl_41
#print axioms neg_ctrl_42
#print axioms neg_ctrl_43
#print axioms neg_ctrl_51
#print axioms neg_ctrl_52
#print axioms neg_ctrl_53
#print axioms neg_ctrl_61
#print axioms neg_ctrl_62
#print axioms neg_ctrl_63
#print axioms admit_iff
#print axioms neg_ctrl_missing
end YangSeries
