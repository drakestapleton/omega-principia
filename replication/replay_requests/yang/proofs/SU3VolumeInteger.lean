-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-!
# The two exact integer inequalities emitted by the volume collider

The Boolean checker uses unbounded naturals. It does not depend on the
arithmetic, limb lengths or search order of the Omega program.
-/
set_option autoImplicit false
namespace YangMills.VolumeTrace

structure RowTest where
  slope : Nat
  base : Nat
  denom : Nat
  half : Nat
  first : Nat
deriving DecidableEq, Repr

namespace RowTest

def a (r : RowTest) (m : Nat) := r.slope * m + r.base

def top (r : RowTest) (m : Nat) :=
  10^9 * (2:Nat)^(3*m-1) * (r.a m ^ 4 * r.denom ^ 2)^(2*r.half)

def bot (r : RowTest) (m : Nat) :=
  ((2:Nat)^47 * (r.a m + r.denom)^6)^(2*r.half)

def valid (r : RowTest) : Bool :=
  decide (0 < r.denom) && decide (0 < r.slope + r.base) && decide (0 < r.half) &&
  decide (16*r.half < r.first) &&
  decide (r.top (r.first-1) < 693147180 * r.bot (r.first-1)) &&
  decide (693147182 * r.bot r.first < r.top r.first)

theorem checked {r : RowTest} (h : r.valid = true) :
    0 < r.denom ∧ 0 < r.slope + r.base ∧ 0 < r.half ∧ 16*r.half < r.first ∧
    r.top (r.first-1) < 693147180 * r.bot (r.first-1) ∧
    693147182 * r.bot r.first < r.top r.first := by
  simpa only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem neg_ctrl_previous : (mk 0 6 1 4 142).valid = false := by decide +kernel
theorem neg_ctrl_next : (mk 0 6 1 4 144).valid = false := by decide +kernel
theorem neg_ctrl_denom : (mk 0 6 0 4 143).valid = false := by decide +kernel
theorem neg_ctrl_period : (mk 0 6 1 0 143).valid = false := by decide +kernel
theorem beta6_h4 : (mk 0 6 1 4 143).valid = true := by decide +kernel

#print axioms checked
#print axioms neg_ctrl_previous
#print axioms neg_ctrl_next
#print axioms neg_ctrl_denom
#print axioms neg_ctrl_period
#print axioms beta6_h4
end RowTest
end YangMills.VolumeTrace
