-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/- Exact numerator model for src/su3_moving_window_collider.om.
   The executable uses unsigned words. All subtractions below in Nat have
   an explicit order hypothesis or involve the fast weight 65536-w. -/

namespace SU3WindowGrid

def moment (a b w k : Nat) := (65536-w) * a^k + w * b^k

theorem moment_bound {a b w k : Nat} (ha : a ≤ 8) (hb : b ≤ 8)
    (hw : w ≤ 65536) (hk : k ≤ 14) : moment a b w k ≤ 2^58 := by
  have bound (x : Nat) (hx : x ≤ 8) : x^k ≤ 8^14 :=
    Nat.le_trans (Nat.pow_le_pow_left hx k) (Nat.pow_le_pow_right (by decide) hk)
  unfold moment
  calc
    _ ≤ (65536-w)*8^14 + w*8^14 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (bound _ ha)) (Nat.mul_le_mul_left _ (bound _ hb))
    _ = 2^58 := by rw [← Nat.add_mul, Nat.sub_add_cancel hw]

theorem scaled_bound {s d t : Nat} (hs : s ≤ 2^58) (hd : d ≤ 8) (ht : t ≤ 8^14) :
    d*s + t < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hd hs) ht) (by decide)

/-- The failing absolute-tolerance input emitted by the collider. -/
theorem neg_ctrl_absolute :
    moment 0 2 1 3 ≤ 1 * moment 0 2 1 2 + 8^2 ∧
    ¬ (moment 0 2 1 3 ≤ 1 * moment 0 2 1 2 + 1^2) ∧
    ¬ (moment 0 2 1 2 ≤ 1 * moment 0 2 1 1 + 1^1) := by decide

/-- A small slow component passes even a zero-error ratio test by time 13.
    The elementary two-mode example fails at a later time. -/
theorem neg_ctrl_hidden :
    moment 5 7 1 14 ≤ 6 * moment 5 7 1 13 ∧
    6 * moment 5 7 1 40 < moment 5 7 1 41 := by decide

/-- A nonnegative sequence can still violate the Hankel condition.
    For S = (1, 3, 1), d = 2 the late pair passes but the early one fails. -/
theorem neg_ctrl_no_hankel :
    1 ≤ 2 * 3 ∧ ¬ (3 ≤ 2 * 1) ∧ ¬ (2 * 2 * 3 ≤ 1 + 2^2 * 1) := by decide

/-- Integer comparison used by su3_temporal_collider.om, for q/10^4
and r/10^6. The three rows give both signed margins as naturals. -/
def cost (q r : Nat) := q * (10^12 + 9000000 * r + r*r)
def budget (r : Nat) := 110000000000 * r

def bracket (q r slack deficit : Nat) : Prop :=
  cost q r + slack = budget r ∧
  cost q (r-1) = budget (r-1) + deficit ∧ 0 < deficit

theorem temporal_rows :
    bracket 9593 511444 10731450352 3118994657 ∧
    bracket 9861 676198 3225153356 4689879549 ∧
    bracket 9966 824137 835332146 3043979136 := by unfold bracket; decide

theorem temporal_no_wrap {q r : Nat} (hq : q ≤ 10000) (hr : r ≤ 1000000) :
    cost q r < 2^64 ∧ budget r < 2^64 := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul hq
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 9000000 hr) (10^12))
      (Nat.mul_le_mul hr hr))) (by decide), ?_⟩
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 110000000000 hr) (by decide)

theorem neg_ctrl_drop_backward :
    9593 * (10^12 + 9000000 * 405401) ≤ budget 405401 ∧ budget 405401 < cost 9593 405401 := by
  decide

/-- Bounds on the signed accumulators in su3_window_archive.om. Each site
contributes at most twice the bound for K * sum xy. The accumulator guard
is evaluated after adding this contribution. -/
theorem archive_no_wrap :
    26 * 2500000 < 2^63 ∧ 26 * 2500000^2 < 2^63 ∧
    9000000000000000000 + 2 * 26^2 * 2500000^2 < 2^63 ∧
    2*416000 + 999*416 + 15*26 + 25 < 1248000 ∧
    26*15 + 2*5 + 4 < 405 := by decide

#print axioms temporal_rows
#print axioms temporal_no_wrap
#print axioms neg_ctrl_drop_backward
#print axioms archive_no_wrap
#print axioms moment_bound
#print axioms scaled_bound
#print axioms neg_ctrl_absolute
#print axioms neg_ctrl_hidden
#print axioms neg_ctrl_no_hankel
end SU3WindowGrid
