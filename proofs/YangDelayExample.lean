-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std
set_option autoImplicit false

/-- For q=4/5, k=0, h=16 the reflected slope is at most 81/100. -/
theorem ds_rate : 100 * (4 * 5^29 + 4^29 * 5) ≤ 81 * (5^30 + 4^30) := by decide
/-- At a=189/200 the old weight 1-t=19/100 is too small at delay seven. -/
theorem ds_neg : ¬ 27 * 100 * 200^6 ≤ 19 * 189^7 := by decide
/-- The delayed price is strictly more than 16.5 times smaller in this example.
(19/100)*(4/27) > (33/2)*(200^6/(7*189^6))*(7^7*4/9^9). -/
theorem ds_gain : 19*4*2*7*189^6*9^9 > 33*200^6*7^7*4*100*27 := by decide

#print axioms ds_rate
#print axioms ds_neg
#print axioms ds_gain
