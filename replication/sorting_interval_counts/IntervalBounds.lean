/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace IntervalBounds


theorem empty_step (a : Int) (b : Int) (p : Int) (q : Int) (hole : (b <= a)) (ordered : (p <= q)) : ((p - a) <= (q - b)) := by let _ := hole; let _ := ordered; omega
theorem equal_interval (a : Int) (b : Int) (p : Int) (q : Int) (answer : ((b - a) <= (q - p))) : ((p - a) <= (q - b)) := by let _ := answer; omega
theorem path_sum (a : Int) (b : Int) (c : Int) (first : (a <= b)) (second : (b <= c)) : (a <= c) := by let _ := first; let _ := second; omega
theorem unit_loss (a : Int) (b : Int) (u : Int) (v : Int) (full : ((a + 1) <= b)) (upper : (u <= 1)) (lower : (0 <= v)) : ((a + u) <= (b + v)) := by let _ := full; let _ := upper; let _ := lower; omega
theorem monotone_shift (a : Int) (b : Int) (u : Int) (v : Int) (d : Int) (ranks : (a <= b)) (rises : (u <= v)) : (((a + u) - d) <= ((b + v) - d)) := by let _ := ranks; let _ := rises; omega
theorem shift_total (x : Int) (u : Int) (v : Int) (wrap : (u <= v)) : (((x + u) - v) <= x) := by let _ := wrap; omega
theorem thin_change (a : Int) (b : Int) (u : Int) (v : Int) (d : Int) (low : (0 <= u)) (high : (v <= 1)) : ((((b + v) - d) - ((a + u) - d)) <= ((b - a) + 1)) := by let _ := low; let _ := high; omega
theorem threshold_witness (a : Int) (b : Int) (p : Int) (q : Int) (t : Int) (below : (((p - a) + 1) <= t)) (above : (t <= (q - b))) (same_answer : ((q - p) <= (b - a))) : False := by let _ := below; let _ := above; let _ := same_answer; omega
theorem reject_rival (k : Int) (d : Int) (e : Int) (distance : ((k + 1) <= d)) (erased : (e <= k)) (hidden : (d <= e)) : False := by let _ := distance; let _ := erased; let _ := hidden; omega
theorem tree_bound (t : Int) (q : Int) (c : Int) (merge : ((t - q) <= c)) (all_equal : (c <= 1)) : ((t - 1) <= q) := by let _ := merge; let _ := all_equal; omega
theorem incidence_bound (n : Int) (e : Int) (q : Int) (h : Int) (needed : (n <= e)) (supplied : (e <= (2 * q))) (rounding : (((2 * h) + 1) <= n)) (smaller : (q <= h)) : False := by let _ := needed; let _ := supplied; let _ := rounding; let _ := smaller; omega
theorem even_cycle (r : Int) (n : Int) (k : Int) (crosses : ((2 * r) <= n)) (rounds : ((k + 1) <= (2 * r))) : ((k + 1) <= n) := by let _ := crosses; let _ := rounds; omega
theorem odd_chord (r : Int) (p : Int) (q : Int) (cycles : ((2 * r) <= p)) (chord : (1 <= q)) : (((2 * r) + 1) <= (p + q)) := by let _ := cycles; let _ := chord; omega
theorem odd_no_chord (r : Int) (p : Int) (cycle : ((4 * r) <= p)) (copies : (1 <= r)) : (((2 * r) + 2) <= p) := by let _ := cycle; let _ := copies; omega

end IntervalBounds

#print axioms IntervalBounds.empty_step
#print axioms IntervalBounds.equal_interval
#print axioms IntervalBounds.path_sum
#print axioms IntervalBounds.unit_loss
#print axioms IntervalBounds.monotone_shift
#print axioms IntervalBounds.shift_total
#print axioms IntervalBounds.thin_change
#print axioms IntervalBounds.threshold_witness
#print axioms IntervalBounds.reject_rival
#print axioms IntervalBounds.tree_bound
#print axioms IntervalBounds.incidence_bound
#print axioms IntervalBounds.even_cycle
#print axioms IntervalBounds.odd_chord
#print axioms IntervalBounds.odd_no_chord
