/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace BatchBounds


theorem window_size (s : Int) (a : Int) (b : Int) (n : Int) (distinct : (s <= n)) (positions : (n <= (b - a))) : ((a + s) <= b) := by let _ := distinct; let _ := positions; omega
theorem one_resident (s : Int) (a : Int) (b : Int) (p : Int) (carry : (p <= (a + 1))) (covers : ((a + s) <= b)) : (((p + s) - 1) <= b) := by let _ := carry; let _ := covers; omega
theorem step_bound (u : Int) (v : Int) (p : Int) (q : Int) (initial : ((1 + u) <= p)) (step : ((p + v) <= q)) : (((1 + u) + v) <= q) := by let _ := initial; let _ := step; omega
theorem forty_eight (p : Int) (q : Int) (r : Int) (first : (17 <= p)) (second : ((p + 16) <= q)) (third : ((q + 16) <= r)) (short : (r <= 48)) : False := by let _ := first; let _ := second; let _ := third; let _ := short; omega
theorem strip_bound (p : Int) (b : Int) (c : Int) (second : (p <= c)) (first : (c <= b)) : (p <= b) := by let _ := second; let _ := first; omega
theorem adjacent_gain (p : Int) (q : Int) (u : Int) (v : Int) (left : (p <= u)) (right : (q <= v)) : ((p + q) <= (u + v)) := by let _ := left; let _ := right; omega
theorem cheaper (p : Int) (q : Int) (c : Int) (preserved : (p <= q)) : ((c - q) <= (c - p)) := by let _ := preserved; omega
theorem nonnegative (p : Int) (q : Int) (a : Int) (b : Int) (left : (p <= a)) (right : (q <= b)) : (0 <= (((a + b) - p) - q)) := by let _ := left; let _ := right; omega
theorem reprice_stability (x : Int) (y : Int) (u : Int) (v : Int) (d : Int) (winner : ((x - u) <= (y - v))) (change : (u <= (v + d))) : (x <= (y + d)) := by let _ := winner; let _ := change; omega
theorem edit_work (h : Int) (a : Int) (b : Int) (t : Int) (from_left : (a <= h)) (from_right : (b <= h)) (shared_root : ((t + 1) <= (a + b))) : ((t + 1) <= (2 * h)) := by let _ := from_left; let _ := from_right; let _ := shared_root; omega
theorem weighted_middle (a : Int) (b : Int) (c : Int) (left : (a <= 1)) (right : (b <= 1)) (center : (9 <= c)) : (((a + b) + 7) <= c) := by let _ := left; let _ := right; let _ := center; omega

end BatchBounds

#print axioms BatchBounds.window_size
#print axioms BatchBounds.one_resident
#print axioms BatchBounds.step_bound
#print axioms BatchBounds.forty_eight
#print axioms BatchBounds.strip_bound
#print axioms BatchBounds.adjacent_gain
#print axioms BatchBounds.cheaper
#print axioms BatchBounds.nonnegative
#print axioms BatchBounds.reprice_stability
#print axioms BatchBounds.edit_work
#print axioms BatchBounds.weighted_middle
