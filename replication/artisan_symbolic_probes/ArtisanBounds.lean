/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace ArtisanBounds


theorem strict_half (x : Int) (r : Int) (large : (2 <= x)) (ceiling : ((2 * r) <= (x + 1))) (wrong : (x <= r)) : False := by let _ := large; let _ := ceiling; let _ := wrong; omega
theorem wrong_order (x : Int) (r : Int) (y : Int) (s : Int) (t : Int) (large : (2 <= x)) (short : ((r + 1) <= x)) (after : ((y - r) <= (2 * s))) (before : ((2 * t) <= (y + 1))) (tie : ((x + s) <= t)) : False := by let _ := large; let _ := short; let _ := after; let _ := before; let _ := tie; omega
theorem parallel_sum (s : Int) (a : Int) (b : Int) (c : Int) (d : Int) (left : ((2 * (a + s)) <= (b + 1))) (right : ((2 * (c + s)) <= (d + 1))) : (((2 * (a + c)) + (4 * s)) <= ((b + d) + 2)) := by let _ := left; let _ := right; omega
theorem parallel_strict (x : Int) (y : Int) (r : Int) (s : Int) (u : Int) (v : Int) (w : Int) (large : (2 <= x)) (short : ((r + 1) <= x)) (after : ((y - r) <= (2 * s))) (combo : (((2 * u) + (4 * s)) <= (v + 2))) (joined : ((v - y) <= (2 * w))) (wrong : (w <= ((u - x) + s))) : False := by let _ := large; let _ := short; let _ := after; let _ := combo; let _ := joined; let _ := wrong; omega
theorem strict_survives (a : Int) (s : Int) (w : Int) (strict : (((a + s) + 1) <= w)) : (((a - w) + 1) <= (0 - s)) := by let _ := strict; omega
theorem double_shadow (x : Int) (y : Int) (r : Int) (larger : (y <= x)) (ceil : (x <= (2 * r))) : ((y - (2 * r)) <= 0) := by let _ := larger; let _ := ceil; omega
theorem parallel_budget (a : Int) (b : Int) (m : Int) (n : Int) (left : (a <= m)) (right : (b <= n)) : ((a + b) <= (m + n)) := by let _ := left; let _ := right; omega
theorem optimal (m : Int) (p : Int) (q : Int) (n : Int) (attained : (m <= p)) (observed : (p <= q)) (bound : (q <= n)) : (m <= n) := by let _ := attained; let _ := observed; let _ := bound; omega
theorem band_order (x : Int) (y : Int) (r : Int) (a : Int) (ceil : (x <= (2 * r))) (slot : ((2 * r) <= a)) (lower : ((a + 1) <= y)) : ((x + 1) <= y) := by let _ := ceil; let _ := slot; let _ := lower; omega
theorem band_gap (y : Int) (a : Int) (b : Int) (r : Int) (left : ((y + 1) <= (a + (4 * r)))) (distance : ((a + (4 * r)) <= b)) (right : ((b + 1) <= y)) : False := by let _ := left; let _ := distance; let _ := right; omega
theorem pair_count (m : Int) (n : Int) (k : Int) (previous : ((2 * n) <= k)) (remove : ((k + 2) <= m)) : ((2 * (n + 1)) <= m) := by let _ := previous; let _ := remove; omega
theorem window (p : Int) (q : Int) (m : Int) (n : Int) (start : (((0 - 64) - (64 * m)) <= p)) (loss : ((p - (64 * n)) <= q)) (budget : ((m + n) <= 64)) : ((0 - 4160) <= q) := by let _ := start; let _ := loss; let _ := budget; omega

end ArtisanBounds

#print axioms ArtisanBounds.strict_half
#print axioms ArtisanBounds.wrong_order
#print axioms ArtisanBounds.parallel_sum
#print axioms ArtisanBounds.parallel_strict
#print axioms ArtisanBounds.strict_survives
#print axioms ArtisanBounds.double_shadow
#print axioms ArtisanBounds.parallel_budget
#print axioms ArtisanBounds.optimal
#print axioms ArtisanBounds.band_order
#print axioms ArtisanBounds.band_gap
#print axioms ArtisanBounds.pair_count
#print axioms ArtisanBounds.window
