/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace TallyBounds


theorem counts (active : Int) (paused : Int) (archived : Int) (total : (((active + paused) + archived) <= 614)) : (((archived + active) + paused) <= 614) := by let _ := total; omega
theorem next_count (docs : Int) (extra : Int) (h1 : (docs <= 612)) (h2 : (extra <= 2)) : ((docs + extra) <= 614) := by let _ := h1; let _ := h2; omega
theorem append_guard (n : Int) (prior : (n <= 523612)) : (((n + 672) + 4) <= 524288) := by let _ := prior; omega

end TallyBounds

#print axioms TallyBounds.counts
#print axioms TallyBounds.next_count
#print axioms TallyBounds.append_guard
