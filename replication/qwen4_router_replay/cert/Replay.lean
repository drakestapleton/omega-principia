/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace RouterGuards


theorem spare (k : Int) (n : Int) (removed : Int) (h1 : (n >= (k + 1))) (h2 : (removed <= 1)) : ((n - removed) >= k) := by let _ := h1; let _ := h2; omega
theorem boundary (k : Int) (n : Int) (after : Int) (h1 : (n >= (k - 1))) (h2 : (after >= (n + 1))) : (after >= k) := by let _ := h1; let _ := h2; omega
theorem strict (s : Int) (r : Int) (cap : Int) (h1 : (s >= (cap + 1))) (h2 : (r <= cap)) : (s > r) := by let _ := h1; let _ := h2; omega
theorem union_bound (a : Int) (b : Int) (both : Int) (h1 : (a <= 3226)) (h2 : (b <= 66584)) (h3 : (both >= 121)) : (((a + b) - both) <= 69689) := by let _ := h1; let _ := h2; let _ := h3; omega

end RouterGuards

#print axioms RouterGuards.spare
#print axioms RouterGuards.boundary
#print axioms RouterGuards.strict
#print axioms RouterGuards.union_bound
