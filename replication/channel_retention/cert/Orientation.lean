/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace OrientationBounds


theorem sign_side (d : Int) (x : Int) (h1 : (d >= 11)) (h2 : (d <= 576684)) (h3 : (x >= (1000000000 - d))) : (x > 999000000) := by let _ := h1; let _ := h2; let _ := h3; omega
theorem positive_defect (d : Int) (h1 : (d >= 11)) : (d > 0) := by let _ := h1; omega
theorem far_from_center (d : Int) (h1 : (d <= 576684)) : (d < 1000000) := by let _ := h1; omega
theorem against_space (s : Int) (h1 : (s >= 532812615)) : (s > 0) := by let _ := h1; omega
theorem against_under (t : Int) (h1 : (t <= (-15692907))) : (t < 0) := by let _ := h1; omega
theorem separated (s : Int) (t : Int) (h1 : (s >= 532812615)) (h2 : (t <= (-15692907))) : ((s - t) > 548505521) := by let _ := h1; let _ := h2; omega
theorem bit_at_two (x : Int) (y : Int) (h1 : (x >= 1)) (h2 : (y <= (0 - x))) : (y < x) := by let _ := h1; let _ := h2; omega

end OrientationBounds

#print axioms OrientationBounds.sign_side
#print axioms OrientationBounds.positive_defect
#print axioms OrientationBounds.far_from_center
#print axioms OrientationBounds.against_space
#print axioms OrientationBounds.against_under
#print axioms OrientationBounds.separated
#print axioms OrientationBounds.bit_at_two
