/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace ValueBounds


theorem text_digit (delta : Int) (raw : Int) (h1 : (delta >= 966022861)) (h2 : (raw >= (delta - 2))) : (raw > 0) := by let _ := h1; let _ := h2; omega
theorem note_digit (delta : Int) (raw : Int) (h1 : (delta <= (-65270916))) (h2 : (raw <= (delta + 2))) : (raw < 0) := by let _ := h1; let _ := h2; omega
theorem non_additive (x : Int) (y : Int) (gap : Int) (h1 : (x >= 966022859)) (h2 : (y <= (-65270914))) (h3 : (gap >= (x - y))) : (gap >= 1031293773) := by let _ := h1; let _ := h2; let _ := h3; omega
theorem value_text (before : Int) (after : Int) (h1 : (before <= (-8201497540))) (h2 : (after >= (-7890554367))) : (after > before) := by let _ := h1; let _ := h2; omega
theorem value_comment (before : Int) (after : Int) (h1 : (before >= (-7297131813))) (h2 : (after <= (-7311314242))) : (after < before) := by let _ := h1; let _ := h2; omega
theorem call7_min (d : Int) (x : Int) (h1 : (d <= (-122478945))) (h2 : (x <= (d + 2))) : (x < 0) := by let _ := h1; let _ := h2; omega
theorem call7_max (d : Int) (x : Int) (h1 : (d >= 119837032)) (h2 : (x >= (d - 2))) : (x > 0) := by let _ := h1; let _ := h2; omega
theorem no_solo_quote (start : Int) (effect : Int) (finish : Int) (h1 : (start <= (-170516769))) (h2 : (effect <= 151864707)) (h3 : (finish <= (start + effect))) : (finish < 0) := by let _ := h1; let _ := h2; let _ := h3; omega
theorem all_values_quote (gap : Int) (x : Int) (h1 : (gap >= 362295846)) (h2 : (x >= (gap - 1))) : (x > 0) := by let _ := h1; let _ := h2; omega
theorem lost_before_better_mean (a : Int) (b : Int) (h1 : (a >= 4033287)) (h2 : (b <= (-214687695))) : (a > b) := by let _ := h1; let _ := h2; omega
theorem net_gain (m : Int) (n : Int) (before : Int) (after : Int) (h1 : (m >= 2)) (h2 : (n <= 1)) (h3 : (after >= ((before + m) - n))) : (after > before) := by let _ := h1; let _ := h2; let _ := h3; omega
theorem no_hit_swap (lost : Int) (extra : Int) (h1 : (lost >= 1)) (h2 : (extra >= 0)) : ((lost + extra) > 0) := by let _ := h1; let _ := h2; omega

end ValueBounds

#print axioms ValueBounds.text_digit
#print axioms ValueBounds.note_digit
#print axioms ValueBounds.non_additive
#print axioms ValueBounds.value_text
#print axioms ValueBounds.value_comment
#print axioms ValueBounds.call7_min
#print axioms ValueBounds.call7_max
#print axioms ValueBounds.no_solo_quote
#print axioms ValueBounds.all_values_quote
#print axioms ValueBounds.lost_before_better_mean
#print axioms ValueBounds.net_gain
#print axioms ValueBounds.no_hit_swap
