/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace ChannelBounds


theorem strict_contrast (a : Int) (b : Int) (x : Int) (y : Int) (h1 : (a >= (b + 3))) (h2 : (x >= (a - 1))) (h3 : (y <= (b + 1))) : (x > y) := by let _ := h1; let _ := h2; let _ := h3; omega
theorem predecessor (start : Int) (mid : Int) (final : Int) (h1 : (start <= final)) : (((mid - start) + (final - mid)) >= 0) := by let _ := h1; omega
theorem reversed_direction (k : Int) (start : Int) (v : Int) (h1 : (k <= (-345529432))) (h2 : (start >= (-170516771))) (h3 : (start <= (-170516769))) (h4 : (v >= 152540012)) : ((v - start) > (k - start)) := by let _ := h1; let _ := h2; let _ := h3; let _ := h4; omega
theorem key_decreases (k : Int) (start : Int) (h1 : (k <= (-345529432))) (h2 : (start >= (-170516771))) : ((k - start) < 0) := by let _ := h1; let _ := h2; omega
theorem value_increases (v : Int) (start : Int) (h1 : (v >= 152540012)) (h2 : (start <= (-170516769))) : ((v - start) > 0) := by let _ := h1; let _ := h2; omega
theorem nonadditive_digit (start : Int) (k : Int) (v : Int) (final : Int) (h1 : (start >= (-170516771))) (h2 : (k <= (-345529432))) (h3 : (v <= 152540014)) (h4 : (final >= 4033287)) : ((((final - k) - v) + start) > 0) := by let _ := h1; let _ := h2; let _ := h3; let _ := h4; omega
theorem immediate_negative (a : Int) (b : Int) (h1 : (a >= 1340248264)) (h2 : (b <= 1314765697)) : ((b - a) < 0) := by let _ := h1; let _ := h2; omega
theorem immediate_positive (a : Int) (b : Int) (h1 : (a <= 1216438566)) (h2 : (b >= 1349263809)) : ((b - a) > 0) := by let _ := h1; let _ := h2; omega
theorem conditional_dependence (a : Int) (b : Int) (c : Int) (d : Int) (h1 : (a >= 1340248264)) (h2 : (b <= 1314765697)) (h3 : (c <= 1216438566)) (h4 : (d >= 1349263809)) : ((d - c) > (b - a)) := by let _ := h1; let _ := h2; let _ := h3; let _ := h4; omega
theorem no_single_sign (lo : Int) (hi : Int) (term : Int) (h1 : (lo < 0)) (h2 : (hi > 0)) (h3 : (term <= lo)) (h4 : (hi <= term)) : False := by let _ := h1; let _ := h2; let _ := h3; let _ := h4; omega

end ChannelBounds

#print axioms ChannelBounds.strict_contrast
#print axioms ChannelBounds.predecessor
#print axioms ChannelBounds.reversed_direction
#print axioms ChannelBounds.key_decreases
#print axioms ChannelBounds.value_increases
#print axioms ChannelBounds.nonadditive_digit
#print axioms ChannelBounds.immediate_negative
#print axioms ChannelBounds.immediate_positive
#print axioms ChannelBounds.conditional_dependence
#print axioms ChannelBounds.no_single_sign
