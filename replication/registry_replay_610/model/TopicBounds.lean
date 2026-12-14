/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace TopicBounds


theorem array_upper (paper : Int) (offset : Int) (width : (paper <= 1023)) (copies : (offset <= 1024)) : ((paper + offset) <= 2047) := by let _ := width; let _ := copies; omega
theorem section_total (ai : Int) (ym : Int) (rest : Int) (original : (((ai + ym) + rest) <= 609)) : (((((ai + 2) + ym) + 3) + rest) <= 614) := by let _ := original; omega
theorem separated (first : Int) (other : Int) (ordinary : (first <= 1023)) (suffix : (0 <= other)) : ((first + 1) <= (other + 1024)) := by let _ := ordinary; let _ := suffix; omega

end TopicBounds

#print axioms TopicBounds.array_upper
#print axioms TopicBounds.section_total
#print axioms TopicBounds.separated
