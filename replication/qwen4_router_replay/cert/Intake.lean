/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace IntakeBounds


theorem strict_leaders_left (n : Int) (lose : Int) (h1 : (n >= 9)) (h2 : (lose <= 1)) : ((n - lose) >= 8) := by let _ := h1; let _ := h2; omega
theorem cannot_enter (r : Int) (extra : Int) (h1 : (r >= 8)) (h2 : (extra >= 0)) : ((r + extra) >= 8) := by let _ := h1; let _ := h2; omega
theorem candidate_rejected (changed : Int) (floor : Int) (unchanged : Int) (h1 : (changed <= floor)) (h2 : (unchanged > floor)) : (unchanged > changed) := by let _ := h1; let _ := h2; omega
theorem score_window (start : Int) (slot : Int) (h1 : ((start + 248320) <= 993280)) (h2 : (slot < 248320)) : ((start + slot) < 993280) := by let _ := h1; let _ := h2; omega
theorem read_chunk (start : Int) (j : Int) (h1 : ((start + 4096) <= 4194304)) (h2 : (j <= 2047)) : ((((start + j) + j) + 1) < 4194304) := by let _ := h1; let _ := h2; omega
theorem read_end (row : Int) (j : Int) (h1 : ((row + 4096) <= 1017118720)) (h2 : (j <= 2047)) : ((((row + j) + j) + 1) < 1017118720) := by let _ := h1; let _ := h2; omega
theorem other_three (quarter : Int) (size : Int) (rank : Int) (h1 : (size > rank)) (h2 : (quarter <= (((rank + rank) + rank) + rank))) : (quarter < (((size + size) + size) + size)) := by let _ := h1; let _ := h2; omega
theorem hits (rows : Int) (hits : Int) (h1 : (rows <= 16384)) (h2 : (hits <= 1048576)) : ((rows + hits) <= 1064960) := by let _ := h1; let _ := h2; omega
theorem text_fit (start : Int) (bytes : Int) (h1 : (start <= 1024)) (h2 : (bytes <= 6912)) : ((start + bytes) <= 8192) := by let _ := h1; let _ := h2; omega

end IntakeBounds

#print axioms IntakeBounds.strict_leaders_left
#print axioms IntakeBounds.cannot_enter
#print axioms IntakeBounds.candidate_rejected
#print axioms IntakeBounds.score_window
#print axioms IntakeBounds.read_chunk
#print axioms IntakeBounds.read_end
#print axioms IntakeBounds.other_three
#print axioms IntakeBounds.hits
#print axioms IntakeBounds.text_fit
