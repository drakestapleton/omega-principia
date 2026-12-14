/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace CoverageBounds


theorem count_bound (i : Int) (limit : (i <= 2047)) : ((i + 1) <= 2048) := by let _ := limit; omega
theorem byte_index (offset : Int) (width : Int) (position : Int) (range : ((offset + width) <= 131072)) (index_ok : ((position + 1) <= width)) : ((offset + position) <= 131071) := by let _ := range; let _ := index_ok; omega
theorem next_row (first : Int) (second : Int) (order : ((first + 1) <= second)) : (first <= second) := by let _ := order; omega

end CoverageBounds

#print axioms CoverageBounds.count_bound
#print axioms CoverageBounds.byte_index
#print axioms CoverageBounds.next_row
