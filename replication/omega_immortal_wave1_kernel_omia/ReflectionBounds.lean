/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace ReflectionBounds


theorem below_bound (l : Int) (n : Int) (y : Int) (small : ((l + 1) <= n)) (test : (y <= l)) : ((y + 1) <= n) := by let _ := small; let _ := test; omega
theorem lift_bound (l : Int) (a : Int) (n : Int) (old : ((l + 1) <= a)) (lift : (a <= n)) : ((l + 1) <= n) := by let _ := old; let _ := lift; omega
theorem prefix_accepts (m : Int) (y : Int) (l : Int) (sample : (y <= m)) (size : (m <= l)) : (y <= l) := by let _ := sample; let _ := size; omega
theorem open_succ (n : Int) (a : Int) (child : (n <= a)) : ((n + 1) <= (a + 1)) := by let _ := child; omega
theorem open_add_left (n : Int) (a : Int) (b : Int) (left : (n <= a)) (right : (0 <= b)) : (n <= (a + b)) := by let _ := left; let _ := right; omega
theorem open_add_right (n : Int) (a : Int) (b : Int) (left : (0 <= a)) (right : (n <= b)) : (n <= (a + b)) := by let _ := left; let _ := right; omega
theorem diagonal (n : Int) (y : Int) (l : Int) (growth : (n <= y)) (test : (y <= l)) (short : ((l + 1) <= n)) : False := by let _ := growth; let _ := test; let _ := short; omega
theorem first_miss (l : Int) (y : Int) (beyond : ((l + 1) <= y)) (test : (y <= l)) : False := by let _ := beyond; let _ := test; omega

end ReflectionBounds

#print axioms ReflectionBounds.below_bound
#print axioms ReflectionBounds.lift_bound
#print axioms ReflectionBounds.prefix_accepts
#print axioms ReflectionBounds.open_succ
#print axioms ReflectionBounds.open_add_left
#print axioms ReflectionBounds.open_add_right
#print axioms ReflectionBounds.diagonal
#print axioms ReflectionBounds.first_miss
