/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace HitLedger


theorem debit (old : Int) (kept : Int) (lost : Int) (gained : Int) (h1 : (old >= (kept + lost))) (h2 : (lost >= 1)) : ((old + gained) > (kept + gained)) := by let _ := h1; let _ := h2; omega
theorem no_loss (old : Int) (kept : Int) (lost : Int) (gained : Int) (final : Int) (h1 : (old >= (kept + lost))) (h2 : (final <= (kept + gained))) (h3 : (final >= (old + gained))) : (lost <= 0) := by let _ := h1; let _ := h2; let _ := h3; omega
theorem math_debit (gained : Int) (net : Int) (h1 : (gained >= 13)) (h2 : (net <= 0)) : ((gained - net) >= 13) := by let _ := h1; let _ := h2; omega
theorem physics_debit (gained : Int) (net : Int) (h1 : (gained >= 6)) (h2 : (net <= 1)) : ((gained - net) >= 5) := by let _ := h1; let _ := h2; omega

end HitLedger

#print axioms HitLedger.debit
#print axioms HitLedger.no_loss
#print axioms HitLedger.math_debit
#print axioms HitLedger.physics_debit
