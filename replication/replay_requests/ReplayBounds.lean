/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace ReplayBounds


theorem enabled (l : Int) (p : Int) (t : Int) (present : (l <= p)) (newrank : ((p + 1) <= t)) : ((l + 1) <= t) := by let _ := present; let _ := newrank; omega
theorem silent (x : Int) (r : Int) (p : Int) (endpoint : (x <= r)) (covered : (r <= p)) : (x <= p) := by let _ := endpoint; let _ := covered; omega
theorem step_preserves_order (l : Int) (p : Int) (q : Int) (ready : (l <= p)) (later : (p <= q)) : (l <= q) := by let _ := ready; let _ := later; omega
theorem dominance (p : Int) (q : Int) (lo : Int) (behind : (p <= q)) (available : (lo <= p)) (stalls : ((q + 1) <= lo)) : False := by let _ := behind; let _ := available; let _ := stalls; omega
theorem dual_cut (r : Int) (greedy : Int) (q : Int) (reach : (r <= greedy)) (later : (greedy <= q)) (again : ((q + 1) <= r)) : False := by let _ := reach; let _ := later; let _ := again; omega
theorem different_blocks (r : Int) (s : Int) (l : Int) (t : Int) (endpoint : (r <= s)) (next : (s <= l)) (belongs : ((l + 1) <= t)) : ((r + 1) <= t) := by let _ := endpoint; let _ := next; let _ := belongs; omega
theorem owner_cut (t : Int) (r : Int) (x : Int) (below : ((x + 1) <= r)) (endpoint : (r <= t)) : ((x + 1) <= t) := by let _ := below; let _ := endpoint; omega
theorem enabled_child (h : Int) (l : Int) (p : Int) (parent : (l <= h)) (selected : (h <= p)) : (l <= p) := by let _ := parent; let _ := selected; omega
theorem transitive (a : Int) (b : Int) (c : Int) (child : (a <= b)) (parent : (b <= c)) : (a <= c) := by let _ := child; let _ := parent; omega
theorem too_short (k : Int) (r : Int) (forced : (405 <= k)) (selected : (k <= r)) (short : (r <= 404)) : False := by let _ := forced; let _ := selected; let _ := short; omega
theorem name_gap (s : Int) (r : Int) (unordered : (s <= 284)) (ordered : (405 <= r)) : ((s + 121) <= r) := by let _ := unordered; let _ := ordered; omega
theorem omitted (r : Int) (d : Int) (kept : (405 <= r)) (total : ((r + d) <= 822)) : (d <= 417) := by let _ := kept; let _ := total; omega
theorem residual (p : Int) (q : Int) (f : Int) (kept : (405 <= p)) (involved : (8 <= q)) (whole : (((p + q) + f) <= 822)) : (f <= 409) := by let _ := kept; let _ := involved; let _ := whole; omega

end ReplayBounds

#print axioms ReplayBounds.enabled
#print axioms ReplayBounds.silent
#print axioms ReplayBounds.step_preserves_order
#print axioms ReplayBounds.dominance
#print axioms ReplayBounds.dual_cut
#print axioms ReplayBounds.different_blocks
#print axioms ReplayBounds.owner_cut
#print axioms ReplayBounds.enabled_child
#print axioms ReplayBounds.transitive
#print axioms ReplayBounds.too_short
#print axioms ReplayBounds.name_gap
#print axioms ReplayBounds.omitted
#print axioms ReplayBounds.residual
