/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  Mechanically emitted from canonical .espec by evidentia_frontend.
  0 sorry, 0 native_decide, zero Mathlib.
-/

namespace PanelBounds


theorem column (j : Int) (h1 : (j <= 2047)) : (((j + j) + 1) < 4096) := by let _ := h1; omega
theorem router_last (base : Int) (j : Int) (h1 : ((base + 4096) <= 1048576)) (h2 : (j <= 2047)) : ((((base + j) + j) + 1) < 1048576) := by let _ := h1; let _ := h2; omega
theorem router_lower (base : Int) (j : Int) (h1 : (base >= 0)) (h2 : (j >= 0)) : ((((base + j) + j) + 1) >= 1) := by let _ := h1; let _ := h2; omega
theorem state (base : Int) (j : Int) (h1 : ((base + 49152) <= 3145728)) (h2 : (j <= 49151)) : ((base + j) < 3145728) := by let _ := h1; let _ := h2; omega
theorem cache_payload (base : Int) (j : Int) (h1 : ((base + 22536) <= 16777216)) (h2 : (j <= 18439)) : (((base + 4096) + j) < 16777216) := by let _ := h1; let _ := h2; omega
theorem four_lane_tile (base : Int) (column : Int) (lane : Int) (h1 : ((base + 32768) <= 524288)) (h2 : ((column + column) <= 16382)) (h3 : (lane <= 3)) : ((((((base + column) + column) + column) + column) + lane) < 524288) := by let _ := h1; let _ := h2; let _ := h3; omega
theorem safe_window (length : Int) (off : Int) (used : Int) (h1 : (off >= 0)) (h2 : (used <= (length - off))) : ((off + used) <= length) := by let _ := h1; let _ := h2; omega

end PanelBounds

#print axioms PanelBounds.column
#print axioms PanelBounds.router_last
#print axioms PanelBounds.router_lower
#print axioms PanelBounds.state
#print axioms PanelBounds.cache_payload
#print axioms PanelBounds.four_lane_tile
#print axioms PanelBounds.safe_window
