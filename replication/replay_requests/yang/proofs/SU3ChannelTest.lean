-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ChannelDataTest

/-!
# Exact direction search and chain errors for Test 2
-/
set_option autoImplicit false
namespace YangMills.Channel
noncomputable section

namespace Test

set_option maxHeartbeats 3000000 in
theorem signSearch :
    approved coarse false ⟨78,379,35320147479940,12195837244035400⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem signExact :
    approved exactTable false ⟨78,379,35322382650349140356,12195830854358772687134⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem midpointSearch :
    approved coarse true ⟨6,17,6394219848152,69071977912930⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem midpointExact :
    approved exactTable true ⟨6,17,6393922546494713232,69071865633428753820⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem diagnostics :
    [0,1,2].all (legal coarse) = true ∧ [0,1,2].all (legal exactTable) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem scores :
    report precise false 0 (2481) = true ∧
    report precise false 1 (2495) = true ∧
    report precise false 2 (4046) = true ∧
    report precise false 17 (110) = true ∧
    report precise false 16 (85) = true ∧
    report precise false 379 (-602) = true ∧
    report precise true 0 (-1567) = true ∧
    report precise true 1 (-1826) = true ∧
    report precise true 2 (-2301) = true ∧
    report precise true 382 (-764) = true ∧
    report precise true 525 (-895) = true ∧
    report precise true 17 (435) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sensitivity :
    (List.range 768).all (fun j => decide (0 < form coarse.d3 j ↔ 0 < form exactTable.d3 j)) = true ∧
    (List.range 768).all (fun j => decide ((0 < last coarse j ↔ 0 < last exactTable j))) = true := by decide +kernel

end Test


#print axioms Test.signSearch
#print axioms Test.signExact
#print axioms Test.midpointSearch
#print axioms Test.midpointExact
#print axioms Test.diagnostics
#print axioms Test.scores
#print axioms Test.sensitivity
end
end YangMills.Channel
