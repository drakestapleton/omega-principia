-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ChannelDataMatched

/-!
# Exact direction search and chain errors for the matched ensemble
-/
set_option autoImplicit false
namespace YangMills.Channel
noncomputable section

namespace Matched

set_option maxHeartbeats 3000000 in
theorem signSearch :
    approved coarse false ⟨26,17,78282358288,5176722783322⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem signExact :
    approved exactTable false ⟨26,17,78263260088629440,5176620553236007576⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem midpointSearch :
    approved coarse true ⟨92,382,173822948171644,936731039017894⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem midpointExact :
    approved exactTable true ⟨91,382,173822341284098379852,936717343823367924650⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem diagnostics :
    [0,1,2].all (legal coarse) = true ∧ [0,1,2].all (legal exactTable) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem scores :
    report precise false 0 (343) = true ∧
    report precise false 1 (671) = true ∧
    report precise false 2 (383) = true ∧
    report precise false 17 (-627) = true ∧
    report precise false 16 (-540) = true ∧
    report precise false 379 (276) = true ∧
    report precise true 0 (-745) = true ∧
    report precise true 1 (-770) = true ∧
    report precise true 2 (-2069) = true ∧
    report precise true 382 (197) = true ∧
    report precise true 525 (-179) = true ∧
    report precise true 17 (-628) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem rounding :
    last coarse 444 = 58667727436 ∧ last exactTable 444 = -361691131419189788 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sensitivity :
    (List.range 768).all (fun j => decide (0 < form coarse.d3 j ↔ 0 < form exactTable.d3 j)) = true ∧
    (List.range 768).all (fun j => decide (j ≠ 444 → (0 < last coarse j ↔ 0 < last exactTable j))) = true := by decide +kernel

end Matched


#print axioms Matched.signSearch
#print axioms Matched.signExact
#print axioms Matched.midpointSearch
#print axioms Matched.midpointExact
#print axioms Matched.diagnostics
#print axioms Matched.scores
#print axioms Matched.rounding
#print axioms Matched.sensitivity
end
end YangMills.Channel
