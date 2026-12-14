-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3ChannelDataPath

/-!
# Exact direction search and chain errors for Path 1
-/
set_option autoImplicit false
namespace YangMills.Channel
noncomputable section

namespace Path

set_option maxHeartbeats 3000000 in
theorem signSearch :
    approved coarse false ⟨66,16,668095316324,59191455868586⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem signExact :
    approved exactTable false ⟨66,16,667874106046138036,59191406276099842446⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem midpointSearch :
    approved coarse true ⟨10,525,405000687351556,22483105968123568⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem midpointExact :
    approved exactTable true ⟨10,525,404772432148243177472,22483110319366035815406⟩ = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem diagnostics :
    [0,1,2].all (legal coarse) = true ∧ [0,1,2].all (legal exactTable) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem scores :
    report precise false 0 (3463) = true ∧
    report precise false 1 (4241) = true ∧
    report precise false 2 (4670) = true ∧
    report precise false 17 (-2189) = true ∧
    report precise false 16 (-2465) = true ∧
    report precise false 379 (-566) = true ∧
    report precise true 0 (-231) = true ∧
    report precise true 1 (-243) = true ∧
    report precise true 2 (-850) = true ∧
    report precise true 382 (-987) = true ∧
    report precise true 525 (78) = true ∧
    report precise true 17 (-2391) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem sensitivity :
    (List.range 768).all (fun j => decide (0 < form coarse.d3 j ↔ 0 < form exactTable.d3 j)) = true ∧
    (List.range 768).all (fun j => decide ((0 < last coarse j ↔ 0 < last exactTable j))) = true := by decide +kernel

end Path


#print axioms Path.signSearch
#print axioms Path.signExact
#print axioms Path.midpointSearch
#print axioms Path.midpointExact
#print axioms Path.diagnostics
#print axioms Path.scores
#print axioms Path.sensitivity
end
end YangMills.Channel
