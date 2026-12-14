import RegistryShare

namespace RegistryShare
theorem shares605 : display 213 609 = 3498 ∧ display 103 609 = 1691 ∧ display 293 609 = 4811 := by decide
theorem shares605Small : display 14 609 = 230 ∧ display 16 609 = 263 := by decide
theorem shares605Other : display 279 609 = 4581 ∧ display 169 609 = 2775 ∧ display 57 609 = 936 ∧
    display 24 609 = 394 ∧ display 22 609 = 361 ∧ display 28 609 = 460 := by decide
theorem dashboard605 : 279+169+57+24+22+28+14+16 = 609 ∧ 169+28+16 = 213 := by decide
theorem catalog605 : 608+1 = 609 ∧ 83241+118 = 83359 ∧ 5703+13 = 5716 ∧ 672*609+4 = 409252 := by decide
theorem systems605 : 75+58+160+71+58+32+76+79 = 609 ∧ 605+4 = 609 := by decide
#print axioms shares605
#print axioms shares605Small
#print axioms shares605Other
#print axioms dashboard605
#print axioms catalog605
#print axioms systems605
end RegistryShare
