import RegistryShare

namespace RegistryShare
theorem shares604 : display 212 608 = 3487 ∧ display 103 608 = 1694 ∧ display 293 608 = 4819 := by decide
theorem shares604Small : display 14 608 = 230 ∧ display 16 608 = 263 := by decide
theorem shares604Other : display 279 608 = 4589 ∧ display 169 608 = 2780 ∧ display 57 608 = 938 ∧
    display 24 608 = 395 ∧ display 22 608 = 362 ∧ display 27 608 = 444 := by decide
theorem dashboard604 : 279+169+57+24+22+27+14+16 = 608 ∧ 169+27+16 = 212 := by decide
theorem catalog604 : 607+1 = 608 ∧ 83157+84 = 83241 ∧ 5691+12 = 5703 ∧ 672*608+4 = 408580 := by decide
#print axioms shares604
#print axioms shares604Small
#print axioms shares604Other
#print axioms dashboard604
#print axioms catalog604
end RegistryShare
