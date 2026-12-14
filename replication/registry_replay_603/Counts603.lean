import RegistryShare

namespace RegistryShare
theorem shares603 : display 211 607 = 3476 ∧ display 103 607 = 1697 ∧ display 293 607 = 4827 := by decide
theorem shares603Small : display 14 607 = 231 ∧ display 15 607 = 247 := by decide
theorem shares603Other : display 279 607 = 4596 ∧ display 169 607 = 2784 ∧ display 57 607 = 939 ∧
    display 24 607 = 395 ∧ display 22 607 = 362 ∧ display 27 607 = 445 := by decide
theorem dashboard603 : 279+169+57+24+22+27+14+15 = 607 ∧ 169+27+15 = 211 := by decide
theorem catalog603 : 606+1 = 607 ∧ 83040+117 = 83157 ∧ 5679+12 = 5691 ∧ 672*607+4 = 407908 := by decide
#print axioms shares603
#print axioms shares603Small
#print axioms shares603Other
#print axioms dashboard603
#print axioms catalog603
end RegistryShare
