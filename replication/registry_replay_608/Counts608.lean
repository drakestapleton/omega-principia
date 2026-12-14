import RegistryShare

namespace RegistryShare
theorem shares608 : display 216 612 = 3529 ∧ display 103 612 = 1683 ∧ display 293 612 = 4788 := by decide
theorem shares608Small : display 14 612 = 229 ∧ display 16 612 = 261 := by decide
theorem shares608Other : display 279 612 = 4559 ∧ display 172 612 = 2810 ∧ display 57 612 = 931 ∧
    display 24 612 = 392 ∧ display 22 612 = 359 ∧ display 28 612 = 458 := by decide
theorem dashboard608 : 279+172+57+24+22+28+14+16 = 612 ∧ 172+28+16 = 216 := by decide
theorem catalog608 : 609+3 = 612 ∧ 83359+21+18+23 = 83421 ∧ 5716+4+4+4 = 5728 ∧ 672*612+4 = 411268 := by decide
theorem topics608 : 75+58+163+71+58+32+76+79 = 612 ∧ 608+4 = 612 := by decide
theorem separate608 : 21+18+23 = 62 ∧ 5+4+5 = 14 ∧ 2+14+21 = 37 := by decide
#print axioms shares608
#print axioms shares608Small
#print axioms shares608Other
#print axioms dashboard608
#print axioms catalog608
#print axioms topics608
#print axioms separate608
end RegistryShare
