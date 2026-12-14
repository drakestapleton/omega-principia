namespace RegistryShare
def display (n total : Nat) := (10000*n+total/2)/total
theorem scaled (n den : Nat) (hn : n ≤ den) (hd : den ≤ 621) :
    n*10000 + den/2 < 18446744073709551616 := by omega
theorem nearest (n den : Nat) (hd : 0 < den) :
    2 * (display n den * den) ≤ 2 * (10000 * n) + den ∧
    2 * (10000 * n) < 2 * (display n den * den) + den := by
  unfold display
  have lo := Nat.div_mul_le_self (10000*n + den/2) den
  have hi := Nat.mod_lt (10000*n + den/2) hd
  have hh := Nat.mod_add_div (10000*n + den/2) den
  rw [Nat.mul_comm den] at hh
  omega
theorem shares601 : display 209 605 = 3455 ∧ display 103 605 = 1702 ∧ display 293 605 = 4843 := by decide
theorem tie : display 1 32 = 313 := by decide
#print axioms scaled
#print axioms nearest
#print axioms shares601
#print axioms tie
end RegistryShare
