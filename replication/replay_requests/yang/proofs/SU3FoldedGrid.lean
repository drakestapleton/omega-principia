-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/- Natural-number core of src/su3_folded_collider.om. The decimal loop
   runs on the magnitude, then restores the sign. The archive contract
   is |C(2i)| ≤ C(0) ≤ 4·10^17. All four time steps use the same C(0). -/
namespace SU3FoldedGrid

def digits (a z : Nat) : Nat → Nat × Nat
  | 0 => (a/z,a%z)
  | k+1 =>
    let (q,r) := digits a z k
    (q*10+(r*10)/z,(r*10)%z)

theorem scaled (a z k : Nat) (hz : 0 < z) :
    digits a z k = (a*10^k/z,a*10^k%z) := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,ih,Nat.pow_succ,← Nat.mul_assoc]
    have he (x : Nat) : x*10 = (x%z)*10+z*(x/z*10) := by
      rw [← Nat.mul_assoc,Nat.add_comm,← Nat.add_mul,Nat.div_add_mod]
    dsimp only
    rw [he (a*10^k),Nat.add_mul_div_left _ _ hz,Nat.add_mul_mod_self_left,
      Nat.add_comm]

theorem words {z a k : Nat} (hz : 0 < z) (h : a ≤ z) (hc : z ≤ 400000000000000000)
    (hk : k ≤ 11) :
    (digits a z k).1 ≤ 100000000000 ∧ (digits a z k).2*10 < 2^63 ∧
    (digits a z k).1*72097 < 2^63 := by
  rw [scaled a z k hz]
  have hv : a*10^k / z ≤ 10^11 :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) hk))
  have hr := Nat.mod_lt (a*10^k) hz
  dsimp only
  omega

def w (k : Nat) := 3^k*4^(8-k)+3^(8-k)*4^k

theorem coefficients :
    w 1*72097 = w 0*57900 ∧ w 2*4825 = w 1*4044 ∧
    w 3*337 = w 2*300 ∧ w 4*25 = w 3*24 := by decide

theorem neg_ctrl_one_way :
    w 3 = 43200 ∧ w 4 = 41472 ∧ w 4*25 = w 3*24 ∧ w 4*4 = w 3*3 + 36288 := by decide

theorem bounds {d : Nat} :
    ((d-6)/100)*100 ≤ d-6 ∧ d+6 ≤ ((d+105)/100)*100 := by omega

theorem variance_words {n pairs a : Nat} (hn : n ≤ 26) (hp : pairs ≤ 325)
    (ha : a ≤ 30000000) :
    (n-1)*(pairs*(a*a)) < 2^63 ∧ 1000000000*1000000000 < 2^63 := by
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul (show n-1 ≤ 25 by omega)
    (Nat.mul_le_mul hp (Nat.mul_le_mul ha ha))) (by decide),by decide⟩

/-- An accepted integer square-root bracket and its millionth bin. -/
theorem rounding {v n s : Nat} (hn : 0 < n)
    (hl : s*s ≤ v/(n*n)) (hu : v/(n*n) < (s+1)*(s+1)) :
    let y := (s+500)/1000
    (1000*y-500)^2 * (n*n) ≤ v ∧ v < (1000*y+500)^2 * (n*n) := by
  have hp := Nat.mul_pos hn hn
  have h1 := (Nat.le_div_iff_mul_le hp).mp hl
  have h2 := (Nat.div_lt_iff_lt_mul hp).mp hu
  have ha : 1000*((s+500)/1000)-500 ≤ s := by omega
  have hb : s+1 ≤ 1000*((s+500)/1000)+500 := by omega
  simp only [Nat.pow_two]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha ha)) h1,
    Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hb))⟩

#print axioms scaled
#print axioms words
#print axioms coefficients
#print axioms neg_ctrl_one_way
#print axioms bounds
#print axioms variance_words
#print axioms rounding

end SU3FoldedGrid
