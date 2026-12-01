-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/PellCfClassNumberLaw.lean
-- Formal Lean 4.36.0 verification of Pell norm multiplicativity, negative-Pell
-- modular obstructions, SL_2(Z) indefinite binary quadratic form discriminant
-- invariance, continued-fraction convergent determinants, iconic Pell fundamental
-- units (D=2, 5, 13, 29, 61, 109), and 5 structural broken-model negative controls.
-- Zero sorry, zero native_decide, standard core axioms only.

namespace PellCfClassNumberLaw

/-! ### 1. Universal Brahmagupta–Fibonacci Norm Multiplicativity & Pell Group Laws -/

/-- Theorem 1: Universal Brahmagupta–Fibonacci norm multiplicativity over ℤ. -/
theorem pell_norm_mul (D x1 y1 x2 y2 : Int) :
    (x1 ^ 2 - D * y1 ^ 2) * (x2 ^ 2 - D * y2 ^ 2) =
    (x1 * x2 + D * y1 * y2) ^ 2 - D * (x1 * y2 + y1 * x2) ^ 2 := by
  grind

/-- Theorem 2: Conjugate sign invariance of the Pell norm over ℤ. -/
theorem pell_norm_conj (D x y : Int) :
    ((-x) ^ 2 - D * y ^ 2 = x ^ 2 - D * y ^ 2) ∧
    (x ^ 2 - D * (-y) ^ 2 = x ^ 2 - D * y ^ 2) := by
  grind

/-- Theorem 3: Squaring any negative-Pell solution (x^2 - D y^2 = -1) yields a positive-Pell solution. -/
theorem neg_pell_square_is_pos_pell (D x y : Int) (h : x ^ 2 - D * y ^ 2 = -1) :
    (x ^ 2 + D * y ^ 2) ^ 2 - D * (2 * x * y) ^ 2 = 1 := by
  have hm := pell_norm_mul D x y x y
  grind

/-- Theorem 4: Positive Pell solutions (x^2 - D y^2 = 1) are closed under Brahmagupta multiplication. -/
theorem pos_pell_mul_closed (D x1 y1 x2 y2 : Int)
    (h1 : x1 ^ 2 - D * y1 ^ 2 = 1) (h2 : x2 ^ 2 - D * y2 ^ 2 = 1) :
    (x1 * x2 + D * y1 * y2) ^ 2 - D * (x1 * y2 + y1 * x2) ^ 2 = 1 := by
  have hm := pell_norm_mul D x1 y1 x2 y2
  grind

/-- Theorem 5: Cubing a negative-Pell solution preserves norm -1. -/
theorem neg_pell_cube_is_neg_pell (D x y : Int) (h : x ^ 2 - D * y ^ 2 = -1) :
    ((x ^ 2 + D * y ^ 2) * x + D * (2 * x * y) * y) ^ 2 -
    D * ((x ^ 2 + D * y ^ 2) * y + (2 * x * y) * x) ^ 2 = -1 := by
  have hsq := neg_pell_square_is_pos_pell D x y h
  have hm := pell_norm_mul D (x ^ 2 + D * y ^ 2) (2 * x * y) x y
  grind

/-! ### 2. Universal Negative-Pell Modular Obstruction Theorems -/

/-- Theorem 6: General modular obstruction — if p > 0 divides D and -1 is a quadratic non-residue mod p,
    then x^2 - D y^2 = -1 has NO integer solutions. -/
theorem neg_pell_no_nonres_divisor (p D : Int)
    (hnonres : ∀ r : Int, (r * r + 1) % p ≠ 0) (hdvd : ∃ k : Int, D = p * k) :
    ∀ x y : Int, x ^ 2 - D * y ^ 2 ≠ -1 := by
  intro x y h
  rcases hdvd with ⟨k, rfl⟩
  have heq : x * x + 1 = p * (k * y ^ 2) := by grind
  have hmod : (x * x + 1) % p = 0 := by
    rw [heq, Int.mul_emod_right]
  exact hnonres x hmod

/-- Theorem 7: Universal mod-4 obstruction — if 4 ∣ D then x^2 - D y^2 ≠ -1 for all x, y ∈ ℤ. -/
theorem neg_pell_no_div4 (D : Int) (hdvd : ∃ k : Int, D = 4 * k) :
    ∀ x y : Int, x ^ 2 - D * y ^ 2 ≠ -1 := by
  apply neg_pell_no_nonres_divisor 4 D _ hdvd
  intro r
  have hlo : 0 ≤ r % 4 := Int.emod_nonneg r (by omega)
  have hhi : r % 4 < 4 := Int.emod_lt_of_pos r (by omega)
  have hmod : (r * r + 1) % 4 = ((r % 4) * (r % 4) + 1) % 4 := by
    rw [Int.add_emod, Int.mul_emod, ← Int.add_emod]
  rw [hmod]
  have hcases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Theorem 8: Universal mod-3 obstruction — if 3 ∣ D then x^2 - D y^2 ≠ -1 for all x, y ∈ ℤ. -/
theorem neg_pell_no_div3 (D : Int) (hdvd : ∃ k : Int, D = 3 * k) :
    ∀ x y : Int, x ^ 2 - D * y ^ 2 ≠ -1 := by
  apply neg_pell_no_nonres_divisor 3 D _ hdvd
  intro r
  have hlo : 0 ≤ r % 3 := Int.emod_nonneg r (by omega)
  have hhi : r % 3 < 3 := Int.emod_lt_of_pos r (by omega)
  have hmod : (r * r + 1) % 3 = ((r % 3) * (r % 3) + 1) % 3 := by
    rw [Int.add_emod, Int.mul_emod, ← Int.add_emod]
  rw [hmod]
  have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> decide

/-- Theorem 9: Universal mod-7 obstruction — if 7 ∣ D then x^2 - D y^2 ≠ -1 for all x, y ∈ ℤ. -/
theorem neg_pell_no_div7 (D : Int) (hdvd : ∃ k : Int, D = 7 * k) :
    ∀ x y : Int, x ^ 2 - D * y ^ 2 ≠ -1 := by
  apply neg_pell_no_nonres_divisor 7 D _ hdvd
  intro r
  have hlo : 0 ≤ r % 7 := Int.emod_nonneg r (by omega)
  have hhi : r % 7 < 7 := Int.emod_lt_of_pos r (by omega)
  have hmod : (r * r + 1) % 7 = ((r % 7) * (r % 7) + 1) % 7 := by
    rw [Int.add_emod, Int.mul_emod, ← Int.add_emod]
  rw [hmod]
  have hcases : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨
                r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Theorem 10: Universal mod-11 obstruction — if 11 ∣ D then x^2 - D y^2 ≠ -1 for all x, y ∈ ℤ. -/
theorem neg_pell_no_div11 (D : Int) (hdvd : ∃ k : Int, D = 11 * k) :
    ∀ x y : Int, x ^ 2 - D * y ^ 2 ≠ -1 := by
  apply neg_pell_no_nonres_divisor 11 D _ hdvd
  intro r
  have hlo : 0 ≤ r % 11 := Int.emod_nonneg r (by omega)
  have hhi : r % 11 < 11 := Int.emod_lt_of_pos r (by omega)
  have hmod : (r * r + 1) % 11 = ((r % 11) * (r % 11) + 1) % 11 := by
    rw [Int.add_emod, Int.mul_emod, ← Int.add_emod]
  rw [hmod]
  have hcases : r % 11 = 0 ∨ r % 11 = 1 ∨ r % 11 = 2 ∨ r % 11 = 3 ∨
                r % 11 = 4 ∨ r % 11 = 5 ∨ r % 11 = 6 ∨ r % 11 = 7 ∨
                r % 11 = 8 ∨ r % 11 = 9 ∨ r % 11 = 10 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-! ### 3. Universal SL_2(Z) Binary Quadratic Form Discriminant Invariance -/

def qfDisc (a b c : Int) : Int := b ^ 2 - 4 * a * c

/-- Theorem 11: Universal SL_2(Z) rho-operator discriminant invariance over ℤ. -/
theorem qf_rho_preserves_disc (a b c k : Int) :
    qfDisc c (-b + 2 * k * c) (a - k * b + k ^ 2 * c) = qfDisc a b c := by
  unfold qfDisc
  grind

/-- Theorem 12: General SL_2(Z) action (p*s - q*r = 1) discriminant invariance over ℤ. -/
theorem qf_sl2_general_preserves_disc (a b c p q r s : Int) (hdet : p * s - q * r = 1) :
    qfDisc (a * p ^ 2 + b * p * r + c * r ^ 2)
           (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s)
           (a * q ^ 2 + b * q * s + c * s ^ 2) = qfDisc a b c := by
  unfold qfDisc
  grind

/-- Theorem 13: Negating (a, b, c) ↦ (-a, b, -c) preserves discriminant identically over ℤ. -/
theorem qf_neg_form_same_disc (a b c : Int) :
    qfDisc (-a) b (-c) = qfDisc a b c := by
  unfold qfDisc
  grind

/-- Theorem 14: Reversing (a, b, c) ↦ (c, b, a) preserves discriminant identically over ℤ. -/
theorem qf_swap_ac_same_disc (a b c : Int) :
    qfDisc c b a = qfDisc a b c := by
  unfold qfDisc
  grind

/-! ### 4. Universal Continued-Fraction Convergent Determinant Theorem -/

def cfStep (st : Int × Int × Int × Int) (a : Int) : Int × Int × Int × Int :=
  (st.2.1, a * st.2.1 + st.1, st.2.2.2, a * st.2.2.2 + st.2.2.1)

def cfRun (st : Int × Int × Int × Int) : List Int → Int × Int × Int × Int
  | [] => st
  | a :: rest => cfRun (cfStep st a) rest

def cfDet (st : Int × Int × Int × Int) : Int :=
  st.2.1 * st.2.2.1 - st.1 * st.2.2.2

/-- Theorem 15: Single continued-fraction convergent step negates the determinant identically. -/
theorem cf_step_det_flip (p0 p1 q0 q1 a : Int) :
    cfDet (cfStep (p0, p1, q0, q1) a) = -(cfDet (p0, p1, q0, q1)) := by
  unfold cfDet cfStep
  grind

/-- Theorem 16: Universal continued-fraction convergent determinant theorem by induction on any list of partial quotients. -/
theorem cf_convergent_det_run (st : Int × Int × Int × Int) (as : List Int) :
    cfDet (cfRun st as) = (-1 : Int) ^ as.length * cfDet st := by
  induction as generalizing st with
  | nil =>
    simp [cfRun]
  | cons a rest ih =>
    simp only [cfRun, List.length_cons]
    rw [ih (cfStep st a)]
    rcases st with ⟨p0, p1, q0, q1⟩
    rw [cf_step_det_flip, Int.pow_succ]
    grind

/-- Theorem 17: Standard CF initialization (1, a0, 0, 1) yields exact determinant (-1)^(k+1) after k steps. -/
theorem cf_convergent_det_std (a0 : Int) (as : List Int) :
    cfDet (cfRun (1, a0, 0, 1) as) = (-1 : Int) ^ (as.length + 1) := by
  rw [cf_convergent_det_run]
  have h0 : cfDet (1, a0, 0, 1) = -1 := by
    unfold cfDet
    grind
  rw [h0, Int.pow_succ]

/-! ### 5. Concrete Verified Iconic Pell Fundamental Units (D = 2, 5, 13, 29, 61, 109) -/

/-- Theorem 18: Verified D = 2 negative and positive Pell fundamental units. -/
theorem pell_d2_neg_and_pos :
    (1 : Int) ^ 2 - 2 * 1 ^ 2 = -1 ∧ (3 : Int) ^ 2 - 2 * 2 ^ 2 = 1 := by
  decide

/-- Theorem 19: Verified D = 5 negative and positive Pell fundamental units. -/
theorem pell_d5_neg_and_pos :
    (2 : Int) ^ 2 - 5 * 1 ^ 2 = -1 ∧ (9 : Int) ^ 2 - 5 * 4 ^ 2 = 1 := by
  decide

/-- Theorem 20: Verified D = 13 (L=5) negative and positive Pell fundamental units. -/
theorem pell_d13_neg_and_pos :
    (18 : Int) ^ 2 - 13 * 5 ^ 2 = -1 ∧ (649 : Int) ^ 2 - 13 * 180 ^ 2 = 1 := by
  decide

/-- Theorem 21: Verified D = 29 (L=5) negative and positive Pell fundamental units. -/
theorem pell_d29_neg_and_pos :
    (70 : Int) ^ 2 - 29 * 13 ^ 2 = -1 ∧ (9801 : Int) ^ 2 - 29 * 1820 ^ 2 = 1 := by
  decide

/-- Theorem 22: Verified iconic D = 61 (L=11) negative and positive Pell fundamental units. -/
theorem pell_d61_iconic_neg_and_pos :
    (29718 : Int) ^ 2 - 61 * 3805 ^ 2 = -1 ∧
    (1766319049 : Int) ^ 2 - 61 * 226153980 ^ 2 = 1 := by
  have hneg : (29718 : Int) ^ 2 - 61 * 3805 ^ 2 = -1 := by decide
  refine ⟨hneg, ?_⟩
  have hpos := neg_pell_square_is_pos_pell 61 29718 3805 hneg
  have hx : (29718 : Int) ^ 2 + 61 * 3805 ^ 2 = 1766319049 := by decide
  have hy : 2 * (29718 : Int) * 3805 = 226153980 := by decide
  rw [hx, hy] at hpos
  exact hpos

/-- Theorem 21: Verified iconic D = 109 (L=15) negative and positive Pell fundamental units. -/
theorem pell_d109_iconic_neg_and_pos :
    (8890182 : Int) ^ 2 - 109 * 851525 ^ 2 = -1 ∧
    (158070671986249 : Int) ^ 2 - 109 * 15140424455100 ^ 2 = 1 := by
  have hneg : (8890182 : Int) ^ 2 - 109 * 851525 ^ 2 = -1 := by decide
  refine ⟨hneg, ?_⟩
  have hpos := neg_pell_square_is_pos_pell 109 8890182 851525 hneg
  have hx : (8890182 : Int) ^ 2 + 109 * 851525 ^ 2 = 158070671986249 := by decide
  have hy : 2 * (8890182 : Int) * 851525 = 15140424455100 := by decide
  rw [hx, hy] at hpos
  exact hpos

/-! ### 6. Structural Broken-Model Negative Controls (5 neg_ctrl_* theorems) -/

/-- Theorem 22 (Negative Control 1): x^2 - 3 y^2 = -1 is universally unsolvable over ℤ. -/
theorem neg_ctrl_d3_no_neg_pell : ∀ x y : Int, x ^ 2 - 3 * y ^ 2 ≠ -1 :=
  neg_pell_no_div3 3 ⟨1, rfl⟩

/-- Theorem 23 (Negative Control 2): x^2 - 4 y^2 = -1 is universally unsolvable over ℤ. -/
theorem neg_ctrl_d4_no_neg_pell : ∀ x y : Int, x ^ 2 - 4 * y ^ 2 ≠ -1 :=
  neg_pell_no_div4 4 ⟨1, rfl⟩

/-- Theorem 24 (Negative Control 3): x^2 - 7 y^2 = -1 is universally unsolvable over ℤ. -/
theorem neg_ctrl_d7_no_neg_pell : ∀ x y : Int, x ^ 2 - 7 * y ^ 2 ≠ -1 :=
  neg_pell_no_div7 7 ⟨1, rfl⟩

/-- Theorem 25 (Negative Control 4): Corrupting b ↦ b + 2 on any reduced form (b > 0) strictly breaks Δ. -/
theorem neg_ctrl_corrupt_b_breaks_disc (a b c : Int) (hb : 0 < b) :
    qfDisc a (b + 2) c ≠ qfDisc a b c := by
  unfold qfDisc
  grind

/-- Theorem 26 (Negative Control 5): Scaling a form by det=2 (2a, 2b, 2c) strictly breaks any non-zero Δ. -/
theorem neg_ctrl_det2_breaks_disc (a b c : Int) (hΔ : qfDisc a b c ≠ 0) :
    qfDisc (2 * a) (2 * b) (2 * c) ≠ qfDisc a b c := by
  unfold qfDisc at *
  grind

end PellCfClassNumberLaw

-- Axiom audit across ALL 28 theorems (must show only standard core axioms, 0 sorryAx)
#print axioms PellCfClassNumberLaw.pell_norm_mul
#print axioms PellCfClassNumberLaw.pell_norm_conj
#print axioms PellCfClassNumberLaw.neg_pell_square_is_pos_pell
#print axioms PellCfClassNumberLaw.pos_pell_mul_closed
#print axioms PellCfClassNumberLaw.neg_pell_cube_is_neg_pell
#print axioms PellCfClassNumberLaw.neg_pell_no_nonres_divisor
#print axioms PellCfClassNumberLaw.neg_pell_no_div4
#print axioms PellCfClassNumberLaw.neg_pell_no_div3
#print axioms PellCfClassNumberLaw.neg_pell_no_div7
#print axioms PellCfClassNumberLaw.neg_pell_no_div11
#print axioms PellCfClassNumberLaw.qf_rho_preserves_disc
#print axioms PellCfClassNumberLaw.qf_sl2_general_preserves_disc
#print axioms PellCfClassNumberLaw.qf_neg_form_same_disc
#print axioms PellCfClassNumberLaw.qf_swap_ac_same_disc
#print axioms PellCfClassNumberLaw.cf_step_det_flip
#print axioms PellCfClassNumberLaw.cf_convergent_det_run
#print axioms PellCfClassNumberLaw.cf_convergent_det_std
#print axioms PellCfClassNumberLaw.pell_d2_neg_and_pos
#print axioms PellCfClassNumberLaw.pell_d5_neg_and_pos
#print axioms PellCfClassNumberLaw.pell_d13_neg_and_pos
#print axioms PellCfClassNumberLaw.pell_d29_neg_and_pos
#print axioms PellCfClassNumberLaw.pell_d61_iconic_neg_and_pos
#print axioms PellCfClassNumberLaw.pell_d109_iconic_neg_and_pos
#print axioms PellCfClassNumberLaw.neg_ctrl_d3_no_neg_pell
#print axioms PellCfClassNumberLaw.neg_ctrl_d4_no_neg_pell
#print axioms PellCfClassNumberLaw.neg_ctrl_d7_no_neg_pell
#print axioms PellCfClassNumberLaw.neg_ctrl_corrupt_b_breaks_disc
#print axioms PellCfClassNumberLaw.neg_ctrl_det2_breaks_disc
