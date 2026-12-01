/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/WaringSumsOfPowersLaw.lean -- Lean 4.36.0 Formal Proofs for
The Pure-Omega Waring g(k)/G(k) Sums-of-Powers, Legendre Three-Square,
& Dickson Cube Census Collider (Milestone Paper #54, Omega Principia).

Zero sorry, zero native_decide, standard core axioms only
[propext, Classical.choice, Quot.sound], #print axioms on ALL 28 theorems,
6 structural broken-model negative controls (neg_ctrl_*).
-/

namespace WaringSumsOfPowersLaw

/-- Sum of fourth powers of a list of integers. -/
def sumFourthZ : List Int → Int
  | [] => 0
  | x :: xs => x ^ 4 + sumFourthZ xs

/-- Sum of cubes of a list of natural numbers. -/
def sumCubesN : List Nat → Nat
  | [] => 0
  | x :: xs => x ^ 3 + sumCubesN xs

/-- Sum of fourth powers of a list of natural numbers. -/
def sumFourthN : List Nat → Nat
  | [] => 0
  | x :: xs => x ^ 4 + sumFourthN xs

/- =========================================================================
   1. UNIVERSAL MULTIPLICATIVE SUM-OF-SQUARES IDENTITIES (OVER Z)
   ========================================================================= -/

/-- Theorem 1: Universal Brahmagupta-Fibonacci Two-Square Identity over Z. -/
theorem brahmagupta_two_square_identity (a b c d : Int) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  grind

/-- Theorem 2: Universal Euler Four-Square Multiplicativity Identity over Z. -/
theorem euler_four_square_identity (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) =
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 +
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 +
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 +
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2 := by
  grind

/- =========================================================================
   2. UNIVERSAL LEGENDRE THREE-SQUARE OBSTRUCTION (4^e (8m + 7))
   ========================================================================= -/

/-- Theorem 3: Every integer square mod 8 lies in {0, 1, 4}. -/
theorem sq_mod8_cases (x : Int) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hpow : x ^ 2 = x * x := by grind
  rw [hpow, Int.mul_emod]
  have hr : 0 ≤ x % 8 ∧ x % 8 < 8 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
  have hcases : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Theorem 4: No integer congruent to 7 mod 8 is a sum of three integer squares. -/
theorem three_squares_ne_7mod8 (a b c m : Int) :
    a ^ 2 + b ^ 2 + c ^ 2 ≠ 8 * m + 7 := by
  intro heq
  have ha := sq_mod8_cases a
  have hb := sq_mod8_cases b
  have hc := sq_mod8_cases c
  omega

/-- Theorem 5: 2-adic descent: if 4 divides a^2 + b^2 + c^2, then a, b, c are all even. -/
theorem three_squares_div4_descent (a b c : Int)
    (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by
  have ha8 := sq_mod8_cases a
  have hb8 := sq_mod8_cases b
  have hc8 := sq_mod8_cases c
  have h2sq : ∀ x : Int, x ^ 2 % 4 = 0 → x % 2 = 0 := by
    intro x hx
    have hpow : x ^ 2 = x * x := by grind
    have hm : (x ^ 2) % 2 = 0 := by omega
    rw [hpow, Int.mul_emod] at hm
    have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hr with h0 | h1
    · exact h0
    · rw [h1] at hm; omega
  exact ⟨h2sq a (by omega), h2sq b (by omega), h2sq c (by omega)⟩

/-- Theorem 6: Universal Legendre Three-Square Obstruction Theorem:
    For all e : Nat and all a b c m : Int, a^2 + b^2 + c^2 != 4^e * (8*m + 7). -/
theorem three_squares_ne_4a_8b7 :
    ∀ e : Nat, ∀ a b c m : Int, a ^ 2 + b ^ 2 + c ^ 2 ≠ (4 : Int) ^ e * (8 * m + 7)
  | 0, a, b, c, m => by
    simp only [Int.pow_zero, Int.one_mul]
    exact three_squares_ne_7mod8 a b c m
  | e + 1, a, b, c, m => by
    intro heq
    have h4 : (4 : Int) ^ (e + 1) * (8 * m + 7) = 4 * ((4 : Int) ^ e * (8 * m + 7)) := by
      rw [Int.pow_succ]; grind
    rw [h4] at heq
    have hdiv4 : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := by omega
    have ⟨ha, hb, hc⟩ := three_squares_div4_descent a b c hdiv4
    have ha2 : a ^ 2 = 4 * ((a / 2) ^ 2) := by
      have h1 : a = 2 * (a / 2) := by omega
      grind
    have hb2 : b ^ 2 = 4 * ((b / 2) ^ 2) := by
      have h1 : b = 2 * (b / 2) := by omega
      grind
    have hc2 : c ^ 2 = 4 * ((c / 2) ^ 2) := by
      have h1 : c = 2 * (c / 2) := by omega
      grind
    have hdesc : (a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2 = (4 : Int) ^ e * (8 * m + 7) := by
      omega
    exact three_squares_ne_4a_8b7 e (a / 2) (b / 2) (c / 2) m hdesc

/- =========================================================================
   3. UNIVERSAL MORDELL SIGNED THREE-CUBES MOD-9 OBSTRUCTION
   ========================================================================= -/

private theorem int_pow_emod (x : Int) (n : Nat) (m : Int) :
    x ^ n % m = (x % m) ^ n % m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, Int.mul_emod ((x % m) ^ k) (x % m) m, Int.emod_emod]

/-- Theorem 7: Every integer cube mod 9 lies in {0, 1, 8}. -/
theorem cube_mod9_cases (x : Int) :
    x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have hmod : x ^ 3 % 9 = ((x % 9) ^ 3) % 9 := int_pow_emod x 3 9
  rw [hmod]
  have hr : 0 ≤ x % 9 ∧ x % 9 < 9 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
  have hcases : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
      x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Theorem 8: Universal Mordell Three-Cubes Obstruction:
    No integer congruent to 4 or 5 mod 9 is a sum of 3 integer cubes (positive or negative). -/
theorem three_cubes_ne_4_or_5_mod9 (a b c : Int) :
    (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 4 ∧ (a ^ 3 + b ^ 3 + c ^ 3) % 9 ≠ 5 := by
  have ha := cube_mod9_cases a
  have hb := cube_mod9_cases b
  have hc := cube_mod9_cases c
  omega

/- =========================================================================
   4. UNIVERSAL FOURTH-POWER MOD-16 OBSTRUCTION & WARING LOWER BOUNDS
   ========================================================================= -/

/-- Theorem 9: Every integer fourth power mod 16 lies in {0, 1}. -/
theorem fourth_power_mod16_cases (x : Int) :
    x ^ 4 % 16 = 0 ∨ x ^ 4 % 16 = 1 := by
  have hmod : x ^ 4 % 16 = ((x % 16) ^ 4) % 16 := int_pow_emod x 4 16
  rw [hmod]
  have hr : 0 ≤ x % 16 ∧ x % 16 < 16 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
  have hcases : x % 16 = 0 ∨ x % 16 = 1 ∨ x % 16 = 2 ∨ x % 16 = 3 ∨ x % 16 = 4 ∨
      x % 16 = 5 ∨ x % 16 = 6 ∨ x % 16 = 7 ∨ x % 16 = 8 ∨ x % 16 = 9 ∨ x % 16 = 10 ∨
      x % 16 = 11 ∨ x % 16 = 12 ∨ x % 16 = 13 ∨ x % 16 = 14 ∨ x % 16 = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> decide

/-- Theorem 10: A sum of r integer fourth powers with r < 16 has residue mod 16 at most r. -/
theorem fourth_power_sum_mod16_le_len :
    ∀ L : List Int, L.length < 16 → sumFourthZ L % 16 ≤ (L.length : Int)
  | [], _ => by simp [sumFourthZ]
  | x :: xs, hlen => by
    simp only [sumFourthZ, List.length_cons] at *
    have hxs := fourth_power_sum_mod16_le_len xs (by omega)
    have hx := fourth_power_mod16_cases x
    have hnn : 0 ≤ sumFourthZ xs % 16 := Int.emod_nonneg _ (by decide)
    omega

/-- Theorem 11: Any representation of 16*k + 15 as a sum of integer fourth powers requires >= 15 terms. -/
theorem fifteen_mod16_needs_15_fourth_powers (L : List Int) (k : Int)
    (heq : sumFourthZ L = 16 * k + 15) : 15 ≤ L.length := by
  cases Nat.lt_or_ge L.length 15 with
  | inl hlt =>
    have hle := fourth_power_sum_mod16_le_len L (by omega)
    omega
  | inr hge => exact hge

/-- Theorem 12: If a sum of <= 15 integer fourth powers is divisible by 16, every summand is even. -/
theorem fourth_powers_div16_all_even :
    ∀ L : List Int, L.length ≤ 15 → sumFourthZ L % 16 = 0 → ∀ x ∈ L, x % 2 = 0
  | [], _, _, _, hx => by cases hx
  | x :: xs, hlen, hdiv, y, hy => by
    simp only [sumFourthZ, List.length_cons] at hlen hdiv
    have hxs_le : sumFourthZ xs % 16 ≤ (xs.length : Int) :=
      fourth_power_sum_mod16_le_len xs (by omega)
    have hxs_nn : 0 ≤ sumFourthZ xs % 16 := Int.emod_nonneg _ (by decide)
    have hx16 := fourth_power_mod16_cases x
    have hx0 : x ^ 4 % 16 = 0 := by omega
    have hxs0 : sumFourthZ xs % 16 = 0 := by omega
    have hxeven : x % 2 = 0 := by
      have hm2 : (x ^ 4) % 2 = 0 := by omega
      rw [int_pow_emod x 4 2] at hm2
      have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hr with h0 | h1
      · exact h0
      · rw [h1] at hm2; omega
    cases hy with
    | head => exact hxeven
    | tail _ hmem => exact fourth_powers_div16_all_even xs (by omega) hxs0 y hmem

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem int_fourth_nonneg (x : Int) : 0 ≤ x ^ 4 := by
  have hp : x ^ 4 = (x * x) * (x * x) := by grind
  rw [hp]
  exact int_sq_nonneg (x * x)

private theorem sumFourthZ_map_div2 :
    ∀ L : List Int, (∀ x ∈ L, x % 2 = 0) →
      sumFourthZ L = 16 * sumFourthZ (L.map (fun x => x / 2))
  | [], _ => by simp [sumFourthZ]
  | x :: xs, hev => by
    simp only [List.map_cons, sumFourthZ]
    have hx : x % 2 = 0 := hev x (List.mem_cons_self ..)
    have hx4 : x ^ 4 = 16 * ((x / 2) ^ 4) := by
      have h1 : x = 2 * (x / 2) := by omega
      grind
    have hxs := sumFourthZ_map_div2 xs (fun y hy => hev y (List.mem_cons_of_mem x hy))
    omega

private theorem sumFourthZ_nonneg : ∀ L : List Int, 0 ≤ sumFourthZ L
  | [] => by simp [sumFourthZ]
  | x :: xs => by
    simp only [sumFourthZ]
    have h1 := int_fourth_nonneg x
    have h2 := sumFourthZ_nonneg xs
    omega

private theorem int_fourth_ge_81_of_abs_ge_3 (x : Int) (h : x ≤ -3 ∨ 3 ≤ x) : 81 ≤ x ^ 4 := by
  have hp : x ^ 4 = (x * x) * (x * x) := by grind
  rw [hp]
  have h9 : 9 ≤ x * x := by
    rcases h with hle | hge
    · have hn : 3 ≤ -x := by omega
      have hmul : 3 * 3 ≤ (-x) * (-x) := Int.mul_le_mul hn hn (by decide) (by omega)
      have heq : (-x) * (-x) = x * x := by grind
      omega
    · exact Int.mul_le_mul hge hge (by decide) (by omega)
  exact Int.mul_le_mul h9 h9 (by decide) (by omega)

private theorem sumFourthZ_mem_le :
    ∀ L : List Int, ∀ x ∈ L, x ^ 4 ≤ sumFourthZ L
  | [], _, hx => by cases hx
  | y :: ys, x, hx => by
    simp only [sumFourthZ]
    have hy0 := int_fourth_nonneg y
    have hys0 := sumFourthZ_nonneg ys
    cases hx with
    | head => omega
    | tail _ hmem =>
      have ih := sumFourthZ_mem_le ys x hmem
      omega

private theorem sumFourthZ_all_odd_of_len_eq_mod16 :
    ∀ L : List Int, L.length < 16 → sumFourthZ L % 16 = (L.length : Int) →
      ∀ x ∈ L, x % 2 ≠ 0
  | [], _, _, _, hx => by cases hx
  | x :: xs, hlen, hmod, y, hy => by
    simp only [sumFourthZ, List.length_cons] at hlen hmod
    have hxs_le := fourth_power_sum_mod16_le_len xs (by omega)
    have hxs_nn : 0 ≤ sumFourthZ xs % 16 := Int.emod_nonneg _ (by decide)
    have hx16 := fourth_power_mod16_cases x
    have hx1 : x ^ 4 % 16 = 1 := by omega
    have hxs_eq : sumFourthZ xs % 16 = (xs.length : Int) := by omega
    have hxodd : x % 2 ≠ 0 := by
      intro heven
      have h1 : x = 2 * (x / 2) := by omega
      have hx4 : x ^ 4 = 16 * ((x / 2) ^ 4) := by grind
      omega
    cases hy with
    | head => exact hxodd
    | tail _ hmem => exact sumFourthZ_all_odd_of_len_eq_mod16 xs (by omega) hxs_eq y hmem

private theorem sumFourthZ_of_odd_le_31 :
    ∀ L : List Int, (∀ x ∈ L, x ^ 4 ≤ 31) → (∀ x ∈ L, x % 2 ≠ 0) →
      sumFourthZ L = (L.length : Int)
  | [], _, _ => by simp [sumFourthZ]
  | x :: xs, hle, hodd => by
    simp only [sumFourthZ, List.length_cons]
    have hxle : x ^ 4 ≤ 31 := hle x (List.mem_cons_self ..)
    have hxodd : x % 2 ≠ 0 := hodd x (List.mem_cons_self ..)
    have hxsmall : -2 ≤ x ∧ x ≤ 2 := by
      have htri : x ≤ -3 ∨ (-2 ≤ x ∧ x ≤ 2) ∨ 3 ≤ x := by omega
      rcases htri with hlt | hmid | hgt
      · have h81 := int_fourth_ge_81_of_abs_ge_3 x (Or.inl hlt); omega
      · exact hmid
      · have h81 := int_fourth_ge_81_of_abs_ge_3 x (Or.inr hgt); omega
    have hx1 : x = 1 ∨ x = -1 := by omega
    have hx4 : x ^ 4 = 1 := by rcases hx1 with rfl | rfl <;> decide
    have hxs := sumFourthZ_of_odd_le_31 xs
      (fun y hy => hle y (List.mem_cons_of_mem x hy))
      (fun y hy => hodd y (List.mem_cons_of_mem x hy))
    omega

/-- Theorem 13: Universal G(4) >= 16 Proof:
    For EVERY a : Nat, 16^a * 31 cannot be written as a sum of <= 15 integer fourth powers! -/
theorem waring_16pow_31_needs_16_fourth_powers :
    ∀ a : Nat, ∀ L : List Int, L.length ≤ 15 → sumFourthZ L ≠ (16 : Int) ^ a * 31
  | 0, L, hlen => by
    simp only [Int.pow_zero, Int.one_mul]
    intro heq
    have h15 : 15 ≤ L.length := fifteen_mod16_needs_15_fourth_powers L 1 (by omega)
    have heq15 : L.length = 15 := by omega
    have hmod15 : sumFourthZ L % 16 = (L.length : Int) := by omega
    have hall_odd := sumFourthZ_all_odd_of_len_eq_mod16 L (by omega) hmod15
    have hall_le : ∀ x ∈ L, x ^ 4 ≤ 31 := by
      intro x hx
      have := sumFourthZ_mem_le L x hx
      omega
    have hsum15 := sumFourthZ_of_odd_le_31 L hall_le hall_odd
    omega
  | a + 1, L, hlen => by
    intro heq
    have h16 : (16 : Int) ^ (a + 1) * 31 = 16 * ((16 : Int) ^ a * 31) := by
      rw [Int.pow_succ]; grind
    rw [h16] at heq
    have hdiv : sumFourthZ L % 16 = 0 := by omega
    have hall_even := fourth_powers_div16_all_even L hlen hdiv
    have hscale := sumFourthZ_map_div2 L hall_even
    have hdesc : sumFourthZ (L.map (fun x => x / 2)) = (16 : Int) ^ a * 31 := by omega
    have hlen2 : (L.map (fun x => x / 2)).length ≤ 15 := by simp [hlen]
    exact waring_16pow_31_needs_16_fourth_powers a (L.map (fun x => x / 2)) hlen2 hdesc

/- =========================================================================
   5. UNIVERSAL WARING g(3) >= 9 (n = 23) AND g(4) >= 19 (n = 79) PROOFS
   ========================================================================= -/

private theorem nat_cube_ge_27 (x : Nat) (h : 3 ≤ x) : 27 ≤ x ^ 3 := by
  have hp : x ^ 3 = x * x * x := by grind
  rw [hp]
  have h9 : 9 ≤ x * x := Nat.mul_le_mul h h
  exact Nat.mul_le_mul h9 h

private theorem count_eights_cubes :
    ∀ L : List Nat, (∀ x ∈ L, x ≤ 2) →
      ∃ q r : Nat, q + r ≤ L.length ∧ sumCubesN L = 8 * q + r
  | [], _ => ⟨0, 0, by simp, by simp [sumCubesN]⟩
  | x :: xs, hle => by
    have hx : x ≤ 2 := hle x (List.mem_cons_self ..)
    have ⟨q, r, hqr, hsum⟩ := count_eights_cubes xs (fun y hy => hle y (List.mem_cons_of_mem x hy))
    simp only [sumCubesN, List.length_cons]
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨q, r, by omega, by omega⟩
    · exact ⟨q, r + 1, by omega, by omega⟩
    · exact ⟨q + 1, r, by omega, by omega⟩

private theorem sumCubesN_mem_le : ∀ L : List Nat, ∀ x ∈ L, x ^ 3 ≤ sumCubesN L
  | [], _, hx => by cases hx
  | y :: ys, x, hx => by
    simp only [sumCubesN]
    cases hx with
    | head => omega
    | tail _ hmem =>
      have := sumCubesN_mem_le ys x hmem
      omega

/-- Theorem 14: Universal g(3) >= 9 Proof:
    No list of <= 8 non-negative cubes sums to 23. -/
theorem waring_23_needs_9_cubes (L : List Nat) (hsum : sumCubesN L = 23) :
    9 ≤ L.length := by
  have hle2 : ∀ x ∈ L, x ≤ 2 := by
    intro x hx
    have hsplit : x ≤ 2 ∨ 3 ≤ x := by omega
    rcases hsplit with h | hgt
    · exact h
    · have h27 := nat_cube_ge_27 x hgt
      have hmem := sumCubesN_mem_le L x hx
      omega
  have ⟨q, r, hqr, hdecomp⟩ := count_eights_cubes L hle2
  omega

private theorem nat_fourth_ge_81 (x : Nat) (h : 3 ≤ x) : 81 ≤ x ^ 4 := by
  have hp : x ^ 4 = (x * x) * (x * x) := by grind
  rw [hp]
  have h9 : 9 ≤ x * x := Nat.mul_le_mul h h
  exact Nat.mul_le_mul h9 h9

private theorem count_sixteens_fourth :
    ∀ L : List Nat, (∀ x ∈ L, x ≤ 2) →
      ∃ q r : Nat, q + r ≤ L.length ∧ sumFourthN L = 16 * q + r
  | [], _ => ⟨0, 0, by simp, by simp [sumFourthN]⟩
  | x :: xs, hle => by
    have hx : x ≤ 2 := hle x (List.mem_cons_self ..)
    have ⟨q, r, hqr, hsum⟩ := count_sixteens_fourth xs (fun y hy => hle y (List.mem_cons_of_mem x hy))
    simp only [sumFourthN, List.length_cons]
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨q, r, by omega, by omega⟩
    · exact ⟨q, r + 1, by omega, by omega⟩
    · exact ⟨q + 1, r, by omega, by omega⟩

private theorem sumFourthN_mem_le : ∀ L : List Nat, ∀ x ∈ L, x ^ 4 ≤ sumFourthN L
  | [], _, hx => by cases hx
  | y :: ys, x, hx => by
    simp only [sumFourthN]
    cases hx with
    | head => omega
    | tail _ hmem =>
      have := sumFourthN_mem_le ys x hmem
      omega

/-- Theorem 15: Universal g(4) >= 19 Proof:
    No list of <= 18 non-negative fourth powers sums to 79. -/
theorem waring_79_needs_19_fourth_powers (L : List Nat) (hsum : sumFourthN L = 79) :
    19 ≤ L.length := by
  have hle2 : ∀ x ∈ L, x ≤ 2 := by
    intro x hx
    have hsplit : x ≤ 2 ∨ 3 ≤ x := by omega
    rcases hsplit with h | hgt
    · exact h
    · have h81 := nat_fourth_ge_81 x hgt
      have hmem := sumFourthN_mem_le L x hx
      omega
  have ⟨q, r, hqr, hdecomp⟩ := count_sixteens_fourth L hle2
  omega

/- =========================================================================
   6. KERNEL-VERIFIED EXTREMAL WITNESS DECOMPOSITIONS
   ========================================================================= -/

/-- Theorem 16: Exact 9-cube witness for n = 23. -/
theorem witness_23_nine_cubes :
    sumCubesN [2, 2, 1, 1, 1, 1, 1, 1, 1] = 23 ∧
    ([2, 2, 1, 1, 1, 1, 1, 1, 1] : List Nat).length = 9 := by
  decide

/-- Theorem 17: Exact 9-cube witness for n = 239 (largest 9-cube exception). -/
theorem witness_239_nine_cubes :
    sumCubesN [4, 4, 3, 3, 3, 3, 1, 1, 1] = 239 ∧
    ([4, 4, 3, 3, 3, 3, 1, 1, 1] : List Nat).length = 9 := by
  decide

/-- Theorem 18: Exact 8-cube witness for n = 454 (largest 8-cube exception). -/
theorem witness_454_eight_cubes :
    sumCubesN [5, 4, 4, 4, 4, 4, 2, 1] = 454 ∧
    ([5, 4, 4, 4, 4, 4, 2, 1] : List Nat).length = 8 := by
  decide

/-- Theorem 19: Exact 7-cube witness for n = 8,042 (largest 7-cube exception). -/
theorem witness_8042_seven_cubes :
    sumCubesN [19, 10, 4, 4, 3, 3, 1] = 8042 ∧
    ([19, 10, 4, 4, 3, 3, 1] : List Nat).length = 7 := by
  decide

/-- Theorem 20: Exact 19-fourth-power witness for n = 79. -/
theorem witness_79_nineteen_fourth_powers :
    sumFourthN [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 79 ∧
    ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List Nat).length = 19 := by
  decide

/-- Theorem 21: Exact 19-fourth-power witness for n = 559 (largest 19-fourth-power exception). -/
theorem witness_559_nineteen_fourth_powers :
    sumFourthN [4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] = 559 ∧
    ([4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List Nat).length = 19 := by
  decide

/-- Theorem 22: Exact 17-fourth-power witness for n = 13,792 (largest 17-fourth-power exception). -/
theorem witness_13792_seventeen_fourth_powers :
    sumFourthN [8, 8, 8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] = 13792 ∧
    ([8, 8, 8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List Nat).length = 17 := by
  decide

/- =========================================================================
   7. STRUCTURAL BROKEN-MODEL NEGATIVE CONTROLS (6/6)
   ========================================================================= -/

/-- Theorem 23 (Negative Control 1): 7 is NOT a sum of three integer squares. -/
theorem neg_ctrl_7_not_three_squares :
    ¬ ∃ a b c : Int, a ^ 2 + b ^ 2 + c ^ 2 = 7 := by
  rintro ⟨a, b, c, h⟩
  exact three_squares_ne_7mod8 a b c 0 (by omega)

/-- Theorem 24 (Negative Control 2): 28 = 4^1 * 7 is NOT a sum of three integer squares. -/
theorem neg_ctrl_28_not_three_squares :
    ¬ ∃ a b c : Int, a ^ 2 + b ^ 2 + c ^ 2 = 28 := by
  rintro ⟨a, b, c, h⟩
  exact three_squares_ne_4a_8b7 1 a b c 0 (by omega)

/-- Theorem 25 (Negative Control 3): 4 is NOT a sum of three integer cubes (signed or unsigned). -/
theorem neg_ctrl_4_not_three_cubes :
    ¬ ∃ a b c : Int, a ^ 3 + b ^ 3 + c ^ 3 = 4 := by
  rintro ⟨a, b, c, h⟩
  have ⟨h4, _⟩ := three_cubes_ne_4_or_5_mod9 a b c
  omega

/-- Theorem 26 (Negative Control 4): 5 is NOT a sum of three integer cubes (signed or unsigned). -/
theorem neg_ctrl_5_not_three_cubes :
    ¬ ∃ a b c : Int, a ^ 3 + b ^ 3 + c ^ 3 = 5 := by
  rintro ⟨a, b, c, h⟩
  have ⟨_, h5⟩ := three_cubes_ne_4_or_5_mod9 a b c
  omega

/-- Theorem 27 (Negative Control 5): 23 is NOT a sum of 8 non-negative cubes. -/
theorem neg_ctrl_23_not_eight_nat_cubes :
    ¬ ∃ L : List Nat, L.length ≤ 8 ∧ sumCubesN L = 23 := by
  rintro ⟨L, hlen, hsum⟩
  have h9 := waring_23_needs_9_cubes L hsum
  omega

/-- Theorem 28 (Negative Control 6): 31 is NOT a sum of 15 integer fourth powers. -/
theorem neg_ctrl_31_not_fifteen_fourth_powers :
    ¬ ∃ L : List Int, L.length ≤ 15 ∧ sumFourthZ L = 31 := by
  rintro ⟨L, hlen, hsum⟩
  exact waring_16pow_31_needs_16_fourth_powers 0 L hlen (by simpa using hsum)

/- =========================================================================
   8. AXIOM AUDIT (#print axioms on ALL 28 theorems)
   ========================================================================= -/
#print axioms brahmagupta_two_square_identity
#print axioms euler_four_square_identity
#print axioms sq_mod8_cases
#print axioms three_squares_ne_7mod8
#print axioms three_squares_div4_descent
#print axioms three_squares_ne_4a_8b7
#print axioms cube_mod9_cases
#print axioms three_cubes_ne_4_or_5_mod9
#print axioms fourth_power_mod16_cases
#print axioms fourth_power_sum_mod16_le_len
#print axioms fifteen_mod16_needs_15_fourth_powers
#print axioms fourth_powers_div16_all_even
#print axioms waring_16pow_31_needs_16_fourth_powers
#print axioms waring_23_needs_9_cubes
#print axioms waring_79_needs_19_fourth_powers
#print axioms witness_23_nine_cubes
#print axioms witness_239_nine_cubes
#print axioms witness_454_eight_cubes
#print axioms witness_8042_seven_cubes
#print axioms witness_79_nineteen_fourth_powers
#print axioms witness_559_nineteen_fourth_powers
#print axioms witness_13792_seventeen_fourth_powers
#print axioms neg_ctrl_7_not_three_squares
#print axioms neg_ctrl_28_not_three_squares
#print axioms neg_ctrl_4_not_three_cubes
#print axioms neg_ctrl_5_not_three_cubes
#print axioms neg_ctrl_23_not_eight_nat_cubes
#print axioms neg_ctrl_31_not_fifteen_fourth_powers

end WaringSumsOfPowersLaw
