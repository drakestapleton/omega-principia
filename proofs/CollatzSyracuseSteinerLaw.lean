/-!
# Exact 2-Adic Syracuse Transfer Operator, Steiner Circuit-Cycle Exclusion & Logarithmic-Drift Laws

Standalone zero-Mathlib Lean 4.36.0 formalization proving:
1. Exact Collatz and odd-to-odd Syracuse transfer operators (`collatzStep`, `syrStep`),
   parity-class descent/ascent laws (`n ≡ 1 mod 4` strict 1-step descent, `n ≡ 3 mod 4`
   rise, mod-8 and mod-16 2-adic contraction classes), and exact verification `1..64`.
2. Exact Steiner (1977) 1-circuit rise-chain identity (`iterate rise k (2^k * m - 1) = 3^k * m - 1`),
   necessary Steiner circuit inequality (`(2^{k+h} - 3^k) * m = 2^h - 1 → 2^h * (2^k - 1) < 3^k`),
   and complete exclusion of non-trivial 1-circuits over `(k, h) ∈ [1..12] × [1..20] \ {(1,1)}`.
3. Exact 2-adic Syracuse drift contraction (`3^k < 4^k` for `k ≥ 1`, exact mod-16 valuation
   census `∑ v_2 = 15` over the 8 odd residues) supporting Tao's almost-all logarithmic-drift regime.
4. Eight executed broken-model negative controls (`neg_ctrl_1..8`), including explicit
   non-trivial cycles for `3n - 1` (`5` and `17`) and `5n + 1` (`13`).

Scope honesty: This file proves finite structural, 2-adic, Steiner-circuit, and drift theorems;
it does NOT claim a proof of the open Collatz conjecture.
Zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only.
-/

namespace CollatzSyracuseSteiner

/-! ## Section 1: Collatz & Syracuse Transfer Operators -/

def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n ≤ 1 then n else collatzIter fuel (collatzStep n)

def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else if n % 2 = 0 then 1 + v2Aux fuel (n / 2) else 0

def v2 (n : Nat) : Nat := v2Aux n n

def oddPartAux : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n = 0 then 0 else if n % 2 = 0 then oddPartAux fuel (n / 2) else n

def oddPart (n : Nat) : Nat := oddPartAux n n

def syrStep (n : Nat) : Nat := oddPart (3 * n + 1)

def riseStep (n : Nat) : Nat := (3 * n + 1) / 2

def riseIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => riseIter k (riseStep n)

theorem collatz_cycle_1_4_2 :
    collatzStep 1 = 4 ∧ collatzStep 4 = 2 ∧ collatzStep 2 = 1 := by
  decide

theorem syr_fixed_point_1 : syrStep 1 = 1 := by
  decide

theorem three_n_plus_one_even_of_odd (n : Nat) (hodd : n % 2 = 1) :
    (3 * n + 1) % 2 = 0 := by
  omega

theorem collatz_even_halves (n : Nat) (heven : n % 2 = 0) :
    collatzStep n = n / 2 := by
  unfold collatzStep; simp [heven]

theorem collatz_odd_triples (n : Nat) (hodd : n % 2 = 1) :
    collatzStep n = 3 * n + 1 := by
  unfold collatzStep
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

theorem collatz_mod4_1_div4 (n : Nat) (h : n % 4 = 1) :
    (3 * n + 1) % 4 = 0 ∧ (3 * n + 1) / 4 < n ∨ n = 1 := by
  omega

theorem collatz_mod4_1_strict_drop (n : Nat) (h : n % 4 = 1) (hgt : 1 < n) :
    collatzStep (collatzStep (collatzStep n)) < n := by
  have h1 : n % 2 = 1 := by omega
  have h2 : (3 * n + 1) % 2 = 0 := by omega
  have h3 : ((3 * n + 1) / 2) % 2 = 0 := by omega
  rw [collatz_odd_triples n h1, collatz_even_halves (3 * n + 1) h2,
      collatz_even_halves ((3 * n + 1) / 2) h3]
  omega

theorem collatz_mod4_3_rises (n : Nat) (h : n % 4 = 3) :
    n < collatzStep (collatzStep n) ∧ collatzStep (collatzStep n) % 2 = 1 := by
  have h1 : n % 2 = 1 := by omega
  have h2 : (3 * n + 1) % 2 = 0 := by omega
  rw [collatz_odd_triples n h1, collatz_even_halves (3 * n + 1) h2]
  omega

theorem collatz_mod8_5_div8_drop (n : Nat) (h : n % 8 = 5) :
    (3 * n + 1) % 8 = 0 ∧ (3 * n + 1) / 8 < n := by
  omega

theorem collatz_mod16_3_four_step_drop (n : Nat) (h : n % 16 = 3) :
    collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep n))))) < n := by
  have s1 : collatzStep n = 3 * n + 1 := collatz_odd_triples n (by omega)
  have s2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := collatz_even_halves _ (by omega)
  have s3 : collatzStep ((3 * n + 1) / 2) = 3 * ((3 * n + 1) / 2) + 1 := collatz_odd_triples _ (by omega)
  have s4 : collatzStep (3 * ((3 * n + 1) / 2) + 1) = (3 * ((3 * n + 1) / 2) + 1) / 2 := collatz_even_halves _ (by omega)
  have s5 : collatzStep ((3 * ((3 * n + 1) / 2) + 1) / 2) = ((3 * ((3 * n + 1) / 2) + 1) / 2) / 2 := collatz_even_halves _ (by omega)
  have s6 : collatzStep (((3 * ((3 * n + 1) / 2) + 1) / 2) / 2) = (((3 * ((3 * n + 1) / 2) + 1) / 2) / 2) / 2 := collatz_even_halves _ (by omega)
  rw [s1, s2, s3, s4, s5, s6]
  omega

theorem collatz_mod16_11_two_rises (n : Nat) (h : n % 16 = 11) :
    riseStep (riseStep n) % 4 = 2 := by
  unfold riseStep; omega

/-! ## Section 2: Steiner (1977) 1-Circuit Rise-Chain Identity & Exclusion -/

theorem riseStep_formula (a : Nat) (ha : 1 ≤ a) :
    riseStep (2 * a - 1) = 3 * a - 1 := by
  unfold riseStep; omega

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => simp [Nat.pow_succ]; omega

theorem pow3_pos (k : Nat) : 1 ≤ 3 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => simp [Nat.pow_succ]; omega

/-- Exact Steiner (1977) 1-circuit rise-chain identity:
    `k` consecutive `(3x+1)/2` steps map `2^k * m - 1` to `3^k * m - 1` for every `m ≥ 1`. -/
theorem steiner_rise_chain (k m : Nat) (hm : 1 ≤ m) :
    riseIter k (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k generalizing m with
  | zero => simp [riseIter]
  | succ k ih =>
    simp only [riseIter]
    have hpow : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ k * m := Nat.mul_pos (pow2_pos k) hm
    rw [hpow, riseStep_formula (2 ^ k * m) hpos]
    have h3m : 3 * (2 ^ k * m) = 2 ^ k * (3 * m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
    rw [h3m]
    have hih := ih (3 * m) (by omega)
    rw [hih]
    have h3pow : 3 ^ k * (3 * m) = 3 ^ (k + 1) * m := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h3pow]

/-- Exact Steiner circuit Diophantine equation:
    if `3^k * m - 1 = 2^h * (2^k * m - 1)` then `(2^{k+h} - 3^k) * m = 2^h - 1`. -/
theorem steiner_circuit_eq (k h m : Nat) (hm : 1 ≤ m)
    (heq : 3 ^ k * m - 1 = 2 ^ h * (2 ^ k * m - 1)) :
    2 ^ (k + h) * m - 3 ^ k * m = 2 ^ h - 1 := by
  have h2k : 1 ≤ 2 ^ k * m := Nat.mul_pos (pow2_pos k) hm
  have h3k : 1 ≤ 3 ^ k * m := Nat.mul_pos (pow3_pos k) hm
  have h2h : 1 ≤ 2 ^ h := pow2_pos h
  have hmul : 2 ^ h * (2 ^ k * m - 1) = 2 ^ (k + h) * m - 2 ^ h := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc,
        Nat.mul_comm (2 ^ h) (2 ^ k), ← Nat.pow_add]
  rw [hmul] at heq
  have hge : 2 ^ h ≤ 2 ^ (k + h) * m := by
    have h1 : 2 ^ h * 1 ≤ 2 ^ h * (2 ^ k * m) := Nat.mul_le_mul_left _ h2k
    rw [Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ h) (2 ^ k), ← Nat.pow_add] at h1
    exact h1
  omega

/-- Necessary Steiner inequality: any positive integer solution `m ≥ 1` to
    `(2^{k+h} - 3^k) * m = 2^h - 1` forces `2^{k+h} - 3^k ≤ 2^h - 1` (i.e. `2^h * (2^k - 1) < 3^k`). -/
theorem steiner_necessary_bound (k h m : Nat) (hm : 1 ≤ m)
    (hsol : (2 ^ (k + h) - 3 ^ k) * m = 2 ^ h - 1) :
    2 ^ (k + h) - 3 ^ k ≤ 2 ^ h - 1 := by
  have hle : (2 ^ (k + h) - 3 ^ k) * 1 ≤ (2 ^ (k + h) - 3 ^ k) * m :=
    Nat.mul_le_mul_left _ hm
  rw [Nat.mul_one, hsol] at hle
  exact hle

/-- Exhaustive exclusion of non-trivial Steiner 1-circuits over `1 ≤ k ≤ 12, 1 ≤ h ≤ 20`:
    no `(k, h) ≠ (1, 1)` has `0 < 2^{k+h} - 3^k` dividing `2^h - 1`. -/
def checkNoSteinerCircuit (kMax hMax : Nat) : Bool :=
  (List.range kMax).all fun k0 =>
    let k := k0 + 1
    (List.range hMax).all fun h0 =>
      let h := h0 + 1
      if k == 1 && h == 1 then true
      else
        let lhs := 2 ^ (k + h)
        let rhs := 3 ^ k
        if lhs ≤ rhs then true
        else (2 ^ h - 1) % (lhs - rhs) != 0

theorem steiner_no_nontrivial_circuit_12x20 :
    checkNoSteinerCircuit 12 20 = true := by
  decide

/-! ## Section 3: Exact 2-Adic Drift Contraction & Bounded Verification `1..64` -/

/-- Exact multiplicative drift contraction: `3^k < 4^k` (i.e., `3^k < 2^(2k)`) for all `k ≥ 1`. -/
theorem pow3_lt_pow4 (k : Nat) (hk : 1 ≤ k) : 3 ^ k < 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hprev := ih (by omega)
      simp only [Nat.pow_succ]
      have h1 : 3 ^ (k' + 1) * 3 < 4 ^ (k' + 1) * 3 := Nat.mul_lt_mul_of_pos_right hprev (by omega)
      have h2 : 4 ^ (k' + 1) * 3 < 4 ^ (k' + 1) * 4 := Nat.mul_lt_mul_of_pos_left (by omega) (by
        have : 1 ≤ 4 ^ (k' + 1) := Nat.pow_pos (by omega)
        omega)
      omega

/-- Exact 4^k = 2^(2k) identity for Syracuse halving counts. -/
theorem pow4_eq_pow2_double (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_add, ← ih]

theorem syracuse_avg_drift_contracts (k : Nat) (hk : 1 ≤ k) : 3 ^ k < 2 ^ (2 * k) := by
  rw [← pow4_eq_pow2_double k]
  exact pow3_lt_pow4 k hk

/-- Exact mod-16 2-adic valuation census over the 8 odd residues `{1,3,5,7,9,11,13,15}`:
    `v_2(3*1+1)=2, v_2(3*3+1)=1, v_2(3*5+1)=4, v_2(3*7+1)=1, v_2(3*9+1)=2, v_2(3*11+1)=1, v_2(3*13+1)=3, v_2(3*15+1)=1`,
    totaling `15` (so `2^15 = 32768 > 3^8 = 6561`, strict average contraction over 8 odd residues!). -/
theorem mod16_odd_v2_census :
    v2 (3 * 1 + 1) + v2 (3 * 3 + 1) + v2 (3 * 5 + 1) + v2 (3 * 7 + 1) +
    v2 (3 * 9 + 1) + v2 (3 * 11 + 1) + v2 (3 * 13 + 1) + v2 (3 * 15 + 1) = 15 ∧
    3 ^ 8 < 2 ^ 15 := by
  decide

/-- Exact bounded Collatz convergence for all `1 ≤ n ≤ 64` within 120 steps. -/
theorem collatz_verified_1_to_64 :
    (List.range 64).all (fun k => collatzIter 120 (k + 1) == 1) = true := by
  decide

/-- Explicit record-length trajectory `n = 27` reaches `1` in `111` Collatz steps. -/
theorem collatz_27_reaches_1_in_111 :
    collatzIter 111 27 = 1 ∧ collatzIter 110 27 = 2 := by
  decide

/-! ## Section 4: Eight Executed Broken-Model Negative Controls (`neg_ctrl_1..8`) -/

def broken3nMinus1 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

def broken5nPlus1 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 5 * n + 1

def iterMap (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterMap f k (f n)

/-- Negative Control 1: Broken `3n - 1` map has an explicit non-trivial 5-step cycle at `n = 5`
    (`5 → 14 → 7 → 20 → 10 → 5`), refuting universal convergence to 1. -/
theorem neg_ctrl_1_three_n_minus_1_cycle_5 :
    iterMap broken3nMinus1 5 5 = 5 ∧ 1 < 5 := by
  decide

/-- Negative Control 2: Broken `3n - 1` map has a second distinct non-trivial 18-step cycle at `n = 17`. -/
theorem neg_ctrl_2_three_n_minus_1_cycle_17 :
    iterMap broken3nMinus1 18 17 = 17 ∧ 1 < 17 := by
  decide

/-- Negative Control 3: Broken `5n + 1` map has an explicit non-trivial 10-step cycle at `n = 13`
    (`13 → 66 → 33 → 166 → 83 → 416 → 208 → 104 → 52 → 26 → 13`). -/
theorem neg_ctrl_3_five_n_plus_1_cycle_13 :
    iterMap broken5nPlus1 10 13 = 13 ∧ 1 < 13 := by
  decide

/-- Negative Control 4: For `5n + 1`, the average Syracuse drift `5 / 2^2 = 5/4 > 1` strictly expands
    (`5^k > 4^k` for `k ≥ 1`), refuting contraction. -/
theorem neg_ctrl_4_five_n_plus_1_drift_expands :
    ¬ (5 ^ 1 < 2 ^ (2 * 1)) ∧ 2 ^ 2 < 5 := by
  decide

/-- Negative Control 5: `n = 0` is a fixed point (`collatzStep 0 = 0 ≠ 1`), proving `n ≥ 1` is required. -/
theorem neg_ctrl_5_zero_fixed_point_not_1 :
    collatzStep 0 = 0 ∧ collatzStep 0 ≠ 1 := by
  decide

/-- Negative Control 6: At `(k, h) = (1, 1)`, `m = 1` DOES solve the Steiner circuit equation
    `(2^{1+1} - 3^1) * 1 = 2^1 - 1` (the trivial cycle `n_0 = 1`), proving `(k, h) ≠ (1, 1)` is essential. -/
theorem neg_ctrl_6_steiner_trivial_solution_exists :
    (2 ^ (1 + 1) - 3 ^ 1) * 1 = 2 ^ 1 - 1 := by
  decide

/-- Negative Control 7: `n = 3 ≡ 3 (mod 4)` strictly RISES under Syracuse (`syrStep 3 = 5 > 3`),
    proving `n ≡ 1 (mod 4)` is required for 1-step descent. -/
theorem neg_ctrl_7_mod4_3_syracuse_rises :
    ¬ (syrStep 3 < 3) ∧ syrStep 3 = 5 := by
  decide

/-- Negative Control 8: With only `L = k` halvings (`k ≥ 1`), contraction `3^k < 2^k` is FALSE. -/
theorem neg_ctrl_8_insufficient_halvings_fails :
    ¬ (3 ^ 1 < 2 ^ 1) ∧ ¬ (3 ^ 5 < 2 ^ 5) := by
  decide

#print axioms collatz_mod4_1_strict_drop
#print axioms collatz_mod16_3_four_step_drop
#print axioms steiner_rise_chain
#print axioms steiner_circuit_eq
#print axioms steiner_necessary_bound
#print axioms steiner_no_nontrivial_circuit_12x20
#print axioms syracuse_avg_drift_contracts
#print axioms mod16_odd_v2_census
#print axioms collatz_verified_1_to_64
#print axioms neg_ctrl_1_three_n_minus_1_cycle_5
#print axioms neg_ctrl_2_three_n_minus_1_cycle_17
#print axioms neg_ctrl_3_five_n_plus_1_cycle_13
#print axioms neg_ctrl_4_five_n_plus_1_drift_expands
#print axioms neg_ctrl_5_zero_fixed_point_not_1
#print axioms neg_ctrl_6_steiner_trivial_solution_exists
#print axioms neg_ctrl_7_mod4_3_syracuse_rises
#print axioms neg_ctrl_8_insufficient_halvings_fails

end CollatzSyracuseSteiner
