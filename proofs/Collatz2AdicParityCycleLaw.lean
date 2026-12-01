/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
proofs/Collatz2AdicParityCycleLaw.lean -- Lean 4.36.0 Formal Proofs for
The Collatz 2-Adic Parity-Vector & Rational Cycle-Denominator Collider
(Milestone Paper #50, Omega Principia).

Zero sorry, zero native_decide, standard core axioms only
[propext, Classical.choice, Quot.sound], #print axioms on ALL 28 theorems,
6 structural broken-model negative controls (neg_ctrl_*).
-/

namespace Collatz2AdicParityCycleLaw

/-- Compressed Collatz map T : Z -> Z. -/
def collatzT (n : Int) : Int :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- k-fold iterate T^k(n) over Z. -/
def collatzIter : Nat → Int → Int
  | 0, n => n
  | k + 1, n => collatzT (collatzIter k n)

/-- Parity bit v(n) in {0, 1}. -/
def collatzBit (n : Int) : Nat :=
  if n % 2 = 0 then 0 else 1

/-- Count of odd steps o(k, n) along the first k compressed steps. -/
def collatzOnes : Nat → Int → Nat
  | 0, _ => 0
  | k + 1, n => collatzOnes k n + collatzBit (collatzIter k n)

/-- Exact affine offset C(k, n) satisfying 2^k * T^k(n) = 3^{o(k,n)} * n + C(k,n). -/
def collatzConst : Nat → Int → Int
  | 0, _ => 0
  | k + 1, n =>
      if collatzIter k n % 2 = 0 then
        collatzConst k n
      else
        3 * collatzConst k n + (2 : Int) ^ k

/-- Length-k parity vector of n under T. -/
def collatzParityVec : Nat → Int → List Nat
  | 0, _ => []
  | k + 1, n => collatzParityVec k n ++ [collatzBit (collatzIter k n)]

/-- Terras stopping-time survival predicate up to step k. -/
def terrasSurvives (k : Nat) (n : Int) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → 2 ^ j ≤ 3 ^ collatzOnes j n

/-- Structurally recursive binomial-lattice DP row for Terras survivors at depth k. -/
def terrasNextRowGo (k : Nat) (prev : List Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, o =>
      let a := prev.getD o 0
      let b := if o = 0 then 0 else prev.getD (o - 1) 0
      let v := if 2 ^ k ≤ 3 ^ o then a + b else 0
      v :: terrasNextRowGo k prev rem (o + 1)

def terrasNextRow (k : Nat) (prev : List Nat) : List Nat :=
  terrasNextRowGo k prev (k + 1) 0

def terrasRow : Nat → List Nat
  | 0 => [1]
  | k + 1 => terrasNextRow (k + 1) (terrasRow k)

def terrasCount (k : Nat) : Nat :=
  (terrasRow k).foldl (· + ·) 0

/- =========================================================================
   HELPER THEOREMS (exact parity & arithmetic over Z)
   ========================================================================= -/

private theorem two_pow_mod_two : ∀ k : Nat, 1 ≤ k → ((2 : Int) ^ k) % 2 = 0 := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    rw [Int.pow_succ]
    omega

private theorem three_pow_mod_two : ∀ o : Nat, ((3 : Int) ^ o) % 2 = 1 := by
  intro o
  induction o with
  | zero => rfl
  | succ m ih =>
    rw [Int.pow_succ]
    have h1 : ((3 : Int) ^ m * 3) % 2 = (((3 : Int) ^ m % 2) * (3 % 2)) % 2 := Int.mul_emod _ _ _
    rw [h1, ih]
    rfl

private theorem int_pow_pos_two (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [Int.pow_succ]
    omega

private theorem even_div_two_mul (n : Int) (h : n % 2 = 0) : 2 * (n / 2) = n := by
  omega

private theorem odd_three_mul_add_one_mod_two (n : Int) (h : n % 2 ≠ 0) : (3 * n + 1) % 2 = 0 := by
  omega

/- =========================================================================
   THEOREMS 1–12: UNIVERSAL STRUCTURAL LAWS OVER Z
   ========================================================================= -/

/-- Theorem 1: Even compressed Collatz step satisfies 2 * T(n) = n. -/
theorem collatzT_two_mul_even (n : Int) (h : n % 2 = 0) : 2 * collatzT n = n := by
  unfold collatzT
  simp only [h, ↓reduceIte]
  exact even_div_two_mul n h

/-- Theorem 2: Odd compressed Collatz step satisfies 2 * T(n) = 3 * n + 1. -/
theorem collatzT_two_mul_odd (n : Int) (h : n % 2 ≠ 0) : 2 * collatzT n = 3 * n + 1 := by
  unfold collatzT
  simp only [h, ↓reduceIte]
  have he : (3 * n + 1) % 2 = 0 := odd_three_mul_add_one_mod_two n h
  exact even_div_two_mul (3 * n + 1) he

/-- Theorem 3: Universal Collatz Compressed Affine Formula over Z. -/
theorem collatz_iter_affine_formula (k : Nat) (n : Int) :
    (2 : Int) ^ k * collatzIter k n = (3 : Int) ^ (collatzOnes k n) * n + collatzConst k n := by
  induction k with
  | zero =>
    simp [collatzIter, collatzOnes, collatzConst]
  | succ m ih =>
    simp only [collatzIter, collatzOnes, collatzConst, collatzBit]
    by_cases h : collatzIter m n % 2 = 0
    · simp only [h, ↓reduceIte, Nat.add_zero]
      have ht : 2 * collatzT (collatzIter m n) = collatzIter m n := collatzT_two_mul_even _ h
      calc
        (2 : Int) ^ (m + 1) * collatzT (collatzIter m n)
            = (2 : Int) ^ m * (2 * collatzT (collatzIter m n)) := by
              rw [Int.pow_succ, Int.mul_assoc]
        _ = (2 : Int) ^ m * collatzIter m n := by rw [ht]
        _ = (3 : Int) ^ collatzOnes m n * n + collatzConst m n := ih
    · simp only [h, ↓reduceIte]
      have ht : 2 * collatzT (collatzIter m n) = 3 * collatzIter m n + 1 := collatzT_two_mul_odd _ h
      calc
        (2 : Int) ^ (m + 1) * collatzT (collatzIter m n)
            = (2 : Int) ^ m * (2 * collatzT (collatzIter m n)) := by
              rw [Int.pow_succ, Int.mul_assoc]
        _ = (2 : Int) ^ m * (3 * collatzIter m n + 1) := by rw [ht]
        _ = 3 * ((2 : Int) ^ m * collatzIter m n) + (2 : Int) ^ m := by
              rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ m) 3, Int.mul_assoc]
        _ = 3 * ((3 : Int) ^ collatzOnes m n * n + collatzConst m n) + (2 : Int) ^ m := by rw [ih]
        _ = (3 : Int) ^ (collatzOnes m n + 1) * n + (3 * collatzConst m n + (2 : Int) ^ m) := by
              rw [Int.pow_succ, Int.mul_add]
              have h3 : 3 * ((3 : Int) ^ collatzOnes m n * n) = (3 : Int) ^ collatzOnes m n * 3 * n := by
                rw [← Int.mul_assoc, Int.mul_comm 3 ((3 : Int) ^ collatzOnes m n)]
              rw [h3, Int.add_assoc]

/-- Theorem 4: Universal Collatz Cycle-Denominator Equation over Z. -/
theorem collatz_cycle_denominator_eq (k : Nat) (n : Int) (hcyc : collatzIter k n = n) :
    ((2 : Int) ^ k - (3 : Int) ^ (collatzOnes k n)) * n = collatzConst k n := by
  have haff := collatz_iter_affine_formula k n
  rw [hcyc] at haff
  rw [Int.sub_mul]
  omega

/-- Theorem 5: The affine offset C(k, n) is always non-negative. -/
theorem collatz_const_nonneg (k : Nat) (n : Int) : 0 ≤ collatzConst k n := by
  induction k with
  | zero => simp [collatzConst]
  | succ m ih =>
    simp only [collatzConst]
    split
    · exact ih
    · have hp := int_pow_pos_two m
      omega

/-- Theorem 6: Odd-step count never exceeds total compressed steps. -/
theorem collatz_ones_le_steps (k : Nat) (n : Int) : collatzOnes k n ≤ k := by
  induction k with
  | zero => simp [collatzOnes]
  | succ m ih =>
    simp only [collatzOnes, collatzBit]
    split <;> omega

/-- Theorem 7: Universal Non-Zero Denominator Theorem (2^k != 3^o for k >= 1, o >= 1). -/
theorem two_pow_ne_three_pow (k o : Nat) (hk : 1 ≤ k) (_ho : 1 ≤ o) :
    (2 : Int) ^ k ≠ (3 : Int) ^ o := by
  intro heq
  have h2 := two_pow_mod_two k hk
  have h3 := three_pow_mod_two o
  rw [heq] at h2
  omega

/-- Theorem 8: Cycle denominator 2^k - 3^o never vanishes for k >= 1, o >= 1. -/
theorem collatz_cycle_denom_ne_zero (k o : Nat) (hk : 1 ≤ k) (ho : 1 ≤ o) :
    (2 : Int) ^ k - (3 : Int) ^ o ≠ 0 := by
  intro h
  have heq : (2 : Int) ^ k = (3 : Int) ^ o := by omega
  exact two_pow_ne_three_pow k o hk ho heq

/-- Theorem 9: Exact 2-adic lifting lemma for one compressed Collatz step. -/
theorem collatzT_shift_two_pow (k : Nat) (n q : Int) :
    collatzT (n + (2 : Int) ^ (k + 1) * q) =
      collatzT n + (if n % 2 = 0 then 1 else 3) * (2 : Int) ^ k * q := by
  have hpow : (2 : Int) ^ (k + 1) * q = 2 * ((2 : Int) ^ k * q) := by
    rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ k) 2, Int.mul_assoc]
  have hshift_mod : (n + (2 : Int) ^ (k + 1) * q) % 2 = n % 2 := by
    rw [hpow]
    omega
  by_cases hn : n % 2 = 0
  · have hns : (n + (2 : Int) ^ (k + 1) * q) % 2 = 0 := by rw [hshift_mod]; exact hn
    have h1 := collatzT_two_mul_even (n + (2 : Int) ^ (k + 1) * q) hns
    have h2 := collatzT_two_mul_even n hn
    simp only [hn, ↓reduceIte, Int.one_mul]
    have hdiff : 2 * collatzT (n + (2 : Int) ^ (k + 1) * q) = 2 * (collatzT n + (2 : Int) ^ k * q) := by
      rw [h1, Int.mul_add, h2, hpow]
    omega
  · have hns : (n + (2 : Int) ^ (k + 1) * q) % 2 ≠ 0 := by rw [hshift_mod]; exact hn
    have h1 := collatzT_two_mul_odd (n + (2 : Int) ^ (k + 1) * q) hns
    have h2 := collatzT_two_mul_odd n hn
    simp only [hn, ↓reduceIte]
    have hdiff : 2 * collatzT (n + (2 : Int) ^ (k + 1) * q) = 2 * (collatzT n + 3 * (2 : Int) ^ k * q) := by
      rw [h1, Int.mul_add 2, h2, Int.mul_add 3, hpow]
      have h3 : 3 * (2 * ((2 : Int) ^ k * q)) = 2 * (3 * (2 : Int) ^ k * q) := by
        rw [← Int.mul_assoc, Int.mul_comm 3 2, Int.mul_assoc, ← Int.mul_assoc 3]
      omega
    omega

/-- Helper: inductive 2-adic congruence preservation for T^j. -/
private theorem collatzIter_shift_two_pow :
    ∀ k : Nat, ∀ m n : Int, (∃ q : Int, m = n + (2 : Int) ^ k * q) →
      collatzParityVec k m = collatzParityVec k n ∧
      collatzOnes k m = collatzOnes k n ∧
      collatzConst k m = collatzConst k n := by
  intro k
  induction k with
  | zero =>
    intro m n _
    simp [collatzParityVec, collatzOnes, collatzConst]
  | succ r ih =>
    intro m n ⟨q, hmn⟩
    have hprev : ∃ q' : Int, m = n + (2 : Int) ^ r * q' := by
      refine ⟨2 * q, ?_⟩
      rw [hmn, Int.pow_succ, Int.mul_assoc]
    have ⟨hpv, hon, hco⟩ := ih m n hprev
    have haff_m := collatz_iter_affine_formula r m
    have haff_n := collatz_iter_affine_formula r n
    rw [hon, hco] at haff_m
    have hdiff : (2 : Int) ^ r * (collatzIter r m - collatzIter r n) =
        (2 : Int) ^ r * ((3 : Int) ^ collatzOnes r n * (2 * q)) := by
      have h1 : (2 : Int) ^ r * (collatzIter r m - collatzIter r n) =
          (3 : Int) ^ collatzOnes r n * (m - n) := by
        rw [Int.mul_sub, haff_m, haff_n, Int.mul_sub]
        omega
      rw [h1, hmn]
      have h2 : n + (2 : Int) ^ (r + 1) * q - n = (2 : Int) ^ r * (2 * q) := by
        rw [Int.pow_succ, Int.mul_assoc]
        omega
      rw [h2, ← Int.mul_assoc, Int.mul_comm ((3 : Int) ^ collatzOnes r n) ((2 : Int) ^ r), Int.mul_assoc]
    have hp2pos : (2 : Int) ^ r ≠ 0 := by have := int_pow_pos_two r; omega
    have hit_eq : collatzIter r m - collatzIter r n = (3 : Int) ^ collatzOnes r n * (2 * q) :=
      Int.eq_of_mul_eq_mul_left hp2pos hdiff
    have hmod_eq : collatzIter r m % 2 = collatzIter r n % 2 := by
      have h2 : collatzIter r m = collatzIter r n + 2 * ((3 : Int) ^ collatzOnes r n * q) := by
        have h3 : (3 : Int) ^ collatzOnes r n * (2 * q) = 2 * ((3 : Int) ^ collatzOnes r n * q) := by
          rw [← Int.mul_assoc, Int.mul_comm ((3 : Int) ^ collatzOnes r n) 2, Int.mul_assoc]
        omega
      rw [h2]
      omega
    have hbit : collatzBit (collatzIter r m) = collatzBit (collatzIter r n) := by
      unfold collatzBit
      rw [hmod_eq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [collatzParityVec, hpv, hbit]
    · simp only [collatzOnes, hon, hbit]
    · simp only [collatzConst, hco, hmod_eq]

/-- Theorem 10: Universal Terras 2-Adic Periodicity Theorem. -/
theorem collatz_parity_mod_two_pow (k : Nat) (m n : Int)
    (hmod : m % (2 : Int) ^ k = n % (2 : Int) ^ k) :
    collatzParityVec k m = collatzParityVec k n ∧
    collatzOnes k m = collatzOnes k n ∧
    collatzConst k m = collatzConst k n := by
  apply collatzIter_shift_two_pow k m n
  refine ⟨m / (2 : Int) ^ k - n / (2 : Int) ^ k, ?_⟩
  have hm := Int.emod_add_mul_ediv m ((2 : Int) ^ k)
  have hn := Int.emod_add_mul_ediv n ((2 : Int) ^ k)
  rw [Int.mul_sub]
  omega

/-- Helper: exact difference of T^k under shift by 2^k * q. -/
private theorem collatzIter_add_two_pow_mul (k : Nat) (n q : Int) :
    collatzIter k (n + (2 : Int) ^ k * q) =
      collatzIter k n + (3 : Int) ^ (collatzOnes k n) * q := by
  have hsh := collatzIter_shift_two_pow k (n + (2 : Int) ^ k * q) n ⟨q, rfl⟩
  have haff_m := collatz_iter_affine_formula k (n + (2 : Int) ^ k * q)
  have haff_n := collatz_iter_affine_formula k n
  rw [hsh.2.1, hsh.2.2] at haff_m
  have hdiff : (2 : Int) ^ k * collatzIter k (n + (2 : Int) ^ k * q) =
      (2 : Int) ^ k * (collatzIter k n + (3 : Int) ^ collatzOnes k n * q) := by
    rw [haff_m, Int.mul_add, Int.mul_add, haff_n]
    have hcomm : (3 : Int) ^ collatzOnes k n * ((2 : Int) ^ k * q) =
        (2 : Int) ^ k * ((3 : Int) ^ collatzOnes k n * q) := by
      rw [← Int.mul_assoc, Int.mul_comm ((3 : Int) ^ collatzOnes k n) ((2 : Int) ^ k), Int.mul_assoc]
    omega
  have hp2pos : (2 : Int) ^ k ≠ 0 := by have := int_pow_pos_two k; omega
  exact Int.eq_of_mul_eq_mul_left hp2pos hdiff

/-- Helper: split any non-empty list of length r + 1 into prefix of length r and last element. -/
private theorem list_split_last : ∀ (v : List Nat) (r : Nat),
    v.length = r + 1 → ∃ (u : List Nat) (b : Nat), v = u ++ [b] ∧ u.length = r := by
  intro v
  induction v with
  | nil =>
    intro r h
    simp at h
  | cons a t ih =>
    intro r h
    cases t with
    | nil =>
      simp at h
      exact ⟨[], a, rfl, by simp [h]⟩
    | cons a2 t2 =>
      cases r with
      | zero => simp at h
      | succ r' =>
        have ht : (a2 :: t2).length = r' + 1 := by simp at h ⊢; omega
        obtain ⟨u, b, hu, hulen⟩ := ih r' ht
        refine ⟨a :: u, b, ?_, ?_⟩
        · simp [hu]
        · simp [hulen]

/-- Theorem 10b: Universal Terras 2-Adic Bijection (Injectivity mod 2^k). -/
theorem collatz_parity_vec_injective_mod_two_pow (k : Nat) (m n : Int)
    (hvec : collatzParityVec k m = collatzParityVec k n) :
    m % (2 : Int) ^ k = n % (2 : Int) ^ k := by
  induction k with
  | zero =>
    simp
  | succ r ih =>
    simp only [collatzParityVec] at hvec
    have hsplit : collatzParityVec r m = collatzParityVec r n ∧
        collatzBit (collatzIter r m) = collatzBit (collatzIter r n) := by
      have h1 := List.append_inj_left' hvec rfl
      have h2 := List.append_inj_right' hvec rfl
      exact ⟨h1, (List.cons.inj h2).1⟩
    have hmod_r : m % (2 : Int) ^ r = n % (2 : Int) ^ r := ih hsplit.1
    let q : Int := m / (2 : Int) ^ r - n / (2 : Int) ^ r
    have hmn : m = n + (2 : Int) ^ r * q := by
      have hm := Int.emod_add_mul_ediv m ((2 : Int) ^ r)
      have hn := Int.emod_add_mul_ediv n ((2 : Int) ^ r)
      have hsub : (2 : Int) ^ r * q =
          (2 : Int) ^ r * (m / (2 : Int) ^ r) - (2 : Int) ^ r * (n / (2 : Int) ^ r) :=
        Int.mul_sub _ _ _
      omega
    have hit : collatzIter r m = collatzIter r n + (3 : Int) ^ collatzOnes r n * q := by
      rw [hmn]
      exact collatzIter_add_two_pow_mul r n q
    have hbit_eq : collatzIter r m % 2 = collatzIter r n % 2 := by
      have hb := hsplit.2
      unfold collatzBit at hb
      by_cases hm2 : collatzIter r m % 2 = 0 <;> by_cases hn2 : collatzIter r n % 2 = 0
      · omega
      · simp [hm2, hn2] at hb
      · simp [hm2, hn2] at hb
      · omega
    have hmul_even : ((3 : Int) ^ collatzOnes r n * q) % 2 = 0 := by omega
    have h3odd : ((3 : Int) ^ collatzOnes r n) % 2 = 1 := three_pow_mod_two _
    have hq_even : q % 2 = 0 := by
      have h1 : ((3 : Int) ^ collatzOnes r n * q) % 2 =
          (((3 : Int) ^ collatzOnes r n % 2) * (q % 2)) % 2 := Int.mul_emod _ _ _
      rw [h3odd, Int.one_mul] at h1
      omega
    have hmn2 : m = n + (2 : Int) ^ (r + 1) * (q / 2) := by
      have hq2 : 2 * (q / 2) = q := by omega
      rw [hmn, Int.pow_succ, Int.mul_assoc, hq2]
    rw [hmn2]
    exact Int.add_mul_emod_self_left n ((2 : Int) ^ (r + 1)) (q / 2)

/-- Theorem 10c: Universal Terras 2-Adic Bijection (Surjectivity onto {0,1}^k). -/
theorem collatz_parity_vec_surjective (k : Nat) (v : List Nat)
    (hlen : v.length = k) (hbits : ∀ b ∈ v, b = 0 ∨ b = 1) :
    ∃ n : Int, 0 ≤ n ∧ n < (2 : Int) ^ k ∧ collatzParityVec k n = v := by
  induction k generalizing v with
  | zero =>
    cases v with
    | nil => exact ⟨0, by omega, by decide, rfl⟩
    | cons _ _ => simp at hlen
  | succ r ih =>
    obtain ⟨u, b, hlast, hulen⟩ := list_split_last v r hlen
    have hubits : ∀ x ∈ u, x = 0 ∨ x = 1 := by
      intro x hx
      apply hbits
      rw [hlast]
      exact List.mem_append_left [b] hx
    have hbbits : b = 0 ∨ b = 1 := by
      apply hbits
      rw [hlast]
      exact List.mem_append_right u (List.mem_cons_self)
    obtain ⟨n0, hn0_lo, hn0_hi, hn0_vec⟩ := ih u hulen hubits
    have hpow_succ : (2 : Int) ^ (r + 1) = (2 : Int) ^ r + (2 : Int) ^ r := by
      rw [Int.pow_succ]; omega
    have hshift_vec : collatzParityVec r (n0 + (2 : Int) ^ r) = u := by
      have hsh := collatzIter_shift_two_pow r (n0 + (2 : Int) ^ r) n0 ⟨1, by rw [Int.mul_one]⟩
      rw [hsh.1, hn0_vec]
    have hshift_it : collatzIter r (n0 + (2 : Int) ^ r) =
        collatzIter r n0 + (3 : Int) ^ collatzOnes r n0 := by
      have h := collatzIter_add_two_pow_mul r n0 1
      rw [Int.mul_one, Int.mul_one] at h
      exact h
    have h3odd : ((3 : Int) ^ collatzOnes r n0) % 2 = 1 := three_pow_mod_two _
    by_cases hmatch : collatzBit (collatzIter r n0) = b
    · refine ⟨n0, hn0_lo, by omega, ?_⟩
      simp only [collatzParityVec, hn0_vec, hmatch, hlast]
    · refine ⟨n0 + (2 : Int) ^ r, by omega, by omega, ?_⟩
      have hflip : collatzBit (collatzIter r (n0 + (2 : Int) ^ r)) = b := by
        rw [hshift_it]
        unfold collatzBit at hmatch ⊢
        by_cases he : collatzIter r n0 % 2 = 0
        · simp only [he, ↓reduceIte] at hmatch
          have hodd : (collatzIter r n0 + (3 : Int) ^ collatzOnes r n0) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte]
          omega
        · simp only [he, ↓reduceIte] at hmatch
          have heven : (collatzIter r n0 + (3 : Int) ^ collatzOnes r n0) % 2 = 0 := by omega
          simp only [heven, ↓reduceIte]
          omega
      simp only [collatzParityVec, hshift_vec, hflip, hlast]

/-- Theorem 11: Any positive integer cycle with C > 0 requires 3^{o} < 2^k. -/
theorem collatz_cycle_pos_requires_two_gt_three (k : Nat) (n : Int)
    (hpos : 0 < n) (hcyc : collatzIter k n = n) (hc : 0 < collatzConst k n) :
    (3 : Int) ^ (collatzOnes k n) < (2 : Int) ^ k := by
  have heq := collatz_cycle_denominator_eq k n hcyc
  by_cases hlt : (3 : Int) ^ collatzOnes k n < (2 : Int) ^ k
  · exact hlt
  · have hd : (2 : Int) ^ k - (3 : Int) ^ collatzOnes k n ≤ 0 := by omega
    have hmul : ((2 : Int) ^ k - (3 : Int) ^ collatzOnes k n) * n ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hd (by omega)
    omega

/-- Theorem 12: Any negative integer cycle with C > 0 requires 2^k < 3^{o}. -/
theorem collatz_cycle_neg_requires_three_gt_two (k : Nat) (n : Int)
    (hneg : n < 0) (hcyc : collatzIter k n = n) (hc : 0 < collatzConst k n) :
    (2 : Int) ^ k < (3 : Int) ^ (collatzOnes k n) := by
  have heq := collatz_cycle_denominator_eq k n hcyc
  by_cases hlt : (2 : Int) ^ k < (3 : Int) ^ collatzOnes k n
  · exact hlt
  · have hd : 0 ≤ (2 : Int) ^ k - (3 : Int) ^ collatzOnes k n := by omega
    have hmul : ((2 : Int) ^ k - (3 : Int) ^ collatzOnes k n) * n ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hd (by omega)
    omega

/- =========================================================================
   THEOREMS 13–17: CONCRETE KERNEL-VERIFIED INTEGER CYCLES OVER Z
   ========================================================================= -/

/-- Theorem 13: Fixed point n = 0 (compressed period 1). -/
theorem collatz_cycle_zero_fixed : collatzIter 1 0 = 0 := by decide

/-- Theorem 14: Trivial positive cycle n = 1 (compressed period 2, o = 1, C = 1). -/
theorem collatz_cycle_pos_one_period2 :
    collatzIter 2 1 = 1 ∧ collatzOnes 2 1 = 1 ∧ collatzConst 2 1 = 1 := by decide

/-- Theorem 15: Negative cycle n = -1 (compressed period 1, o = 1, C = 1). -/
theorem collatz_cycle_neg_one_period1 :
    collatzIter 1 (-1) = -1 ∧ collatzOnes 1 (-1) = 1 ∧ collatzConst 1 (-1) = 1 := by decide

/-- Theorem 16: Negative cycle n = -5 (compressed period 3, o = 2, C = 5). -/
theorem collatz_cycle_neg_five_period3 :
    collatzIter 3 (-5) = -5 ∧ collatzOnes 3 (-5) = 2 ∧ collatzConst 3 (-5) = 5 := by decide

/-- Theorem 17: Negative cycle n = -17 (compressed period 11, 18 uncompressed steps, o = 7, C = 2363). -/
theorem collatz_cycle_neg_seventeen_period11 :
    collatzIter 11 (-17) = -17 ∧ collatzOnes 11 (-17) = 7 ∧ collatzConst 11 (-17) = 2363 := by decide

/- =========================================================================
   THEOREMS 18–20: TERRAS S(1..10) CONSERVATION & CONVERGENT GAP WITNESSES
   ========================================================================= -/

/-- Theorem 18: Exact Terras stopping-time survivor sequence S(1..10) (OEIS A076227). -/
theorem terras_sequence_k1_to_k10 :
    [terrasCount 1, terrasCount 2, terrasCount 3, terrasCount 4, terrasCount 5,
     terrasCount 6, terrasCount 7, terrasCount 8, terrasCount 9, terrasCount 10] =
    [1, 1, 2, 3, 4, 8, 13, 19, 38, 64] := by decide

/-- Theorem 19: Exact monotone non-increasing Terras density S(k+1) <= 2 * S(k) for k = 1..9. -/
theorem terras_density_monotone_k1_to_k10 :
    terrasCount 2 ≤ 2 * terrasCount 1 ∧
    terrasCount 3 ≤ 2 * terrasCount 2 ∧
    terrasCount 4 ≤ 2 * terrasCount 3 ∧
    terrasCount 5 ≤ 2 * terrasCount 4 ∧
    terrasCount 6 ≤ 2 * terrasCount 5 ∧
    terrasCount 7 ≤ 2 * terrasCount 6 ∧
    terrasCount 8 ≤ 2 * terrasCount 7 ∧
    terrasCount 9 ≤ 2 * terrasCount 8 ∧
    terrasCount 10 ≤ 2 * terrasCount 9 := by decide

/-- Theorem 20: Exact rational denominator convergent gap witnesses |2^k - 3^o|. -/
theorem collatz_convergent_gap_witnesses :
    (2 : Int) ^ 5 - 3 ^ 3 = 5 ∧
    (2 : Int) ^ 8 - 3 ^ 5 = 13 ∧
    (3 : Int) ^ 7 - 2 ^ 11 = 139 ∧
    (3 : Int) ^ 12 - 2 ^ 19 = 7153 := by decide

/- =========================================================================
   THEOREMS 21–26: STRUCTURAL BROKEN-MODEL NEGATIVE CONTROLS (neg_ctrl_*)
   ========================================================================= -/

/-- Theorem 21 (Neg Ctrl 1): Refutes bogus period-3 positive cycle at n = 3. -/
theorem neg_ctrl_three_not_period3_cycle : collatzIter 3 3 ≠ 3 := by decide

/-- Theorem 22 (Neg Ctrl 2): Refutes vanishing cycle denominator 2^k = 3^o for k,o >= 1. -/
theorem neg_ctrl_two_pow_eq_three_pow_impossible :
    ¬ ∃ k o : Nat, 1 ≤ k ∧ 1 ≤ o ∧ (2 : Int) ^ k = (3 : Int) ^ o := by
  rintro ⟨k, o, hk, ho, heq⟩
  exact two_pow_ne_three_pow k o hk ho heq

/-- Theorem 23 (Neg Ctrl 3): Corrupting C(v) by +1 breaks the cycle equation for n = -5. -/
theorem neg_ctrl_corrupted_const_breaks_cycle_n5 :
    ((2 : Int) ^ 3 - (3 : Int) ^ 2) * (-5) ≠ collatzConst 3 (-5) + 1 := by decide

/-- Theorem 24 (Neg Ctrl 4): Flipping bit 10 of the n = -17 parity vector is refuted. -/
theorem neg_ctrl_corrupted_parity_vec_n17 :
    collatzParityVec 11 (-17) ≠ [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1] := by decide

/-- Theorem 25 (Neg Ctrl 5): No even integer can survive Terras stopping time at k = 1. -/
theorem neg_ctrl_even_residue_fails_terras_k1 (n : Int) (he : n % 2 = 0) :
    ¬ terrasSurvives 1 n := by
  intro hsurv
  have h1 := hsurv 1 (Nat.le_refl 1) (Nat.le_refl 1)
  simp only [collatzOnes, collatzIter, collatzBit, he, ↓reduceIte] at h1
  omega

/-- Theorem 26 (Neg Ctrl 6): No positive integer cycle can exist when 2^k < 3^{o} and C > 0. -/
theorem neg_ctrl_no_pos_cycle_when_three_gt_two (k : Nat) (n : Int)
    (hpos : 0 < n) (hc : 0 < collatzConst k n)
    (hden : (2 : Int) ^ k < (3 : Int) ^ (collatzOnes k n)) :
    collatzIter k n ≠ n := by
  intro hcyc
  have hlt := collatz_cycle_pos_requires_two_gt_three k n hpos hcyc hc
  omega

end Collatz2AdicParityCycleLaw

-- Audit: verify standard core axioms ONLY on ALL 28 theorems
#print axioms Collatz2AdicParityCycleLaw.collatzT_two_mul_even
#print axioms Collatz2AdicParityCycleLaw.collatzT_two_mul_odd
#print axioms Collatz2AdicParityCycleLaw.collatz_iter_affine_formula
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_denominator_eq
#print axioms Collatz2AdicParityCycleLaw.collatz_const_nonneg
#print axioms Collatz2AdicParityCycleLaw.collatz_ones_le_steps
#print axioms Collatz2AdicParityCycleLaw.two_pow_ne_three_pow
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_denom_ne_zero
#print axioms Collatz2AdicParityCycleLaw.collatzT_shift_two_pow
#print axioms Collatz2AdicParityCycleLaw.collatz_parity_mod_two_pow
#print axioms Collatz2AdicParityCycleLaw.collatz_parity_vec_injective_mod_two_pow
#print axioms Collatz2AdicParityCycleLaw.collatz_parity_vec_surjective
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_pos_requires_two_gt_three
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_neg_requires_three_gt_two
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_zero_fixed
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_pos_one_period2
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_neg_one_period1
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_neg_five_period3
#print axioms Collatz2AdicParityCycleLaw.collatz_cycle_neg_seventeen_period11
#print axioms Collatz2AdicParityCycleLaw.terras_sequence_k1_to_k10
#print axioms Collatz2AdicParityCycleLaw.terras_density_monotone_k1_to_k10
#print axioms Collatz2AdicParityCycleLaw.collatz_convergent_gap_witnesses
#print axioms Collatz2AdicParityCycleLaw.neg_ctrl_three_not_period3_cycle
#print axioms Collatz2AdicParityCycleLaw.neg_ctrl_two_pow_eq_three_pow_impossible
#print axioms Collatz2AdicParityCycleLaw.neg_ctrl_corrupted_const_breaks_cycle_n5
#print axioms Collatz2AdicParityCycleLaw.neg_ctrl_corrupted_parity_vec_n17
#print axioms Collatz2AdicParityCycleLaw.neg_ctrl_even_residue_fails_terras_k1
#print axioms Collatz2AdicParityCycleLaw.neg_ctrl_no_pos_cycle_when_three_gt_two
