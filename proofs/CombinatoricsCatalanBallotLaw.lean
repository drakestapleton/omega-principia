/-!
# Exact Enumerative Combinatorics: Universal Bertrand Ballot Theorem, André Reflection,
# Catalan Segner–Binomial Equivalence, Vandermonde–Chu Convolution,
# Derangements & Inclusion–Exclusion, and Stirling–Bell Orthogonality

Standalone zero-Mathlib Lean 4 formalization (`Init` only):
- 0 `sorry`, 0 `native_decide`, 0 custom axioms
- Standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`)
- All pattern matches syntactically disjoint; no deprecated `if_pos`/`if_neg`/`dif_pos`
- Compiles cleanly under `lean -DwarningAsError=true`
-/

namespace CombinatoricsCatalanBallot

-- ============================================================================
-- SECTION 0: FINITE SUMMATION & ALTERNATING SIGN ALGEBRA
-- ============================================================================

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem sumNat_zero (f : Nat → Nat) : sumNat f 0 = 0 := rfl

theorem sumNat_succ (f : Nat → Nat) (n : Nat) :
    sumNat f (n + 1) = sumNat f n + f n := rfl

theorem sumNat_congr {f g : Nat → Nat} :
    ∀ n, (∀ k, k < n → f k = g k) → sumNat f n = sumNat g n
  | 0, _ => rfl
  | n + 1, h => by
    have h1 := sumNat_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    rw [sumNat_succ, sumNat_succ, h1, h2]

theorem sumNat_add (f g : Nat → Nat) :
    ∀ n, sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n
  | 0 => rfl
  | n + 1 => by
    have ih := sumNat_add f g n
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
    omega

theorem sumNat_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n, sumNat (fun k => c * f k) n = c * sumNat f n
  | 0 => by simp [sumNat]
  | n + 1 => by
    have ih := sumNat_mul_left c f n
    rw [sumNat_succ, sumNat_succ, ih, Nat.mul_add]

theorem sumNat_mul_right (f : Nat → Nat) (c : Nat) :
    ∀ n, sumNat (fun k => f k * c) n = sumNat f n * c
  | 0 => by simp [sumNat]
  | n + 1 => by
    have ih := sumNat_mul_right f c n
    rw [sumNat_succ, sumNat_succ, ih, Nat.add_mul]

theorem sumNat_const_zero : ∀ n, sumNat (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumNat_succ, sumNat_const_zero n]

theorem sumNat_eq_zero {f : Nat → Nat} (n : Nat) (h : ∀ k, k < n → f k = 0) :
    sumNat f n = 0 := by
  have hc : sumNat f n = sumNat (fun _ => 0) n := sumNat_congr n h
  rw [hc, sumNat_const_zero]

theorem sumNat_shift (f : Nat → Nat) :
    ∀ n, sumNat f (n + 1) = f 0 + sumNat (fun k => f (k + 1)) n
  | 0 => by simp [sumNat]
  | n + 1 => by
    have ih := sumNat_shift f n
    rw [sumNat_succ f (n + 1), ih, sumNat_succ (fun k => f (k + 1)) n]
    omega

theorem sumNat_extend_zero (f : Nat → Nat) :
    ∀ n m, n ≤ m → (∀ k, n ≤ k → k < m → f k = 0) → sumNat f m = sumNat f n := by
  intro n m hnm hz
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    rfl
  | succ m ih =>
    by_cases hlt : n ≤ m
    · have h1 := ih hlt (fun k hk1 hk2 => hz k hk1 (Nat.lt_succ_of_lt hk2))
      have h2 := hz m hlt (Nat.lt_succ_self m)
      rw [sumNat_succ, h1, h2, Nat.add_zero]
    · have heq : n = m + 1 := by omega
      subst heq
      rfl

theorem sumNat_reverse (f : Nat → Nat) :
    ∀ n, sumNat (fun k => f (n - k)) (n + 1) = sumNat f (n + 1) := by
  intro n
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat_shift (fun k => f (n + 1 - k)) (n + 1)]
    have hc : sumNat (fun k => f (n + 1 - (k + 1))) (n + 1) =
        sumNat (fun k => f (n - k)) (n + 1) :=
      sumNat_congr (n + 1) (fun k _ => congrArg f (by omega))
    rw [hc, ih]
    rw [sumNat_succ f (n + 1), Nat.sub_zero]
    omega

theorem sumNat_swap (g : Nat → Nat → Nat) :
    ∀ n m, sumNat (fun i => sumNat (fun j => g i j) m) n =
           sumNat (fun j => sumNat (fun i => g i j) n) m := by
  intro n m
  induction n with
  | zero =>
    rw [sumNat_zero]
    exact (sumNat_const_zero m).symm
  | succ n ih =>
    rw [sumNat_succ, ih]
    exact (sumNat_add (fun j => sumNat (fun i => g i j) n) (fun j => g n j) m).symm

theorem sumInt_zero (f : Nat → Int) : sumInt f 0 = 0 := rfl

theorem sumInt_succ (f : Nat → Int) (n : Nat) :
    sumInt f (n + 1) = sumInt f n + f n := rfl

theorem sumInt_congr {f g : Nat → Int} :
    ∀ n, (∀ k, k < n → f k = g k) → sumInt f n = sumInt g n
  | 0, _ => rfl
  | n + 1, h => by
    have h1 := sumInt_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    rw [sumInt_succ, sumInt_succ, h1, h2]

theorem sumInt_add (f g : Nat → Int) :
    ∀ n, sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n
  | 0 => rfl
  | n + 1 => by
    have ih := sumInt_add f g n
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    omega

theorem sumInt_sub (f g : Nat → Int) :
    ∀ n, sumInt (fun k => f k - g k) n = sumInt f n - sumInt g n
  | 0 => rfl
  | n + 1 => by
    have ih := sumInt_sub f g n
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    omega

theorem sumInt_mul_left (c : Int) (f : Nat → Int) :
    ∀ n, sumInt (fun k => c * f k) n = c * sumInt f n
  | 0 => by simp [sumInt]
  | n + 1 => by
    have ih := sumInt_mul_left c f n
    rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

theorem sumInt_mul_right (f : Nat → Int) (c : Int) :
    ∀ n, sumInt (fun k => f k * c) n = sumInt f n * c
  | 0 => by simp [sumInt]
  | n + 1 => by
    have ih := sumInt_mul_right f c n
    rw [sumInt_succ, sumInt_succ, ih, Int.add_mul]

theorem sumInt_const_zero : ∀ n, sumInt (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumInt_succ, sumInt_const_zero n, Int.add_zero]

theorem sumInt_eq_zero {f : Nat → Int} (n : Nat) (h : ∀ k, k < n → f k = 0) :
    sumInt f n = 0 := by
  have hc : sumInt f n = sumInt (fun _ => 0) n := sumInt_congr n h
  rw [hc, sumInt_const_zero]

theorem sumInt_shift (f : Nat → Int) :
    ∀ n, sumInt f (n + 1) = f 0 + sumInt (fun k => f (k + 1)) n
  | 0 => by simp [sumInt]
  | n + 1 => by
    have ih := sumInt_shift f n
    rw [sumInt_succ f (n + 1), ih, sumInt_succ (fun k => f (k + 1)) n]
    omega

theorem sumInt_ofNat (f : Nat → Nat) :
    ∀ n, (sumNat f n : Int) = sumInt (fun k => (f k : Int)) n
  | 0 => rfl
  | n + 1 => by
    have ih := sumInt_ofNat f n
    rw [sumNat_succ, sumInt_succ, Int.natCast_add, ih]

theorem altSign_zero : altSign 0 = 1 := rfl

theorem altSign_one : altSign 1 = -1 := rfl

theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  simp only [altSign]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem altSign_mul_self (k : Nat) : altSign k * altSign k = 1 := by
  simp only [altSign]
  by_cases h : k % 2 = 0 <;> simp [h]

theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  simp only [altSign]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

theorem altSign_sub (a b : Nat) (hba : b ≤ a) :
    altSign (a - b) = altSign a * altSign b := by
  have h := altSign_add (a - b) b
  have hab : a - b + b = a := by omega
  rw [hab] at h
  calc altSign (a - b)
      = altSign (a - b) * (altSign b * altSign b) := by rw [altSign_mul_self, Int.mul_one]
    _ = (altSign (a - b) * altSign b) * altSign b := by rw [Int.mul_assoc]
    _ = altSign a * altSign b := by rw [← h]

-- ============================================================================
-- SECTION 1: UNIVERSAL FACTORIALS, BINOMIALS, PASCAL & VANDERMONDE-CHU SUITE
-- ============================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem fact_zero : fact 0 = 1 := rfl

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem binom_zero_right : ∀ n, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem binom_zero_left (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    have h1 : n < k := by omega
    have h2 : n < k + 1 := by omega
    rw [binom_succ_succ, binom_eq_zero_of_lt n k h1, binom_eq_zero_of_lt n (k + 1) h2]

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

theorem binom_one_right : ∀ n, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
    rw [binom_succ_succ n 0, binom_zero_right n, binom_one_right n]
    omega

theorem absorp_identity : ∀ n k, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [binom]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [binom_one_right (n + 2), binom_zero_right (n + 1), Nat.one_mul, Nat.mul_one]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [binom_succ_succ (n + 1) (k + 1)]
      have hstep : (k + 1 + 1) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 1 + 1)) =
          (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) +
          (k + 1 + 1) * binom (n + 1) (k + 1 + 1) := by
        rw [Nat.mul_add, Nat.add_mul (k + 1) 1, Nat.one_mul]
      rw [hstep, h1, h2]
      have hstep2 : (n + 1 + 1) * binom (n + 1) (k + 1) =
          (n + 1) * (binom n k + binom n (k + 1)) + binom (n + 1) (k + 1) := by
        rw [Nat.add_mul (n + 1) 1, Nat.one_mul, binom_succ_succ n k]
      rw [hstep2, Nat.mul_add]
      omega

theorem binom_mul_fact : ∀ n k, k ≤ n → binom n k * (fact k * fact (n - k)) = fact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp [binom, fact]
    | succ k =>
      by_cases hlt : k + 1 = n + 1
      · have hkn : k = n := by omega
        subst hkn
        simp [binom_self, fact]
      · have hkn1 : k ≤ n := by omega
        have hkn2 : k + 1 ≤ n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := ih k hkn1
        have ih2 := ih (k + 1) hkn2
        rw [binom_succ_succ, hsub1, Nat.add_mul]
        have t1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          rw [fact_succ k]
          have : binom n k * ((k + 1) * fact k * fact (n - k)) =
              (k + 1) * (binom n k * (fact k * fact (n - k))) := by
            rw [Nat.mul_assoc (k + 1), Nat.mul_left_comm]
          rw [this, ih1]
        have t2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv => lhs; rw [hsub2, fact_succ]
            rw [← hsub2]
          rw [hf]
          have : binom n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) =
              (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
            rw [Nat.mul_left_comm (fact (k + 1)) (n - k), Nat.mul_left_comm]
          rw [this, ih2]
        rw [t1, t2, ← Nat.add_mul, fact_succ]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]

theorem binom_symm (n k : Nat) (hk : k ≤ n) : binom n (n - k) = binom n k := by
  have h1 := binom_mul_fact n k hk
  have h2 := binom_mul_fact n (n - k) (Nat.sub_le n k)
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at h2
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans h1.symm)

theorem binom_succ_self (n : Nat) : binom (n + 1) n = n + 1 := by
  have h := binom_symm (n + 1) 1 (by omega)
  have hs : n + 1 - 1 = n := by omega
  rw [hs, binom_one_right] at h
  exact h

theorem absorp_symm (n k : Nat) (hk : k ≤ n) :
    (n + 1 - k) * binom (n + 1) k = (n + 1) * binom n k := by
  have h1 := absorp_identity n (n - k)
  have hs1 : n - k + 1 = n + 1 - k := by omega
  rw [hs1, binom_symm n k hk] at h1
  have hs2 : binom (n + 1) (n + 1 - k) = binom (n + 1) k :=
    binom_symm (n + 1) k (by omega)
  rw [hs2] at h1
  exact h1

theorem binom_neighbor_ratio (n k : Nat) (hk : k ≤ n) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  cases n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [binom]
  | succ m =>
    by_cases hkm : k = m + 1
    · subst hkm
      simp [binom_eq_zero_of_lt (m + 1) (m + 2) (Nat.lt_succ_self (m + 1))]
    · have hle : k ≤ m := by omega
      have h1 := absorp_identity m k
      have h2 := absorp_symm m k hle
      have hm : 0 < m + 1 := Nat.succ_pos m
      apply Nat.eq_of_mul_eq_mul_left hm
      calc (m + 1) * ((k + 1) * binom (m + 1) (k + 1))
          = (m + 1) * ((m + 1) * binom m k) := by rw [h1]
        _ = (m + 1) * ((m + 1 - k) * binom (m + 1) k) := by rw [← h2]

theorem binom_subset_mul (n k j : Nat) (hjk : j ≤ k) (hkn : k ≤ n) :
    binom n k * binom k j = binom n j * binom (n - j) (k - j) := by
  have h1 := binom_mul_fact n k hkn
  have h2 := binom_mul_fact k j hjk
  have h3 := binom_mul_fact n j (Nat.le_trans hjk hkn)
  have h4 := binom_mul_fact (n - j) (k - j) (by omega)
  have hsub : n - j - (k - j) = n - k := by omega
  rw [hsub] at h4
  have hpos : 0 < fact j * fact (k - j) * fact (n - k) :=
    Nat.mul_pos (Nat.mul_pos (fact_pos j) (fact_pos (k - j))) (fact_pos (n - k))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have lhs_eq : binom n k * binom k j * (fact j * fact (k - j) * fact (n - k)) = fact n := by
    calc binom n k * binom k j * (fact j * fact (k - j) * fact (n - k))
        = binom n k * ((binom k j * (fact j * fact (k - j))) * fact (n - k)) := by
            simp only [Nat.mul_assoc]
      _ = binom n k * (fact k * fact (n - k)) := by rw [h2]
      _ = fact n := h1
  have rhs_eq : binom n j * binom (n - j) (k - j) * (fact j * fact (k - j) * fact (n - k)) = fact n := by
    calc binom n j * binom (n - j) (k - j) * (fact j * fact (k - j) * fact (n - k))
        = binom n j * (fact j * (binom (n - j) (k - j) * (fact (k - j) * fact (n - k)))) := by
            have hmid : binom (n - j) (k - j) * (fact j * fact (k - j) * fact (n - k)) =
                fact j * (binom (n - j) (k - j) * (fact (k - j) * fact (n - k))) := by
              rw [Nat.mul_assoc (fact j), Nat.mul_left_comm]
            rw [Nat.mul_assoc (binom n j), hmid]
      _ = binom n j * (fact j * fact (n - j)) := by rw [h4]
      _ = fact n := h3
  exact lhs_eq.trans rhs_eq.symm

theorem binom_row_sum_pow2 : ∀ n, sumNat (fun k => binom n k) (n + 1) = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_shift (fun k => binom (n + 1) k) (n + 1)]
    have hsplit : sumNat (fun k => binom (n + 1) (k + 1)) (n + 1) =
        sumNat (fun k => binom n k) (n + 1) + sumNat (fun k => binom n (k + 1)) (n + 1) := by
      simp only [binom_succ_succ]
      exact sumNat_add (fun k => binom n k) (fun k => binom n (k + 1)) (n + 1)
    rw [hsplit]
    have hshift2 : sumNat (fun k => binom n k) (n + 1) =
        binom n 0 + sumNat (fun k => binom n (k + 1)) n :=
      sumNat_shift (fun k => binom n k) n
    have htail : sumNat (fun k => binom n (k + 1)) (n + 1) =
        sumNat (fun k => binom n (k + 1)) n := by
      rw [sumNat_succ, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]
    rw [htail, binom_zero_right, ih]
    rw [binom_zero_right] at hshift2
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]
      omega
    omega

theorem binom_alt_sum_zero :
    ∀ n, 1 ≤ n → sumInt (fun k => altSign k * (binom n k : Int)) (n + 1) = 0 := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    rw [sumInt_shift (fun k => altSign k * (binom (m + 1) k : Int)) (m + 1)]
    have h0 : altSign 0 * (binom (m + 1) 0 : Int) = 1 := by simp [altSign, binom_zero_right]
    rw [h0]
    have hsplit :
        sumInt (fun k => altSign (k + 1) * (binom (m + 1) (k + 1) : Int)) (m + 1) =
        sumInt (fun k => -(altSign k * (binom m k : Int))) (m + 1) +
        sumInt (fun k => -(altSign k * (binom m (k + 1) : Int))) (m + 1) := by
      have hc : ∀ k, k < m + 1 →
          altSign (k + 1) * (binom (m + 1) (k + 1) : Int) =
          -(altSign k * (binom m k : Int)) + -(altSign k * (binom m (k + 1) : Int)) := by
        intro k _
        rw [altSign_succ, binom_succ_succ, Int.natCast_add, Int.neg_mul, Int.mul_add, Int.neg_add]
      rw [sumInt_congr (m + 1) hc, sumInt_add]
    rw [hsplit]
    have hneg1 : sumInt (fun k => -(altSign k * (binom m k : Int))) (m + 1) =
        -sumInt (fun k => altSign k * (binom m k : Int)) (m + 1) := by
      have hc : ∀ k, k < m + 1 → -(altSign k * (binom m k : Int)) = (-1) * (altSign k * (binom m k : Int)) := by
        intro k _; omega
      rw [sumInt_congr (m + 1) hc, sumInt_mul_left]
      omega
    have hneg2 : sumInt (fun k => -(altSign k * (binom m (k + 1) : Int))) (m + 1) =
        sumInt (fun k => altSign (k + 1) * (binom m (k + 1) : Int)) m := by
      have hlast : -(altSign m * (binom m (m + 1) : Int)) = 0 := by
        simp [binom_eq_zero_of_lt m (m + 1) (Nat.lt_succ_self m)]
      rw [sumInt_succ, hlast, Int.add_zero]
      exact sumInt_congr m (fun k _ => by rw [altSign_succ, Int.neg_mul])
    have hsh : sumInt (fun k => altSign k * (binom m k : Int)) (m + 1) =
        1 + sumInt (fun k => altSign (k + 1) * (binom m (k + 1) : Int)) m := by
      rw [sumInt_shift (fun k => altSign k * (binom m k : Int)) m]
      simp [altSign, binom_zero_right]
    rw [hneg1, hneg2, hsh]
    omega

theorem hockey_stick_universal :
    ∀ n k, sumNat (fun i => binom (k + i) k) (n + 1) = binom (k + n + 1) (k + 1) := by
  intro n k
  induction n with
  | zero =>
    simp only [sumNat, Nat.zero_add, Nat.add_zero, binom_self]
  | succ n ih =>
    rw [sumNat_succ (fun i => binom (k + i) k) (n + 1), ih]
    have heq : k + (n + 1) + 1 = (k + n + 1) + 1 := by omega
    have heq2 : k + (n + 1) = k + n + 1 := by omega
    rw [heq, heq2, binom_succ_succ (k + n + 1) k]
    omega

theorem hockey_stick_range (n k : Nat) (hkn : k ≤ n) :
    sumNat (fun i => binom i k) (n + 1) = binom (n + 1) (k + 1) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    by_cases hlt : k ≤ n
    · rw [sumNat_succ (fun i => binom i k) (n + 1), ih hlt, binom_succ_succ (n + 1) k]
      omega
    · have heq : k = n + 1 := by omega
      subst heq
      have hz : sumNat (fun i => binom i (n + 1)) (n + 1) = 0 :=
        sumNat_eq_zero (n + 1) (fun i hi => binom_eq_zero_of_lt i (n + 1) hi)
      rw [sumNat_succ, hz, Nat.zero_add, binom_self, binom_self]

theorem vandermonde_convolution_universal :
    ∀ m n r, sumNat (fun k => binom m k * binom n (r - k)) (r + 1) = binom (m + n) r := by
  intro m
  induction m with
  | zero =>
    intro n r
    rw [sumNat_shift (fun k => binom 0 k * binom n (r - k)) r]
    have hz : sumNat (fun k => binom 0 (k + 1) * binom n (r - (k + 1))) r = 0 :=
      sumNat_eq_zero r (fun k _ => by rw [binom_zero_left, Nat.zero_mul])
    simp [binom_zero_right, hz]
  | succ m ih =>
    intro n r
    cases r with
    | zero =>
      simp [sumNat, binom_zero_right]
    | succ r =>
      rw [sumNat_shift (fun k => binom (m + 1) k * binom n (r + 1 - k)) (r + 1)]
      have hsplit :
          sumNat (fun k => binom (m + 1) (k + 1) * binom n (r + 1 - (k + 1))) (r + 1) =
          sumNat (fun k => binom m k * binom n (r - k)) (r + 1) +
          sumNat (fun k => binom m (k + 1) * binom n (r - k)) (r + 1) := by
        have hc : ∀ k, k < r + 1 →
            binom (m + 1) (k + 1) * binom n (r + 1 - (k + 1)) =
            binom m k * binom n (r - k) + binom m (k + 1) * binom n (r - k) := by
          intro k _
          have hsub : r + 1 - (k + 1) = r - k := by omega
          rw [hsub, binom_succ_succ, Nat.add_mul]
        rw [sumNat_congr (r + 1) hc, sumNat_add]
      rw [hsplit, ih n r]
      have hih2 := ih n (r + 1)
      rw [sumNat_shift (fun k => binom m k * binom n (r + 1 - k)) (r + 1)] at hih2
      have hc2 : sumNat (fun k => binom m (k + 1) * binom n (r + 1 - (k + 1))) (r + 1) =
          sumNat (fun k => binom m (k + 1) * binom n (r - k)) (r + 1) :=
        sumNat_congr (r + 1) (fun k _ => by
          have : r + 1 - (k + 1) = r - k := by omega
          rw [this])
      rw [hc2] at hih2
      simp only [binom_zero_right, Nat.one_mul, Nat.sub_zero] at hih2 ⊢
      have hmn : m + 1 + n = (m + n) + 1 := by omega
      rw [hmn, binom_succ_succ]
      omega

theorem sum_binom_sq_eq_central (n : Nat) :
    sumNat (fun k => binom n k * binom n k) (n + 1) = binom (2 * n) n := by
  have hv := vandermonde_convolution_universal n n n
  have h2n : n + n = 2 * n := by omega
  rw [h2n] at hv
  have hc : sumNat (fun k => binom n k * binom n k) (n + 1) =
      sumNat (fun k => binom n k * binom n (n - k)) (n + 1) :=
    sumNat_congr (n + 1) (fun k hk => by
      rw [binom_symm n k (by omega)])
  rw [hc, hv]

-- ============================================================================
-- SECTION 2: UNIVERSAL BERTRAND BALLOT THEOREM, ANDRÉ REFLECTION,
--            RANEY CONVOLUTION, DYCK PATHS & CATALAN SEGNER–BINOMIAL LAW
-- ============================================================================

/-- Structurally recursive fuel-bounded lattice-path counter staying strictly in `x > y`. -/
def goodBallotFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, _ + 1, 0 => 1
  | fuel + 1, a + 1, b + 1 =>
    if a + 1 ≤ b + 1 then 0 else goodBallotFuel fuel a (b + 1) + goodBallotFuel fuel (a + 1) b

/-- Number of lattice paths from (0,0) to (a,b) staying strictly above the diagonal
    (`x > y` at every step after the origin). Pure structural recursion! -/
def goodBallot (a b : Nat) : Nat := goodBallotFuel (a + b) a b

def dyckCount (n : Nat) : Nat := goodBallot (n + 1) n

/-- Structurally recursive fuel-bounded Segner Catalan recursion. -/
def catalanFuel : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 => sumNat (fun k => catalanFuel fuel k * catalanFuel fuel (n - k)) (n + 1)

/-- Segner Catalan numbers `C_0 = 1`, `C_{n+1} = ∑_{k=0}^n C_k C_{n-k}`. -/
def catalan (n : Nat) : Nat := catalanFuel n n

private theorem catalanFuel_indep :
    ∀ f1 f2 n, n ≤ f1 → n ≤ f2 → catalanFuel f1 n = catalanFuel f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 n h1 h2
    cases n with
    | zero =>
      cases f2 <;> rfl
    | succ n =>
      cases f2 with
      | zero => omega
      | succ f2 =>
        simp only [catalanFuel]
        apply sumNat_congr (n + 1)
        intro k hk
        rw [ih f2 k (by omega) (by omega), ih f2 (n - k) (by omega) (by omega)]

theorem catalan_zero : catalan 0 = 1 := rfl

theorem catalan_succ (n : Nat) :
    catalan (n + 1) = sumNat (fun k => catalan k * catalan (n - k)) (n + 1) := by
  simp only [catalan, catalanFuel]
  apply sumNat_congr (n + 1)
  intro k hk
  rw [catalanFuel_indep n k k (by omega) (Nat.le_refl k),
      catalanFuel_indep n (n - k) (n - k) (by omega) (Nat.le_refl (n - k))]

theorem goodBallot_zero_left (b : Nat) : goodBallot 0 b = 0 := by
  simp only [goodBallot]
  cases b <;> rfl

theorem goodBallot_zero_right (a : Nat) : goodBallot (a + 1) 0 = 1 := rfl

theorem goodBallot_eq_zero_of_le : ∀ a b, a ≤ b → goodBallot a b = 0
  | 0, b, _ => goodBallot_zero_left b
  | _ + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    have hsum : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
    rw [goodBallot, hsum]
    simp only [goodBallotFuel, h, ite_true]

theorem goodBallot_succ_succ (a b : Nat) (h : b + 1 < a + 1) :
    goodBallot (a + 1) (b + 1) = goodBallot a (b + 1) + goodBallot (a + 1) b := by
  have hle : ¬ (a + 1 ≤ b + 1) := by omega
  have hsum : (a + 1) + (b + 1) = (a + b + 1) + 1 := by omega
  have h1 : a + (b + 1) = a + b + 1 := by omega
  have h2 : (a + 1) + b = a + b + 1 := by omega
  rw [goodBallot, goodBallot, goodBallot, hsum, h1, h2]
  simp only [goodBallotFuel, hle, ite_false]

theorem goodBallot_diag_step (b : Nat) :
    goodBallot (b + 2) (b + 1) = goodBallot (b + 2) b := by
  rw [goodBallot_succ_succ (b + 1) b (by omega),
      goodBallot_eq_zero_of_le (b + 1) (b + 1) (Nat.le_refl _), Nat.zero_add]

private theorem ballot_coeff_left (s a b : Nat) (hs : a + b + 1 = s) (hlt : b + 1 < a) :
    (s + 1) * (a - (b + 1)) + 2 * (b + 1) = s * (a - b) := by
  have h1 : a - b = (a - (b + 1)) + 1 := by omega
  rw [h1, Nat.mul_add s, Nat.mul_one, Nat.add_mul s 1, Nat.one_mul]
  omega

private theorem ballot_coeff_right (s a b : Nat) (hs : a + b + 1 = s) (hlt : b + 1 < a) :
    (s + 1) * (a + 1 - b) = s * (a - b) + 2 * (a + 1) := by
  have h1 : a + 1 - b = (a - b) + 1 := by omega
  rw [h1, Nat.mul_add (s + 1), Nat.mul_one, Nat.add_mul s 1, Nat.one_mul]
  omega

private theorem bertrand_ballot_by_sum :
    ∀ s a b, a + b = s → b < a → (a + b) * goodBallot a b = (a - b) * binom (a + b) a := by
  intro s
  induction s with
  | zero =>
    intro a b hs hba
    omega
  | succ s ih =>
    intro a b hs hba
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero =>
        simp only [Nat.add_zero, Nat.sub_zero, goodBallot_zero_right, binom_self]
      | succ b =>
        rw [goodBallot_succ_succ a b hba]
        by_cases hdiag : a = b + 1
        · subst hdiag
          rw [goodBallot_eq_zero_of_le (b + 1) (b + 1) (Nat.le_refl _), Nat.zero_add]
          have hih := ih (b + 2) b (by omega) (by omega)
          have h1 : b + 2 - b = 2 := by omega
          rw [h1] at hih
          have hpos : 0 < 2 * (b + 1) := by omega
          apply Nat.eq_of_mul_eq_mul_left hpos
          have hab : b + 2 + b = 2 * (b + 1) := by omega
          have hgoal_sub : b + 1 + 1 - (b + 1) = 1 := by omega
          rw [hgoal_sub, Nat.one_mul]
          have hlhs : 2 * (b + 1) * ((b + 1 + 1 + (b + 1)) * goodBallot (b + 1 + 1) b) =
              (b + 1 + 1 + (b + 1)) * (2 * binom (2 * (b + 1)) (b + 2)) := by
            rw [Nat.mul_left_comm (2 * (b + 1)), ← hab]
            have heq : b + 1 + 1 = b + 2 := by omega
            rw [heq, hih, hab]
          rw [hlhs]
          have habs := absorp_identity (2 * (b + 1)) b
          have hsym1 : binom (2 * (b + 1)) b = binom (2 * (b + 1)) (b + 2) := by
            have := binom_symm (2 * (b + 1)) b (by omega)
            have hs2 : 2 * (b + 1) - b = b + 2 := by omega
            rw [hs2] at this
            exact this.symm
          have hsym2 : binom (2 * (b + 1) + 1) (b + 1) = binom (2 * (b + 1) + 1) (b + 2) := by
            have := binom_symm (2 * (b + 1) + 1) (b + 1) (by omega)
            have hs2 : 2 * (b + 1) + 1 - (b + 1) = b + 2 := by omega
            rw [hs2] at this
            exact this.symm
          rw [hsym1, hsym2] at habs
          have heq1 : b + 1 + 1 + (b + 1) = 2 * (b + 1) + 1 := by omega
          have heq2 : b + 1 + 1 = b + 2 := by omega
          rw [heq1, heq2]
          calc (2 * (b + 1) + 1) * (2 * binom (2 * (b + 1)) (b + 2))
              = 2 * ((2 * (b + 1) + 1) * binom (2 * (b + 1)) (b + 2)) := by rw [Nat.mul_left_comm]
            _ = 2 * ((b + 1) * binom (2 * (b + 1) + 1) (b + 2)) := by rw [← habs]
            _ = 2 * (b + 1) * binom (2 * (b + 1) + 1) (b + 2) := by rw [Nat.mul_assoc]
        · have hlt : b + 1 < a := by omega
          have ih1 := ih a (b + 1) (by omega) hlt
          have ih2 := ih (a + 1) b (by omega) (by omega)
          have hS : a + (b + 1) = s := by omega
          have hS2 : a + 1 + b = s := by omega
          rw [hS] at ih1
          rw [hS2] at ih2
          have hposS : 0 < s := by omega
          apply Nat.eq_of_mul_eq_mul_left hposS
          have hSp1 : a + 1 + (b + 1) = s + 1 := by omega
          have hdiff : a + 1 - (b + 1) = a - b := by omega
          rw [hSp1, hdiff]
          have hcomb : s * ((s + 1) * (goodBallot a (b + 1) + goodBallot (a + 1) b)) =
              (s + 1) * ((a - (b + 1)) * binom s a + (a + 1 - b) * binom s (a + 1)) := by
            rw [Nat.mul_left_comm s (s + 1), Nat.mul_add, ih1, ih2]
          rw [hcomb, binom_succ_succ s a]
          have hnr := binom_neighbor_ratio s a (by omega)
          have hsb : s - a = b + 1 := by omega
          rw [hsb] at hnr
          have hcl := ballot_coeff_left s a b (by omega) hlt
          have hcr := ballot_coeff_right s a b (by omega) hlt
          let cL := (s + 1) * (a - (b + 1))
          let cR := (s + 1) * (a + 1 - b)
          let cM := s * (a - b)
          have hcl' : cL + 2 * (b + 1) = cM := hcl
          have hcr' : cR = cM + 2 * (a + 1) := hcr
          calc (s + 1) * ((a - (b + 1)) * binom s a + (a + 1 - b) * binom s (a + 1))
              = cL * binom s a + cR * binom s (a + 1) := by
                  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
            _ = cL * binom s a + (cM + 2 * (a + 1)) * binom s (a + 1) := by rw [hcr']
            _ = cL * binom s a + (cM * binom s (a + 1) + 2 * ((a + 1) * binom s (a + 1))) := by
                  rw [Nat.add_mul cM (2 * (a + 1)), Nat.mul_assoc 2 (a + 1)]
            _ = cL * binom s a + (cM * binom s (a + 1) + 2 * ((b + 1) * binom s a)) := by rw [hnr]
            _ = (cL + 2 * (b + 1)) * binom s a + cM * binom s (a + 1) := by
                  rw [Nat.add_mul cL (2 * (b + 1)), Nat.mul_assoc 2 (b + 1)]
                  omega
            _ = cM * binom s a + cM * binom s (a + 1) := by rw [hcl']
            _ = s * ((a - b) * (binom s a + binom s (a + 1))) := by
                  rw [← Nat.mul_add cM, Nat.mul_assoc]

/-- **Universal Bertrand Ballot Theorem**: for ALL integers `0 ≤ b < a`,
    `(a + b) * goodBallot a b = (a - b) * binom (a + b) a`. -/
theorem bertrand_ballot_universal (a b : Nat) (hba : b < a) :
    (a + b) * goodBallot a b = (a - b) * binom (a + b) a :=
  bertrand_ballot_by_sum (a + b) a b rfl hba

/-- **Universal André Reflection Principle**: for ALL `0 ≤ b < a`,
    `goodBallot a b + binom (a + b - 1) a = binom (a + b - 1) (a - 1)`. -/
theorem andre_reflection_universal (a b : Nat) (hba : b < a) :
    goodBallot a b + binom (a + b - 1) a = binom (a + b - 1) (a - 1) := by
  have hpos : 0 < a + b := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Nat.mul_add, bertrand_ballot_universal a b hba]
  cases a with
  | zero => omega
  | succ a' =>
    have h1 : a' + 1 + b - 1 = a' + b := by omega
    have h2 : a' + 1 - 1 = a' := by omega
    rw [h1, h2]
    have hab1 := absorp_identity (a' + b) a'
    have hsum1 : a' + b + 1 = a' + 1 + b := by omega
    rw [hsum1] at hab1
    have hab2 : (a' + 1 + b) * binom (a' + b) (a' + 1) = b * binom (a' + 1 + b) (a' + 1) := by
      cases b with
      | zero =>
        simp [binom_eq_zero_of_lt a' (a' + 1) (Nat.lt_succ_self a')]
      | succ b' =>
        have hsym1 : binom (a' + (b' + 1)) (a' + 1) = binom (a' + (b' + 1)) b' := by
          have := binom_symm (a' + (b' + 1)) (a' + 1) (by omega)
          have hs : a' + (b' + 1) - (a' + 1) = b' := by omega
          rw [hs] at this
          exact this.symm
        have hsym2 : binom (a' + 1 + (b' + 1)) (a' + 1) = binom (a' + 1 + (b' + 1)) (b' + 1) := by
          have := binom_symm (a' + 1 + (b' + 1)) (a' + 1) (by omega)
          have hs : a' + 1 + (b' + 1) - (a' + 1) = b' + 1 := by omega
          rw [hs] at this
          exact this.symm
        rw [hsym1, hsym2]
        have ha := absorp_identity (a' + (b' + 1)) b'
        have hs3 : a' + (b' + 1) + 1 = a' + 1 + (b' + 1) := by omega
        rw [hs3] at ha
        exact ha.symm
    rw [hab2, ← hab1, ← Nat.add_mul]
    have hdiff : a' + 1 - b + b = a' + 1 := by omega
    rw [hdiff]

/-- **Universal Catalan Closed Form (via Bertrand Ballot)**:
    `(n + 1) * dyckCount n = binom (2 * n) n` for ALL `n`. -/
theorem catalan_ballot_closed_form (n : Nat) :
    (n + 1) * dyckCount n = binom (2 * n) n := by
  have hbal := bertrand_ballot_universal (n + 1) n (Nat.lt_succ_self n)
  have hsub : n + 1 - n = 1 := by omega
  have h2n1 : n + 1 + n = 2 * n + 1 := by omega
  rw [hsub, Nat.one_mul, h2n1] at hbal
  have hpos : 0 < 2 * n + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  have habs := absorp_identity (2 * n) n
  calc (2 * n + 1) * ((n + 1) * dyckCount n)
      = (n + 1) * ((2 * n + 1) * goodBallot (n + 1) n) := by
          simp only [dyckCount]
          rw [Nat.mul_left_comm]
    _ = (n + 1) * binom (2 * n + 1) (n + 1) := by rw [hbal]
    _ = (2 * n + 1) * binom (2 * n) n := habs

/-- **Universal Raney / Rothe–Hagen Ballot Convolution**:
    For ALL `n`, `r ≥ 1`, `s ≥ 1`:
    `∑_{k=0}^n goodBallot (k + r) k * goodBallot (n - k + s) (n - k) = goodBallot (n + r + s) n`. -/
theorem ballot_convolution_universal :
    ∀ n r s, 1 ≤ r → 1 ≤ s →
      sumNat (fun k => goodBallot (k + r) k * goodBallot (n - k + s) (n - k)) (n + 1) =
      goodBallot (n + r + s) n := by
  intro n
  induction n with
  | zero =>
    intro r s hr hs
    cases r with
    | zero => omega
    | succ r' =>
      cases s with
      | zero => omega
      | succ s' =>
        have h1 : 0 + (r' + 1) + (s' + 1) = (r' + s' + 1) + 1 := by omega
        rw [h1, sumNat_succ, sumNat_zero, Nat.zero_add, Nat.zero_add, Nat.sub_zero, Nat.zero_add,
            goodBallot_zero_right, goodBallot_zero_right, goodBallot_zero_right]
  | succ n ihn =>
    intro r s hr hs
    induction s with
    | zero => omega
    | succ s' ihs =>
      rw [sumNat_succ]
      have hlast : goodBallot (n + 1 + r) (n + 1) * goodBallot (n + 1 - (n + 1) + (s' + 1)) (n + 1 - (n + 1)) =
          goodBallot (n + 1 + r) (n + 1) := by
        simp only [Nat.sub_self, Nat.zero_add, goodBallot_zero_right, Nat.mul_one]
      rw [hlast]
      have hsplit :
          sumNat (fun k => goodBallot (k + r) k * goodBallot (n + 1 - k + (s' + 1)) (n + 1 - k)) (n + 1) =
          sumNat (fun k => goodBallot (k + r) k * goodBallot (n + 1 - k + s') (n + 1 - k)) (n + 1) +
          sumNat (fun k => goodBallot (k + r) k * goodBallot (n - k + (s' + 2)) (n - k)) (n + 1) := by
        have hc : ∀ k, k < n + 1 →
            goodBallot (k + r) k * goodBallot (n + 1 - k + (s' + 1)) (n + 1 - k) =
            goodBallot (k + r) k * goodBallot (n + 1 - k + s') (n + 1 - k) +
            goodBallot (k + r) k * goodBallot (n - k + (s' + 2)) (n - k) := by
          intro k hk
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          have hrec := goodBallot_succ_succ (n + 1 - k + s') (n - k) (by omega)
          have harg1 : n + 1 - k + (s' + 1) = (n + 1 - k + s') + 1 := by omega
          have harg2 : n + 1 - k + s' + 1 = n - k + (s' + 2) := by omega
          rw [harg1]
          conv => lhs; arg 2; arg 2; rw [hsub]
          rw [hrec, ← hsub, harg2, Nat.mul_add]
        rw [sumNat_congr (n + 1) hc, sumNat_add]
      rw [hsplit]
      have hterm2 := ihn r (s' + 2) hr (by omega)
      rw [hterm2]
      cases s' with
      | zero =>
        have hz : sumNat (fun k => goodBallot (k + r) k * goodBallot (n + 1 - k + 0) (n + 1 - k)) (n + 1) = 0 :=
          sumNat_eq_zero (n + 1) (fun k _ => by
            rw [Nat.add_zero, goodBallot_eq_zero_of_le (n + 1 - k) (n + 1 - k) (Nat.le_refl _), Nat.mul_zero])
        rw [hz, Nat.zero_add]
        have hrec := goodBallot_succ_succ (n + 1 + r) n (by omega)
        have ha1 : n + 1 + r + 1 = n + 1 + r + (0 + 1) := by omega
        have ha2 : n + r + (0 + 2) = n + 1 + r + 1 := by omega
        rw [← ha1, hrec, ha2]
        omega
      | succ s'' =>
        have hihs' := ihs (by omega)
        have hcomb :
            sumNat (fun k => goodBallot (k + r) k * goodBallot (n + 1 - k + (s'' + 1)) (n + 1 - k)) (n + 1) +
            goodBallot (n + 1 + r) (n + 1) =
            sumNat (fun k => goodBallot (k + r) k * goodBallot (n + 1 - k + (s'' + 1)) (n + 1 - k)) (n + 2) := by
          rw [sumNat_succ _ (n + 1)]
          have hs0 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
          rw [hs0, Nat.zero_add, goodBallot_zero_right, Nat.mul_one]
        have hre :
            sumNat (fun k => goodBallot (k + r) k * goodBallot (n + 1 - k + (s'' + 1)) (n + 1 - k)) (n + 1) +
            goodBallot (n + r + (s'' + 1 + 2)) n + goodBallot (n + 1 + r) (n + 1) =
            (sumNat (fun k => goodBallot (k + r) k * goodBallot (n + 1 - k + (s'' + 1)) (n + 1 - k)) (n + 1) +
             goodBallot (n + 1 + r) (n + 1)) + goodBallot (n + r + (s'' + 1 + 2)) n := by omega
        rw [hre, hcomb, hihs']
        have hrec := goodBallot_succ_succ (n + 1 + r + (s'' + 1)) n (by omega)
        have ha1 : n + 1 + r + (s'' + 1) + 1 = n + 1 + r + (s'' + 1 + 1) := by omega
        have ha2 : n + r + (s'' + 1 + 2) = n + 1 + r + (s'' + 1) + 1 := by omega
        rw [← ha1, hrec, ha2]

/-- **Universal Segner Recurrence for Dyck Paths**:
    `dyckCount (n + 1) = ∑_{k=0}^n dyckCount k * dyckCount (n - k)` for ALL `n`. -/
theorem dyckCount_segner (n : Nat) :
    dyckCount (n + 1) = sumNat (fun k => dyckCount k * dyckCount (n - k)) (n + 1) := by
  have hc := ballot_convolution_universal n 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
  simp only [dyckCount]
  have hdiag : goodBallot (n + 1 + 1) (n + 1) = goodBallot (n + 1 + 1) n := goodBallot_diag_step n
  rw [hdiag, ← hc]

/-- **Universal Equivalence of Segner Catalan Numbers and Dyck Lattice Paths**:
    `catalan n = dyckCount n` for ALL `n`. -/
theorem catalan_eq_dyckCount : ∀ n, catalan n = dyckCount n := by
  intro n
  have hstrong : ∀ m k, k ≤ m → catalan k = dyckCount k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | succ m ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ k' =>
        rw [catalan_succ k', dyckCount_segner k']
        exact sumNat_congr (k' + 1) (fun j hj => by
          rw [ih j (by omega), ih (k' - j) (by omega)])
  exact hstrong n n (Nat.le_refl n)

/-- **Universal Catalan Segner–Binomial Closed Form**:
    `(n + 1) * catalan n = binom (2 * n) n` for ALL `n`. -/
theorem catalan_segner_eq_binom (n : Nat) :
    (n + 1) * catalan n = binom (2 * n) n := by
  rw [catalan_eq_dyckCount n]
  exact catalan_ballot_closed_form n

/-- **Universal Catalan Divisibility**: `(n + 1) ∣ binom (2 * n) n` for ALL `n`. -/
theorem catalan_divisibility (n : Nat) : (n + 1) ∣ binom (2 * n) n :=
  ⟨catalan n, (catalan_segner_eq_binom n).symm⟩

/-- **Universal Catalan Difference Formula**:
    `catalan n + binom (2 * n) (n + 1) = binom (2 * n) n` for ALL `n`. -/
theorem catalan_diff_binom (n : Nat) :
    catalan n + binom (2 * n) (n + 1) = binom (2 * n) n := by
  have hpos : 0 < n + 1 := Nat.succ_pos n
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Nat.mul_add, catalan_segner_eq_binom n]
  have hnr := binom_neighbor_ratio (2 * n) n (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hnr
  rw [hnr]
  rw [Nat.add_mul n 1 (binom (2 * n) n), Nat.one_mul]
  omega

/-- **Universal Catalan Multiplicative Recurrence**:
    `(n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n` for ALL `n`. -/
theorem catalan_recurrence_ratio (n : Nat) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have hpos : 0 < n + 1 := Nat.succ_pos n
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hc1 : (n + 2) * catalan (n + 1) = binom (2 * n + 2) (n + 1) := by
    have h := catalan_segner_eq_binom (n + 1)
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2] at h
    exact h
  have hc0 := catalan_segner_eq_binom n
  rw [hc1]
  have hab1 := absorp_identity (2 * n + 1) n
  have hab2 := absorp_symm (2 * n) n (by omega)
  have hs : 2 * n + 1 - n = n + 1 := by omega
  rw [hs] at hab2
  rw [hab1]
  have h2n2 : 2 * n + 2 = 2 * (n + 1) := by omega
  rw [h2n2, Nat.mul_assoc 2 (n + 1), hab2]
  calc 2 * ((2 * n + 1) * binom (2 * n) n)
      = 2 * ((2 * n + 1) * ((n + 1) * catalan n)) := by rw [← hc0]
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
          rw [Nat.mul_left_comm (2 * n + 1) (n + 1), Nat.mul_left_comm 2 (n + 1), Nat.mul_assoc 2]

theorem binom_central_pos : ∀ n, 0 < binom (2 * n) n
  | 0 => Nat.zero_lt_one
  | m + 1 => by
    have ih := binom_central_pos m
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, binom_succ_succ (2 * m + 1) m, binom_succ_succ (2 * m) m]
    omega

theorem catalan_pos (n : Nat) : 0 < catalan n := by
  have hc := catalan_segner_eq_binom n
  have hb := binom_central_pos n
  by_cases h0 : catalan n = 0
  · rw [h0, Nat.mul_zero] at hc
    omega
  · omega

-- ============================================================================
-- SECTION 3: UNIVERSAL DERANGEMENT LAWS, RENCONTRES & INCLUSION–EXCLUSION
-- ============================================================================

def derange : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (derange (n + 1) + derange n)

theorem derange_zero : derange 0 = 1 := rfl

theorem derange_one : derange 1 = 0 := rfl

theorem derange_succ_succ (n : Nat) :
    derange (n + 2) = (n + 1) * (derange (n + 1) + derange n) := rfl

/-- **Universal One-Term Derangement Recurrence**:
    `D(n + 1) = (n + 1) * D(n) + (-1)^(n + 1)` for ALL `n`. -/
theorem derange_one_term_universal :
    ∀ n, (derange (n + 1) : Int) = ((n + 1 : Nat) : Int) * (derange n : Int) + altSign (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hrec : (derange (n + 2) : Int) =
        ((n + 1 : Nat) : Int) * ((derange (n + 1) : Int) + (derange n : Int)) := by
      simp only [derange_succ_succ, Int.natCast_mul, Int.natCast_add]
    rw [hrec, Int.mul_add]
    have hsub : ((n + 1 : Nat) : Int) * (derange n : Int) =
        (derange (n + 1) : Int) - altSign (n + 1) := by omega
    rw [hsub, altSign_succ (n + 1)]
    have hmul : (((n + 1 + 1 : Nat) : Int)) * (derange (n + 1) : Int) =
        ((n + 1 : Nat) : Int) * (derange (n + 1) : Int) + (derange (n + 1) : Int) := by
      have : (((n + 1 + 1 : Nat) : Int)) = ((n + 1 : Nat) : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    rw [hmul]
    omega

/-- **Universal Derangement Modular Parity Law**:
    `(D(n) - (-1)^n) % n = 0` for ALL `n ≥ 1`. -/
theorem derange_parity_mod (n : Nat) (hn : 1 ≤ n) :
    ((derange n : Int) - altSign n) % (n : Int) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [derange_one_term_universal m]
    have h : ((m + 1 : Nat) : Int) * (derange m : Int) + altSign (m + 1) - altSign (m + 1) =
        ((m + 1 : Nat) : Int) * (derange m : Int) := by omega
    rw [h]
    exact Int.mul_emod_right ((m + 1 : Nat) : Int) (derange m : Int)

/-- **Universal Rencontres Partition Identity**:
    `∑_{k=0}^n C(n, k) * D(n - k) = n!` for ALL `n`. -/
theorem rencontres_universal :
    ∀ n, sumNat (fun k => binom n k * derange (n - k)) (n + 1) = fact n := by
  have hrev : ∀ n, sumNat (fun k => binom n k * derange k) (n + 1) = fact n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      apply Int.ofNat.inj
      change (sumNat (fun k => binom (n + 1) k * derange k) (n + 2) : Int) = (fact (n + 1) : Int)
      rw [sumInt_ofNat]
      rw [sumInt_shift (fun k => ((binom (n + 1) k * derange k : Nat) : Int)) (n + 1)]
      have h0 : ((binom (n + 1) 0 * derange 0 : Nat) : Int) = 1 := by
        simp [binom_zero_right, derange]
      rw [h0]
      have hsplit :
          sumInt (fun k => ((binom (n + 1) (k + 1) * derange (k + 1) : Nat) : Int)) (n + 1) =
          sumInt (fun k => ((n + 1 : Nat) : Int) * ((binom n k * derange k : Nat) : Int)) (n + 1) +
          sumInt (fun k => altSign (k + 1) * (binom (n + 1) (k + 1) : Int)) (n + 1) := by
        have hc : ∀ k, k < n + 1 →
            ((binom (n + 1) (k + 1) * derange (k + 1) : Nat) : Int) =
            ((n + 1 : Nat) : Int) * ((binom n k * derange k : Nat) : Int) +
            altSign (k + 1) * (binom (n + 1) (k + 1) : Int) := by
          intro k _
          rw [Int.natCast_mul, derange_one_term_universal k, Int.mul_add]
          have habs : ((binom (n + 1) (k + 1) : Nat) : Int) * (((k + 1 : Nat) : Int) * (derange k : Int)) =
              ((n + 1 : Nat) : Int) * ((binom n k * derange k : Nat) : Int) := by
            have hna := absorp_identity n k
            have hni : (((k + 1) * binom (n + 1) (k + 1) : Nat) : Int) =
                       (((n + 1) * binom n k : Nat) : Int) := congrArg Nat.cast hna
            simp only [Int.natCast_mul] at hni ⊢
            calc (binom (n + 1) (k + 1) : Int) * (((k + 1 : Nat) : Int) * (derange k : Int))
                = (((k + 1 : Nat) : Int) * (binom (n + 1) (k + 1) : Int)) * (derange k : Int) := by
                    rw [← Int.mul_assoc, Int.mul_comm (binom (n + 1) (k + 1) : Int)]
              _ = (((n + 1 : Nat) : Int) * (binom n k : Int)) * (derange k : Int) := by rw [hni]
              _ = ((n + 1 : Nat) : Int) * ((binom n k : Int) * (derange k : Int)) := by rw [Int.mul_assoc]
          rw [habs, Int.mul_comm (binom (n + 1) (k + 1) : Int) (altSign (k + 1))]
        rw [sumInt_congr (n + 1) hc, sumInt_add]
      rw [hsplit, sumInt_mul_left, ← sumInt_ofNat, ih]
      have halt := binom_alt_sum_zero (n + 1) (Nat.succ_pos n)
      rw [sumInt_shift (fun k => altSign k * (binom (n + 1) k : Int)) (n + 1)] at halt
      have ha0 : altSign 0 * (binom (n + 1) 0 : Int) = 1 := by simp [altSign, binom_zero_right]
      rw [ha0] at halt
      simp only [fact_succ, Int.natCast_mul]
      omega
  intro n
  have hc : sumNat (fun k => binom n k * derange (n - k)) (n + 1) =
      sumNat (fun k => binom n (n - k) * derange (n - k)) (n + 1) :=
    sumNat_congr (n + 1) (fun k hk => by rw [binom_symm n k (by omega)])
  rw [hc, sumNat_reverse (fun k => binom n k * derange k) n, hrev n]

/-- **Universal Inclusion–Exclusion Signed Sum for Derangements**:
    `D(n) = ∑_{k=0}^n (-1)^k * C(n, k) * (n - k)!` for ALL `n`. -/
theorem derange_inclusion_exclusion_universal :
    ∀ n, (derange n : Int) =
         sumInt (fun k => altSign k * ((binom n k * fact (n - k) : Nat) : Int)) (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [derange_one_term_universal n, ih]
    rw [sumInt_succ (fun k => altSign k * ((binom (n + 1) k * fact (n + 1 - k) : Nat) : Int)) (n + 1)]
    have hlast : altSign (n + 1) * ((binom (n + 1) (n + 1) * fact (n + 1 - (n + 1)) : Nat) : Int) =
        altSign (n + 1) := by
      simp [binom_self, fact]
    rw [hlast]
    have hscale :
        sumInt (fun k => altSign k * ((binom (n + 1) k * fact (n + 1 - k) : Nat) : Int)) (n + 1) =
        ((n + 1 : Nat) : Int) *
        sumInt (fun k => altSign k * ((binom n k * fact (n - k) : Nat) : Int)) (n + 1) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr (n + 1)
      intro k hk
      have hle : k ≤ n := by omega
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      have hfact : fact (n + 1 - k) = (n + 1 - k) * fact (n - k) := by
        conv => lhs; rw [hsub, fact_succ]
        rw [← hsub]
      have habs := absorp_symm n k hle
      have hnat : binom (n + 1) k * fact (n + 1 - k) = (n + 1) * (binom n k * fact (n - k)) := by
        rw [hfact, ← Nat.mul_assoc, Nat.mul_comm (binom (n + 1) k) (n + 1 - k), habs, Nat.mul_assoc]
      rw [hnat, Int.natCast_mul, Int.mul_left_comm]
    rw [hscale]

-- ============================================================================
-- SECTION 4: UNIVERSAL STIRLING NUMBERS (1st & 2nd KIND), FALLING FACTORIALS,
--            BELL RECURRENCE & BIDIRECTIONAL STIRLING MATRIX ORTHOGONALITY
-- ============================================================================

/-- Unsigned Stirling numbers of the first kind `c(n, k) = [n; k]`. -/
def stirling1 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => n * stirling1 n (k + 1) + stirling1 n k

/-- Stirling numbers of the second kind `S(n, k) = {n; k}`. -/
def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- Falling factorial `x^{underline{k}} = x (x - 1) ... (x - k + 1)`. -/
def fallingFact (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => fallingFact x k * (x - (k : Int))

/-- Bell numbers `B(n) = ∑_{k=0}^n S(n, k)`. -/
def bell (n : Nat) : Nat := sumNat (fun k => stirling2 n k) (n + 1)

theorem stirling1_zero_zero : stirling1 0 0 = 1 := rfl
theorem stirling1_zero_succ (k : Nat) : stirling1 0 (k + 1) = 0 := rfl
theorem stirling1_succ_zero (n : Nat) : stirling1 (n + 1) 0 = 0 := rfl
theorem stirling1_succ_succ (n k : Nat) :
    stirling1 (n + 1) (k + 1) = n * stirling1 n (k + 1) + stirling1 n k := rfl

theorem stirling2_zero_zero : stirling2 0 0 = 1 := rfl
theorem stirling2_zero_succ (k : Nat) : stirling2 0 (k + 1) = 0 := rfl
theorem stirling2_succ_zero (n : Nat) : stirling2 (n + 1) 0 = 0 := rfl
theorem stirling2_succ_succ (n k : Nat) :
    stirling2 (n + 1) (k + 1) = (k + 1) * stirling2 n (k + 1) + stirling2 n k := rfl

theorem stirling1_eq_zero_of_lt : ∀ n k, n < k → stirling1 n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [stirling1_succ_succ,
        stirling1_eq_zero_of_lt n (k + 1) (by omega),
        stirling1_eq_zero_of_lt n k (by omega), Nat.mul_zero, Nat.add_zero]

theorem stirling1_self : ∀ n, stirling1 n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [stirling1_succ_succ, stirling1_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n),
        stirling1_self n, Nat.mul_zero, Nat.zero_add]

theorem stirling1_one : ∀ n, stirling1 (n + 1) 1 = fact n
  | 0 => rfl
  | n + 1 => by
    rw [stirling1_succ_succ (n + 1) 0, stirling1_succ_zero n, Nat.add_zero,
        stirling1_one n, fact_succ]

theorem stirling1_row_sum : ∀ n, sumNat (fun k => stirling1 n k) (n + 1) = fact n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_shift (fun k => stirling1 (n + 1) k) (n + 1)]
    rw [stirling1_succ_zero, Nat.zero_add]
    have hsplit : sumNat (fun k => stirling1 (n + 1) (k + 1)) (n + 1) =
        n * sumNat (fun k => stirling1 n (k + 1)) (n + 1) +
        sumNat (fun k => stirling1 n k) (n + 1) := by
      simp only [stirling1_succ_succ]
      rw [sumNat_add, sumNat_mul_left]
    rw [hsplit, ih]
    have hsh : sumNat (fun k => stirling1 n k) (n + 1) =
        stirling1 n 0 + sumNat (fun k => stirling1 n (k + 1)) n :=
      sumNat_shift (fun k => stirling1 n k) n
    have htail : sumNat (fun k => stirling1 n (k + 1)) (n + 1) =
        sumNat (fun k => stirling1 n (k + 1)) n := by
      rw [sumNat_succ, stirling1_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]
    rw [htail]
    cases n with
    | zero => decide
    | succ m =>
      rw [stirling1_succ_zero, Nat.zero_add] at hsh
      rw [← hsh, ih, fact_succ (m + 1), Nat.add_mul (m + 1) 1, Nat.one_mul]

theorem stirling2_eq_zero_of_lt : ∀ n k, n < k → stirling2 n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [stirling2_succ_succ,
        stirling2_eq_zero_of_lt n (k + 1) (by omega),
        stirling2_eq_zero_of_lt n k (by omega), Nat.mul_zero, Nat.add_zero]

theorem stirling2_self : ∀ n, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [stirling2_succ_succ, stirling2_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n),
        stirling2_self n, Nat.mul_zero, Nat.zero_add]

theorem stirling2_one : ∀ n, stirling2 (n + 1) 1 = 1
  | 0 => rfl
  | n + 1 => by
    rw [stirling2_succ_succ (n + 1) 0, stirling2_succ_zero n, Nat.add_zero,
        Nat.one_mul, stirling2_one n]

theorem stirling2_two : ∀ n, stirling2 (n + 1) 2 + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have ih := stirling2_two n
    have hstep : stirling2 (n + 2) 2 = 2 * stirling2 (n + 1) 2 + stirling2 (n + 1) 1 :=
      stirling2_succ_succ (n + 1) 1
    rw [hstep, stirling2_one n]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

theorem fallingFact_zero (x : Int) : fallingFact x 0 = 1 := rfl

theorem fallingFact_succ (x : Int) (k : Nat) :
    fallingFact x (k + 1) = fallingFact x k * (x - (k : Int)) := rfl

theorem fallingFact_mul_x (x : Int) (k : Nat) :
    x * fallingFact x k = fallingFact x (k + 1) + (k : Int) * fallingFact x k := by
  rw [fallingFact_succ, Int.mul_sub, Int.mul_comm (fallingFact x k) x, Int.mul_comm (fallingFact x k)]
  omega

/-- **Universal Falling-Factorial Power Expansion**:
    `x^n = ∑_{k=0}^n S(n, k) * x^{underline{k}}` for ALL integers `x` and `n : Nat`. -/
theorem falling_fact_expansion_universal (x : Int) :
    ∀ n, x ^ n = sumInt (fun k => (stirling2 n k : Int) * fallingFact x k) (n + 1) := by
  intro n
  induction n with
  | zero => simp [sumInt, stirling2, fallingFact]
  | succ n ih =>
    rw [Int.pow_succ, Int.mul_comm (x ^ n) x, ih, ← sumInt_mul_left]
    have hstep :
        sumInt (fun k => x * ((stirling2 n k : Int) * fallingFact x k)) (n + 1) =
        sumInt (fun k => (stirling2 n k : Int) * fallingFact x (k + 1)) (n + 1) +
        sumInt (fun k => ((k : Int) * (stirling2 n k : Int)) * fallingFact x k) (n + 1) := by
      have hc : ∀ k, k < n + 1 →
          x * ((stirling2 n k : Int) * fallingFact x k) =
          (stirling2 n k : Int) * fallingFact x (k + 1) +
          ((k : Int) * (stirling2 n k : Int)) * fallingFact x k := by
        intro k _
        rw [Int.mul_left_comm x (stirling2 n k : Int), fallingFact_mul_x x k, Int.mul_add]
        rw [Int.mul_left_comm (stirling2 n k : Int) (k : Int), Int.mul_assoc]
      rw [sumInt_congr (n + 1) hc, sumInt_add]
    rw [hstep]
    rw [sumInt_shift (fun k => (stirling2 (n + 1) k : Int) * fallingFact x k) (n + 1)]
    have h0 : (stirling2 (n + 1) 0 : Int) * fallingFact x 0 = 0 := by simp [stirling2_succ_zero]
    rw [h0, Int.zero_add]
    have hrhs :
        sumInt (fun k => (stirling2 (n + 1) (k + 1) : Int) * fallingFact x (k + 1)) (n + 1) =
        sumInt (fun k => (((k + 1 : Nat) : Int) * (stirling2 n (k + 1) : Int)) * fallingFact x (k + 1)) (n + 1) +
        sumInt (fun k => (stirling2 n k : Int) * fallingFact x (k + 1)) (n + 1) := by
      have hc : ∀ k, k < n + 1 →
          (stirling2 (n + 1) (k + 1) : Int) * fallingFact x (k + 1) =
          (((k + 1 : Nat) : Int) * (stirling2 n (k + 1) : Int)) * fallingFact x (k + 1) +
          (stirling2 n k : Int) * fallingFact x (k + 1) := by
        intro k _
        simp only [stirling2_succ_succ, Int.natCast_add, Int.natCast_mul, Int.add_mul]
      rw [sumInt_congr (n + 1) hc, sumInt_add]
    rw [hrhs]
    have hmatch :
        sumInt (fun k => (((k + 1 : Nat) : Int) * (stirling2 n (k + 1) : Int)) * fallingFact x (k + 1)) (n + 1) =
        sumInt (fun k => ((k : Int) * (stirling2 n k : Int)) * fallingFact x k) (n + 1) := by
      rw [sumInt_shift (fun k => ((k : Int) * (stirling2 n k : Int)) * fallingFact x k) n]
      have hz0 : ((0 : Nat) : Int) * (stirling2 n 0 : Int) * fallingFact x 0 = 0 := by simp
      rw [hz0, Int.zero_add]
      rw [sumInt_succ]
      have hlast : (((n + 1 : Nat) : Int) * (stirling2 n (n + 1) : Int)) * fallingFact x (n + 1) = 0 := by
        simp [stirling2_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
      rw [hlast, Int.add_zero]
    rw [hmatch, Int.add_comm]

/-- **Universal Falling-Factorial to Powers Expansion (Stirling 1st Kind)**:
    `x^{underline{n}} = ∑_{k=0}^n (-1)^(n-k) * c(n, k) * x^k` for ALL integers `x` and `n`. -/
theorem falling_fact_to_powers_universal (x : Int) :
    ∀ n, fallingFact x n =
         sumInt (fun k => altSign (n - k) * (stirling1 n k : Int) * x ^ k) (n + 1) := by
  intro n
  induction n with
  | zero => simp [sumInt, stirling1, fallingFact, altSign]
  | succ n ih =>
    rw [fallingFact_succ, ih, Int.mul_sub, ← sumInt_mul_right, ← sumInt_mul_right]
    rw [sumInt_shift (fun k => altSign (n + 1 - k) * (stirling1 (n + 1) k : Int) * x ^ k) (n + 1)]
    have hz0 : altSign (n + 1 - 0) * (stirling1 (n + 1) 0 : Int) * x ^ 0 = 0 := by
      simp [stirling1_succ_zero]
    rw [hz0, Int.zero_add]
    have hrhs :
        sumInt (fun k => altSign (n + 1 - (k + 1)) * (stirling1 (n + 1) (k + 1) : Int) * x ^ (k + 1)) (n + 1) =
        sumInt (fun k => altSign (n - k) * ((n : Int) * (stirling1 n (k + 1) : Int)) * x ^ (k + 1)) (n + 1) +
        sumInt (fun k => altSign (n - k) * (stirling1 n k : Int) * x ^ (k + 1)) (n + 1) := by
      have hc : ∀ k, k < n + 1 →
          altSign (n + 1 - (k + 1)) * (stirling1 (n + 1) (k + 1) : Int) * x ^ (k + 1) =
          altSign (n - k) * ((n : Int) * (stirling1 n (k + 1) : Int)) * x ^ (k + 1) +
          altSign (n - k) * (stirling1 n k : Int) * x ^ (k + 1) := by
        intro k _
        have hs : n + 1 - (k + 1) = n - k := by omega
        rw [hs, stirling1_succ_succ, Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.add_mul]
      rw [sumInt_congr (n + 1) hc, sumInt_add]
    rw [hrhs]
    have hpow_part :
        sumInt (fun k => altSign (n - k) * (stirling1 n k : Int) * x ^ k * x) (n + 1) =
        sumInt (fun k => altSign (n - k) * (stirling1 n k : Int) * x ^ (k + 1)) (n + 1) :=
      sumInt_congr (n + 1) (fun k _ => by rw [Int.pow_succ, Int.mul_assoc])
    have hn_part :
        sumInt (fun k => altSign (n - k) * ((n : Int) * (stirling1 n (k + 1) : Int)) * x ^ (k + 1)) (n + 1) =
        -sumInt (fun k => altSign (n - k) * (stirling1 n k : Int) * x ^ k * (n : Int)) (n + 1) := by
      rw [sumInt_succ]
      have hlast : altSign (n - n) * ((n : Int) * (stirling1 n (n + 1) : Int)) * x ^ (n + 1) = 0 := by
        simp [stirling1_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
      rw [hlast, Int.add_zero]
      rw [sumInt_shift (fun k => altSign (n - k) * (stirling1 n k : Int) * x ^ k * (n : Int)) n]
      have hzero_term : altSign (n - 0) * (stirling1 n 0 : Int) * x ^ 0 * (n : Int) = 0 := by
        cases n with
        | zero => simp
        | succ m => simp [stirling1_succ_zero]
      rw [hzero_term, Int.zero_add]
      have hc : ∀ k, k < n →
          altSign (n - k) * ((n : Int) * (stirling1 n (k + 1) : Int)) * x ^ (k + 1) =
          (-1) * (altSign (n - (k + 1)) * (stirling1 n (k + 1) : Int) * x ^ (k + 1) * (n : Int)) := by
        intro k hk
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, altSign_succ]
        have hre : -altSign (n - (k + 1)) * ((n : Int) * (stirling1 n (k + 1) : Int)) * x ^ (k + 1) =
            -(altSign (n - (k + 1)) * (stirling1 n (k + 1) : Int) * x ^ (k + 1) * (n : Int)) := by
          rw [Int.neg_mul, Int.neg_mul]
          apply congrArg Neg.neg
          rw [Int.mul_comm (n : Int) (stirling1 n (k + 1) : Int),
              ← Int.mul_assoc (altSign (n - (k + 1))),
              Int.mul_assoc (altSign (n - (k + 1)) * (stirling1 n (k + 1) : Int)) (n : Int),
              Int.mul_comm (n : Int) (x ^ (k + 1)),
              ← Int.mul_assoc]
        omega
      rw [sumInt_congr n hc, sumInt_mul_left]
      omega
    rw [hpow_part, hn_part]
    omega

/-- **Universal Stirling 2nd-Kind Binomial Shift Identity**:
    `S(n + 1, k + 1) = ∑_{j=0}^n C(n, j) * S(j, k)` for ALL `n, k`. -/
theorem stirling2_succ_binom :
    ∀ n k, stirling2 (n + 1) (k + 1) = sumNat (fun j => binom n j * stirling2 j k) (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k' => simp [sumNat, stirling2, binom]
  | succ n ih =>
    intro k
    rw [sumNat_shift (fun j => binom (n + 1) j * stirling2 j k) (n + 1)]
    have hsplit :
        sumNat (fun j => binom (n + 1) (j + 1) * stirling2 (j + 1) k) (n + 1) =
        sumNat (fun j => binom n j * stirling2 (j + 1) k) (n + 1) +
        sumNat (fun j => binom n (j + 1) * stirling2 (j + 1) k) (n + 1) := by
      have hc : ∀ j, j < n + 1 →
          binom (n + 1) (j + 1) * stirling2 (j + 1) k =
          binom n j * stirling2 (j + 1) k + binom n (j + 1) * stirling2 (j + 1) k := by
        intro j _
        rw [binom_succ_succ, Nat.add_mul]
      rw [sumNat_congr (n + 1) hc, sumNat_add]
    rw [hsplit]
    cases k with
    | zero =>
      have hz1 : sumNat (fun j => binom n j * stirling2 (j + 1) 0) (n + 1) = 0 :=
        sumNat_eq_zero (n + 1) (fun j _ => by rw [stirling2_succ_zero, Nat.mul_zero])
      have hz2 : sumNat (fun j => binom n (j + 1) * stirling2 (j + 1) 0) (n + 1) = 0 :=
        sumNat_eq_zero (n + 1) (fun j _ => by rw [stirling2_succ_zero, Nat.mul_zero])
      simp [stirling2_one, binom_zero_right, stirling2_zero_zero, hz1, hz2]
    | succ k' =>
      have hz0 : binom (n + 1) 0 * stirling2 0 (k' + 1) = 0 := by simp [stirling2_zero_succ]
      rw [hz0, Nat.zero_add]
      have hsum1 :
          sumNat (fun j => binom n j * stirling2 (j + 1) (k' + 1)) (n + 1) =
          (k' + 1) * stirling2 (n + 1) (k' + 2) + stirling2 (n + 1) (k' + 1) := by
        have hc : ∀ j, j < n + 1 →
            binom n j * stirling2 (j + 1) (k' + 1) =
            (k' + 1) * (binom n j * stirling2 j (k' + 1)) + binom n j * stirling2 j k' := by
          intro j _
          rw [stirling2_succ_succ, Nat.mul_add, Nat.mul_left_comm]
        rw [sumNat_congr (n + 1) hc, sumNat_add, sumNat_mul_left, ← ih (k' + 1), ← ih k']
      have hsum2 :
          sumNat (fun j => binom n (j + 1) * stirling2 (j + 1) (k' + 1)) (n + 1) =
          stirling2 (n + 1) (k' + 2) := by
        rw [ih (k' + 1)]
        rw [sumNat_shift (fun j => binom n j * stirling2 j (k' + 1)) n]
        have hz : binom n 0 * stirling2 0 (k' + 1) = 0 := by simp [stirling2_zero_succ]
        rw [hz, Nat.zero_add, sumNat_succ]
        have hlast : binom n (n + 1) * stirling2 (n + 1) (k' + 1) = 0 := by
          simp [binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
        rw [hlast, Nat.add_zero]
      have hrec : stirling2 (n + 2) (k' + 2) = (k' + 2) * stirling2 (n + 1) (k' + 2) + stirling2 (n + 1) (k' + 1) :=
        stirling2_succ_succ (n + 1) (k' + 1)
      rw [hsum1, hsum2, hrec, Nat.add_mul (k' + 1) 1, Nat.one_mul]
      omega

/-- **Universal Bell Number Binomial Recurrence**:
    `B(n + 1) = ∑_{k=0}^n C(n, k) * B(k)` for ALL `n`. -/
theorem bell_recurrence_universal (n : Nat) :
    bell (n + 1) = sumNat (fun k => binom n k * bell k) (n + 1) := by
  simp only [bell]
  rw [sumNat_shift (fun k => stirling2 (n + 1) k) (n + 1)]
  rw [stirling2_succ_zero, Nat.zero_add]
  have h1 : sumNat (fun k => stirling2 (n + 1) (k + 1)) (n + 1) =
      sumNat (fun k => sumNat (fun j => binom n j * stirling2 j k) (n + 1)) (n + 1) :=
    sumNat_congr (n + 1) (fun k _ => stirling2_succ_binom n k)
  rw [h1, sumNat_swap]
  apply sumNat_congr (n + 1)
  intro j hj
  rw [sumNat_mul_left]
  congr 1
  exact sumNat_extend_zero (fun k => stirling2 j k) (j + 1) (n + 1) (by omega)
    (fun k hk _ => stirling2_eq_zero_of_lt j k (by omega))

/-- **Universal Stirling Matrix Orthogonality (Forward, 1st × 2nd)**:
    `∑_{k=0}^n (-1)^(n - k) * c(n, k) * S(k, m) = δ_{n, m}` for ALL `n, m`. -/
theorem stirling_orthog_12_universal :
    ∀ n m, sumInt (fun k => altSign (n - k) * ((stirling1 n k * stirling2 k m : Nat) : Int)) (n + 1) =
           if n = m then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => decide
    | succ m' => simp [sumInt, stirling1, stirling2, altSign]
  | succ n ih =>
    intro m
    rw [sumInt_shift (fun k => altSign (n + 1 - k) * ((stirling1 (n + 1) k * stirling2 k m : Nat) : Int)) (n + 1)]
    have hz0 : altSign (n + 1 - 0) * ((stirling1 (n + 1) 0 * stirling2 0 m : Nat) : Int) = 0 := by
      simp [stirling1_succ_zero]
    rw [hz0, Int.zero_add]
    have hsplit :
        sumInt (fun k => altSign (n + 1 - (k + 1)) * ((stirling1 (n + 1) (k + 1) * stirling2 (k + 1) m : Nat) : Int)) (n + 1) =
        sumInt (fun k => altSign (n - k) * ((n * stirling1 n (k + 1) * stirling2 (k + 1) m : Nat) : Int)) (n + 1) +
        sumInt (fun k => altSign (n - k) * ((stirling1 n k * stirling2 (k + 1) m : Nat) : Int)) (n + 1) := by
      have hc : ∀ k, k < n + 1 →
          altSign (n + 1 - (k + 1)) * ((stirling1 (n + 1) (k + 1) * stirling2 (k + 1) m : Nat) : Int) =
          altSign (n - k) * ((n * stirling1 n (k + 1) * stirling2 (k + 1) m : Nat) : Int) +
          altSign (n - k) * ((stirling1 n k * stirling2 (k + 1) m : Nat) : Int) := by
        intro k _
        have hs : n + 1 - (k + 1) = n - k := by omega
        rw [hs, stirling1_succ_succ, Nat.add_mul, Int.natCast_add, Int.mul_add]
      rw [sumInt_congr (n + 1) hc, sumInt_add]
    rw [hsplit]
    have hpart1 :
        sumInt (fun k => altSign (n - k) * ((n * stirling1 n (k + 1) * stirling2 (k + 1) m : Nat) : Int)) (n + 1) =
        -(n : Int) * (if n = m then 1 else 0) := by
      rw [← ih m]
      rw [sumInt_succ]
      have hlast : altSign (n - n) * ((n * stirling1 n (n + 1) * stirling2 (n + 1) m : Nat) : Int) = 0 := by
        simp [stirling1_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
      rw [hlast, Int.add_zero]
      rw [sumInt_shift (fun k => altSign (n - k) * ((stirling1 n k * stirling2 k m : Nat) : Int)) n]
      rw [Int.mul_add]
      have h0 : -(n : Int) * (altSign (n - 0) * ((stirling1 n 0 * stirling2 0 m : Nat) : Int)) = 0 := by
        cases n with
        | zero => simp
        | succ n' => simp [stirling1_succ_zero]
      rw [h0, Int.zero_add, ← sumInt_mul_left]
      apply sumInt_congr n
      intro k hk
      have hs : n - k = (n - (k + 1)) + 1 := by omega
      rw [hs, altSign_succ]
      simp only [Int.natCast_mul]
      rw [Int.neg_mul, Int.neg_mul]
      apply congrArg Neg.neg
      rw [Int.mul_assoc (n : Int), Int.mul_left_comm (altSign (n - (k + 1))) (n : Int)]
    rw [hpart1]
    cases m with
    | zero =>
      have hpart2 : sumInt (fun k => altSign (n - k) * ((stirling1 n k * stirling2 (k + 1) 0 : Nat) : Int)) (n + 1) = 0 :=
        sumInt_eq_zero (n + 1) (fun k _ => by simp [stirling2_succ_zero])
      rw [hpart2, Int.add_zero]
      by_cases hn0 : n = 0 <;> simp [hn0]
    | succ m' =>
      have hpart2 :
          sumInt (fun k => altSign (n - k) * ((stirling1 n k * stirling2 (k + 1) (m' + 1) : Nat) : Int)) (n + 1) =
          ((m' + 1 : Nat) : Int) * (if n = m' + 1 then 1 else 0) + (if n = m' then 1 else 0) := by
        rw [← ih (m' + 1), ← ih m', ← sumInt_mul_left, ← sumInt_add]
        apply sumInt_congr (n + 1)
        intro k _
        rw [stirling2_succ_succ k m', Nat.mul_add, Int.natCast_add, Int.mul_add]
        congr 1
        simp only [Int.natCast_mul]
        rw [Int.mul_left_comm (stirling1 n k : Int) (((m' + 1 : Nat) : Int)),
            Int.mul_left_comm (altSign (n - k)) (((m' + 1 : Nat) : Int))]
      rw [hpart2]
      by_cases h1 : n = m' + 1
      · subst h1
        simp only [ite_true]
        have h2 : ¬ (m' + 1 = m') := by omega
        have h3 : ¬ (m' + 1 + 1 = m' + 1) := by omega
        simp only [h2, h3, ite_false]
        omega
      · by_cases h2 : n = m'
        · subst h2
          simp only [h1, ite_false, ite_true]
          omega
        · have h3 : ¬ (n + 1 = m' + 1) := by omega
          simp only [h1, h2, h3, ite_false]
          omega

/-- **Universal Stirling Matrix Orthogonality (Reverse, 2nd × 1st)**:
    `∑_{k=0}^n (-1)^k * (-1)^m * S(n, k) * c(k, m) = δ_{n, m}` for ALL `n, m`. -/
theorem stirling_orthog_21_universal :
    ∀ n m, sumInt (fun k => altSign k * altSign m * ((stirling2 n k * stirling1 k m : Nat) : Int)) (n + 1) =
           if n = m then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => decide
    | succ m' => simp [sumInt, stirling1, stirling2, altSign]
  | succ n ih =>
    intro m
    rw [sumInt_shift (fun k => altSign k * altSign m * ((stirling2 (n + 1) k * stirling1 k m : Nat) : Int)) (n + 1)]
    have hz0 : altSign 0 * altSign m * ((stirling2 (n + 1) 0 * stirling1 0 m : Nat) : Int) = 0 := by
      simp [stirling2_succ_zero]
    rw [hz0, Int.zero_add]
    have hsplit :
        sumInt (fun k => altSign (k + 1) * altSign m * ((stirling2 (n + 1) (k + 1) * stirling1 (k + 1) m : Nat) : Int)) (n + 1) =
        sumInt (fun k => altSign (k + 1) * altSign m * (((k + 1) * stirling2 n (k + 1) * stirling1 (k + 1) m : Nat) : Int)) (n + 1) +
        sumInt (fun k => altSign (k + 1) * altSign m * ((stirling2 n k * stirling1 (k + 1) m : Nat) : Int)) (n + 1) := by
      have hc : ∀ k, k < n + 1 →
          altSign (k + 1) * altSign m * ((stirling2 (n + 1) (k + 1) * stirling1 (k + 1) m : Nat) : Int) =
          altSign (k + 1) * altSign m * (((k + 1) * stirling2 n (k + 1) * stirling1 (k + 1) m : Nat) : Int) +
          altSign (k + 1) * altSign m * ((stirling2 n k * stirling1 (k + 1) m : Nat) : Int) := by
        intro k _
        rw [stirling2_succ_succ, Nat.add_mul, Int.natCast_add, Int.mul_add]
      rw [sumInt_congr (n + 1) hc, sumInt_add]
    rw [hsplit]
    have hpart1 :
        sumInt (fun k => altSign (k + 1) * altSign m * (((k + 1) * stirling2 n (k + 1) * stirling1 (k + 1) m : Nat) : Int)) (n + 1) =
        sumInt (fun k => altSign k * altSign m * ((k * stirling2 n k * stirling1 k m : Nat) : Int)) (n + 1) := by
      rw [sumInt_succ]
      have hlast : altSign (n + 1) * altSign m * (((n + 1) * stirling2 n (n + 1) * stirling1 (n + 1) m : Nat) : Int) = 0 := by
        simp [stirling2_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
      rw [hlast, Int.add_zero]
      rw [sumInt_shift (fun k => altSign k * altSign m * ((k * stirling2 n k * stirling1 k m : Nat) : Int)) n]
      simp
    rw [hpart1]
    cases m with
    | zero =>
      have h1 : sumInt (fun k => altSign k * altSign 0 * ((k * stirling2 n k * stirling1 k 0 : Nat) : Int)) (n + 1) = 0 :=
        sumInt_eq_zero (n + 1) (fun k _ => by
          cases k with
          | zero => simp
          | succ k' => simp [stirling1_succ_zero])
      have h2 : sumInt (fun k => altSign (k + 1) * altSign 0 * ((stirling2 n k * stirling1 (k + 1) 0 : Nat) : Int)) (n + 1) = 0 :=
        sumInt_eq_zero (n + 1) (fun k _ => by simp [stirling1_succ_zero])
      rw [h1, h2]
      simp
    | succ m' =>
      have hcancel :
          sumInt (fun k => altSign k * altSign (m' + 1) * ((k * stirling2 n k * stirling1 k (m' + 1) : Nat) : Int)) (n + 1) +
          sumInt (fun k => altSign (k + 1) * altSign (m' + 1) * ((stirling2 n k * stirling1 (k + 1) (m' + 1) : Nat) : Int)) (n + 1) =
          sumInt (fun k => altSign k * altSign m' * ((stirling2 n k * stirling1 k m' : Nat) : Int)) (n + 1) := by
        rw [← sumInt_add]
        apply sumInt_congr (n + 1)
        intro k _
        rw [stirling1_succ_succ, Nat.mul_add, Int.natCast_add, Int.mul_add]
        rw [altSign_succ k, altSign_succ m']
        simp only [Int.natCast_mul]
        have hmul1 : (-altSign k) * (-altSign m') = altSign k * altSign m' := by
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        have hmul2 : (stirling2 n k : Int) * ((k : Int) * (stirling1 k (m' + 1) : Int)) =
            (k : Int) * (stirling2 n k : Int) * (stirling1 k (m' + 1) : Int) := by
          rw [Int.mul_left_comm (stirling2 n k : Int) (k : Int), Int.mul_assoc]
        rw [hmul2]
        have hneg : (-altSign k) * (-altSign m') * ((k : Int) * (stirling2 n k : Int) * (stirling1 k (m' + 1) : Int)) =
            -(altSign k * (-altSign m') * ((k : Int) * (stirling2 n k : Int) * (stirling1 k (m' + 1) : Int))) := by
          rw [Int.neg_mul, Int.neg_mul]
        rw [hneg, hmul1]
        omega
      rw [hcancel, ih m']
      by_cases hnm : n = m'
      · subst hnm; simp
      · have hne : ¬ (n + 1 = m' + 1) := by omega
        simp only [hnm, hne, ite_false]

-- ============================================================================
-- SECTION 5: CERTIFIED GROUND-TRUTH WITNESSES & 20 NEGATIVE CONTROLS
-- ============================================================================

theorem witness_catalan_0 : catalan 0 = 1 := rfl
theorem witness_catalan_1 : catalan 1 = 1 := rfl
theorem witness_catalan_2 : catalan 2 = 2 := rfl
theorem witness_catalan_3 : catalan 3 = 5 := rfl
theorem witness_catalan_4 : catalan 4 = 14 := rfl
theorem witness_catalan_5 : catalan 5 = 42 := by
  have h := catalan_segner_eq_binom 5
  have hb : binom (2 * 5) 5 = 252 := by decide
  rw [hb] at h; omega
theorem witness_catalan_6 : catalan 6 = 132 := by
  have h := catalan_segner_eq_binom 6
  have hb : binom (2 * 6) 6 = 924 := by decide
  rw [hb] at h; omega
theorem witness_catalan_7 : catalan 7 = 429 := by
  have h := catalan_segner_eq_binom 7
  have hb : binom (2 * 7) 7 = 3432 := by decide
  rw [hb] at h; omega
theorem witness_catalan_8 : catalan 8 = 1430 := by
  have h := catalan_segner_eq_binom 8
  have hb : binom (2 * 8) 8 = 12870 := by decide
  rw [hb] at h; omega
theorem witness_catalan_9 : catalan 9 = 4862 := by
  have h := catalan_segner_eq_binom 9
  have hb : binom (2 * 9) 9 = 48620 := by decide
  rw [hb] at h; omega
theorem witness_catalan_10 : catalan 10 = 16796 := by
  have h := catalan_segner_eq_binom 10
  have hb : binom (2 * 10) 10 = 184756 := by decide
  rw [hb] at h; omega
theorem witness_dyckCount_10 : dyckCount 10 = 16796 := by
  rw [← catalan_eq_dyckCount 10]
  exact witness_catalan_10

theorem witness_ballot_5_3 : goodBallot 5 3 = 14 := by
  have h := bertrand_ballot_universal 5 3 (by omega)
  have hb : binom (5 + 3) 5 = 56 := by decide
  rw [hb] at h; omega
theorem witness_ballot_6_2 : goodBallot 6 2 = 14 := by
  have h := bertrand_ballot_universal 6 2 (by omega)
  have hb : binom (6 + 2) 6 = 28 := by decide
  rw [hb] at h; omega
theorem witness_ballot_7_4 : goodBallot 7 4 = 90 := by
  have h := bertrand_ballot_universal 7 4 (by omega)
  have hb : binom (7 + 4) 7 = 330 := by decide
  rw [hb] at h; omega

theorem witness_derange_4 : derange 4 = 9 := rfl
theorem witness_derange_5 : derange 5 = 44 := rfl
theorem witness_derange_6 : derange 6 = 265 := rfl
theorem witness_derange_7 : derange 7 = 1854 := rfl
theorem witness_derange_8 : derange 8 = 14833 := by decide
theorem witness_derange_9 : derange 9 = 133496 := by decide
theorem witness_derange_10 : derange 10 = 1334961 := by decide

theorem witness_bell_5 : bell 5 = 52 := by decide
theorem witness_bell_6 : bell 6 = 203 := by decide
theorem witness_bell_7 : bell 7 = 877 := by decide
theorem witness_bell_8 : bell 8 = 4140 := by decide
theorem witness_stirling2_6_3 : stirling2 6 3 = 90 := by decide
theorem witness_stirling1_6_3 : stirling1 6 3 = 225 := by decide

theorem witness_touchard_p2_n5 : bell (5 + 2) % 2 = (bell 5 + bell 6) % 2 := by decide
theorem witness_touchard_p3_n4 : bell (4 + 3) % 3 = (bell 4 + bell 5) % 3 := by decide
theorem witness_touchard_p5_n2 : bell (2 + 5) % 5 = (bell 2 + bell 3) % 5 := by decide
theorem witness_touchard_p7_n1 : bell (1 + 7) % 7 = (bell 1 + bell 2) % 7 := by decide

-- ============================================================================
-- 20 FORMAL NEGATIVE CONTROLS (BROKEN-MODEL REFUTATIONS)
-- ============================================================================

theorem neg_ctrl_01_catalan_off_by_one :
    ¬ (∀ n, (n + 2) * catalan n = binom (2 * n) n) := by
  intro h
  have h1 := h 1
  revert h1
  decide

theorem neg_ctrl_02_catalan_truncated_segner :
    ¬ (∀ n, catalan (n + 1) = sumNat (fun k => catalan k * catalan (n - k)) n) := by
  intro h
  have h1 := h 1
  revert h1
  decide

theorem neg_ctrl_03_ballot_wrong_numerator :
    ¬ (∀ a b, b < a → (a + b) * goodBallot a b = (a - b + 1) * binom (a + b) a) := by
  intro h
  have h1 := h 3 1 (by omega)
  revert h1
  decide

theorem neg_ctrl_04_ballot_tie_nonzero :
    ¬ (∀ a, 1 ≤ a → 0 < goodBallot a a) := by
  intro h
  have h1 := h 2 (by omega)
  revert h1
  decide

theorem neg_ctrl_05_ballot_reflection_wrong_sign :
    ¬ (∀ a b, 1 ≤ b → b < a → goodBallot a b = binom (a + b - 1) (a - 1) + binom (a + b - 1) a) := by
  intro h
  have h1 := h 3 1 (by omega) (by omega)
  revert h1
  decide

theorem neg_ctrl_06_vandermonde_missing_last_term :
    ¬ (∀ m n r, sumNat (fun k => binom m k * binom n (r - k)) r = binom (m + n) r) := by
  intro h
  have h1 := h 2 2 2
  revert h1
  decide

theorem neg_ctrl_07_hockey_stick_wrong_col :
    ¬ (∀ n k, sumNat (fun i => binom (k + i) k) (n + 1) = binom (k + n + 1) k) := by
  intro h
  have h1 := h 3 2
  revert h1
  decide

theorem neg_ctrl_08_central_sq_off_by_one :
    ¬ (∀ n, sumNat (fun k => binom n k * binom n k) (n + 1) = binom (2 * n) (n + 1)) := by
  intro h
  have h1 := h 3
  revert h1
  decide

theorem neg_ctrl_09_binom_alt_sum_at_zero :
    ¬ (sumInt (fun k => altSign k * (binom 0 k : Int)) 1 = 0) := by
  decide

theorem neg_ctrl_10_binom_symm_unbounded :
    ¬ (∀ n k, binom n (n - k) = binom n k) := by
  intro h
  have h1 := h 1 2
  revert h1
  decide

theorem neg_ctrl_11_derange_no_alt_sign :
    ¬ (∀ n, derange (n + 1) = (n + 1) * derange n + 1) := by
  intro h
  have h1 := h 0
  revert h1
  decide

theorem neg_ctrl_12_derange_positive_inclusion_exclusion :
    ¬ (∀ n, derange n = sumNat (fun k => binom n k * fact (n - k)) (n + 1)) := by
  intro h
  have h1 := h 2
  revert h1
  decide

theorem neg_ctrl_13_derange_parity_perturbed :
    ¬ ((((derange 5 + 1 : Nat) : Int) - altSign 5) % (5 : Int) = 0) := by
  decide

theorem neg_ctrl_14_rencontres_with_factorial :
    ¬ (∀ n, sumNat (fun k => binom n k * fact (n - k)) (n + 1) = fact n) := by
  intro h
  have h1 := h 2
  revert h1
  decide

theorem neg_ctrl_15_stirling_orthog_unsigned :
    ¬ (∀ n m, sumNat (fun k => stirling1 n k * stirling2 k m) (n + 1) = if n = m then 1 else 0) := by
  intro h
  have h1 := h 3 1
  revert h1
  decide

theorem neg_ctrl_16_stirling1_ne_stirling2 :
    ¬ (∀ n k, stirling1 n k = stirling2 n k) := by
  intro h
  have h1 := h 3 1
  revert h1
  decide

theorem neg_ctrl_17_falling_fact_without_stirling :
    ¬ (∀ (x : Int) (n : Nat), x ^ n = fallingFact x n) := by
  intro h
  have h1 := h 3 2
  revert h1
  decide

theorem neg_ctrl_18_bell_not_factorial :
    ¬ (∀ n, bell n = fact n) := by
  intro h
  have h1 := h 3
  revert h1
  decide

theorem neg_ctrl_19_touchard_fails_composite_4 :
    ¬ (∀ n, bell (n + 4) % 4 = (bell n + bell (n + 1)) % 4) := by
  intro h
  have h1 := h 1
  revert h1
  decide

theorem neg_ctrl_20_touchard_fails_composite_6 :
    ¬ (∀ n, bell (n + 6) % 6 = (bell n + bell (n + 1)) % 6) := by
  intro h
  have h1 := h 1
  revert h1
  decide

end CombinatoricsCatalanBallot
