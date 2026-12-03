/-
  Wave 32: Standalone Zero-Mathlib Fermat's Little Theorem, First Supplement to Quadratic
  Reciprocity (p == 3 mod 4 => p ∤ y^2 + 1), Infinite Universal Mordell Elliptic Curve
  Non-Existence Family (y^2 = x^3 + 8*m^3 - 1 has NO integer points for ANY odd m in Z,
  covering Lebesgue's y^2 = x^3 + 7, y^2 = x^3 - 9, y^2 = x^3 + 215, ...), and Universal
  Negative-Pell Obstruction for ALL Primes p == 3 (mod 4)!

  Classical attribution: Fermat (1640), Euler (1750), Lebesgue (1850), Mordell (1969).
  Author: M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

namespace Wave32MordellCurves

-- ============================================================================
-- SECTION 1: ZERO-MATHLIB PRIMALITY, EUCLID'S LEMMA & FERMAT'S LITTLE THEOREM
-- ============================================================================

/-- Elementary primality predicate in pure Lean 4 core (no Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 <= p /\ ∀ d : Nat, d ∣ p -> d = 1 \/ d = p

/-- Euclid's Lemma: if p is prime and p | a * b, then p | a or p | b. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a \/ p ∣ b := by
  have hg_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg_dvd with hg1 | hgp
  · right
    -- gcd(p, a) = 1 and p | a * b => p | b
    exact (Nat.Coprime.dvd_of_dvd_mul_left hg1 hdvd)
  · left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a

/-- If p is prime and 1 <= k < p, then p does not divide k. -/
theorem prime_not_dvd_lt {p k : Nat} (_hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    ¬ (p ∣ k) := by
  intro hd
  have hle : p <= k := Nat.le_of_dvd hk0 hd
  omega

/-- Factorial in Nat. -/
def fact : Nat -> Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

/-- If p is prime and k < p, then p does not divide k!. -/
theorem prime_not_dvd_fact {p k : Nat} (hp : IsPrime p) (hkp : k < p) :
    ¬ (p ∣ fact k) := by
  induction k with
  | zero =>
    dsimp [fact]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.1
    omega
  | succ m ih =>
    dsimp [fact]
    intro hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact prime_not_dvd_lt hp (by omega) hkp h1
    · exact ih (by omega) h2

/-- Pascal binomial coefficient in Nat. -/
def choose : Nat -> Nat -> Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_gt_zero (a b : Nat) (h : a < b) : choose a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ _ => rfl
  | succ x ih =>
    cases b with
    | zero => omega
    | succ y =>
      dsimp [choose]
      rw [ih y (by omega), ih (y + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [choose]
    rw [ih, choose_gt_zero m (m + 1) (by omega)]

/-- Classic identity: choose n k * k! * (n - k)! = n! for all k <= n. -/
theorem choose_mul_fact (n k : Nat) (hk : k <= n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    cases k with
    | zero =>
      rw [choose_zero]
      dsimp [fact]
      grind
    | succ j =>
      by_cases hjm : j = m
      · subst hjm
        rw [choose_self (j + 1)]
        have hsub : j + 1 - (j + 1) = 0 := by omega
        rw [hsub]
        dsimp [fact]
        grind
      · have hjlt : j + 1 <= m := by omega
        have h1 := ih j (by omega)
        have h2 := ih (j + 1) hjlt
        have hsub1 : m - j = (m - (j + 1)) + 1 := by omega
        have hsub2 : m + 1 - (j + 1) = m - j := by omega
        rw [hsub2]
        dsimp [choose, fact]
        have hf1 : fact (m - j) = (m - j) * fact (m - (j + 1)) := by
          rw [hsub1]; rfl
        have hstep :
            (choose m j + choose m (j + 1)) * (((j + 1) * fact j) * fact (m - j)) =
            (j + 1) * (choose m j * (fact j * fact (m - j))) +
            (m - j) * (choose m (j + 1) * (fact (j + 1) * fact (m - (j + 1)))) := by
          have hf2 : fact (j + 1) = (j + 1) * fact j := rfl
          rw [hf2, hf1]; grind
        rw [hstep, h1, h2]
        have hsum : j + 1 + (m - j) = m + 1 := by omega
        grind

/-- Prime divisibility of interior binomial coefficients: if p is prime and 1 <= k < p, p | choose p k. -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 <= k) (hkp : k < p) :
    p ∣ choose p k := by
  have heq := choose_mul_fact p k (by omega)
  have hpf : p ∣ fact p := by
    cases p with
    | zero => have := hp.1; omega
    | succ m => exact ⟨fact m, rfl⟩
  rw [← heq] at hpf
  rcases prime_dvd_mul hp hpf with h1 | h2
  · exact h1
  · rcases prime_dvd_mul hp h2 with h3 | h4
    · exact False.elim (prime_not_dvd_fact hp hkp h3)
    · exact False.elim (prime_not_dvd_fact hp (by omega) h4)

/-- Binomial sum helper in Nat. -/
def binomSum (a n : Nat) : Nat -> Nat
  | 0     => choose n 0 * a ^ 0
  | k + 1 => binomSum a n k + choose n (k + 1) * a ^ (k + 1)

/-- Binomial theorem in Nat: (a + 1)^n = binomSum a n n. -/
theorem nat_binomial_one (a n : Nat) : (a + 1) ^ n = binomSum a n n := by
  have hshift : ∀ m k, k <= m ->
      binomSum a (m + 1) k = binomSum a m k + (if k = 0 then 0 else a * binomSum a m (k - 1)) := by
    intro m k
    induction k with
    | zero =>
      intro _; dsimp [binomSum]; rw [choose_zero, choose_zero]
    | succ j ih =>
      intro hj
      dsimp [binomSum, choose]
      rw [ih (by omega)]
      cases j with
      | zero =>
        dsimp [binomSum]; rw [choose_zero]; grind
      | succ t =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        dsimp [binomSum]
        have hp : a ^ (t + 2) = a * a ^ (t + 1) := by
          rw [Nat.pow_succ]; grind
        grind
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm := hshift m m (Nat.le_refl m)
    dsimp [binomSum]
    rw [hm, choose_self (m + 1)]
    cases m with
    | zero =>
      dsimp [binomSum]; rw [choose_zero]; grind
    | succ t =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : (a + 1) ^ (t + 2) = (a + 1) * (a + 1) ^ (t + 1) := by
        rw [Nat.pow_succ]; grind
      rw [hpow, ih]
      dsimp [binomSum]
      rw [choose_self (t + 1)]
      have hpa : a ^ (t + 2) = a * a ^ (t + 1) := by
        rw [Nat.pow_succ]; grind
      grind

/-- Freshman's Dream: for prime p and any a : Nat, ((a + 1)^p) % p = (a^p + 1) % p. -/
theorem freshman_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hp2 : 2 <= p := hp.1
  have hmid : ∀ k, k < p -> binomSum a p k % p = 1 % p := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp [binomSum]; rw [choose_zero]
    | succ j ih =>
      intro hjp
      dsimp [binomSum]
      have hdvd : p ∣ choose p (j + 1) := prime_dvd_choose hp (by omega) hjp
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.add_mod, ih (by omega)]
      have h0 : p * q * a ^ (j + 1) % p = 0 := by
        have : p * q * a ^ (j + 1) = p * (q * a ^ (j + 1)) := by grind
        rw [this, Nat.mul_mod_right]
      rw [h0, Nat.add_zero, Nat.mod_mod]
  rw [nat_binomial_one]
  cases p with
  | zero => omega
  | succ m =>
    dsimp [binomSum]
    rw [choose_self (m + 1), Nat.one_mul, Nat.add_mod, hmid m (by omega)]
    rw [← Nat.add_mod, Nat.add_comm]

/-- HEADLINE UNIVERSAL THEOREM 1 (Fermat's Little Theorem from Scratch, ZERO Mathlib!):
    For EVERY prime p and EVERY a : Nat, a^p % p = a % p. -/
theorem fermat_little_theorem {p : Nat} (hp : IsPrime p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp1 : 1 <= p := by have := hp.1; omega
    cases p with
    | zero => omega
    | succ m => rw [Nat.zero_pow (by omega)]
  | succ k ih =>
    rw [freshman_dream hp k, Nat.add_mod, ih, ← Nat.add_mod]

/-- Corollary: if p is prime and p does not divide a, then a^(p - 1) % p = 1. -/
theorem fermat_little_coprime {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : 2 <= p := hp.1
  have hflt := fermat_little_theorem hp a
  have hpow : a ^ p = a * a ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    grind
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hpos : 1 <= a ^ (p - 1) := by
      have ha0 : 0 < a := by
        cases a with
        | zero => exact False.elim (hnd (Nat.dvd_zero p))
        | succ _ => omega
      exact Nat.one_le_pow (p - 1) a ha0
    have hmul : a * a ^ (p - 1) % p = a % p := by rw [← hpow]; exact hflt
    have hsub : a * (a ^ (p - 1) - 1) = a * a ^ (p - 1) - a := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hsub]
    have hle : a <= a * a ^ (p - 1) := Nat.le_mul_of_pos_right a hpos
    have h1 := Nat.div_add_mod (a * a ^ (p - 1)) p
    have h2 := Nat.div_add_mod a p
    have hqle : a / p <= a * a ^ (p - 1) / p := Nat.div_le_div_right hle
    refine ⟨a * a ^ (p - 1) / p - a / p, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  rcases prime_dvd_mul hp hdvd with h1 | h2
  · exact False.elim (hnd h1)
  · have hpos : 1 <= a ^ (p - 1) := by
      have ha0 : 0 < a := by
        cases a with
        | zero => exact False.elim (hnd (Nat.dvd_zero p))
        | succ _ => omega
      exact Nat.one_le_pow (p - 1) a ha0
    rcases h2 with ⟨q, hq⟩
    have heq : a ^ (p - 1) = p * q + 1 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

-- ============================================================================
-- SECTION 2: FIRST SUPPLEMENT TO QUADRATIC RECIPROCITY & 3-MOD-4 PRIME FACTOR
-- ============================================================================

/-- Helper: if p | (r^2 + 1), then (r^2)^m % p = (if m % 2 = 0 then 1 else p - 1). -/
theorem sq_pow_mod_of_dvd_sq_add_one {p r : Nat} (hp : 3 <= p) (hdvd : p ∣ r ^ 2 + 1) (m : Nat) :
    (r ^ 2) ^ m % p = if m % 2 = 0 then 1 else p - 1 := by
  have hr2 : r ^ 2 % p = p - 1 := by
    rcases hdvd with ⟨q, hq⟩
    have hq1 : 1 <= q := by
      cases q with
      | zero => omega
      | succ _ => omega
    have : r ^ 2 = p * (q - 1) + (p - 1) := by
      have : p * q = p * (q - 1) + p := by
        cases q with | zero => omega | succ t => grind
      omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  induction m with
  | zero =>
    simp only [Nat.pow_zero, Nat.zero_mod, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hr2]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, hk1, ↓reduceIte]
      rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, hk1, ↓reduceIte]
      have hsq : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
        cases p with
        | zero => omega
        | succ t =>
          cases t with
          | zero => omega
          | succ u => grind
      rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- HEADLINE UNIVERSAL THEOREM 2 (First Supplement to Quadratic Reciprocity, ZERO Mathlib!):
    For EVERY prime p with p % 4 = 3 and EVERY integer y : Int, p does NOT divide y^2 + 1! -/
theorem neg_one_not_sq_mod_prime_3mod4 {p : Nat} (hp : IsPrime p) (hp3 : p % 4 = 3) (y : Int) :
    ¬ ((p : Int) ∣ y ^ 2 + 1) := by
  intro hdvd
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp3_ge : 3 <= p := by omega
  let r : Nat := (y % (p : Int)).toNat
  have hr_eq : (r : Int) = y % (p : Int) := by
    dsimp [r]
    exact Int.toNat_of_nonneg (Int.emod_nonneg y (by omega))
  have hr_dvd : p ∣ r ^ 2 + 1 := by
    rcases hdvd with ⟨k, hk⟩
    have hmod0 : (y ^ 2 + 1) % (p : Int) = 0 := by
      rw [hk, Int.mul_emod_right]
    have hcong : ((r : Int) ^ 2 + 1) % (p : Int) = (y ^ 2 + 1) % (p : Int) := by
      rw [hr_eq]
      have h1 : (y % (p : Int)) ^ 2 = (y % (p : Int)) * (y % (p : Int)) := by grind
      have h2 : y ^ 2 = y * y := by grind
      rw [h1, h2, Int.add_emod (y * y), Int.mul_emod y y,
          Int.add_emod ((y % (p : Int)) * (y % (p : Int)))]
    have hr0 : ((r ^ 2 + 1 : Nat) : Int) % (p : Int) = 0 := by
      have : ((r ^ 2 + 1 : Nat) : Int) = (r : Int) ^ 2 + 1 := by grind
      rw [this, hcong, hmod0]
    have hnat0 : (r ^ 2 + 1) % p = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hnat0
  have hnd : ¬ (p ∣ r) := by
    intro hpr
    rcases hpr with ⟨q, hq⟩
    rcases hr_dvd with ⟨t, ht⟩
    have : p * t = p * (p * q * q) + 1 := by rw [← ht, hq]; grind
    have : (p * (p * q * q) + 1) % p = 0 := by rw [← this, Nat.mul_mod_right]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hflt := fermat_little_coprime hp hnd
  let m : Nat := (p - 1) / 2
  have hm_odd : m % 2 = 1 := by dsimp [m]; omega
  have h2m : 2 * m = p - 1 := by dsimp [m]; omega
  have hpow : (r ^ 2) ^ m = r ^ (p - 1) := by
    rw [← Nat.pow_mul, h2m]
  have hsq := sq_pow_mod_of_dvd_sq_add_one hp3_ge hr_dvd m
  rw [hpow, hflt] at hsq
  have hm_ne : m % 2 ≠ 0 := by omega
  simp only [hm_ne, ↓reduceIte] at hsq
  omega

/-- Every natural number M with M % 4 = 3 has a prime divisor p with p % 4 = 3. -/
theorem exists_prime_3mod4_dvd (M : Nat) (hM : M % 4 = 3) :
    ∃ p : Nat, IsPrime p /\ p % 4 = 3 /\ p ∣ M := by
  -- Strong induction on M using Nat.strongRecOn
  refine Nat.strongRecOn (motive := fun n => n % 4 = 3 -> ∃ p, IsPrime p /\ p % 4 = 3 /\ p ∣ n) M ?_ hM
  intro n ih hn3
  by_cases hpr : IsPrime n
  · exact ⟨n, hpr, hn3, Nat.dvd_refl n⟩
  · -- n >= 3 is not prime, so there exists d | n with 1 < d < n
    have hn_ge : 3 <= n := by omega
    have hcomp : ∃ d, d ∣ n /\ 1 < d /\ d < n := by
      dsimp [IsPrime] at hpr
      have hnotall : ¬ (∀ d, d ∣ n -> d = 1 \/ d = n) := by
        intro hall; exact hpr ⟨by omega, hall⟩
      -- Classical choice from ¬∀
      have hex : ∃ d, d ∣ n /\ d ≠ 1 /\ d ≠ n := by
        by_cases h : ∃ d, d ∣ n /\ d ≠ 1 /\ d ≠ n
        · exact h
        · exfalso
          apply hnotall
          intro d hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (h ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hd, h1, h2⟩
      have hd0 : 0 < d := by
        cases d with
        | zero => rcases hd with ⟨q, hq⟩; omega
        | succ _ => omega
      have hdle : d <= n := Nat.le_of_dvd (by omega) hd
      exact ⟨d, hd, by omega, by omega⟩
    rcases hcomp with ⟨a, ⟨b, hab⟩, ha1, han⟩
    have hb1 : 1 < b := by
      by_cases hb : 1 < b
      · exact hb
      · cases b with
        | zero => omega
        | succ t =>
          have : t = 0 := by omega
          subst this; omega
    have hbn : b < n := by
      have : 2 * b <= a * b := Nat.mul_le_mul_right b (by omega)
      omega
    -- Since a * b = n == 3 (mod 4), either a % 4 = 3 or b % 4 = 3!
    have hab3 : a % 4 = 3 \/ b % 4 = 3 := by
      have hmod : (a % 4) * (b % 4) % 4 = 3 := by
        rw [← Nat.mul_mod, ← hab]; exact hn3
      have ha4 : a % 4 = 0 \/ a % 4 = 1 \/ a % 4 = 2 \/ a % 4 = 3 := by omega
      have hb4 : b % 4 = 0 \/ b % 4 = 1 \/ b % 4 = 2 \/ b % 4 = 3 := by omega
      rcases ha4 with h | h | h | h <;> rcases hb4 with g | g | g | g <;>
        (try omega) <;> (rw [h, g] at hmod; omega)
    rcases hab3 with ha3 | hb3
    · rcases ih a han ha3 with ⟨p, hp, hp3, hpa⟩
      exact ⟨p, hp, hp3, Nat.dvd_trans hpa ⟨b, hab⟩⟩
    · rcases ih b hbn hb3 with ⟨p, hp, hp3, hpb⟩
      exact ⟨p, hp, hp3, Nat.dvd_trans hpb ⟨a, by rw [hab, Nat.mul_comm]⟩⟩

-- ============================================================================
-- SECTION 3: HEADLINE UNIVERSAL MORDELL ELLIPTIC CURVE & NEGATIVE PELL THEOREMS
-- ============================================================================

/-- HEADLINE UNIVERSAL THEOREM 3 (Infinite Family of Impossible Mordell Elliptic Curves!):
    For EVERY odd integer m (m = 2*t + 1, t in Z) — yielding the infinite family
    k = 8*m^3 - 1 in {..., -1001, -217, -9, 7, 215, 999, 2743, ...} —
    the Mordell elliptic curve y^2 = x^3 + 8*m^3 - 1 has NO INTEGER POINTS (x, y) in Z^2! -/
theorem mordell_infinite_family_no_integer_points (t x y : Int) :
    y ^ 2 ≠ x ^ 3 + 8 * (2 * t + 1) ^ 3 - 1 := by
  intro h
  let m : Int := 2 * t + 1
  -- Step 1: Prove x % 4 = 1 (since y^2 % 4 in {0, 1} and (8*m^3 - 1) % 4 = 3)
  have hy4 : y ^ 2 % 4 = 0 \/ y ^ 2 % 4 = 1 := by
    have hcases : y % 4 = 0 \/ y % 4 = 1 \/ y % 4 = 2 \/ y % 4 = 3 := by omega
    have hsq : y ^ 2 % 4 = ((y % 4) * (y % 4)) % 4 := by
      have : y ^ 2 = y * y := by grind
      rw [this, Int.mul_emod]
    rw [hsq]
    rcases hcases with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
  have hx4 : x % 4 = 1 := by
    have hxc : x % 4 = 0 \/ x % 4 = 1 \/ x % 4 = 2 \/ x % 4 = 3 := by omega
    have hcube : x ^ 3 % 4 = ((x % 4) * (x % 4) * (x % 4)) % 4 := by
      have : x ^ 3 = x * x * x := by grind
      rw [this, Int.mul_emod (x * x) x, Int.mul_emod x x]
      rw [Int.mul_emod ((x % 4) * (x % 4)) (x % 4), Int.emod_emod]
    have hmod : y ^ 2 % 4 = (x ^ 3 - 1) % 4 := by
      have : y ^ 2 = (x ^ 3 - 1) + 4 * (2 * m ^ 3) := by dsimp [m]; grind
      rw [this, Int.add_mul_emod_self_left]
    rcases hxc with h0 | h0 | h0 | h0
    · have : x ^ 3 % 4 = 0 := by rw [hcube, h0]; decide
      omega
    · exact h0
    · have : x ^ 3 % 4 = 0 := by rw [hcube, h0]; decide
      omega
    · have : x ^ 3 % 4 = 3 := by rw [hcube, h0]; decide
      omega
  -- Step 2: Factor y^2 + 1 = (x + 2*m) * (x^2 - 2*m*x + 4*m^2)
  let Q : Int := x ^ 2 - 2 * m * x + 4 * m ^ 2
  have hfac : y ^ 2 + 1 = (x + 2 * m) * Q := by
    dsimp [Q, m]; grind
  -- Step 3: Q = (x - m)^2 + 3*m^2 >= 3 > 0 and Q % 4 = 3!
  have hQ_pos : 3 <= Q := by
    have h1 : Q = (x - m) ^ 2 + 3 * m ^ 2 := by dsimp [Q]; grind
    have h2 : 0 <= (x - m) ^ 2 := by
      have : (x - m) ^ 2 = (x - m) * (x - m) := by grind
      rw [this]
      by_cases hxm : 0 <= x - m
      · exact Int.mul_nonneg hxm hxm
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have h3 : 1 <= m ^ 2 := by
      have : m ^ 2 = 4 * t ^ 2 + 4 * t + 1 := by dsimp [m]; grind
      have h4 : 0 <= t * (t + 1) := by
        by_cases ht : 0 <= t
        · exact Int.mul_nonneg ht (by omega)
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have : 4 * t ^ 2 + 4 * t = 4 * (t * (t + 1)) := by grind
      omega
    omega
  have hQ_mod4 : Q % 4 = 3 := by
    have h1 : Q = (x - m) ^ 2 + 3 * m ^ 2 := by dsimp [Q]; grind
    have heven : 2 ∣ (x - m) := by
      refine ⟨(x - m) / 2, ?_⟩
      dsimp [m]; omega
    rcases heven with ⟨u, hu⟩
    have hsq1 : (x - m) ^ 2 = 4 * u ^ 2 := by rw [hu]; grind
    have hsq2 : 3 * m ^ 2 = 4 * (3 * t ^ 2 + 3 * t) + 3 := by dsimp [m]; grind
    have : Q = 4 * (u ^ 2 + 3 * t ^ 2 + 3 * t) + 3 := by rw [h1, hsq1, hsq2]; grind
    omega
  -- Step 4: Q.toNat % 4 = 3 => exists prime p == 3 (mod 4) dividing Q => p | (y^2 + 1), contradiction!
  let M : Nat := Q.toNat
  have hMQ : (M : Int) = Q := Int.toNat_of_nonneg (by omega)
  have hM3 : M % 4 = 3 := by omega
  rcases exists_prime_3mod4_dvd M hM3 with ⟨p, hp, hp3, hpM⟩
  have hpQ : (p : Int) ∣ Q := by
    rcases hpM with ⟨k, hk⟩
    refine ⟨(k : Int), ?_⟩
    rw [← hMQ, hk]; grind
  have hp_y2 : (p : Int) ∣ y ^ 2 + 1 := by
    rcases hpQ with ⟨k, hk⟩
    refine ⟨(x + 2 * m) * k, ?_⟩
    rw [hfac, hk]; grind
  exact neg_one_not_sq_mod_prime_3mod4 hp hp3 y hp_y2

/-- Classic Corollary (Lebesgue 1850): y^2 = x^3 + 7 has NO integer solutions! -/
theorem lebesgue_1850_y2_eq_x3_plus_7 (x y : Int) : y ^ 2 ≠ x ^ 3 + 7 := by
  have h := mordell_infinite_family_no_integer_points 0 x y
  intro hxy; apply h; omega

/-- Corollary: y^2 = x^3 - 9 has NO integer solutions (m = -1, t = -1)! -/
theorem mordell_y2_eq_x3_minus_9 (x y : Int) : y ^ 2 ≠ x ^ 3 - 9 := by
  have h := mordell_infinite_family_no_integer_points (-1) x y
  intro hxy; apply h; omega

/-- HEADLINE UNIVERSAL THEOREM 4 (Full Negative-Pell Obstruction for ALL Primes p == 3 mod 4!):
    For EVERY prime p == 3 (mod 4) and EVERY integer D divisible by p,
    x^2 - D * y^2 = -1 has NO integer solutions (x, y) in Z^2! -/
theorem neg_pell_impossible_any_prime_3mod4 {p : Nat} (hp : IsPrime p) (hp3 : p % 4 = 3)
    (D x y : Int) (hdvd : (p : Int) ∣ D) :
    x ^ 2 - D * y ^ 2 ≠ -1 := by
  intro h
  rcases hdvd with ⟨k, hk⟩
  have hpx : (p : Int) ∣ x ^ 2 + 1 := ⟨k * y ^ 2, by rw [hk] at h; grind⟩
  exact neg_one_not_sq_mod_prime_3mod4 hp hp3 x hpx

-- ============================================================================
-- SECTION 4: ADVERSARIAL BROKEN-MODEL NEGATIVE CONTROLS (4 ZERO-AXIOM neg_ctrl_*)
-- ============================================================================

/-- NEG CTRL 1: Even m = 0 (k = -1) DOES have an exact integer point (1, 0) on y^2 = x^3 - 1! -/
theorem neg_ctrl_even_m0_has_point : (0 : Int) ^ 2 = (1 : Int) ^ 3 + 8 * 0 ^ 3 - 1 := rfl

/-- NEG CTRL 2: Even m = 2 (k = 63) DOES have an exact integer point (1, 8) on y^2 = x^3 + 63! -/
theorem neg_ctrl_even_m2_has_point : (8 : Int) ^ 2 = (1 : Int) ^ 3 + 8 * 2 ^ 3 - 1 := rfl

/-- NEG CTRL 3: Prime p = 5 == 1 (mod 4) DOES divide 2^2 + 1 = 5! -/
theorem neg_ctrl_prime_1mod4_divides_sq_add_one : (5 : Int) ∣ (2 : Int) ^ 2 + 1 := ⟨1, rfl⟩

/-- NEG CTRL 4: Shifting k = 7 by +1 to k = 8 DOES yield integer point (1, 3) on y^2 = x^3 + 8! -/
theorem neg_ctrl_mordell_k8_has_point : (3 : Int) ^ 2 = (1 : Int) ^ 3 + 8 := rfl

#print axioms fermat_little_theorem
#print axioms neg_one_not_sq_mod_prime_3mod4
#print axioms exists_prime_3mod4_dvd
#print axioms mordell_infinite_family_no_integer_points
#print axioms lebesgue_1850_y2_eq_x3_plus_7
#print axioms mordell_y2_eq_x3_minus_9
#print axioms neg_pell_impossible_any_prime_3mod4
#print axioms neg_ctrl_even_m0_has_point
#print axioms neg_ctrl_even_m2_has_point
#print axioms neg_ctrl_prime_1mod4_divides_sq_add_one
#print axioms neg_ctrl_mordell_k8_has_point

end Wave32MordellCurves
