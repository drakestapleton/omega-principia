/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/primality_pratt_pell_units/PrimalityPrattPellLaw.lean

Standalone Zero-Mathlib Lean 4 Formalization (0 sorry, 0 native_decide, core axioms only):
  Part 1: Primality, Bezout, Euclid's Lemma, Binomial Theorem, Fermat's Little Theorem,
          and Euclidean Modular Order Division (pow_gcd_mod_eq_one).
  Part 2: Universal Pocklington-Lehmer Primality Theorem (universal_pocklington_primality)
          + Structural Binary Modular Exponentiation (modPow_eq_pow_mod).
  Part 3: Unconditional Primality Certificates:
            - Omega 64-bit Goldilocks Prime P_Gold = 2^64 - 2^32 + 1 (witness a = 7, F = 2^32 * 3)
              plus full primitive-root verification over all 6 prime factors of P_Gold - 1.
            - All 5 Fermat Primes F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257, F_4 = 65537.
            - Mersenne Primes M_31 = 2^31 - 1 and M_61 = 2^61 - 1.
  Part 4: Exact Composite & Carmichael Proofs:
            - Euler's F_5 = 641 * 6700417, Landry's F_6 = 274177 * 67280421310721,
              M_11, M_23, M_29, and Cole's 1903 M_67 = 193707721 * 761838257287.
            - Universal Korselt Theorem + Carmichael 561, 1105, 1729, 2465, 2821.
  Part 5: Universal Pell Equation Theory:
            - Brahmagupta-Fibonacci Composition, Infinite Solution Tower,
              Strict Monotonicity & Infinitely Many Solutions.
            - Universal Negative-Pell Obstructions (D % 4 = 3, 4 | D, and prime p % 4 = 3 | D).
            - Exact Fundamental Positive & Negative Pell Certificates for
              D = 2, 3, 5, 7, 13, 29, 41, 61, 94, 97, 103, 109 (15-digit Fermat challenge!).
  Part 6: 18 Broken-Model Negative Control Theorems (neg_ctrl_*).
-/

namespace PrimalityPrattPellLaw

/-! ### Part 1: Elementary Primality, Bezout, Euclid's Lemma, Fermat's Little Theorem -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Fast sound trial-division primality check for small primes (up to `1321`). -/
def noDivisorFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivisorFrom n (d + 1) fuel'

def isPrimeCheck (n : Nat) : Bool :=
  decide (2 ≤ n) && noDivisorFrom n 2 n

/-- Theorem 1: Soundness helper for `noDivisorFrom`. -/
theorem noDivisorFrom_sound :
    ∀ (fuel n d : Nat), noDivisorFrom n d fuel = true →
      ∀ k : Nat, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d _ k hdk hlt _
    omega
  | succ fuel' ih =>
    intro n d hok k hdk hlt hsq hdvd
    unfold noDivisorFrom at hok
    by_cases hgt : d * d > n
    · have hkd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at hok
      by_cases hmod : (n % d == 0) = true
      · simp only [hmod, ↓reduceIte] at hok
        exact Bool.noConfusion hok
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hkeq : k = d
        · subst hkeq
          have h0 : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have hbeq : (n % k == 0) = true := by simp [h0]
          exact hmod hbeq
        · have hlt' : d + 1 ≤ k := by omega
          have hup' : k < d + 1 + fuel' := by omega
          exact ih n (d + 1) hok k hlt' hup' hsq hdvd

/-- Theorem 2: If `isPrimeCheck n = true`, then `IsPrime n`. -/
theorem isPrime_of_check (n : Nat) (h : isPrimeCheck n = true) : IsPrime n := by
  unfold isPrimeCheck at h
  have h1 : decide (2 ≤ n) = true := (Bool.and_eq_true _ _).mp h |>.1
  have h2 : noDivisorFrom n 2 n = true := (Bool.and_eq_true _ _).mp h |>.2
  have hn2 : 2 ≤ n := of_decide_eq_true h1
  refine ⟨hn2, ?_⟩
  intro d hdvd
  by_cases hd0 : d = 0
  · subst hd0
    rcases hdvd with ⟨q, hq⟩
    omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        have hd_ge2 : 2 ≤ d := by omega
        rcases hdvd with ⟨q, hq⟩
        have hq_ge2 : 2 ≤ q := by
          by_cases hq0 : q = 0
          · subst hq0; omega
          · by_cases hq1 : q = 1
            · subst hq1; simp at hq; exact absurd hq.symm hdn
            · omega
        by_cases hdsq : d * d ≤ n
        · have hd_le : d ≤ n := Nat.le_of_dvd (by omega) ⟨q, hq⟩
          have hlt : d < 2 + n := by omega
          exact noDivisorFrom_sound n n 2 h2 d hd_ge2 hlt hdsq ⟨q, hq⟩
        · have hq_le_d : q ≤ d := by
            by_cases hqd : d < q
            · have hmul : d * d < d * q := Nat.mul_lt_mul_of_pos_left hqd (by omega)
              omega
            · omega
          have hqsq : q * q ≤ n := by
            have hmul : q * q ≤ d * q := Nat.mul_le_mul_right q hq_le_d
            omega
          have hqdvd : q ∣ n := ⟨d, by rw [hq, Nat.mul_comm]⟩
          have hq_le : q ≤ n := Nat.le_of_dvd (by omega) hqdvd
          have hqlt : q < 2 + n := by omega
          exact noDivisorFrom_sound n n 2 h2 q hq_ge2 hqlt hqsq hqdvd

/-- Theorem 3: Non-trivial factorization proves a number is composite. -/
theorem not_isPrime_of_mul {n a b : Nat} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ IsPrime n := by
  intro ⟨_, hp⟩
  have hdvd : a ∣ n := ⟨b, h.symm⟩
  rcases hp a hdvd with rfl | han
  · omega
  · have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
    omega

/-- Helper: minimal divisor `≥ 2` of any `n ≥ 2` exists. -/
theorem exists_min_divisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d ∣ n → p ≤ d := by
  suffices h : ∀ k : Nat, (∃ d, 2 ≤ d ∧ d ≤ k ∧ d ∣ n) →
      ∃ p, 2 ≤ p ∧ p ∣ n ∧ ∀ d, 2 ≤ d → d ∣ n → p ≤ d by
    exact h n ⟨n, hn, Nat.le_refl n, Nat.dvd_refl n⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨d, hd2, hd0, _⟩
    omega
  | succ k' ih =>
    intro hex
    by_cases hprev : ∃ d, 2 ≤ d ∧ d ≤ k' ∧ d ∣ n
    · exact ih hprev
    · rcases hex with ⟨d, hd2, hdk, hddvd⟩
      have hd_eq : d = k' + 1 := by
        by_cases hle : d ≤ k'
        · exact absurd ⟨d, hd2, hle, hddvd⟩ hprev
        · omega
      subst hd_eq
      refine ⟨k' + 1, hd2, hddvd, ?_⟩
      intro x hx2 hxdvd
      by_cases hle : x ≤ k'
      · exact absurd ⟨x, hx2, hle, hxdvd⟩ hprev
      · omega

/-- Theorem 4: Every `n ≥ 2` has a prime divisor `p ∣ n`. -/
theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  rcases exists_min_divisor n hn with ⟨p, hp2, hpn, hmin⟩
  refine ⟨p, ⟨hp2, ?_⟩, hpn⟩
  intro d hdp
  by_cases hd0 : d = 0
  · subst hd0; rcases hdp with ⟨q, hq⟩; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · have hd2 : 2 ≤ d := by omega
      have hdn : d ∣ n := Nat.dvd_trans hdp hpn
      have hle1 : p ≤ d := hmin d hd2 hdn
      have hle2 : d ≤ p := Nat.le_of_dvd (by omega) hdp
      exact Or.inr (Nat.le_antisymm hle2 hle1)

/-- Theorem 5: Every composite `n ≥ 2` has a prime divisor `p` with `p * p ≤ n`. -/
theorem exists_prime_dvd_le_sqrt (n : Nat) (hn : 2 ≤ n) (hcomp : ¬ IsPrime n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n ∧ p * p ≤ n := by
  rcases exists_min_divisor n hn with ⟨p, hp2, hpn, hmin⟩
  have hprime : IsPrime p := by
    refine ⟨hp2, ?_⟩
    intro d hdp
    by_cases hd0 : d = 0
    · subst hd0; rcases hdp with ⟨q, hq⟩; omega
    · by_cases hd1 : d = 1
      · exact Or.inl hd1
      · have hd2 : 2 ≤ d := by omega
        have hdn : d ∣ n := Nat.dvd_trans hdp hpn
        have hle1 : p ≤ d := hmin d hd2 hdn
        have hle2 : d ≤ p := Nat.le_of_dvd (by omega) hdp
        exact Or.inr (Nat.le_antisymm hle2 hle1)
  have hne : p ≠ n := fun h => hcomp (h ▸ hprime)
  rcases hpn with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by
    by_cases hq0 : q = 0
    · subst hq0; omega
    · by_cases hq1 : q = 1
      · subst hq1; simp at hq; exact absurd hq.symm hne
      · omega
  have hqdvd : q ∣ n := ⟨p, by rw [hq, Nat.mul_comm]⟩
  have hpq : p ≤ q := hmin q hq2 hqdvd
  have hsq : p * p ≤ n := by
    calc p * p ≤ p * q := Nat.mul_le_mul_left p hpq
      _ = n := hq.symm
  exact ⟨p, hprime, ⟨q, hq⟩, hsq⟩

/-- Helper: Standalone Bezout's identity for `Nat.gcd` over `Int`. -/
theorem bezout_nat :
    ∀ b a : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨1, 0, ?_⟩
      simp
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      rcases ih (a % b) hlt b with ⟨x', y', hxy'⟩
      have hgcd_eq : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
        have hint : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, hnat]
        omega
      refine ⟨y', x' - ((a / b : Nat) : Int) * y', ?_⟩
      rw [hgcd_eq, hxy', hdiv]
      rw [Int.mul_sub, Int.sub_mul]
      have h1 : (b : Int) * ((a / b : Nat) : Int) * y' =
          (b : Int) * (((a / b : Nat) : Int) * y') := Int.mul_assoc _ _ _
      omega

/-- Theorem 6: Coprime divisibility (Gauss's Lemma) from Bezout. -/
theorem coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  rcases bezout_nat b a with ⟨x, y, hbez⟩
  rw [hcop] at hbez
  rcases hdvd with ⟨k, hk⟩
  have hbc : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
  have hce : (c : Int) = (a : Int) * ((c : Int) * x + (k : Int) * y) := by
    calc (c : Int) = ((a : Int) * x + (b : Int) * y) * (c : Int) := by
            rw [← hbez]; omega
      _ = (a : Int) * ((c : Int) * x) + ((b : Int) * (c : Int)) * y := by
            rw [Int.add_mul]
            have t1 : (a : Int) * x * (c : Int) = (a : Int) * ((c : Int) * x) := by ac_rfl
            have t2 : (b : Int) * y * (c : Int) = (b : Int) * (c : Int) * y := by ac_rfl
            rw [t1, t2]
      _ = (a : Int) * ((c : Int) * x) + ((a : Int) * (k : Int)) * y := by
            rw [hbc]
      _ = (a : Int) * ((c : Int) * x + (k : Int) * y) := by
            rw [Int.mul_add, Int.mul_assoc]
  have hdvd_int : (a : Int) ∣ (c : Int) := ⟨(c : Int) * x + (k : Int) * y, hce⟩
  exact Int.ofNat_dvd.mp hdvd_int

/-- Theorem 7: Euclid's Lemma: if prime `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 (Nat.gcd p a) hgdvd with h1 | hp_eq
    · exact coprime_dvd_of_dvd_mul h1 h
    · exfalso
      have : p ∣ a := hp_eq ▸ Nat.gcd_dvd_right p a
      exact ha this

/-- Theorem 8: If prime `p ∣ a ^ k`, then `p ∣ a`. -/
theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1
    omega
  | succ k' ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

/-- Theorem 9: If `p` and `q` are primes and `p ∣ q`, then `p = q`. -/
theorem prime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with rfl | heq
  · have := hp.1; omega
  · exact heq

/-- Theorem 10: Product of coprime divisors divides `x`. -/
theorem mul_dvd_of_coprime {p q x : Nat} (hcop : Nat.gcd p q = 1) (hp : p ∣ x) (hq : q ∣ x) :
    p * q ∣ x := by
  rcases hp with ⟨k, rfl⟩
  have hqk : q ∣ k := coprime_dvd_of_dvd_mul (Nat.gcd_comm p q ▸ hcop) hq
  rcases hqk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

/-- Binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Theorem 11: Absorption identity `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose :
    ∀ n k : Nat, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k' => simp [choose]
  | succ n' ih =>
    intro k
    cases k with
    | zero =>
      simp only [choose, Nat.mul_one]
      have h0 := ih 0
      simp only [choose, Nat.mul_one] at h0
      omega
    | succ k' =>
      change (k' + 2) * (choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 2)) =
             (n' + 2) * (choose n' k' + choose n' (k' + 1))
      have h1 := ih k'
      have h2 := ih (k' + 1)
      rw [Nat.mul_add]
      have hstep1 : (k' + 2) * choose (n' + 1) (k' + 1) =
          (k' + 1) * choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 1) :=
        Nat.succ_mul (k' + 1) (choose (n' + 1) (k' + 1))
      rw [hstep1, h1, h2]
      have hstep2 : (n' + 2) * (choose n' k' + choose n' (k' + 1)) =
          (n' + 1) * choose n' k' + choose n' k' +
          (n' + 1) * choose n' (k' + 1) + choose n' (k' + 1) := by
        rw [Nat.mul_add, Nat.succ_mul (n' + 1) (choose n' k'),
            Nat.succ_mul (n' + 1) (choose n' (k' + 1))]
        omega
      rw [hstep2]
      change (n' + 1) * choose n' k' + (choose n' k' + choose n' (k' + 1)) +
          (n' + 1) * choose n' (k' + 1) = _
      omega

/-- Theorem 12: For prime `p` and `0 < k < p`, `p ∣ choose p k`. -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have habs : (k' + 1) * choose (p' + 1) (k' + 1) = (p' + 1) * choose p' k' :=
        succ_mul_choose p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * choose (p' + 1) (k' + 1) :=
        ⟨choose p' k', habs⟩
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · exfalso
        have hle : p' + 1 ≤ k' + 1 := Nat.le_of_dvd (by omega) h1
        omega
      · exact h2

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => sumRange n' f + f n'

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n' ih =>
    simp only [sumRange, Nat.mul_add, ih]

theorem sumRange_dvd {p n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → p ∣ f i) :
    p ∣ sumRange n f := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ n' ih =>
    simp only [sumRange]
    exact Nat.dvd_add (ih fun i hi => h i (by omega)) (h n' (by omega))

theorem sumRange_succ_shift (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n' ih =>
    simp only [sumRange] at ih ⊢
    omega

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [choose, ih, choose_gt n' (n' + 1) (by omega)]

/-- Theorem 13: Binomial Theorem `(a + 1)^n = ∑_{k=0}^n choose n k * a^k`. -/
theorem binomial_add_one (a n : Nat) :
    (a + 1) ^ n = sumRange (n + 1) (fun k => choose n k * a ^ k) := by
  induction n with
  | zero =>
    simp [sumRange, choose]
  | succ n' ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hleft : sumRange (n' + 1) (fun k => choose n' k * a ^ k) * a =
        sumRange (n' + 1) (fun k => choose n' k * a ^ (k + 1)) := by
      rw [Nat.mul_comm, sumRange_mul_left]
      congr 1
      funext k
      rw [Nat.pow_succ, Nat.mul_comm a (choose n' k * a ^ k), Nat.mul_assoc]
    rw [hleft]
    have hsplit1 : sumRange (n' + 1) (fun k => choose n' k * a ^ (k + 1)) =
        sumRange n' (fun i => choose n' i * a ^ (i + 1)) + a ^ (n' + 1) := by
      simp only [sumRange, choose_self, Nat.one_mul]
    have hsplit2 : sumRange (n' + 1) (fun k => choose n' k * a ^ k) =
        1 + sumRange n' (fun i => choose n' (i + 1) * a ^ (i + 1)) := by
      rw [sumRange_succ_shift n']
      simp [choose]
    have hrhs : sumRange (n' + 2) (fun k => choose (n' + 1) k * a ^ k) =
        1 + (sumRange n' (fun i => choose (n' + 1) (i + 1) * a ^ (i + 1)) + a ^ (n' + 1)) := by
      rw [sumRange_succ_shift (n' + 1)]
      simp only [choose, Nat.pow_zero, Nat.one_mul]
      conv => lhs; rhs; rw [sumRange]
      have htop : choose (n' + 1) (n' + 1) * a ^ (n' + 1) = a ^ (n' + 1) := by
        rw [choose_self, Nat.one_mul]
      have htop' : (choose n' n' + choose n' (n' + 1)) * a ^ (n' + 1) = a ^ (n' + 1) := htop
      rw [htop']
    have hmid : sumRange n' (fun i => choose (n' + 1) (i + 1) * a ^ (i + 1)) =
        sumRange n' (fun i => choose n' i * a ^ (i + 1)) +
        sumRange n' (fun i => choose n' (i + 1) * a ^ (i + 1)) := by
      rw [← sumRange_add]
      congr 1
      funext i
      simp only [choose, Nat.add_mul]
    rw [hsplit1, hsplit2, hrhs, hmid]
    omega

/-- Theorem 14: Freshman's Dream: for prime `p`, `(a + 1)^p % p = (a^p + 1) % p`. -/
theorem freshmans_dream {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p := by
  have hbin := binomial_add_one a p
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    have hsplit : sumRange (p' + 2) (fun k => choose (p' + 1) k * a ^ k) =
        1 + (sumRange p' (fun i => choose (p' + 1) (i + 1) * a ^ (i + 1)) + a ^ (p' + 1)) := by
      rw [sumRange_succ_shift (p' + 1)]
      conv => lhs; rhs; rw [sumRange]
      have h0 : choose (p' + 1) 0 * a ^ 0 = 1 := by simp [choose]
      have htop : choose (p' + 1) (p' + 1) * a ^ (p' + 1) = a ^ (p' + 1) := by
        rw [choose_self, Nat.one_mul]
      rw [h0, htop]
    rw [hbin, hsplit]
    have hmid_dvd : (p' + 1) ∣ sumRange p' (fun i => choose (p' + 1) (i + 1) * a ^ (i + 1)) := by
      apply sumRange_dvd
      intro i hi
      exact Nat.dvd_mul_right_of_dvd (prime_dvd_choose hp (by omega) (by omega)) (a ^ (i + 1))
    rcases hmid_dvd with ⟨m, hm⟩
    have hrew : 1 + (sumRange p' (fun i => choose (p' + 1) (i + 1) * a ^ (i + 1)) + a ^ (p' + 1)) =
        (a ^ (p' + 1) + 1) + (p' + 1) * m := by
      omega
    rw [hrew, Nat.add_mul_mod_self_left]

/-- Theorem 15: Fermat's Little Theorem (additive form): `a ^ p % p = a % p`. -/
theorem fermat_pow_mod {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero =>
    cases p with
    | zero => have := hp.1; omega
    | succ p' => simp [Nat.zero_pow (by omega : 0 < p' + 1)]
  | succ a' ih =>
    rw [freshmans_dream hp a']
    calc (a' ^ p + 1) % p = ((a' ^ p % p) + 1 % p) % p := Nat.add_mod _ _ _
      _ = ((a' % p) + 1 % p) % p := by rw [ih]
      _ = (a' + 1) % p := (Nat.add_mod a' 1 p).symm

/-- Theorem 16: Fermat's Little Theorem: if `IsPrime p` and `¬ (p ∣ a)`, then `a^(p-1) % p = 1`. -/
theorem fermat_little_theorem {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hp2 := hp.1
  have hap : a ^ p % p = a % p := fermat_pow_mod hp a
  have hfact : a ^ p = a * a ^ (p - 1) := by
    conv => lhs; rw [show p = (p - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ a ^ (p - 1) := by
    have ha0 : 0 < a := by
      by_cases h0 : a = 0
      · subst h0; exact absurd (Nat.dvd_zero p) hnd
      · omega
    exact Nat.one_le_pow (p - 1) a ha0
  have hdvd : p ∣ a * (a ^ (p - 1) - 1) := by
    have hsub : a * a ^ (p - 1) - a = a * (a ^ (p - 1) - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
    have hle : a ≤ a * a ^ (p - 1) := Nat.le_mul_of_pos_right a (by omega)
    rw [← hsub]
    have hmod_eq : (a * a ^ (p - 1)) % p = a % p := by rw [← hfact]; exact hap
    have h0 : (a * a ^ (p - 1) - a) % p = 0 := by
      have h1 : a * a ^ (p - 1) = (a * a ^ (p - 1) - a) + a := by omega
      have h2 := Nat.add_mod (a * a ^ (p - 1) - a) a p
      rw [← h1, hmod_eq] at h2
      have ha_lt : a % p < p := Nat.mod_lt a (by omega)
      have hrem_lt : (a * a ^ (p - 1) - a) % p < p := Nat.mod_lt _ (by omega)
      by_cases hsum : (a * a ^ (p - 1) - a) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h2
        omega
      · have hsubp : ((a * a ^ (p - 1) - a) % p + a % p) % p =
            (a * a ^ (p - 1) - a) % p + a % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsubp] at h2
        omega
    exact Nat.dvd_of_mod_eq_zero h0
  rcases prime_dvd_mul hp hdvd with ha | hpow
  · exact absurd ha hnd
  · rcases hpow with ⟨k, hk⟩
    have h1 : a ^ (p - 1) = 1 + p * k := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Modular power reduction helper. -/
theorem pow_mod_mul_pow_mod (a b c m : Nat) :
    a ^ (b + c) % m = ((a ^ b % m) * (a ^ c % m)) % m := by
  rw [Nat.pow_add, Nat.mul_mod]

/-- Theorem 17: If `a^e % m = 1`, then `a^(e * k) % m = 1` (for `m ≥ 2`). -/
theorem pow_mul_mod_eq_one {a e m : Nat} (hm : 2 ≤ m) (h : a ^ e % m = 1) (k : Nat) :
    a ^ (e * k) % m = 1 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  | succ k' ih =>
    rw [Nat.mul_succ, pow_mod_mul_pow_mod, ih, h, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]

/-- Theorem 18: Euclidean Modular Order Reduction: if `a^x % m = 1` and `a^y % m = 1`,
    then `a^(Nat.gcd x y) % m = 1` (for `m ≥ 2`). -/
theorem pow_gcd_mod_eq_one {a m : Nat} (hm : 2 ≤ m) :
    ∀ (y x : Nat), a ^ x % m = 1 → a ^ y % m = 1 → a ^ (Nat.gcd x y) % m = 1 := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hx hy
    by_cases hy0 : y = 0
    · subst hy0; simp [hx]
    · have hlt : x % y < y := Nat.mod_lt x (by omega)
      have hrem : a ^ (x % y) % m = 1 := by
        have hdiv : y * (x / y) + x % y = x := Nat.div_add_mod x y
        have h1 : a ^ (y * (x / y)) % m = 1 := pow_mul_mod_eq_one hm hy (x / y)
        have h2 : a ^ x % m = ((a ^ (y * (x / y)) % m) * (a ^ (x % y) % m)) % m := by
          rw [← pow_mod_mul_pow_mod, hdiv]
        rw [hx, h1, Nat.one_mul, Nat.mod_mod] at h2
        exact h2.symm
      have hgcd_eq : Nat.gcd x y = Nat.gcd y (x % y) := by
        rw [Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm]
      rw [hgcd_eq]
      exact ih (x % y) hlt y hy hrem

/-! ### Part 2: Universal Pocklington-Lehmer Primality Theorem & Structural `modPow` -/

/-- Helper: If `p ∣ n`, then `(x % n) % p = x % p`. -/
theorem mod_mod_of_dvd {x n p : Nat} (hpn : p ∣ n) : (x % n) % p = x % p := by
  rcases hpn with ⟨k, rfl⟩
  exact Nat.mod_mul_right_mod x p k

/-- Helper: If `x % n = 1` and `p ∣ n` and `2 ≤ p`, then `x % p = 1`. -/
theorem mod_eq_one_of_dvd {x n p : Nat} (hp : 2 ≤ p) (hpn : p ∣ n) (hx : x % n = 1) :
    x % p = 1 := by
  rw [← mod_mod_of_dvd hpn, hx, Nat.mod_eq_of_lt (by omega)]

/-- Helper: If `F = h * r` and `g = h * g'` with `gcd F g = h` and `q` prime dividing `r`,
    then `¬ (q ∣ g')`. -/
theorem not_dvd_of_gcd_quot {F g h r g' q : Nat}
    (hF : F = h * r) (hg : g = h * g') (hh : h = Nat.gcd F g) (hh0 : 0 < h)
    (hq : IsPrime q) (hqr : q ∣ r) : ¬ (q ∣ g') := by
  intro hqg'
  have h1 : h * q ∣ F := by
    rcases hqr with ⟨m, rfl⟩
    exact ⟨m, by rw [hF, Nat.mul_assoc]⟩
  have h2 : h * q ∣ g := by
    rcases hqg' with ⟨m, rfl⟩
    exact ⟨m, by rw [hg, Nat.mul_assoc]⟩
  have h3 : h * q ∣ h := by
    subst hh
    exact Nat.dvd_gcd h1 h2
  have hle : h * q ≤ h := Nat.le_of_dvd hh0 h3
  have hq2 := hq.1
  have hlt : h * 1 < h * q := Nat.mul_lt_mul_of_pos_left (by omega) hh0
  omega

/-- Theorem 19: **UNIVERSAL POCKLINGTON-LEHMER PRIMALITY THEOREM** (zero-Mathlib!).
    If `2 ≤ n`, `F ∣ (n - 1)`, `n < F * F`, `a^(n - 1) % n = 1`, and for every prime `q ∣ F`,
    `Nat.gcd (a^((n - 1) / q) % n - 1) n = 1`, then **`IsPrime n`** unconditionally! -/
theorem universal_pocklington_primality
    (n F a : Nat)
    (hn : 2 ≤ n)
    (hF_dvd : F ∣ (n - 1))
    (hF_sq : n < F * F)
    (hflt : a ^ (n - 1) % n = 1)
    (hwit : ∀ q : Nat, IsPrime q → q ∣ F → Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1) :
    IsPrime n := by
  by_cases hprime : IsPrime n
  · exact hprime
  · exfalso
    rcases exists_prime_dvd_le_sqrt n hn hprime with ⟨p, hp, hpn, hpsq⟩
    have hp2 := hp.1
    have hap_flt : a ^ (n - 1) % p = 1 := mod_eq_one_of_dvd hp2 hpn hflt
    have hnd_pa : ¬ (p ∣ a) := by
      intro hpa
      have hdiv : p ∣ a ^ (n - 1) := by
        rw [show n - 1 = (n - 2) + 1 by omega, Nat.pow_succ]
        exact Nat.dvd_mul_left_of_dvd hpa _
      have h0 : a ^ (n - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
      omega
    have hferm : a ^ (p - 1) % p = 1 := fermat_little_theorem hp hnd_pa
    let g := Nat.gcd (n - 1) (p - 1)
    have hag : a ^ g % p = 1 := pow_gcd_mod_eq_one hp2 (p - 1) (n - 1) hap_flt hferm
    -- Show F ∣ g
    have hFg : F ∣ g := by
      let h := Nat.gcd F g
      have hhF : h ∣ F := Nat.gcd_dvd_left F g
      have hhg : h ∣ g := Nat.gcd_dvd_right F g
      rcases hhF with ⟨r, hr⟩
      rcases hhg with ⟨g', hg'⟩
      have hFpos : 0 < F := by
        by_cases h0 : F = 0
        · subst h0; simp at hF_sq
        · omega
      have hhpos : 0 < h := by
        by_cases h0 : h = 0
        · rw [h0, Nat.zero_mul] at hr; omega
        · omega
      by_cases hr1 : r = 1
      · rw [hr1, Nat.mul_one] at hr
        rw [hr]
        exact ⟨g', hg'⟩
      · exfalso
        have hr2 : 2 ≤ r := by
          by_cases hr0 : r = 0
          · rw [hr0, Nat.mul_zero] at hr; omega
          · omega
        rcases exists_prime_dvd r hr2 with ⟨q, hq, hqr⟩
        have hqF : q ∣ F := Nat.dvd_trans hqr ⟨h, by rw [hr, Nat.mul_comm]⟩
        have hq_nd_g' : ¬ (q ∣ g') := not_dvd_of_gcd_quot hr hg' rfl hhpos hq hqr
        rcases hF_dvd with ⟨s, hs⟩
        rcases hqr with ⟨r', hr'⟩
        have hn1_eq : n - 1 = q * (h * r' * s) := by
          calc n - 1 = F * s := hs
            _ = (h * (q * r')) * s := by rw [hr, hr']
            _ = q * (h * r' * s) := by
                rw [Nat.mul_comm h (q * r'), Nat.mul_assoc q r' h,
                    Nat.mul_comm r' h, Nat.mul_assoc q (h * r') s]
        have hdivq : (n - 1) / q = h * r' * s := by
          rw [hn1_eq, Nat.mul_div_cancel_left _ (by have := hq.1; omega)]
        have hg_dvd_n1 : g ∣ n - 1 := Nat.gcd_dvd_left (n - 1) (p - 1)
        rcases hg_dvd_n1 with ⟨t, ht⟩
        have hg'_dvd : g' ∣ q * (r' * s) := by
          have heq : h * (g' * t) = h * (q * (r' * s)) := by
            calc h * (g' * t) = (h * g') * t := (Nat.mul_assoc h g' t).symm
              _ = g * t := by rw [← hg']
              _ = n - 1 := ht.symm
              _ = q * (h * r' * s) := hn1_eq
              _ = h * (q * (r' * s)) := by
                  rw [Nat.mul_assoc h r' s, ← Nat.mul_assoc q h (r' * s),
                      Nat.mul_comm q h, Nat.mul_assoc h q (r' * s)]
          have hcancel := Nat.eq_of_mul_eq_mul_left hhpos heq
          exact ⟨t, hcancel.symm⟩
        have hcop_g'q : Nat.gcd g' q = 1 := by
          have hdvd_q : Nat.gcd g' q ∣ q := Nat.gcd_dvd_right g' q
          rcases hq.2 (Nat.gcd g' q) hdvd_q with h1 | hqeq
          · exact h1
          · exfalso
            have : q ∣ g' := hqeq ▸ Nat.gcd_dvd_left g' q
            exact hq_nd_g' this
        have hg'_dvd_rs : g' ∣ r' * s := coprime_dvd_of_dvd_mul hcop_g'q hg'_dvd
        rcases hg'_dvd_rs with ⟨u, hu⟩
        have hg_dvd_quot : g ∣ (n - 1) / q := by
          refine ⟨u, ?_⟩
          rw [hdivq, hg', Nat.mul_assoc h r' s, hu, Nat.mul_assoc]
        rcases hg_dvd_quot with ⟨v, hv⟩
        have hpow1 : a ^ ((n - 1) / q) % p = 1 := by
          rw [hv]
          exact pow_mul_mod_eq_one hp2 hag v
        have hgcd1 := hwit q hq hqF
        have hrem : (a ^ ((n - 1) / q) % n) % p = 1 := by
          rw [mod_mod_of_dvd hpn, hpow1]
        have hmod_n_pos : 1 ≤ a ^ ((n - 1) / q) % n := by
          by_cases h0 : a ^ ((n - 1) / q) % n = 0
          · rw [h0, Nat.zero_mod] at hrem; omega
          · omega
        have hp_dvd_sub : p ∣ (a ^ ((n - 1) / q) % n - 1) := by
          have hsub0 : (a ^ ((n - 1) / q) % n - 1) % p = 0 := by
            have h1 : a ^ ((n - 1) / q) % n = (a ^ ((n - 1) / q) % n - 1) + 1 := by omega
            have h2 := Nat.add_mod (a ^ ((n - 1) / q) % n - 1) 1 p
            rw [← h1, hrem, Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
            have hltp : (a ^ ((n - 1) / q) % n - 1) % p < p := Nat.mod_lt _ (by omega)
            by_cases hlt : (a ^ ((n - 1) / q) % n - 1) % p + 1 < p
            · rw [Nat.mod_eq_of_lt hlt] at h2; omega
            · have hsubp : ((a ^ ((n - 1) / q) % n - 1) % p + 1) % p =
                  (a ^ ((n - 1) / q) % n - 1) % p + 1 - p := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsubp] at h2; omega
          exact Nat.dvd_of_mod_eq_zero hsub0
        have hp_dvd_1 : p ∣ 1 := hgcd1 ▸ Nat.dvd_gcd hp_dvd_sub hpn
        have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hp_dvd_1
        omega
    have hFp : F ∣ (p - 1) := Nat.dvd_trans hFg (Nat.gcd_dvd_right (n - 1) (p - 1))
    have hF_le : F ≤ p - 1 := Nat.le_of_dvd (by omega) hFp
    have hF_lt_p : F < p := by omega
    have hFF_lt_pp : F * F < p * p :=
      Nat.mul_lt_mul_of_lt_of_lt hF_lt_p hF_lt_p
    omega

/-- Helper: `(a % m) ^ k % m = a ^ k % m`. -/
theorem mod_pow_mod (a k m : Nat) : (a % m) ^ k % m = a ^ k % m := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

/-- Helper: Squaring modulo `m`. -/
def sqMod (x m : Nat) : Nat := (x * x) % m

/-- Helper: `sqMod (base ^ k % m) m = base ^ (2 * k) % m`. -/
theorem sqMod_pow (base k m : Nat) :
    sqMod (base ^ k % m) m = base ^ (2 * k) % m := by
  unfold sqMod
  rw [← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]

/-- 4-bit window modular power step (`base^r % m` for `r < 16`). -/
def powStep16 (base r m : Nat) : Nat :=
  let b1 := base % m
  let b2 := sqMod b1 m
  let b4 := sqMod b2 m
  let b8 := sqMod b4 m
  let a0 := if r % 2 == 1 then b1 else 1 % m
  let a1 := if (r / 2) % 2 == 1 then (a0 * b2) % m else a0
  let a2 := if (r / 4) % 2 == 1 then (a1 * b4) % m else a1
  if (r / 8) % 2 == 1 then (a2 * b8) % m else a2

/-- Exact soundness of `powStep16`: for all `r < 16`, `powStep16 base r m = base ^ r % m`. -/
theorem powStep16_eq (base r m : Nat) (hr : r < 16) :
    powStep16 base r m = base ^ r % m := by
  unfold powStep16
  have hb1 : base % m = base ^ 1 % m := by simp
  have hb2 : sqMod (base % m) m = base ^ 2 % m := by rw [hb1]; exact sqMod_pow base 1 m
  have hb4 : sqMod (sqMod (base % m) m) m = base ^ 4 % m := by rw [hb2]; exact sqMod_pow base 2 m
  have hb8 : sqMod (sqMod (sqMod (base % m) m) m) m = base ^ 8 % m := by rw [hb4]; exact sqMod_pow base 4 m
  dsimp only
  rw [hb8, hb4, hb2, hb1]
  have hbitN : ∀ (k w b : Nat),
      (if b % 2 == 1 then (base ^ k % m * (base ^ w % m)) % m else base ^ k % m) =
        base ^ (k + w * (b % 2)) % m := by
    intro k w b
    by_cases h1 : b % 2 = 1
    · rw [h1]; simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_one, ← Nat.mul_mod, ← Nat.pow_add]
    · have h0 : b % 2 = 0 := by omega
      rw [h0]; simp
  have ha0 : (if r % 2 == 1 then base ^ 1 % m else 1 % m) = base ^ (r % 2) % m := by
    by_cases h1 : r % 2 = 1
    · rw [h1]; simp
    · have h0 : r % 2 = 0 := by omega
      rw [h0]; simp
  rw [ha0, hbitN (r % 2) 2 (r / 2), hbitN _ 4 (r / 4), hbitN _ 8 (r / 8)]
  have hdecomp : r % 2 + 2 * ((r / 2) % 2) + 4 * ((r / 4) % 2) + 8 * ((r / 8) % 2) = r := by omega
  rw [hdecomp]

/-- Tail-recursive Base-16 modular exponentiation (17 steps cover all 68-bit exponents;
    reduces natively in `< 1 ms` under `decide` well below default `maxRecDepth = 512`). -/
def modPow16Loop (fuel acc base e m : Nat) : Nat :=
  match fuel with
  | 0 => acc % m
  | fuel' + 1 =>
    if e == 0 then acc % m
    else
      let d := e % 16
      let acc' := if d == 0 then acc else (acc * powStep16 base d m) % m
      let b2 := sqMod base m
      let b4 := sqMod b2 m
      let b8 := sqMod b4 m
      let b16 := sqMod b8 m
      modPow16Loop fuel' acc' b16 (e / 16) m

/-- Theorem 20: Exact soundness of `modPow16Loop`: whenever `e < 16 ^ fuel`,
    `modPow16Loop fuel acc base e m = (acc * base ^ e) % m`. -/
theorem modPow16Loop_eq :
    ∀ (fuel acc base e m : Nat), e < 16 ^ fuel →
      modPow16Loop fuel acc base e m = (acc * base ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc base e m hlt
    have he0 : e = 0 := by simp at hlt; omega
    subst he0
    simp [modPow16Loop]
  | succ fuel' ih =>
    intro acc base e m hlt
    unfold modPow16Loop
    by_cases he0 : e = 0
    · subst he0
      simp
    · have hbeq : (e == 0) = false := by
        cases h : (e == 0)
        · rfl
        · exfalso; exact he0 (beq_iff_eq.mp h)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : e / 16 < 16 ^ fuel' := by
        rw [Nat.pow_succ] at hlt
        omega
      have hb2 : sqMod base m = base ^ 2 % m := by
        unfold sqMod
        have h1 : base * base = base ^ 2 := by simp [Nat.pow_succ]
        rw [h1]
      have hb4 : sqMod (sqMod base m) m = base ^ 4 % m := by rw [hb2]; exact sqMod_pow base 2 m
      have hb8 : sqMod (sqMod (sqMod base m) m) m = base ^ 8 % m := by rw [hb4]; exact sqMod_pow base 4 m
      have hb16 : sqMod (sqMod (sqMod (sqMod base m) m) m) m = base ^ 16 % m := by
        rw [hb8]; exact sqMod_pow base 8 m
      rw [hb16]
      rw [ih _ (base ^ 16 % m) (e / 16) m hdiv_lt]
      have hpow16 : (base ^ 16 % m) ^ (e / 16) % m = base ^ (16 * (e / 16)) % m := by
        rw [mod_pow_mod, ← Nat.pow_mul]
      have hstep : ((if (e % 16 == 0) = true then acc else acc * powStep16 base (e % 16) m % m) *
          (base ^ 16 % m) ^ (e / 16)) % m =
          (acc * base ^ (e % 16 + 16 * (e / 16))) % m := by
        rw [Nat.mul_mod, hpow16]
        by_cases hd0 : e % 16 = 0
        · rw [hd0]
          simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, ← Nat.mul_mod]
        · have hdb : (e % 16 == 0) = false := by
            cases h : (e % 16 == 0)
            · rfl
            · exfalso; exact hd0 (beq_iff_eq.mp h)
          simp only [hdb, Bool.false_eq_true, ↓reduceIte]
          rw [powStep16_eq base (e % 16) m (Nat.mod_lt e (by omega))]
          calc (acc * (base ^ (e % 16) % m) % m % m * (base ^ (16 * (e / 16)) % m)) % m
              = (acc * (base ^ (e % 16) % m) % m * (base ^ (16 * (e / 16)) % m)) % m := by
                rw [Nat.mod_mod]
            _ = (acc * (base ^ (e % 16) % m) * base ^ (16 * (e / 16))) % m := by
                rw [← Nat.mul_mod]
            _ = ((acc * (base ^ (e % 16) % m) % m) * (base ^ (16 * (e / 16)) % m)) % m := by
                rw [Nat.mul_mod]
            _ = (((acc % m * (base ^ (e % 16) % m % m)) % m) * (base ^ (16 * (e / 16)) % m)) % m := by
                rw [Nat.mul_mod acc (base ^ (e % 16) % m) m]
            _ = (((acc % m * (base ^ (e % 16) % m)) % m) * (base ^ (16 * (e / 16)) % m)) % m := by
                rw [Nat.mod_mod]
            _ = ((acc * base ^ (e % 16) % m) * (base ^ (16 * (e / 16)) % m)) % m := by
                rw [← Nat.mul_mod acc (base ^ (e % 16)) m]
            _ = (acc * base ^ (e % 16) * base ^ (16 * (e / 16))) % m := by
                rw [← Nat.mul_mod]
            _ = (acc * base ^ (e % 16 + 16 * (e / 16))) % m := by
                rw [Nat.mul_assoc, ← Nat.pow_add]
      rw [hstep, show e % 16 + 16 * (e / 16) = e by omega]

/-- Wrapper for all exponents `< 16^17 = 2^68` (covers 64-bit Goldilocks, `M_61`, Fermat). -/
def modPow (a e m : Nat) : Nat := modPow16Loop 17 1 (a % m) e m

theorem modPow_eq_pow_mod (a e m : Nat) (h : e < 16 ^ 17) : modPow a e m = a ^ e % m := by
  unfold modPow
  rw [modPow16Loop_eq 17 1 (a % m) e m h, Nat.one_mul, mod_pow_mod]

theorem pow_mod_eq_of_modPow {a e m r : Nat} (hlt : e < 16 ^ 17) (h : modPow a e m = r) :
    a ^ e % m = r := by
  rw [← modPow_eq_pow_mod a e m hlt]; exact h

theorem pow_mod_ne_of_modPow {a e m r : Nat} (hlt : e < 16 ^ 17) (h : modPow a e m ≠ r) :
    a ^ e % m ≠ r := by
  rw [← modPow_eq_pow_mod a e m hlt]; exact h

theorem gcd_pow_mod_sub1_eq_one_of_modPow {a e m : Nat} (hlt : e < 16 ^ 17)
    (h : Nat.gcd (modPow a e m - 1) m = 1) :
    Nat.gcd (a ^ e % m - 1) m = 1 := by
  rw [← modPow_eq_pow_mod a e m hlt]; exact h

theorem gcd_pow_mod_sub1_ne_one_of_modPow {a e m : Nat} (hlt : e < 16 ^ 17)
    (h : Nat.gcd (modPow a e m - 1) m ≠ 1) :
    Nat.gcd (a ^ e % m - 1) m ≠ 1 := by
  rw [← modPow_eq_pow_mod a e m hlt]; exact h

/-- Helper: Any prime dividing `2 ^ k` equals `2`. -/
theorem prime_dvd_pow2 {q k : Nat} (hq : IsPrime q) (h : q ∣ 2 ^ k) : q = 2 := by
  have h2 : IsPrime 2 := isPrime_of_check 2 (by decide)
  exact prime_eq_of_dvd hq h2 (prime_dvd_pow hq h)

/-- Helper: Any prime dividing `2 ^ k * 3` equals `2` or `3`. -/
theorem prime_dvd_pow2_mul3 {q k : Nat} (hq : IsPrime q) (h : q ∣ 2 ^ k * 3) : q = 2 ∨ q = 3 := by
  have h3 : IsPrime 3 := isPrime_of_check 3 (by decide)
  rcases prime_dvd_mul hq h with h1 | h2
  · exact Or.inl (prime_dvd_pow2 hq h1)
  · exact Or.inr (prime_eq_of_dvd hq h3 h2)

/-! ### Part 3: Unconditional Primality Certificates (Goldilocks, Fermat F0..F4, Mersenne M31 & M61) -/

/-- Omega's 64-bit Goldilocks Prime `P_Gold = 2^64 - 2^32 + 1`. -/
def P_Gold : Nat := 18446744069414584321

/-- Theorem 21: Exact algebraic identity `P_Gold = 2^64 - 2^32 + 1`. -/
theorem goldilocks_def_eq : P_Gold = 2 ^ 64 - 2 ^ 32 + 1 := by decide

/-- Theorem 22: Complete prime factorization of `P_Gold - 1`. -/
theorem goldilocks_pred_factorization :
    P_Gold - 1 = 2 ^ 32 * 3 * 5 * 17 * 257 * 65537 := by decide

/-- Theorem 23: **UNCONDITIONAL PRIMALITY OF OMEGA'S 64-BIT GOLDILOCKS PRIME**
    `P_Gold = 2^64 - 2^32 + 1 = 18,446,744,069,414,584,321` via `universal_pocklington_primality`
    with `F = 2^32 * 3` (`F^2 > P_Gold`) and witness `a = 7`! -/
theorem goldilocks_prime_unconditional : IsPrime P_Gold := by
  apply universal_pocklington_primality P_Gold (2 ^ 32 * 3) 7
  · decide
  · refine ⟨5 * 17 * 257 * 65537, ?_⟩; decide
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    rcases prime_dvd_pow2_mul3 hq hqF with rfl | rfl
    · exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)
    · exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-- Theorem 24: `a = 7` is a full primitive root modulo `P_Gold` (certified over all 6 prime factors). -/
theorem goldilocks_primitive_root_7 :
    7 ^ (P_Gold - 1) % P_Gold = 1 ∧
    7 ^ ((P_Gold - 1) / 2) % P_Gold ≠ 1 ∧
    7 ^ ((P_Gold - 1) / 3) % P_Gold ≠ 1 ∧
    7 ^ ((P_Gold - 1) / 5) % P_Gold ≠ 1 ∧
    7 ^ ((P_Gold - 1) / 17) % P_Gold ≠ 1 ∧
    7 ^ ((P_Gold - 1) / 257) % P_Gold ≠ 1 ∧
    7 ^ ((P_Gold - 1) / 65537) % P_Gold ≠ 1 :=
  ⟨pow_mod_eq_of_modPow (by decide) (by decide),
   pow_mod_ne_of_modPow (by decide) (by decide),
   pow_mod_ne_of_modPow (by decide) (by decide),
   pow_mod_ne_of_modPow (by decide) (by decide),
   pow_mod_ne_of_modPow (by decide) (by decide),
   pow_mod_ne_of_modPow (by decide) (by decide),
   pow_mod_ne_of_modPow (by decide) (by decide)⟩

/-- Theorem 25: Fermat Prime `F_0 = 2^(2^0) + 1 = 3` via Pocklington. -/
theorem fermat0_prime : IsPrime (2 ^ 1 + 1) := by
  apply universal_pocklington_primality (2 ^ 1 + 1) (2 ^ 1) 2
  · decide
  · exact ⟨1, by decide⟩
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    have hq2 : q = 2 := prime_dvd_pow2 hq hqF
    subst hq2
    exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-- Theorem 26: Fermat Prime `F_1 = 2^(2^1) + 1 = 5` via Pepin/Pocklington (`a = 3`). -/
theorem fermat1_prime : IsPrime (2 ^ 2 + 1) := by
  apply universal_pocklington_primality (2 ^ 2 + 1) (2 ^ 2) 3
  · decide
  · exact ⟨1, by decide⟩
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    have hq2 : q = 2 := prime_dvd_pow2 hq hqF
    subst hq2
    exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-- Theorem 27: Fermat Prime `F_2 = 2^(2^2) + 1 = 17` via Pepin/Pocklington (`a = 3`). -/
theorem fermat2_prime : IsPrime (2 ^ 4 + 1) := by
  apply universal_pocklington_primality (2 ^ 4 + 1) (2 ^ 4) 3
  · decide
  · exact ⟨1, by decide⟩
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    have hq2 : q = 2 := prime_dvd_pow2 hq hqF
    subst hq2
    exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-- Theorem 28: Fermat Prime `F_3 = 2^(2^3) + 1 = 257` via Pepin/Pocklington (`a = 3`). -/
theorem fermat3_prime : IsPrime (2 ^ 8 + 1) := by
  apply universal_pocklington_primality (2 ^ 8 + 1) (2 ^ 8) 3
  · decide
  · exact ⟨1, by decide⟩
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    have hq2 : q = 2 := prime_dvd_pow2 hq hqF
    subst hq2
    exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-- Named constants for Fermat/Mersenne/Carmichael moduli (prevents eager literal-exponent warnings). -/
def F4_val : Nat := 2 ^ 16 + 1
def F5_val : Nat := 2 ^ 32 + 1
def M31_val : Nat := 2 ^ 31 - 1
def M61_val : Nat := 2 ^ 61 - 1
def C341_val : Nat := 341
def C561_val : Nat := 561
def C1105_val : Nat := 1105
def C1729_val : Nat := 1729

/-- Theorem 29: Fermat Prime `F_4 = 2^(2^4) + 1 = 65537` via Pepin/Pocklington (`a = 3`). -/
theorem fermat4_prime : IsPrime (2 ^ 16 + 1) := by
  change IsPrime F4_val
  apply universal_pocklington_primality F4_val (2 ^ 16) 3
  · decide
  · exact ⟨1, by decide⟩
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    have hq2 : q = 2 := prime_dvd_pow2 hq hqF
    subst hq2
    exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-- Small prime helpers for `M_31` and `M_61` Pocklington certificates. -/
theorem prime_61 : IsPrime 61 := isPrime_of_check 61 (by decide)
theorem prime_151 : IsPrime 151 := isPrime_of_check 151 (by decide)
theorem prime_331 : IsPrime 331 := isPrime_of_check 331 (by decide)
theorem prime_1321 : IsPrime 1321 := isPrime_of_check 1321 (by decide)

/-- Theorem 30: **Unconditional Primality of Mersenne Prime `M_31 = 2^31 - 1 = 2,147,483,647`**
    via `universal_pocklington_primality` with `F = 151 * 331 = 49,981` and `a = 3`. -/
theorem mersenne31_prime : IsPrime (2 ^ 31 - 1) := by
  change IsPrime M31_val
  apply universal_pocklington_primality M31_val (151 * 331) 3
  · decide
  · exact ⟨42966, by decide⟩
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    rcases prime_dvd_mul hq hqF with h1 | h2
    · have heq := prime_eq_of_dvd hq prime_151 h1
      subst heq
      exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)
    · have heq := prime_eq_of_dvd hq prime_331 h2
      subst heq
      exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-- Theorem 31: **Unconditional Primality of Mersenne Prime `M_61 = 2^61 - 1`**
    via `universal_pocklington_primality` with `F = 61 * 151 * 331 * 1321` and `a = 3`. -/
theorem mersenne61_prime : IsPrime (2 ^ 61 - 1) := by
  change IsPrime M61_val
  apply universal_pocklington_primality M61_val (61 * 151 * 331 * 1321) 3
  · decide
  · exact ⟨572521950, by decide⟩
  · decide
  · exact pow_mod_eq_of_modPow (by decide) (by decide)
  · intro q hq hqF
    rcases prime_dvd_mul hq hqF with h123 | h4
    · rcases prime_dvd_mul hq h123 with h12 | h3
      · rcases prime_dvd_mul hq h12 with h1 | h2
        · have heq := prime_eq_of_dvd hq prime_61 h1
          subst heq
          exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)
        · have heq := prime_eq_of_dvd hq prime_151 h2
          subst heq
          exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)
      · have heq := prime_eq_of_dvd hq prime_331 h3
        subst heq
        exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)
    · have heq := prime_eq_of_dvd hq prime_1321 h4
      subst heq
      exact gcd_pow_mod_sub1_eq_one_of_modPow (by decide) (by decide)

/-! ### Part 4: Exact Composite Proofs (F5, F6, M11, M23, M29, M67) & Carmichael / Korselt -/

/-- Theorem 32: Euler (1732): `F_5 = 2^32 + 1 = 641 * 6700417` is composite. -/
theorem fermat5_composite : ¬ IsPrime (2 ^ 32 + 1) :=
  not_isPrime_of_mul (a := 641) (b := 6700417) (by decide) (by decide) (by decide)

/-- Theorem 33: Landry (1880): `F_6 = 2^64 + 1 = 274177 * 67280421310721` is composite. -/
theorem fermat6_composite : ¬ IsPrime (2 ^ 64 + 1) :=
  not_isPrime_of_mul (a := 274177) (b := 67280421310721) (by decide) (by decide) (by decide)

/-- Theorem 34: `M_11 = 2^11 - 1 = 23 * 89` is composite. -/
theorem mersenne11_composite : ¬ IsPrime (2 ^ 11 - 1) :=
  not_isPrime_of_mul (a := 23) (b := 89) (by decide) (by decide) (by decide)

/-- Theorem 35: `M_23 = 2^23 - 1 = 47 * 178481` is composite. -/
theorem mersenne23_composite : ¬ IsPrime (2 ^ 23 - 1) :=
  not_isPrime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by decide)

/-- Theorem 36: `M_29 = 2^29 - 1 = 233 * 2304167` (`233 * 1103 * 2089`) is composite. -/
theorem mersenne29_composite : ¬ IsPrime (2 ^ 29 - 1) :=
  not_isPrime_of_mul (a := 233) (b := 1103 * 2089) (by decide) (by decide) (by decide)

/-- Theorem 37: Cole (1903): `M_67 = 2^67 - 1 = 193707721 * 761838257287` is composite. -/
theorem mersenne67_composite : ¬ IsPrime (2 ^ 67 - 1) :=
  not_isPrime_of_mul (a := 193707721) (b := 761838257287) (by decide) (by decide) (by decide)

/-- Theorem 38: **Universal Korselt-to-Carmichael Theorem**:
    If `n = p1 * p2 * p3` is a product of three pairwise-coprime primes satisfying
    `(p_i - 1) ∣ (n - 1)`, then EVERY `a` coprime to `n` satisfies `a^(n - 1) % n = 1`! -/
theorem korselt_three_primes_fermat_pseudoprime
    {n nm1 p1 p2 p3 : Nat} (hn_eq : n = p1 * p2 * p3)
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3)
    (hc12 : Nat.gcd p1 p2 = 1) (hc13 : Nat.gcd p1 p3 = 1) (hc23 : Nat.gcd p2 p3 = 1)
    (hk1 : (p1 - 1) ∣ nm1)
    (hk2 : (p2 - 1) ∣ nm1)
    (hk3 : (p3 - 1) ∣ nm1)
    (a : Nat) (hcop : Nat.gcd a n = 1) :
    a ^ nm1 % n = 1 := by
  have hn_ge2 : 2 ≤ n := by
    have h1 := hp1.1; have h2 := hp2.1; have h3 := hp3.1
    have h12 : 4 ≤ p1 * p2 := Nat.mul_le_mul h1 h2
    have h123 : 8 ≤ p1 * p2 * p3 := Nat.mul_le_mul h12 h3
    omega
  have hnd : ∀ p : Nat, IsPrime p → p ∣ n → ¬ (p ∣ a) := by
    intro p hp hpn hpa
    have hd : p ∣ Nat.gcd a n := Nat.dvd_gcd hpa hpn
    rw [hcop] at hd
    have hle := Nat.le_of_dvd (by omega) hd
    have := hp.1; omega
  have hmod_p : ∀ p : Nat, IsPrime p → p ∣ n → (p - 1) ∣ nm1 →
      p ∣ (a ^ nm1 - 1) := by
    intro p hp hpn hkp
    have h1 : a ^ (p - 1) % p = 1 := fermat_little_theorem hp (hnd p hp hpn)
    rcases hkp with ⟨k, hk⟩
    have h2 : a ^ nm1 % p = 1 := by
      rw [hk]; exact pow_mul_mod_eq_one hp.1 h1 k
    have ha_pos : 1 ≤ a ^ nm1 := by
      have ha0 : 0 < a := by
        by_cases h0 : a = 0
        · subst h0; exact absurd (Nat.dvd_zero p) (hnd p hp hpn)
        · omega
      exact Nat.one_le_pow nm1 a ha0
    have h0 : (a ^ nm1 - 1) % p = 0 := by
      have heq : a ^ nm1 = (a ^ nm1 - 1) + 1 := by omega
      have hadd := Nat.add_mod (a ^ nm1 - 1) 1 p
      rw [← heq, h2, Nat.mod_eq_of_lt (by have := hp.1; omega : 1 < p)] at hadd
      have hltp : (a ^ nm1 - 1) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
      by_cases hlt : (a ^ nm1 - 1) % p + 1 < p
      · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
      · have hsubp : ((a ^ nm1 - 1) % p + 1) % p =
            (a ^ nm1 - 1) % p + 1 - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsubp] at hadd; omega
    exact Nat.dvd_of_mod_eq_zero h0
  have hp1_n : p1 ∣ n := ⟨p2 * p3, by rw [hn_eq, Nat.mul_assoc]⟩
  have hp2_n : p2 ∣ n := ⟨p1 * p3, by rw [hn_eq, Nat.mul_comm p1 p2, Nat.mul_assoc]⟩
  have hp3_n : p3 ∣ n := ⟨p1 * p2, by rw [hn_eq, Nat.mul_comm (p1 * p2) p3]⟩
  have hd1 : p1 ∣ (a ^ nm1 - 1) := hmod_p p1 hp1 hp1_n hk1
  have hd2 : p2 ∣ (a ^ nm1 - 1) := hmod_p p2 hp2 hp2_n hk2
  have hd3 : p3 ∣ (a ^ nm1 - 1) := hmod_p p3 hp3 hp3_n hk3
  have hd12 : p1 * p2 ∣ (a ^ nm1 - 1) := mul_dvd_of_coprime hc12 hd1 hd2
  have hc12_3 : Nat.gcd (p1 * p2) p3 = 1 := by
    have hdg : Nat.gcd (p1 * p2) p3 ∣ p3 := Nat.gcd_dvd_right (p1 * p2) p3
    rcases hp3.2 _ hdg with h1 | heq
    · exact h1
    · exfalso
      have hp3_dvd : p3 ∣ p1 * p2 := heq ▸ Nat.gcd_dvd_left (p1 * p2) p3
      rcases prime_dvd_mul hp3 hp3_dvd with h31 | h32
      · have : p3 ∣ 1 := hc13 ▸ Nat.dvd_gcd h31 (Nat.dvd_refl p3)
        have hle := Nat.le_of_dvd (by omega) this; have := hp3.1; omega
      · have : p3 ∣ 1 := hc23 ▸ Nat.dvd_gcd h32 (Nat.dvd_refl p3)
        have hle := Nat.le_of_dvd (by omega) this; have := hp3.1; omega
  have hdn : n ∣ (a ^ nm1 - 1) := hn_eq.symm ▸ mul_dvd_of_coprime hc12_3 hd12 hd3
  have ha_pos : 1 ≤ a ^ nm1 := by
    have ha0 : 0 < a := by
      by_cases h0 : a = 0
      · subst h0; exact absurd (Nat.dvd_zero p1) (hnd p1 hp1 hp1_n)
      · omega
    exact Nat.one_le_pow nm1 a ha0
  rcases hdn with ⟨m, hm⟩
  have hrew : a ^ nm1 = 1 + n * m := by omega
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

def C2465_val : Nat := 2465
def C2821_val : Nat := 2821

/-- Theorem 39: Carmichael `561 = 3 * 11 * 17` is composite AND fools Fermat for ALL coprime `a`. -/
theorem carmichael_561_composite_and_korselt :
    ¬ IsPrime C561_val ∧ (∀ a, Nat.gcd a C561_val = 1 → a ^ (C561_val - 1) % C561_val = 1) :=
  ⟨not_isPrime_of_mul (a := 3) (b := 187) (by decide) (by decide) (by decide),
   fun a hcop =>
    korselt_three_primes_fermat_pseudoprime (n := C561_val) (nm1 := C561_val - 1) (p1 := 3) (p2 := 11) (p3 := 17)
      (by decide)
      (isPrime_of_check 3 (by decide)) (isPrime_of_check 11 (by decide)) (isPrime_of_check 17 (by decide))
      (by decide) (by decide) (by decide)
      ⟨280, by decide⟩ ⟨56, by decide⟩ ⟨35, by decide⟩ a hcop⟩

/-- Theorem 40: Carmichael `1105 = 5 * 13 * 17` is composite AND fools Fermat for ALL coprime `a`. -/
theorem carmichael_1105_composite_and_korselt :
    ¬ IsPrime C1105_val ∧ (∀ a, Nat.gcd a C1105_val = 1 → a ^ (C1105_val - 1) % C1105_val = 1) :=
  ⟨not_isPrime_of_mul (a := 5) (b := 221) (by decide) (by decide) (by decide),
   fun a hcop =>
    korselt_three_primes_fermat_pseudoprime (n := C1105_val) (nm1 := C1105_val - 1) (p1 := 5) (p2 := 13) (p3 := 17)
      (by decide)
      (isPrime_of_check 5 (by decide)) (isPrime_of_check 13 (by decide)) (isPrime_of_check 17 (by decide))
      (by decide) (by decide) (by decide)
      ⟨276, by decide⟩ ⟨92, by decide⟩ ⟨69, by decide⟩ a hcop⟩

/-- Theorem 41: Carmichael `1729 = 7 * 13 * 19` (Hardy-Ramanujan!) is composite AND Carmichael. -/
theorem carmichael_1729_composite_and_korselt :
    ¬ IsPrime C1729_val ∧ (∀ a, Nat.gcd a C1729_val = 1 → a ^ (C1729_val - 1) % C1729_val = 1) :=
  ⟨not_isPrime_of_mul (a := 7) (b := 247) (by decide) (by decide) (by decide),
   fun a hcop =>
    korselt_three_primes_fermat_pseudoprime (n := C1729_val) (nm1 := C1729_val - 1) (p1 := 7) (p2 := 13) (p3 := 19)
      (by decide)
      (isPrime_of_check 7 (by decide)) (isPrime_of_check 13 (by decide)) (isPrime_of_check 19 (by decide))
      (by decide) (by decide) (by decide)
      ⟨288, by decide⟩ ⟨144, by decide⟩ ⟨96, by decide⟩ a hcop⟩

/-- Theorem 42: Carmichael `2465 = 5 * 17 * 29` is composite AND Carmichael. -/
theorem carmichael_2465_composite_and_korselt :
    ¬ IsPrime C2465_val ∧ (∀ a, Nat.gcd a C2465_val = 1 → a ^ (C2465_val - 1) % C2465_val = 1) :=
  ⟨not_isPrime_of_mul (a := 5) (b := 493) (by decide) (by decide) (by decide),
   fun a hcop =>
    korselt_three_primes_fermat_pseudoprime (n := C2465_val) (nm1 := C2465_val - 1) (p1 := 5) (p2 := 17) (p3 := 29)
      (by decide)
      (isPrime_of_check 5 (by decide)) (isPrime_of_check 17 (by decide)) (isPrime_of_check 29 (by decide))
      (by decide) (by decide) (by decide)
      ⟨616, by decide⟩ ⟨154, by decide⟩ ⟨88, by decide⟩ a hcop⟩

/-- Theorem 43: Carmichael `2821 = 7 * 13 * 31` is composite AND Carmichael. -/
theorem carmichael_2821_composite_and_korselt :
    ¬ IsPrime C2821_val ∧ (∀ a, Nat.gcd a C2821_val = 1 → a ^ (C2821_val - 1) % C2821_val = 1) :=
  ⟨not_isPrime_of_mul (a := 7) (b := 403) (by decide) (by decide) (by decide),
   fun a hcop =>
    korselt_three_primes_fermat_pseudoprime (n := C2821_val) (nm1 := C2821_val - 1) (p1 := 7) (p2 := 13) (p3 := 31)
      (by decide)
      (isPrime_of_check 7 (by decide)) (isPrime_of_check 13 (by decide)) (isPrime_of_check 31 (by decide))
      (by decide) (by decide) (by decide)
      ⟨470, by decide⟩ ⟨235, by decide⟩ ⟨94, by decide⟩ a hcop⟩

/-! ### Part 5: Universal Pell Composition, Infinite Tower, Negative-Pell Obstructions & Exact Units -/

/-- Theorem 44: **Brahmagupta-Fibonacci Identity** for arbitrary norm forms `x^2 - D y^2`. -/
theorem brahmagupta_pell_mul (D x1 y1 x2 y2 : Int) :
    (x1 * x2 + D * y1 * y2) ^ 2 - D * (x1 * y2 + y1 * x2) ^ 2 =
    (x1 ^ 2 - D * y1 ^ 2) * (x2 ^ 2 - D * y2 ^ 2) := by
  have h1 : (x1 * x2 + D * y1 * y2) ^ 2 =
      (x1 * x2 + D * y1 * y2) * (x1 * x2 + D * y1 * y2) := by simp [Int.pow_succ]
  have h2 : (x1 * y2 + y1 * x2) ^ 2 =
      (x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2) := by simp [Int.pow_succ]
  have h3 : x1 ^ 2 = x1 * x1 := by simp [Int.pow_succ]
  have h4 : y1 ^ 2 = y1 * y1 := by simp [Int.pow_succ]
  have h5 : x2 ^ 2 = x2 * x2 := by simp [Int.pow_succ]
  have h6 : y2 ^ 2 = y2 * y2 := by simp [Int.pow_succ]
  rw [h1, h2, h3, h4, h5, h6]
  have hL : (x1 * x2 + D * y1 * y2) * (x1 * x2 + D * y1 * y2) -
            D * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) =
            (x1 * x1) * (x2 * x2) - D * (x1 * x1) * (y2 * y2) -
            D * (y1 * y1) * (x2 * x2) + D * D * (y1 * y1) * (y2 * y2) := by
    let C := D * (x1 * x2 * y1 * y2)
    have e1 : (x1 * x2 + D * y1 * y2) * (x1 * x2 + D * y1 * y2) =
        x1 * x1 * (x2 * x2) + 2 * C + D * D * (y1 * y1) * (y2 * y2) := by
      simp only [Int.add_mul, Int.mul_add]
      have t1 : x1 * x2 * (x1 * x2) = x1 * x1 * (x2 * x2) := by ac_rfl
      have t2 : x1 * x2 * (D * y1 * y2) = C := by dsimp [C]; ac_rfl
      have t3 : D * y1 * y2 * (x1 * x2) = C := by dsimp [C]; ac_rfl
      have t4 : D * y1 * y2 * (D * y1 * y2) = D * D * (y1 * y1) * (y2 * y2) := by ac_rfl
      rw [t1, t2, t3, t4]
      omega
    have e2 : D * ((x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2)) =
        D * (x1 * x1) * (y2 * y2) + 2 * C + D * (y1 * y1) * (x2 * x2) := by
      simp only [Int.add_mul, Int.mul_add]
      have s1 : D * (x1 * y2 * (x1 * y2)) = D * (x1 * x1) * (y2 * y2) := by ac_rfl
      have s2 : D * (x1 * y2 * (y1 * x2)) = C := by dsimp [C]; ac_rfl
      have s3 : D * (y1 * x2 * (x1 * y2)) = C := by dsimp [C]; ac_rfl
      have s4 : D * (y1 * x2 * (y1 * x2)) = D * (y1 * y1) * (x2 * x2) := by ac_rfl
      rw [s1, s2, s3, s4]
      omega
    rw [e1, e2]
    omega
  have hR : (x1 * x1 - D * (y1 * y1)) * (x2 * x2 - D * (y2 * y2)) =
            (x1 * x1) * (x2 * x2) - D * (x1 * x1) * (y2 * y2) -
            D * (y1 * y1) * (x2 * x2) + D * D * (y1 * y1) * (y2 * y2) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have r1 : x1 * x1 * (D * (y2 * y2)) = D * (x1 * x1) * (y2 * y2) := by ac_rfl
    have r3 : D * (y1 * y1) * (D * (y2 * y2)) = D * D * (y1 * y1) * (y2 * y2) := by ac_rfl
    rw [r1, r3]
    omega
  rw [hL, hR]

/-- Theorem 45: Squaring a negative Pell solution `u^2 - D v^2 = -1` produces a positive Pell solution. -/
theorem brahmagupta_neg_to_pos {D u v : Int} (h : u ^ 2 - D * v ^ 2 = -1) :
    (u ^ 2 + D * v ^ 2) ^ 2 - D * (2 * u * v) ^ 2 = 1 := by
  have hb := brahmagupta_pell_mul D u v u v
  have h1 : u * u + D * v * v = u ^ 2 + D * v ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
  have h2 : u * v + v * u = 2 * u * v := by
    rw [Int.mul_comm v u, Int.mul_assoc 2 u v]
    omega
  rw [h1, h2, h] at hb
  exact hb

/-- Recursive Pell power tower `(x_k, y_k) = (x_1 + y_1 √D)^k`. -/
def pellTower (D x1 y1 : Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | k + 1 =>
    let p := pellTower D x1 y1 k
    (x1 * p.1 + D * y1 * p.2, x1 * p.2 + y1 * p.1)

/-- Theorem 46: **Universal Pell Tower Norm Preservation**:
    Every `(x_k, y_k) = pellTower D x1 y1 k` satisfies `x_k^2 - D y_k^2 = 1`! -/
theorem pell_tower_norm (D x1 y1 : Nat) (h1 : (x1 : Int) ^ 2 - (D : Int) * (y1 : Int) ^ 2 = 1) :
    ∀ k : Nat,
      ((pellTower D x1 y1 k).1 : Int) ^ 2 - (D : Int) * ((pellTower D x1 y1 k).2 : Int) ^ 2 = 1 := by
  intro k
  induction k with
  | zero => simp [pellTower]
  | succ k' ih =>
    simp only [pellTower]
    have hb := brahmagupta_pell_mul (D : Int) (x1 : Int) (y1 : Int)
        ((pellTower D x1 y1 k').1 : Int) ((pellTower D x1 y1 k').2 : Int)
    rw [h1, ih, Int.one_mul] at hb
    exact_mod_cast hb

/-- Helper: Convert integer Pell equation `x^2 - D * y^2 = -1` to `Nat` equation. -/
theorem int_neg_pell_to_nat {D : Nat} {x y : Int} (h : x ^ 2 - (D : Int) * y ^ 2 = -1) :
    x.natAbs * x.natAbs + 1 = D * (y.natAbs * y.natAbs) := by
  have hx : x ^ 2 = ((x.natAbs * x.natAbs : Nat) : Int) := by
    rw [Int.natAbs_mul_self]; simp [Int.pow_succ]
  have hy : y ^ 2 = ((y.natAbs * y.natAbs : Nat) : Int) := by
    rw [Int.natAbs_mul_self]; simp [Int.pow_succ]
  rw [hx, hy, ← Int.natCast_mul] at h
  omega

/-- Theorem 47: **Strict Monotonicity of the Pell Tower**:
    For any nontrivial fundamental unit (`1 ≤ D`, `1 ≤ y1`), `x_k < x_{k+1}` and `y_k < y_{k+1}`. -/
theorem pell_tower_strictly_increasing (D x1 y1 : Nat)
    (hD : 1 ≤ D) (hy1 : 1 ≤ y1)
    (h1 : (x1 : Int) ^ 2 - (D : Int) * (y1 : Int) ^ 2 = 1) :
    ∀ k : Nat,
      (pellTower D x1 y1 k).1 < (pellTower D x1 y1 (k + 1)).1 ∧
      (pellTower D x1 y1 k).2 < (pellTower D x1 y1 (k + 1)).2 := by
  have hx1_ge2 : 2 ≤ x1 := by
    have hx : (x1 : Int) ^ 2 = ((x1 * x1 : Nat) : Int) := by
      rw [Int.natCast_mul]; simp [Int.pow_succ]
    have hy : (y1 : Int) ^ 2 = ((y1 * y1 : Nat) : Int) := by
      rw [Int.natCast_mul]; simp [Int.pow_succ]
    rw [hx, hy, ← Int.natCast_mul] at h1
    have hsq : x1 * x1 = D * (y1 * y1) + 1 := by omega
    have hDy : 1 ≤ D * (y1 * y1) := Nat.mul_le_mul hD (Nat.mul_le_mul hy1 hy1)
    by_cases hlt : x1 < 2
    · have : x1 * x1 ≤ 1 := by
        cases x1 with
        | zero => simp
        | succ m =>
          cases m with
          | zero => simp
          | succ _ => omega
      omega
    · omega
  have hxk_pos : ∀ k, 1 ≤ (pellTower D x1 y1 k).1 := by
    intro k
    induction k with
    | zero => simp [pellTower]
    | succ k' ih =>
      simp only [pellTower]
      have : 1 ≤ x1 * (pellTower D x1 y1 k').1 := Nat.mul_le_mul (by omega : 1 ≤ x1) ih
      omega
  intro k
  simp only [pellTower]
  have hp1 := hxk_pos k
  constructor
  · have hmul : 2 * (pellTower D x1 y1 k).1 ≤ x1 * (pellTower D x1 y1 k).1 :=
      Nat.mul_le_mul_right _ hx1_ge2
    omega
  · have hmul1 : (pellTower D x1 y1 k).2 ≤ x1 * (pellTower D x1 y1 k).2 :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hmul2 : 1 ≤ y1 * (pellTower D x1 y1 k).1 := Nat.mul_le_mul hy1 hp1
    omega

/-- Theorem 48: **Infinitely Many Pell Solutions**:
    Given any fundamental solution `(x1, y1)` with `y1 ≥ 1`, for every bound `N : Nat` there exists
    a Pell solution `(x, y)` with `N < x` and `N < y`. -/
theorem pell_infinitely_many_solutions (D x1 y1 : Nat)
    (hD : 1 ≤ D) (hy1 : 1 ≤ y1)
    (h1 : (x1 : Int) ^ 2 - (D : Int) * (y1 : Int) ^ 2 = 1) (N : Nat) :
    ∃ x y : Nat, N < x ∧ N < y ∧ (x : Int) ^ 2 - (D : Int) * (y : Int) ^ 2 = 1 := by
  have hgrow : ∀ k, k ≤ (pellTower D x1 y1 k).1 ∧ k ≤ (pellTower D x1 y1 k).2 := by
    intro k
    induction k with
    | zero => simp [pellTower]
    | succ k' ih =>
      have hinc := pell_tower_strictly_increasing D x1 y1 hD hy1 h1 k'
      omega
  refine ⟨(pellTower D x1 y1 (N + 1)).1, (pellTower D x1 y1 (N + 1)).2, ?_, ?_, ?_⟩
  · have := (hgrow (N + 1)).1; omega
  · have := (hgrow (N + 1)).2; omega
  · exact pell_tower_norm D x1 y1 h1 (N + 1)

/-- Helper: Any square modulo 4 is `0` or `1`. -/
theorem sq_mod_four (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  have hr := Nat.mod_lt n (by omega : 0 < 4)
  rw [Nat.mul_mod]
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Theorem 49: **Universal Negative-Pell Obstruction (`D % 4 = 3`)**:
    If `D % 4 = 3`, then `x^2 - D y^2 = -1` has NO integer solution. -/
theorem neg_pell_impossible_of_mod4_eq3 {D : Nat} (hD : D % 4 = 3) :
    ¬ ∃ x y : Int, x ^ 2 - (D : Int) * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩
  have hnat := int_neg_pell_to_nat hxy
  have hmod : (x.natAbs * x.natAbs + 1) % 4 = (D * (y.natAbs * y.natAbs)) % 4 :=
    congrArg (· % 4) hnat
  have hL : (x.natAbs * x.natAbs + 1) % 4 = ((x.natAbs * x.natAbs) % 4 + 1 % 4) % 4 :=
    Nat.add_mod _ _ _
  have hR : (D * (y.natAbs * y.natAbs)) % 4 = ((D % 4) * ((y.natAbs * y.natAbs) % 4)) % 4 :=
    Nat.mul_mod _ _ _
  rw [hL, hR, hD] at hmod
  rcases sq_mod_four x.natAbs with hx | hx <;>
    rcases sq_mod_four y.natAbs with hy | hy <;>
    rw [hx, hy] at hmod <;> omega

/-- Theorem 50: **Universal Negative-Pell Obstruction (`4 ∣ D`)**:
    If `4 ∣ D`, then `x^2 - D y^2 = -1` has NO integer solution. -/
theorem neg_pell_impossible_of_dvd4 {D : Nat} (hD : 4 ∣ D) :
    ¬ ∃ x y : Int, x ^ 2 - (D : Int) * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩
  have hnat := int_neg_pell_to_nat hxy
  have hmod : (x.natAbs * x.natAbs + 1) % 4 = (D * (y.natAbs * y.natAbs)) % 4 :=
    congrArg (· % 4) hnat
  have hD0 : D % 4 = 0 := Nat.mod_eq_zero_of_dvd hD
  have hL : (x.natAbs * x.natAbs + 1) % 4 = ((x.natAbs * x.natAbs) % 4 + 1 % 4) % 4 :=
    Nat.add_mod _ _ _
  have hR : (D * (y.natAbs * y.natAbs)) % 4 = ((D % 4) * ((y.natAbs * y.natAbs) % 4)) % 4 :=
    Nat.mul_mod _ _ _
  rw [hL, hR, hD0, Nat.zero_mul, Nat.zero_mod] at hmod
  rcases sq_mod_four x.natAbs with hx | hx <;> rw [hx] at hmod <;> omega

/-- Helper: If `r % p = p - 1` (with `p ≥ 3`), then `r^(2*k + 1) % p = p - 1`. -/
theorem pow_odd_neg_one_mod {r p : Nat} (hp : 3 ≤ p) (hr : r % p = p - 1) :
    ∀ k : Nat, r ^ (2 * k + 1) % p = p - 1 := by
  have hr2 : (r * r) % p = 1 := by
    rw [Nat.mul_mod, hr]
    have hsq : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      have hp1 : p = (p - 2) + 2 := by omega
      have hpm1 : p - 1 = (p - 2) + 1 := by omega
      rw [hpm1]
      calc ((p - 2) + 1) * ((p - 2) + 1)
          = (p - 2) * (p - 2) + 2 * (p - 2) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]; omega
        _ = ((p - 2) + 2) * (p - 2) + 1 := by rw [Nat.add_mul]
        _ = p * (p - 2) + 1 := by rw [← hp1]
    rw [hsq, Nat.mul_comm p (p - 2), Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
  intro k
  induction k with
  | zero => simpa using hr
  | succ k' ih =>
    have hexp : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
    rw [hexp, pow_mod_mul_pow_mod, ih]
    have hpow2 : r ^ 2 % p = 1 := by simpa [Nat.pow_succ] using hr2
    rw [hpow2, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]

/-- Theorem 51: **Universal Prime-Factor Negative-Pell Obstruction (`p ≡ 3 mod 4, p ∣ D`)**:
    Via Euler's criterion / Fermat's Little Theorem, `-1` is a quadratic non-residue mod `p ≡ 3 (mod 4)`,
    so `x^2 - D y^2 = -1` has NO integer solution whenever ANY prime `p ≡ 3 (mod 4)` divides `D`! -/
theorem neg_pell_impossible_of_prime_mod4_eq3_dvd
    {p D : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3) (hpD : p ∣ D) :
    ¬ ∃ x y : Int, x ^ 2 - (D : Int) * y ^ 2 = -1 := by
  rintro ⟨x, y, hxy⟩
  have hnat := int_neg_pell_to_nat hxy
  let u := x.natAbs
  have hp_dvd_u2p1 : p ∣ u * u + 1 := by
    change p ∣ x.natAbs * x.natAbs + 1
    rw [hnat]
    exact Nat.dvd_mul_right_of_dvd hpD _
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hnd_u : ¬ (p ∣ u) := by
    intro hpu
    have hpu2 : p ∣ u * u := Nat.dvd_mul_right_of_dvd hpu u
    have hp1 : p ∣ 1 := by
      rcases hpu2 with ⟨a, ha⟩
      rcases hp_dvd_u2p1 with ⟨b, hb⟩
      have : p * (b - a) = 1 := by
        rw [Nat.mul_sub]; omega
      exact ⟨b - a, this.symm⟩
    have hle := Nat.le_of_dvd (by omega) hp1
    omega
  have hu2_mod : (u ^ 2) % p = p - 1 := by
    rcases hp_dvd_u2p1 with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      by_cases h0 : m = 0
      · subst h0; omega
      · omega
    have hu2_eq : u ^ 2 = p * (m - 1) + (p - 1) := by
      have hsq : u ^ 2 = u * u := by simp [Nat.pow_succ]
      rw [hsq]
      have : p * m = p * (m - 1) + p := by
        conv => lhs; rw [show m = (m - 1) + 1 by omega, Nat.mul_succ]
      omega
    rw [hu2_eq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
  have hflt : u ^ (p - 1) % p = 1 := fermat_little_theorem hp hnd_u
  have hp_form : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  have hpow_neg1 : u ^ (p - 1) % p = p - 1 := by
    conv => lhs; rw [hp_form, Nat.pow_mul]
    exact pow_odd_neg_one_mod hp3 hu2_mod (p / 4)
  omega

/-- Exact Fundamental Pell Certificates (Theorems 52..63): `D = 2, 3, 5, 7, 13, 29, 41, 61, 94, 97, 103, 109`. -/
theorem pell_cert_D2 :
    (1 : Int) ^ 2 - 2 * 1 ^ 2 = -1 ∧ (3 : Int) ^ 2 - 2 * 2 ^ 2 = 1 := by decide

theorem pell_cert_D3 :
    (2 : Int) ^ 2 - 3 * 1 ^ 2 = 1 ∧ (7 : Int) ^ 2 - 3 * 4 ^ 2 = 1 := by decide

theorem pell_cert_D5 :
    (2 : Int) ^ 2 - 5 * 1 ^ 2 = -1 ∧ (9 : Int) ^ 2 - 5 * 4 ^ 2 = 1 := by decide

theorem pell_cert_D7 :
    (8 : Int) ^ 2 - 7 * 3 ^ 2 = 1 ∧ (127 : Int) ^ 2 - 7 * 48 ^ 2 = 1 := by decide

theorem pell_cert_D13 :
    (18 : Int) ^ 2 - 13 * 5 ^ 2 = -1 ∧ (649 : Int) ^ 2 - 13 * 180 ^ 2 = 1 := by decide

theorem pell_cert_D29 :
    (70 : Int) ^ 2 - 29 * 13 ^ 2 = -1 ∧ (9801 : Int) ^ 2 - 29 * 1820 ^ 2 = 1 := by decide

theorem pell_cert_D41 :
    (32 : Int) ^ 2 - 41 * 5 ^ 2 = -1 ∧ (2049 : Int) ^ 2 - 41 * 320 ^ 2 = 1 := by decide

theorem pell_cert_D61 :
    (29718 : Int) ^ 2 - 61 * 3805 ^ 2 = -1 ∧
    (1766319049 : Int) ^ 2 - 61 * 226153980 ^ 2 = 1 := by decide

theorem pell_cert_D94_max_period :
    (2143295 : Int) ^ 2 - 94 * 221064 ^ 2 = 1 := by decide

theorem pell_cert_D97 :
    (5604 : Int) ^ 2 - 97 * 569 ^ 2 = -1 ∧
    (62809633 : Int) ^ 2 - 97 * 6377352 ^ 2 = 1 := by decide

theorem pell_cert_D103 :
    (227528 : Int) ^ 2 - 103 * 22419 ^ 2 = 1 := by decide

/-- Theorem 63: Fermat's Famous 15-Digit Challenge `D = 109` (period 15, odd):
    both negative fundamental unit `(8890182, 851525)` and positive fundamental unit
    `(158070671986249, 15140424455100)`. -/
theorem pell_cert_D109_fermat_challenge :
    (8890182 : Int) ^ 2 - 109 * 851525 ^ 2 = -1 ∧
    (158070671986249 : Int) ^ 2 - 109 * 15140424455100 ^ 2 = 1 := by decide

/-- Theorem 64: `D = 109` has infinitely many arbitrarily large positive Pell solutions. -/
theorem pell_D109_infinitely_many (N : Nat) :
    ∃ x y : Nat, N < x ∧ N < y ∧ (x : Int) ^ 2 - 109 * (y : Int) ^ 2 = 1 :=
  pell_infinitely_many_solutions 109 158070671986249 15140424455100
    (by decide) (by decide) pell_cert_D109_fermat_challenge.2 N

/-! ### Part 6: 18 Broken-Model Negative Control Theorems (`neg_ctrl_*`) -/

/-- NC1: Carmichael `561` passes Fermat base-2 test yet is strictly composite. -/
theorem neg_ctrl_carmichael_561_fermat_base2_composite :
    2 ^ (C561_val - 1) % C561_val = 1 ∧ ¬ IsPrime C561_val :=
  ⟨pow_mod_eq_of_modPow (by decide) (by decide), carmichael_561_composite_and_korselt.1⟩

/-- NC2: Carmichael `1105` passes Fermat base-2 test yet is strictly composite. -/
theorem neg_ctrl_carmichael_1105_fermat_base2_composite :
    2 ^ (C1105_val - 1) % C1105_val = 1 ∧ ¬ IsPrime C1105_val :=
  ⟨pow_mod_eq_of_modPow (by decide) (by decide), carmichael_1105_composite_and_korselt.1⟩

/-- NC3: Carmichael `1729` passes Fermat base-2 test yet is strictly composite. -/
theorem neg_ctrl_carmichael_1729_fermat_base2_composite :
    2 ^ (C1729_val - 1) % C1729_val = 1 ∧ ¬ IsPrime C1729_val :=
  ⟨pow_mod_eq_of_modPow (by decide) (by decide), carmichael_1729_composite_and_korselt.1⟩

/-- NC4: Pocklington fails when `F^2 ≤ n`: `n = 341 = 11 * 31` has `F = 10 ∣ 340`, `F^2 ≤ 341`,
    and `2^340 % 341 = 1`, yet `341` is composite! -/
theorem neg_ctrl_pocklington_bound_fail_341 :
    10 ∣ (C341_val - 1) ∧ 10 * 10 ≤ C341_val ∧ 2 ^ (C341_val - 1) % C341_val = 1 ∧ ¬ IsPrime C341_val :=
  ⟨⟨34, by decide⟩, by decide, pow_mod_eq_of_modPow (by decide) (by decide),
   not_isPrime_of_mul (a := 11) (b := 31) (by decide) (by decide) (by decide)⟩

/-- NC5: Pocklington gcd check catches Carmichael `561`: `gcd(2^280 % 561 - 1, 561) ≠ 1`. -/
theorem neg_ctrl_pocklington_gcd_fail_561 :
    Nat.gcd (2 ^ ((C561_val - 1) / 2) % C561_val - 1) C561_val ≠ 1 :=
  gcd_pow_mod_sub1_ne_one_of_modPow (by decide) (by decide)

/-- NC6: Base `a = 2` is NOT a primitive root mod `P_Gold` (`2^((P_Gold - 1)/2) ≡ 1 mod P_Gold`). -/
theorem neg_ctrl_goldilocks_base2_not_primitive :
    2 ^ ((P_Gold - 1) / 2) % P_Gold = 1 :=
  pow_mod_eq_of_modPow (by decide) (by decide)

/-- NC7: Tampered `P_Gold + 2` is composite (divisible by `3`). -/
theorem neg_ctrl_goldilocks_tampered_plus2_composite :
    ¬ IsPrime (P_Gold + 2) :=
  not_isPrime_of_mul (a := 3) (b := (P_Gold + 2) / 3) (by decide) (by decide) (by decide)

/-- NC8: Euler's composite `F_5 = 2^32 + 1` fails Pepin's test (`3^(2^31) % F_5 ≠ 2^32`). -/
theorem neg_ctrl_fermat5_pepin_fail :
    3 ^ ((F5_val - 1) / 2) % F5_val ≠ F5_val - 1 :=
  pow_mod_ne_of_modPow (by decide) (by decide)

/-- NC9: Composite `M_11 = 2^11 - 1` is not prime (counterexample to "prime p => prime M_p"). -/
theorem neg_ctrl_mersenne11_composite_not_prime :
    IsPrime 11 ∧ ¬ IsPrime (2 ^ 11 - 1) :=
  ⟨isPrime_of_check 11 (by decide), mersenne11_composite⟩

/-- NC10: Cole's 1903 composite `M_67 = 2^67 - 1` has prime exponent `67` yet is composite. -/
theorem neg_ctrl_mersenne67_cole_composite :
    IsPrime 67 ∧ ¬ IsPrime (2 ^ 67 - 1) :=
  ⟨isPrime_of_check 67 (by decide), mersenne67_composite⟩

/-- NC11: `D = 3` has NO negative Pell solution (`3 % 4 = 3`). -/
theorem neg_ctrl_neg_pell_D3_impossible :
    ¬ ∃ x y : Int, x ^ 2 - 3 * y ^ 2 = -1 :=
  neg_pell_impossible_of_mod4_eq3 (by decide)

/-- NC12: `D = 7` has NO negative Pell solution (`7 % 4 = 3`). -/
theorem neg_ctrl_neg_pell_D7_impossible :
    ¬ ∃ x y : Int, x ^ 2 - 7 * y ^ 2 = -1 :=
  neg_pell_impossible_of_mod4_eq3 (by decide)

/-- NC13: `D = 11` has NO negative Pell solution (`11 % 4 = 3`). -/
theorem neg_ctrl_neg_pell_D11_impossible :
    ¬ ∃ x y : Int, x ^ 2 - 11 * y ^ 2 = -1 :=
  neg_pell_impossible_of_mod4_eq3 (by decide)

/-- NC14: `D = 19` has NO negative Pell solution (`19 % 4 = 3`). -/
theorem neg_ctrl_neg_pell_D19_impossible :
    ¬ ∃ x y : Int, x ^ 2 - 19 * y ^ 2 = -1 :=
  neg_pell_impossible_of_mod4_eq3 (by decide)

/-- NC15: `D = 21 = 3 * 7` has `21 % 4 = 1`, YET still has NO negative Pell solution (`3 ∣ 21`). -/
theorem neg_ctrl_neg_pell_D21_mod4eq1_still_impossible :
    21 % 4 = 1 ∧ ¬ ∃ x y : Int, x ^ 2 - 21 * y ^ 2 = -1 :=
  ⟨by decide, neg_pell_impossible_of_prime_mod4_eq3_dvd
    (isPrime_of_check 3 (by decide)) (by decide) ⟨7, by decide⟩⟩

/-- NC16: `D = 8` (`4 ∣ 8`) has NO negative Pell solution. -/
theorem neg_ctrl_neg_pell_D8_dvd4_impossible :
    ¬ ∃ x y : Int, x ^ 2 - 8 * y ^ 2 = -1 :=
  neg_pell_impossible_of_dvd4 ⟨2, by decide⟩

/-- NC17: Perfect square `D = 4`: `x^2 = 4 * y^2 + 1` forces trivial `y = 0`. -/
theorem neg_ctrl_perfect_square_D4_trivial_only (x y : Nat) (h : x * x = 4 * (y * y) + 1) :
    y = 0 := by
  have h1 : (x - 2 * y) * (x + 2 * y) = 1 := by
    have hgt : 2 * y < x := by
      by_cases hle : x ≤ 2 * y
      · have hsq : x * x ≤ (2 * y) * (2 * y) := Nat.mul_le_mul hle hle
        have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by ac_rfl
        omega
      · omega
    have hexp : (x - 2 * y) * (x + 2 * y) + (2 * y) * (2 * y) = x * x := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : 2 * y * x = x * (2 * y) := Nat.mul_comm (2 * y) x
      have hle2 : 2 * y * (2 * y) ≤ x * (2 * y) := Nat.mul_le_mul_right (2 * y) (by omega)
      have hle3 : x * (2 * y) ≤ x * x := Nat.mul_le_mul_left x (by omega)
      omega
    have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by ac_rfl
    omega
  have hpos : 0 < x + 2 * y := by
    by_cases h0 : x + 2 * y = 0
    · rw [h0, Nat.mul_zero] at h1; omega
    · omega
  have hle : x + 2 * y ≤ 1 := Nat.le_of_dvd (by omega) ⟨x - 2 * y, by rw [Nat.mul_comm, h1]⟩
  omega

/-- NC18: Perfect square `D = 9`: `x^2 = 9 * y^2 + 1` forces trivial `y = 0`. -/
theorem neg_ctrl_perfect_square_D9_trivial_only (x y : Nat) (h : x * x = 9 * (y * y) + 1) :
    y = 0 := by
  have h1 : (x - 3 * y) * (x + 3 * y) = 1 := by
    have hgt : 3 * y < x := by
      by_cases hle : x ≤ 3 * y
      · have hsq : x * x ≤ (3 * y) * (3 * y) := Nat.mul_le_mul hle hle
        have h9 : (3 * y) * (3 * y) = 9 * (y * y) := by ac_rfl
        omega
      · omega
    have hexp : (x - 3 * y) * (x + 3 * y) + (3 * y) * (3 * y) = x * x := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : 3 * y * x = x * (3 * y) := Nat.mul_comm (3 * y) x
      have hle2 : 3 * y * (3 * y) ≤ x * (3 * y) := Nat.mul_le_mul_right (3 * y) (by omega)
      have hle3 : x * (3 * y) ≤ x * x := Nat.mul_le_mul_left x (by omega)
      omega
    have h9 : (3 * y) * (3 * y) = 9 * (y * y) := by ac_rfl
    omega
  have hpos : 0 < x + 3 * y := by
    by_cases h0 : x + 3 * y = 0
    · rw [h0, Nat.mul_zero] at h1; omega
    · omega
  have hle : x + 3 * y ≤ 1 := Nat.le_of_dvd (by omega) ⟨x - 3 * y, by rw [Nat.mul_comm, h1]⟩
  omega

end PrimalityPrattPellLaw
