/-!
# Exact Zero-Float Analytic and Additive Number Theory:
# Universal Dirichlet Convolution & Möbius Inversion, Gauss Totient Identity,
# Euler Distinct = Odd & Glaisher (k=3) Power-Series Identities,
# Euler Pentagonal & Divisor-Sum Partition Recurrences, Ramanujan Congruences
# (5, 7, 11) with Dyson Rank Obstruction & Andrews–Garvan Crank Resolution,
# and Universal Erdős–Chebyshev Central-Binomial & Primorial Bounds

Standalone zero-Mathlib Lean 4 formalization (`Init` only):
- 0 `sorry`, 0 `native_decide`, 0 custom axioms
- Standard core axioms only
- All pattern matches syntactically disjoint; no deprecated `if_pos`/`if_neg`/`dif_pos`
- Compiles cleanly under `lean -DwarningAsError=true`
-/

namespace NumberTheoryMobiusPartitions

-- ============================================================================
-- SECTION 0: FINITE SUMMATION & PRODUCT ALGEBRA (ZERO MATHLIB)
-- ============================================================================

def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

def prodNat (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodNat f n * f n

theorem sumNat_zero (f : Nat → Nat) : sumNat f 0 = 0 := rfl

theorem sumNat_succ (f : Nat → Nat) (n : Nat) :
    sumNat f (n + 1) = sumNat f n + f n := rfl

theorem sumInt_zero (f : Nat → Int) : sumInt f 0 = 0 := rfl

theorem sumInt_succ (f : Nat → Int) (n : Nat) :
    sumInt f (n + 1) = sumInt f n + f n := rfl

theorem prodNat_zero (f : Nat → Nat) : prodNat f 0 = 1 := rfl

theorem prodNat_succ (f : Nat → Nat) (n : Nat) :
    prodNat f (n + 1) = prodNat f n * f n := rfl

theorem sumNat_congr {f g : Nat → Nat} :
    ∀ n, (∀ k, k < n → f k = g k) → sumNat f n = sumNat g n
  | 0, _ => rfl
  | n + 1, h => by
    have h1 := sumNat_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    rw [sumNat_succ, sumNat_succ, h1, h2]

theorem sumInt_congr {f g : Nat → Int} :
    ∀ n, (∀ k, k < n → f k = g k) → sumInt f n = sumInt g n
  | 0, _ => rfl
  | n + 1, h => by
    have h1 := sumInt_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h n (Nat.lt_succ_self n)
    rw [sumInt_succ, sumInt_succ, h1, h2]

theorem sumNat_add (f g : Nat → Nat) :
    ∀ n, sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n
  | 0 => rfl
  | n + 1 => by
    have ih := sumNat_add f g n
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
    omega

theorem sumInt_add (f g : Nat → Int) :
    ∀ n, sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n
  | 0 => rfl
  | n + 1 => by
    have ih := sumInt_add f g n
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    omega

theorem sumInt_const_zero : ∀ n, sumInt (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumInt_succ, sumInt_const_zero n]; omega

theorem sumInt_eq_zero {f : Nat → Int} (n : Nat) (h : ∀ k, k < n → f k = 0) :
    sumInt f n = 0 := by
  rw [sumInt_congr n h, sumInt_const_zero]

theorem sumNat_const_zero : ∀ n, sumNat (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumNat_succ, sumNat_const_zero n]

theorem sumNat_eq_zero {f : Nat → Nat} (n : Nat) (h : ∀ k, k < n → f k = 0) :
    sumNat f n = 0 := by
  rw [sumNat_congr n h, sumNat_const_zero]

theorem sumInt_mul_left (c : Int) (f : Nat → Int) :
    ∀ n, sumInt (fun k => c * f k) n = c * sumInt f n
  | 0 => by rw [sumInt_zero, sumInt_zero, Int.mul_zero]
  | n + 1 => by
    have ih := sumInt_mul_left c f n
    rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

theorem sumInt_mul_right (f : Nat → Int) (c : Int) :
    ∀ n, sumInt (fun k => f k * c) n = sumInt f n * c
  | 0 => by rw [sumInt_zero, sumInt_zero, Int.zero_mul]
  | n + 1 => by
    have ih := sumInt_mul_right f c n
    rw [sumInt_succ, sumInt_succ, ih, Int.add_mul]

theorem sumInt_swap (f : Nat → Nat → Int) :
    ∀ m n, sumInt (fun i => sumInt (fun j => f i j) n) m =
           sumInt (fun j => sumInt (fun i => f i j) m) n
  | 0, n => by
    rw [sumInt_zero]
    symm
    exact sumInt_eq_zero n (fun _ _ => rfl)
  | m + 1, n => by
    rw [sumInt_succ, sumInt_swap f m n]
    rw [← sumInt_add]
    exact sumInt_congr n (fun j _ => by rw [sumInt_succ])

theorem sumNat_swap (f : Nat → Nat → Nat) :
    ∀ m n, sumNat (fun i => sumNat (fun j => f i j) n) m =
           sumNat (fun j => sumNat (fun i => f i j) m) n
  | 0, n => by
    rw [sumNat_zero]
    symm
    exact sumNat_eq_zero n (fun _ _ => rfl)
  | m + 1, n => by
    rw [sumNat_succ, sumNat_swap f m n]
    rw [← sumNat_add]
    exact sumNat_congr n (fun j _ => by rw [sumNat_succ])

theorem sumInt_single (f : Nat → Int) (a : Nat) :
    ∀ n, a < n → sumInt (fun k => if k = a then f k else 0) n = f a
  | 0, h => by omega
  | n + 1, h => by
    rw [sumInt_succ]
    by_cases hna : n = a
    · subst hna
      have h0 : sumInt (fun k => if k = n then f k else 0) n = 0 :=
        sumInt_eq_zero n (fun k hk => by
          have hne : k ≠ n := by omega
          simp [hne])
      rw [h0]
      simp
    · have ha : a < n := by omega
      have ih := sumInt_single f a n ha
      rw [ih]
      simp [hna]

theorem sumNat_single (f : Nat → Nat) (a : Nat) :
    ∀ n, a < n → sumNat (fun k => if k = a then f k else 0) n = f a
  | 0, h => by omega
  | n + 1, h => by
    rw [sumNat_succ]
    by_cases hna : n = a
    · subst hna
      have h0 : sumNat (fun k => if k = n then f k else 0) n = 0 :=
        sumNat_eq_zero n (fun k hk => by
          have hne : k ≠ n := by omega
          simp [hne])
      rw [h0]
      simp
    · have ha : a < n := by omega
      have ih := sumNat_single f a n ha
      rw [ih]
      simp [hna]

theorem sumInt_extend (f : Nat → Int) (m n : Nat) (hmn : m ≤ n)
    (hzero : ∀ k, m ≤ k → k < n → f k = 0) :
    sumInt f m = sumInt f n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
  | succ n ih =>
    by_cases hle : m ≤ n
    · rw [sumInt_succ, hzero n hle (Nat.lt_succ_self n), Int.add_zero]
      exact ih hle (fun k hk1 hk2 => hzero k hk1 (Nat.lt_succ_of_lt hk2))
    · have hm : m = n + 1 := by omega
      rw [hm]

theorem sumNat_extend (f : Nat → Nat) (m n : Nat) (hmn : m ≤ n)
    (hzero : ∀ k, m ≤ k → k < n → f k = 0) :
    sumNat f m = sumNat f n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
  | succ n ih =>
    by_cases hle : m ≤ n
    · rw [sumNat_succ, hzero n hle (Nat.lt_succ_self n), Nat.add_zero]
      exact ih hle (fun k hk1 hk2 => hzero k hk1 (Nat.lt_succ_of_lt hk2))
    · have hm : m = n + 1 := by omega
      rw [hm]

theorem sumInt_split (f : Nat → Int) (a : Nat) :
    ∀ b, sumInt f (a + b) = sumInt f a + sumInt (fun k => f (a + k)) b
  | 0 => by rw [Nat.add_zero, sumInt_zero, Int.add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc, sumInt_succ, sumInt_succ, sumInt_split f a b]
    omega

theorem sumNat_split (f : Nat → Nat) (a : Nat) :
    ∀ b, sumNat f (a + b) = sumNat f a + sumNat (fun k => f (a + k)) b
  | 0 => by rw [Nat.add_zero, sumNat_zero, Nat.add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc, sumNat_succ, sumNat_succ, sumNat_split f a b]
    omega

theorem sumInt_rev (f : Nat → Int) :
    ∀ n, sumInt (fun k => f (n - k)) (n + 1) = sumInt f (n + 1)
  | 0 => by simp [sumInt]
  | n + 1 => by
    have hsplit := sumInt_split (fun k => f (n + 1 - k)) 1 (n + 1)
    have h1 : 1 + (n + 1) = n + 2 := by omega
    rw [h1] at hsplit
    rw [hsplit]
    have hfirst : sumInt (fun k => f (n + 1 - k)) 1 = f (n + 1) := by
      simp [sumInt]
    have hrest : sumInt (fun k => f (n + 1 - (1 + k))) (n + 1) =
        sumInt (fun k => f (n - k)) (n + 1) :=
      sumInt_congr (n + 1) (fun k _ => by
        have heq : n + 1 - (1 + k) = n - k := by omega
        rw [heq])
    rw [hfirst, hrest, sumInt_rev f n, sumInt_succ f (n + 1)]
    omega

-- ============================================================================
-- SECTION 1: DIVISIBILITY, PRIMES & EUCLID'S LEMMA (ZERO MATHLIB)
-- ============================================================================

theorem nat_strong_ind {P : Nat → Prop}
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have hle : ∀ k m, m ≤ k → P m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact h 0 (fun _ hlt => by omega)
    | succ k ih =>
      intro m hm
      by_cases hmk : m ≤ k
      · exact ih m hmk
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        exact h (k + 1) (fun r hr => ih r (by omega))
  intro n
  exact hle n n (Nat.le_refl n)

theorem dvd_mul_left_of_dvd {a b c : Nat} (h : a ∣ b) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

theorem dvd_mul_right_of_dvd {a b c : Nat} (h : a ∣ c) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_left c b)

theorem dvd_add_self_right_iff {a b : Nat} : a ∣ b + a ↔ a ∣ b := by
  constructor
  · intro h
    have := (Nat.dvd_add_left (Nat.dvd_refl a)).mp h
    exact this
  · intro h
    exact Nat.dvd_add h (Nat.dvd_refl a)

def isPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem dvd_antisymm {a b : Nat} (h1 : a ∣ b) (h2 : b ∣ a) : a = b :=
  Nat.dvd_antisymm h1 h2

theorem coprime_dvd_of_dvd_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := Nat.gcd_mul_right a c b
  rw [hcop, Nat.one_mul] at h1
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd

theorem coprime_dvd_of_dvd_mul_right {a b c : Nat} (hcop : Nat.gcd a c = 1)
    (hdvd : a ∣ b * c) : a ∣ b := by
  rw [Nat.mul_comm] at hdvd
  exact coprime_dvd_of_dvd_mul_left hcop hdvd

theorem prime_dvd_mul {p a b : Nat} (hp : isPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | h2
  · exact Or.inr (coprime_dvd_of_dvd_mul_left h1 hdvd)
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem coprime_mul_dvd {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hcop) hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

theorem coprime_of_prime_not_dvd {p a : Nat} (hp : isPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exfalso
    apply hnd
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem coprime_pow_left {p a : Nat} (hcop : Nat.gcd p a = 1) :
    ∀ k, Nat.gcd (p ^ k) a = 1
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ]
    have ih := coprime_pow_left hcop k
    exact Nat.Coprime.mul_left ih hcop

theorem dvd_prime_pow {p : Nat} (hp : isPrime p) :
    ∀ k d, d ∣ p ^ k → ∃ j, j ≤ k ∧ d = p ^ j
  | 0, d, hd => by
    rw [Nat.pow_zero] at hd
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
    exact ⟨0, Nat.le_refl 0, hd1⟩
  | k + 1, d, hd => by
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p] at hd
      have hp0 : 0 < p := by have := hp.1; omega
      have he : e ∣ p ^ k := (Nat.mul_dvd_mul_iff_left hp0).mp hd
      rcases dvd_prime_pow hp k e he with ⟨j, hjk, rfl⟩
      exact ⟨j + 1, Nat.succ_le_succ hjk, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hcop : Nat.gcd p d = 1 := coprime_of_prime_not_dvd hp hpd
      have hcopk : Nat.gcd (p ^ (k + 1)) d = 1 := coprime_pow_left hcop (k + 1)
      have hd1 : d ∣ 1 := by
        rw [← hcopk]
        exact Nat.dvd_gcd hd (Nat.dvd_refl d)
      exact ⟨0, Nat.zero_le _, Nat.eq_one_of_dvd_one hd1⟩

-- ============================================================================
-- SECTION 2: UNIVERSAL DIRICHLET CONVOLUTION COMMUTATIVE MONOID
-- ============================================================================

def delta (n : Nat) : Int :=
  if n = 1 then 1 else 0

def oneFn (n : Nat) : Int :=
  if n ≥ 1 then 1 else 0

def idFn (n : Nat) : Int :=
  (n : Int)

def dirConv (f g : Nat → Int) (n : Nat) : Int :=
  if n = 0 then 0
  else sumInt (fun d => if d ≥ 1 ∧ d ∣ n then f d * g (n / d) else 0) (n + 1)

theorem dirConv_zero (f g : Nat → Int) : dirConv f g 0 = 0 := rfl

theorem dirConv_pos (f g : Nat → Int) {n : Nat} (hn : n ≥ 1) :
    dirConv f g n =
      sumInt (fun d => if d ≥ 1 ∧ d ∣ n then f d * g (n / d) else 0) (n + 1) := by
  have hne : n ≠ 0 := by omega
  simp [dirConv, hne]

theorem dirConv_congr {f1 f2 g1 g2 : Nat → Int} (n : Nat)
    (hf : ∀ d, d ≥ 1 → d ∣ n → f1 d = f2 d)
    (hg : ∀ d, d ≥ 1 → d ∣ n → g1 d = g2 d) :
    dirConv f1 g1 n = dirConv f2 g2 n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have hpos : n ≥ 1 := by omega
    rw [dirConv_pos f1 g1 hpos, dirConv_pos f2 g2 hpos]
    apply sumInt_congr (n + 1)
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ n
    · have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd.2
      have hq_pos : n / d ≥ 1 := by
        have hle : d ≤ n := Nat.le_of_dvd hpos hd.2
        exact Nat.div_pos hle hd.1
      simp only [hd, and_self, ↓reduceIte]
      rw [hf d hd.1 hd.2, hg (n / d) hq_pos hq_dvd]
    · simp only [hd, ↓reduceIte]

theorem dirConv_zero_left (g : Nat → Int) (n : Nat) :
    dirConv (fun _ => 0) g n = 0 := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [dirConv_pos _ _ (by omega)]
    exact sumInt_eq_zero (n + 1) (fun d _ => by
      by_cases hd : d ≥ 1 ∧ d ∣ n <;> simp [hd])

theorem dirConv_zero_right (f : Nat → Int) (n : Nat) :
    dirConv f (fun _ => 0) n = 0 := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [dirConv_pos _ _ (by omega)]
    exact sumInt_eq_zero (n + 1) (fun d _ => by
      by_cases hd : d ≥ 1 ∧ d ∣ n <;> simp [hd])

theorem dirConv_add_left (f1 f2 g : Nat → Int) (n : Nat) :
    dirConv (fun k => f1 k + f2 k) g n = dirConv f1 g n + dirConv f2 g n := by
  by_cases hn : n = 0
  · subst hn; simp [dirConv]
  · have hpos : n ≥ 1 := by omega
    rw [dirConv_pos _ _ hpos, dirConv_pos _ _ hpos, dirConv_pos _ _ hpos, ← sumInt_add]
    apply sumInt_congr (n + 1)
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ n
    · simp [hd, Int.add_mul]
    · simp [hd]

theorem dirConv_add_right (f g1 g2 : Nat → Int) (n : Nat) :
    dirConv f (fun k => g1 k + g2 k) n = dirConv f g1 n + dirConv f g2 n := by
  by_cases hn : n = 0
  · subst hn; simp [dirConv]
  · have hpos : n ≥ 1 := by omega
    rw [dirConv_pos _ _ hpos, dirConv_pos _ _ hpos, dirConv_pos _ _ hpos, ← sumInt_add]
    apply sumInt_congr (n + 1)
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ n
    · simp [hd, Int.mul_add]
    · simp [hd]

theorem dirConv_smul_left (c : Int) (f g : Nat → Int) (n : Nat) :
    dirConv (fun k => c * f k) g n = c * dirConv f g n := by
  by_cases hn : n = 0
  · subst hn; simp [dirConv]
  · have hpos : n ≥ 1 := by omega
    rw [dirConv_pos _ _ hpos, dirConv_pos _ _ hpos, ← sumInt_mul_left]
    apply sumInt_congr (n + 1)
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ n
    · simp [hd, Int.mul_assoc]
    · simp [hd]

/-- Helper: double-sum representation of `dirConv f g n` over all pairs `(a, b)` with `a * b = n`. -/
theorem dirConv_eq_pair_sum (f g : Nat → Int) {n : Nat} (hn : n ≥ 1) :
    dirConv f g n =
      sumInt (fun a => sumInt (fun b => if a * b = n then f a * g b else 0) (n + 1)) (n + 1) := by
  rw [dirConv_pos f g hn]
  apply sumInt_congr (n + 1)
  intro a ha
  by_cases hda : a ≥ 1 ∧ a ∣ n
  · simp only [hda, and_self, ↓reduceIte]
    have hq_le : n / a ≤ n := Nat.div_le_self n a
    have hq_lt : n / a < n + 1 := by omega
    have hinner : sumInt (fun b => if a * b = n then f a * g b else 0) (n + 1) =
        sumInt (fun b => if b = n / a then f a * g b else 0) (n + 1) := by
      apply sumInt_congr (n + 1)
      intro b _
      have hiff : a * b = n ↔ b = n / a := by
        constructor
        · intro hab
          rw [← hab, Nat.mul_div_cancel_left b hda.1]
        · intro hb
          rw [hb]
          exact Nat.mul_div_cancel' hda.2
      by_cases hb : b = n / a
      · have hab : a * b = n := hiff.mpr hb
        rw [hb] at hab
        simp only [hb, hab, ↓reduceIte]
      · have hab : a * b ≠ n := fun h => hb (hiff.mp h)
        simp only [hb, hab, ↓reduceIte]
    rw [hinner, sumInt_single (fun b => f a * g b) (n / a) (n + 1) hq_lt]
  · simp only [hda, ↓reduceIte]
    symm
    apply sumInt_eq_zero (n + 1)
    intro b _
    have hne : a * b ≠ n := by
      intro hab
      apply hda
      refine ⟨?_, ⟨b, hab.symm⟩⟩
      by_cases ha0 : a = 0
      · rw [ha0, Nat.zero_mul] at hab; omega
      · omega
    simp [hne]

/-- Universal commutativity of Dirichlet convolution. -/
theorem dirConv_comm (f g : Nat → Int) (n : Nat) :
    dirConv f g n = dirConv g f n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have hpos : n ≥ 1 := by omega
    rw [dirConv_eq_pair_sum f g hpos, dirConv_eq_pair_sum g f hpos]
    rw [sumInt_swap]
    apply sumInt_congr (n + 1)
    intro b _
    apply sumInt_congr (n + 1)
    intro a _
    by_cases hab : a * b = n
    · have hba : b * a = n := by rw [Nat.mul_comm]; exact hab
      simp [hab, hba, Int.mul_comm]
    · have hba : b * a ≠ n := by rw [Nat.mul_comm]; exact hab
      simp [hab, hba]

/-- Universal left identity of Dirichlet convolution (`delta * f = f`). -/
theorem dirConv_delta_left (f : Nat → Int) {n : Nat} (hn : n ≥ 1) :
    dirConv delta f n = f n := by
  rw [dirConv_pos delta f hn]
  have h1lt : 1 < n + 1 := by omega
  have heq : sumInt (fun d => if d ≥ 1 ∧ d ∣ n then delta d * f (n / d) else 0) (n + 1) =
      sumInt (fun d => if d = 1 then f (n / d) else 0) (n + 1) := by
    apply sumInt_congr (n + 1)
    intro d _
    by_cases hd1 : d = 1
    · subst hd1
      simp [delta]
    · by_cases hd : d ≥ 1 ∧ d ∣ n <;> simp [hd, hd1, delta]
  rw [heq, sumInt_single (fun d => f (n / d)) 1 (n + 1) h1lt, Nat.div_one]

/-- Universal right identity of Dirichlet convolution (`f * delta = f`). -/
theorem dirConv_delta_right (f : Nat → Int) {n : Nat} (hn : n ≥ 1) :
    dirConv f delta n = f n := by
  rw [dirConv_comm, dirConv_delta_left f hn]

/-- Helper: triple-sum representation of `(f * g) * h`. -/
theorem dirConv_assoc_left_triple (f g h : Nat → Int) {n : Nat} (hn : n ≥ 1) :
    dirConv (dirConv f g) h n =
      sumInt (fun a => sumInt (fun b => sumInt (fun c =>
        if a * b * c = n then f a * g b * h c else 0) (n + 1)) (n + 1)) (n + 1) := by
  rw [dirConv_eq_pair_sum (dirConv f g) h hn]
  have hstep1 :
      sumInt (fun ab => sumInt (fun c => if ab * c = n then dirConv f g ab * h c else 0) (n + 1)) (n + 1) =
      sumInt (fun ab => sumInt (fun c => sumInt (fun a => sumInt (fun b =>
        if ab * c = n ∧ a * b = ab then f a * g b * h c else 0) (n + 1)) (n + 1)) (n + 1)) (n + 1) := by
    apply sumInt_congr (n + 1)
    intro ab hab
    apply sumInt_congr (n + 1)
    intro c _
    by_cases habc : ab * c = n
    · have hab_pos : ab ≥ 1 := by
        by_cases h0 : ab = 0
        · rw [h0, Nat.zero_mul] at habc; omega
        · omega
      have hab_le : ab ≤ n := by omega
      simp only [habc, true_and, ↓reduceIte]
      rw [dirConv_eq_pair_sum f g hab_pos, ← sumInt_mul_right]
      have hext1 :
          sumInt (fun a => sumInt (fun b => if a * b = ab then f a * g b else 0) (ab + 1) * h c) (ab + 1) =
          sumInt (fun a => sumInt (fun b => if a * b = ab then f a * g b * h c else 0) (n + 1)) (n + 1) := by
        have hinner : ∀ a,
            sumInt (fun b => if a * b = ab then f a * g b else 0) (ab + 1) * h c =
            sumInt (fun b => if a * b = ab then f a * g b * h c else 0) (n + 1) := by
          intro a
          rw [← sumInt_mul_right]
          have h0 : sumInt (fun b => (if a * b = ab then f a * g b else 0) * h c) (ab + 1) =
              sumInt (fun b => if a * b = ab then f a * g b * h c else 0) (ab + 1) := by
            apply sumInt_congr (ab + 1)
            intro b _
            by_cases hba : a * b = ab <;> simp [hba]
          rw [h0]
          apply sumInt_extend _ (ab + 1) (n + 1) (by omega)
          intro b hb _
          have hne : a * b ≠ ab := by
            intro hEq
            by_cases ha0 : a = 0
            · rw [ha0, Nat.zero_mul] at hEq; omega
            · have hge : b ≤ a * b := Nat.le_mul_of_pos_left b (by omega)
              omega
          simp [hne]
        rw [sumInt_congr (ab + 1) (fun a _ => hinner a)]
        apply sumInt_extend _ (ab + 1) (n + 1) (by omega)
        intro a ha _
        apply sumInt_eq_zero (n + 1)
        intro b _
        have hne : a * b ≠ ab := by
          intro hEq
          by_cases hb0 : b = 0
          · rw [hb0, Nat.mul_zero] at hEq; omega
          · have hge : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
            omega
        simp [hne]
      exact hext1
    · simp only [habc, false_and, ↓reduceIte]
      symm
      apply sumInt_eq_zero (n + 1)
      intro a _
      exact sumInt_eq_zero (n + 1) (fun _ _ => rfl)
  rw [hstep1]
  -- Swap `ab` to the innermost sum and collapse it via `sumInt_single`
  rw [sumInt_swap]
  have hs1 :
      sumInt (fun c => sumInt (fun ab => sumInt (fun a => sumInt (fun b =>
        if ab * c = n ∧ a * b = ab then f a * g b * h c else 0) (n + 1)) (n + 1)) (n + 1)) (n + 1) =
      sumInt (fun c => sumInt (fun a => sumInt (fun b => sumInt (fun ab =>
        if ab * c = n ∧ a * b = ab then f a * g b * h c else 0) (n + 1)) (n + 1)) (n + 1)) (n + 1) := by
    apply sumInt_congr (n + 1)
    intro c _
    rw [sumInt_swap]
    apply sumInt_congr (n + 1)
    intro a _
    rw [sumInt_swap]
  rw [hs1]
  -- Collapse the `ab` sum
  have hcol :
      sumInt (fun c => sumInt (fun a => sumInt (fun b => sumInt (fun ab =>
        if ab * c = n ∧ a * b = ab then f a * g b * h c else 0) (n + 1)) (n + 1)) (n + 1)) (n + 1) =
      sumInt (fun c => sumInt (fun a => sumInt (fun b =>
        if a * b * c = n then f a * g b * h c else 0) (n + 1)) (n + 1)) (n + 1) := by
    apply sumInt_congr (n + 1)
    intro c _
    apply sumInt_congr (n + 1)
    intro a _
    apply sumInt_congr (n + 1)
    intro b _
    by_cases hprod : a * b * c = n
    · have hab_le : a * b ≤ n := by
        by_cases hc0 : c = 0
        · rw [hc0, Nat.mul_zero] at hprod; omega
        · have hle : a * b ≤ a * b * c := Nat.le_mul_of_pos_right (a * b) (by omega)
          omega
      have hab_lt : a * b < n + 1 := by omega
      have hinner :
          sumInt (fun ab => if ab * c = n ∧ a * b = ab then f a * g b * h c else 0) (n + 1) =
          sumInt (fun ab => if ab = a * b then f a * g b * h c else 0) (n + 1) := by
        apply sumInt_congr (n + 1)
        intro ab _
        by_cases heq : ab = a * b
        · subst heq; simp [hprod]
        · have hne : ¬ (a * b = ab) := fun h => heq h.symm
          simp [heq, hne]
      rw [hinner, sumInt_single (fun _ => f a * g b * h c) (a * b) (n + 1) hab_lt]
      simp [hprod]
    · simp only [hprod, ↓reduceIte]
      apply sumInt_eq_zero (n + 1)
      intro ab _
      have hnot : ¬ (ab * c = n ∧ a * b = ab) := by
        intro ⟨h1, h2⟩
        apply hprod
        rw [h2, h1]
      simp [hnot]
  rw [hcol]
  -- Move `c` from outermost to innermost: (c, a, b) -> (a, c, b) -> (a, b, c)
  rw [sumInt_swap]
  apply sumInt_congr (n + 1)
  intro a _
  rw [sumInt_swap]

/-- Universal associativity of Dirichlet convolution: `(f * g) * h = f * (g * h)`. -/
theorem dirConv_assoc (f g h : Nat → Int) (n : Nat) :
    dirConv (dirConv f g) h n = dirConv f (dirConv g h) n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have hpos : n ≥ 1 := by omega
    rw [dirConv_assoc_left_triple f g h hpos]
    rw [dirConv_comm f (dirConv g h) n]
    rw [dirConv_assoc_left_triple g h f hpos]
    -- Reorder (b, c, a) -> (a, b, c)
    have hsw1 :
        sumInt (fun b => sumInt (fun c => sumInt (fun a =>
          if b * c * a = n then g b * h c * f a else 0) (n + 1)) (n + 1)) (n + 1) =
        sumInt (fun a => sumInt (fun b => sumInt (fun c =>
          if a * b * c = n then f a * g b * h c else 0) (n + 1)) (n + 1)) (n + 1) := by
      have s1 :
          sumInt (fun b => sumInt (fun c => sumInt (fun a =>
            if b * c * a = n then g b * h c * f a else 0) (n + 1)) (n + 1)) (n + 1) =
          sumInt (fun b => sumInt (fun a => sumInt (fun c =>
            if b * c * a = n then g b * h c * f a else 0) (n + 1)) (n + 1)) (n + 1) := by
        apply sumInt_congr (n + 1); intro b _; exact sumInt_swap _ _ _
      rw [s1, sumInt_swap]
      apply sumInt_congr (n + 1); intro a _
      apply sumInt_congr (n + 1); intro b _
      apply sumInt_congr (n + 1); intro c _
      have hmul : b * c * a = a * b * c := by
        rw [Nat.mul_comm (b * c) a, Nat.mul_assoc]
      have himul : g b * h c * f a = f a * g b * h c := by
        rw [Int.mul_comm (g b * h c) (f a), Int.mul_assoc]
      rw [hmul, himul]
    rw [hsw1]

-- ============================================================================
-- SECTION 3: LEAST PRIME FACTOR, MÖBIUS FUNCTION & UNIVERSAL MÖBIUS INVERSION
-- ============================================================================

def lpfAux (n d : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | f + 1 =>
    if d ≥ 2 ∧ d ∣ n then d
    else lpfAux n (d + 1) f

def lpf (n : Nat) : Nat :=
  lpfAux n 2 n

theorem lpfAux_spec (n : Nat) :
    ∀ fuel d, d ≥ 2 → n ≥ 2 → d ≤ n → d + fuel ≥ n →
      (∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) →
      let p := lpfAux n d fuel
      2 ≤ p ∧ p ∣ n ∧ (∀ k, 2 ≤ k → k < p → ¬ (k ∣ n))
  | 0, d, hd2, _, hdn, hdf, hmin => by
    have heq : d = n := by omega
    subst heq
    exact ⟨hd2, Nat.dvd_refl d, hmin⟩
  | f + 1, d, hd2, hn2, hdn, hdf, hmin => by
    simp only [lpfAux]
    split
    · rename_i h
      exact ⟨h.1, h.2, hmin⟩
    · rename_i h
      have hnd : ¬ (d ∣ n) := fun hdvd => h ⟨hd2, hdvd⟩
      have hlt : d < n := by
        have hne : d ≠ n := fun heq => hnd (by rw [heq]; exact Nat.dvd_refl n)
        omega
      apply lpfAux_spec n f (d + 1) (by omega) hn2 (by omega) (by omega)
      intro k hk2 hkd
      by_cases hkd' : k < d
      · exact hmin k hk2 hkd'
      · have hkeq : k = d := by omega
        rw [hkeq]; exact hnd

theorem lpf_ge_two {n : Nat} (hn : n ≥ 2) : 2 ≤ lpf n :=
  (lpfAux_spec n n 2 (Nat.le_refl 2) hn hn (by omega) (fun _ h1 h2 => by omega)).1

theorem lpf_dvd {n : Nat} (hn : n ≥ 2) : lpf n ∣ n :=
  (lpfAux_spec n n 2 (Nat.le_refl 2) hn hn (by omega) (fun _ h1 h2 => by omega)).2.1

theorem lpf_minimal {n : Nat} (hn : n ≥ 2) :
    ∀ k, 2 ≤ k → k < lpf n → ¬ (k ∣ n) :=
  (lpfAux_spec n n 2 (Nat.le_refl 2) hn hn (by omega) (fun _ h1 h2 => by omega)).2.2

theorem lpf_isPrime {n : Nat} (hn : n ≥ 2) : isPrime (lpf n) := by
  refine ⟨lpf_ge_two hn, fun d hd => ?_⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hd_pos : 0 < d := by
      by_cases hd0 : d = 0
      · rw [hd0] at hd
        have hp0 : lpf n = 0 := Nat.zero_dvd.mp hd
        have hp2 := lpf_ge_two hn; omega
      · omega
    have hd2 : 2 ≤ d := by omega
    have hd_le : d ≤ lpf n := Nat.le_of_dvd (by have := lpf_ge_two hn; omega) hd
    by_cases hlt : d < lpf n
    · exfalso
      exact lpf_minimal hn d hd2 hlt (Nat.dvd_trans hd (lpf_dvd hn))
    · omega

theorem lpf_eq_of_dvd_min {n p : Nat} (hn : n ≥ 2) (hp2 : 2 ≤ p) (hpd : p ∣ n)
    (hmin : ∀ k, 2 ≤ k → k < p → ¬ (k ∣ n)) : lpf n = p := by
  have h1 : lpf n ≤ p := by
    by_cases hlt : p < lpf n
    · exfalso; exact lpf_minimal hn p hp2 hlt hpd
    · omega
  have h2 : p ≤ lpf n := by
    by_cases hlt : lpf n < p
    · exfalso; exact hmin (lpf n) (lpf_ge_two hn) hlt (lpf_dvd hn)
    · omega
  omega

theorem lpf_prime_self {p : Nat} (hp : isPrime p) : lpf p = p :=
  lpf_eq_of_dvd_min hp.1 hp.1 (Nat.dvd_refl p) (fun k hk2 hkp hkd => by
    rcases hp.2 k hkd with h1 | h2 <;> omega)

/-- Exact Möbius function `μ(n)` defined by structural fuel recursion via `lpf`. -/
def mobiusAux (n : Nat) : Nat → Int
  | 0 => if n = 1 then 1 else 0
  | fuel + 1 =>
    if n = 0 then 0
    else if n = 1 then 1
    else
      let p := lpf n
      let q := n / p
      if p ∣ q then 0 else - mobiusAux q fuel

def mobius (n : Nat) : Int :=
  mobiusAux n n

theorem mobiusAux_eq_of_ge : ∀ fuel n, n ≤ fuel → mobiusAux n fuel = mobiusAux n n
  | 0, n, h => by
    have : n = 0 := by omega
    subst this; rfl
  | fuel + 1, n, h => by
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · by_cases hn1 : n = 1
      · subst hn1; rfl
      · have hn2 : n ≥ 2 := by omega
        have hn_pos : n ≥ 1 := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [mobiusAux, hn0, hn1, ↓reduceIte]
        have hq_lt : (m + 1) / lpf (m + 1) < m + 1 :=
          Nat.div_lt_self (by omega) (lpf_ge_two hn2)
        by_cases hd : lpf (m + 1) ∣ ((m + 1) / lpf (m + 1))
        · simp only [hd, ↓reduceIte]
        · simp only [hd, ↓reduceIte]
          have ih1 := mobiusAux_eq_of_ge fuel ((m + 1) / lpf (m + 1)) (by omega)
          have ih2 := mobiusAux_eq_of_ge m ((m + 1) / lpf (m + 1)) (by omega)
          rw [ih1, ih2]

theorem mobius_zero : mobius 0 = 0 := rfl
theorem mobius_one : mobius 1 = 1 := rfl

theorem mobius_ge_two {n : Nat} (hn : n ≥ 2) :
    mobius n = if lpf n ∣ (n / lpf n) then 0 else - mobius (n / lpf n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hne0 : m + 1 ≠ 0 := by omega
  have hne1 : m + 1 ≠ 1 := by omega
  have hq_lt : (m + 1) / lpf (m + 1) < m + 1 :=
    Nat.div_lt_self (by omega) (lpf_ge_two hn)
  change mobiusAux (m + 1) (m + 1) = _
  simp only [mobiusAux, hne0, hne1, ↓reduceIte]
  by_cases hd : lpf (m + 1) ∣ ((m + 1) / lpf (m + 1))
  · simp only [hd, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    rw [mobiusAux_eq_of_ge m ((m + 1) / lpf (m + 1)) (by omega)]
    rfl

theorem mobius_prime {p : Nat} (hp : isPrime p) : mobius p = -1 := by
  rw [mobius_ge_two hp.1, lpf_prime_self hp]
  have hp0 : 0 < p := by have := hp.1; omega
  rw [Nat.div_self hp0]
  have hnd : ¬ (p ∣ 1) := by
    intro h
    have := Nat.eq_one_of_dvd_one h
    have := hp.1; omega
  simp [hnd, mobius_one]

theorem mobius_mul_lpf_not_dvd {p e : Nat} (hp : isPrime p) (he : e ≥ 1)
    (hmin : ∀ k, 2 ≤ k → k < p → ¬ (k ∣ e)) (hnd : ¬ (p ∣ e)) :
    mobius (p * e) = - mobius e := by
  have hpe2 : p * e ≥ 2 := by
    have hp2 := hp.1
    have hge : p ≤ p * e := Nat.le_mul_of_pos_right p he
    omega
  have hlpf : lpf (p * e) = p := by
    apply lpf_eq_of_dvd_min hpe2 hp.1 (Nat.dvd_mul_right p e)
    intro k hk2 hkp hkd
    have hk_cop : Nat.gcd k p = 1 := by
      rw [Nat.gcd_comm]
      apply coprime_of_prime_not_dvd hp
      intro hpk
      have := Nat.le_of_dvd (by omega) hpk
      omega
    have hke : k ∣ e := coprime_dvd_of_dvd_mul_left hk_cop hkd
    exact hmin k hk2 hkp hke
  rw [mobius_ge_two hpe2, hlpf]
  have hp0 : 0 < p := by have := hp.1; omega
  rw [Nat.mul_div_cancel_left e hp0]
  simp [hnd]

theorem mobius_mul_lpf_sq {p e : Nat} (hp : isPrime p) (he : e ≥ 1)
    (hmin : ∀ k, 2 ≤ k → k < p → ¬ (k ∣ e)) (j : Nat) (hj : j ≥ 2) :
    mobius (p ^ j * e) = 0 := by
  have hp2 := hp.1
  have hp0 : 0 < p := by omega
  have hpe_ge2 : p ^ j * e ≥ 2 := by
    have hpow : p ≤ p ^ j := by
      have : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp0 (by omega)
      simpa using this
    have hmul : p ^ j ≤ p ^ j * e := Nat.le_mul_of_pos_right (p ^ j) he
    omega
  have hp_dvd_pow : p ∣ p ^ j := by
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left p (p ^ r)
  have hlpf : lpf (p ^ j * e) = p := by
    apply lpf_eq_of_dvd_min hpe_ge2 hp2 (dvd_mul_left_of_dvd hp_dvd_pow)
    intro k hk2 hkp hkd
    have hk_cop : Nat.gcd k p = 1 := by
      rw [Nat.gcd_comm]
      apply coprime_of_prime_not_dvd hp
      intro hpk
      have := Nat.le_of_dvd (by omega) hpk
      omega
    have hk_copj : Nat.gcd (p ^ j) k = 1 :=
      coprime_pow_left (by rw [Nat.gcd_comm]; exact hk_cop) j
    have hke : k ∣ e := coprime_dvd_of_dvd_mul_left (by rw [Nat.gcd_comm]; exact hk_copj) hkd
    exact hmin k hk2 hkp hke
  rw [mobius_ge_two hpe_ge2, hlpf]
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  have hdiv : p ^ (r + 2) * e / p = p * (p ^ r * e) := by
    have hrew : p ^ (r + 2) * e = p * (p * (p ^ r * e)) := by
      rw [Nat.pow_succ, Nat.pow_succ]
      simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [hrew, Nat.mul_div_cancel_left _ hp0]
  rw [hdiv]
  simp [Nat.dvd_mul_right]

/-- Splitting any `n ≥ 2` into `p^k * m` where `p = lpf n`, `k ≥ 1`, `¬(p ∣ m)`. -/
theorem split_lpf_pow :
    ∀ n, n ≥ 2 → ∃ k m, k ≥ 1 ∧ m ≥ 1 ∧ ¬ (lpf n ∣ m) ∧ n = lpf n ^ k * m := by
  apply nat_strong_ind
  intro n ih hn
  let p := lpf n
  have hp : isPrime p := lpf_isPrime hn
  have hpd : p ∣ n := lpf_dvd hn
  have hp2 : 2 ≤ p := hp.1
  let q := n / p
  have hnq : p * q = n := Nat.mul_div_cancel' hpd
  have hq_pos : q ≥ 1 := by
    have := Nat.le_of_dvd (by omega) hpd
    exact Nat.div_pos this (by omega)
  have hq_lt : q < n := Nat.div_lt_self (by omega) hp2
  by_cases hpq : p ∣ q
  · have hq2 : q ≥ 2 := by
      have := Nat.le_of_dvd hq_pos hpq
      omega
    have hlpf_q : lpf q = p := by
      apply lpf_eq_of_dvd_min hq2 hp2 hpq
      intro k hk2 hkp hkq
      have hkn : k ∣ n := by
        rw [← hnq]; exact dvd_mul_right_of_dvd hkq
      exact lpf_minimal hn k hk2 hkp hkn
    rcases ih q hq_lt hq2 with ⟨k, m, hk, hm, hnd, hqeq⟩
    rw [hlpf_q] at hnd hqeq
    have hres : n = p ^ (k + 1) * m := by
      calc n = p * q := hnq.symm
        _ = p * (p ^ k * m) := by rw [hqeq]
        _ = p ^ (k + 1) * m := by
          rw [Nat.pow_succ]
          simp [Nat.mul_comm, Nat.mul_left_comm]
    exact ⟨k + 1, m, by omega, hm, hnd, hres⟩
  · refine ⟨1, q, Nat.le_refl 1, hq_pos, hpq, ?_⟩
    rw [Nat.pow_one]
    exact hnq.symm

/-- Multiplicative divisor-sum decomposition for coprime factors `a, b`. -/
theorem divSum_coprime_split (f : Nat → Int) {a b : Nat} (ha : a ≥ 1) (hb : b ≥ 1)
    (hcop : Nat.gcd a b = 1) :
    sumInt (fun d => if d ≥ 1 ∧ d ∣ a * b then f d else 0) (a * b + 1) =
      sumInt (fun u => sumInt (fun v =>
        if (u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) then f (u * v) else 0) (b + 1)) (a + 1) := by
  have hab_pos : a * b ≥ 1 := Nat.mul_pos ha hb
  -- Rewrite LHS by inserting an inner sum over `(u, v)` with `u * v = d`
  have h1 :
      sumInt (fun d => if d ≥ 1 ∧ d ∣ a * b then f d else 0) (a * b + 1) =
      sumInt (fun d => sumInt (fun u => sumInt (fun v =>
        if (u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u * v = d then f (u * v) else 0)
        (b + 1)) (a + 1)) (a * b + 1) := by
    apply sumInt_congr (a * b + 1)
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ a * b
    · simp only [hd, and_self, ↓reduceIte]
      let u0 := Nat.gcd d a
      let v0 := Nat.gcd d b
      have hu0_dvd : u0 ∣ a := Nat.gcd_dvd_right d a
      have hv0_dvd : v0 ∣ b := Nat.gcd_dvd_right d b
      have hu0_pos : u0 ≥ 1 := Nat.gcd_pos_of_pos_left a hd.1
      have hv0_pos : v0 ≥ 1 := Nat.gcd_pos_of_pos_left b hd.1
      have hu0_le : u0 ≤ a := Nat.le_of_dvd ha hu0_dvd
      have hv0_le : v0 ≤ b := Nat.le_of_dvd hb hv0_dvd
      have huv_cop : Nat.gcd u0 v0 = 1 := by
        have h1 : Nat.gcd u0 v0 ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left u0 v0) hu0_dvd
        have h2 : Nat.gcd u0 v0 ∣ b := Nat.dvd_trans (Nat.gcd_dvd_right u0 v0) hv0_dvd
        have h3 : Nat.gcd u0 v0 ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
        rw [hcop] at h3
        exact Nat.eq_one_of_dvd_one h3
      have huv_eq : u0 * v0 = d := by
        apply dvd_antisymm
        · exact coprime_mul_dvd huv_cop (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
        · have hda : d ∣ a * b := hd.2
          have h1 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right d b) hda
          rw [Nat.gcd_mul_right] at h1
          have h2 : d ∣ Nat.gcd (d * u0) (u0 * b) := by
            apply Nat.dvd_gcd (Nat.dvd_mul_right d u0)
            exact h1
          rw [Nat.mul_comm d u0, Nat.gcd_mul_left] at h2
          exact h2
      -- Uniqueness: if `u ∣ a`, `v ∣ b`, `u * v = d`, then `u = u0` and `v = v0`
      have huniq : ∀ u v, (u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u * v = d →
          u = u0 ∧ v = v0 := by
        intro u v ⟨⟨_, hua⟩, ⟨_, hvb⟩, huv⟩
        have hvcop : Nat.gcd v a = 1 := by
          have hg1 : Nat.gcd v a ∣ a := Nat.gcd_dvd_right v a
          have hg2 : Nat.gcd v a ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left v a) hvb
          have hg3 : Nat.gcd v a ∣ Nat.gcd a b := Nat.dvd_gcd hg1 hg2
          rw [hcop] at hg3
          exact Nat.eq_one_of_dvd_one hg3
        have hu_eq : u = u0 := by
          apply dvd_antisymm
          · exact Nat.dvd_gcd (by rw [← huv]; exact Nat.dvd_mul_right u v) hua
          · have : u0 ∣ u * v := by rw [huv]; exact Nat.gcd_dvd_left d a
            have hcu : Nat.gcd u0 v = 1 := by
              have hg1 : Nat.gcd u0 v ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left u0 v) hu0_dvd
              have hg2 : Nat.gcd u0 v ∣ b := Nat.dvd_trans (Nat.gcd_dvd_right u0 v) hvb
              have hg3 : Nat.gcd u0 v ∣ Nat.gcd a b := Nat.dvd_gcd hg1 hg2
              rw [hcop] at hg3
              exact Nat.eq_one_of_dvd_one hg3
            exact coprime_dvd_of_dvd_mul_right hcu this
        have hv_eq : v = v0 := by
          have hmul : u0 * v = u0 * v0 := by
            calc u0 * v = u * v := by rw [hu_eq]
              _ = d := huv
              _ = u0 * v0 := huv_eq.symm
          exact Nat.eq_of_mul_eq_mul_left hu0_pos hmul
        exact ⟨hu_eq, hv_eq⟩
      -- Collapse the double sum to `(u0, v0)`
      have hcol :
          sumInt (fun u => sumInt (fun v =>
            if (u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u * v = d then f (u * v) else 0)
            (b + 1)) (a + 1) =
          sumInt (fun u => if u = u0 then f d else 0) (a + 1) := by
        apply sumInt_congr (a + 1)
        intro u _
        by_cases hu : u = u0
        · subst hu
          have hinner :
              sumInt (fun v =>
                if (u0 ≥ 1 ∧ u0 ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u0 * v = d then f (u0 * v) else 0)
                (b + 1) =
              sumInt (fun v => if v = v0 then f d else 0) (b + 1) := by
            apply sumInt_congr (b + 1)
            intro v _
            by_cases hv : v = v0
            · subst hv
              simp [hu0_pos, hu0_dvd, hv0_pos, hv0_dvd, huv_eq]
            · have hnot : ¬ ((u0 ≥ 1 ∧ u0 ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u0 * v = d) := by
                intro h
                exact hv (huniq u0 v h).2
              simp [hv, hnot]
          rw [hinner, sumInt_single (fun _ => f d) v0 (b + 1) (by omega)]
          simp
        · simp only [hu, ↓reduceIte]
          apply sumInt_eq_zero (b + 1)
          intro v _
          have hnot : ¬ ((u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u * v = d) := by
            intro h
            exact hu (huniq u v h).1
          simp [hnot]
      rw [hcol, sumInt_single (fun _ => f d) u0 (a + 1) (by omega)]
    · simp only [hd, ↓reduceIte]
      symm
      apply sumInt_eq_zero (a + 1)
      intro u _
      apply sumInt_eq_zero (b + 1)
      intro v _
      have hnot : ¬ ((u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u * v = d) := by
        intro ⟨⟨hu1, hua⟩, ⟨hv1, hvb⟩, huv⟩
        apply hd
        refine ⟨by rw [← huv]; exact Nat.mul_pos hu1 hv1, ?_⟩
        rw [← huv]
        exact Nat.mul_dvd_mul hua hvb
      simp [hnot]
  rw [h1]
  -- Swap `d` to innermost and collapse via `sumInt_single`
  rw [sumInt_swap]
  apply sumInt_congr (a + 1)
  intro u _
  rw [sumInt_swap]
  apply sumInt_congr (b + 1)
  intro v _
  by_cases huv : (u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b)
  · have hle : u * v ≤ a * b :=
      Nat.mul_le_mul (Nat.le_of_dvd ha huv.1.2) (Nat.le_of_dvd hb huv.2.2)
    have hlt : u * v < a * b + 1 := by omega
    have heq :
        sumInt (fun d =>
          if (u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u * v = d then f (u * v) else 0) (a * b + 1) =
        sumInt (fun d => if d = u * v then f (u * v) else 0) (a * b + 1) := by
      apply sumInt_congr (a * b + 1)
      intro d _
      by_cases hd : d = u * v
      · subst hd; simp [huv]
      · have hne : ¬ (u * v = d) := fun h => hd h.symm
        simp [hd, hne]
    rw [heq, sumInt_single (fun _ => f (u * v)) (u * v) (a * b + 1) hlt]
    simp [huv]
  · simp only [huv, ↓reduceIte]
    apply sumInt_eq_zero (a * b + 1)
    intro d _
    have hnot : ¬ ((u ≥ 1 ∧ u ∣ a) ∧ (v ≥ 1 ∧ v ∣ b) ∧ u * v = d) := by
      intro ⟨h1', h2', _⟩; exact huv ⟨h1', h2'⟩
    simp only [hnot, ↓reduceIte]

/-- Universal Fundamental Möbius Identity: `∑_{d | n} μ(d) = δ(n)` for all `n ≥ 1`. -/
theorem sum_mobius_divisors : ∀ n, n ≥ 1 → dirConv mobius oneFn n = delta n := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    simp [dirConv, sumInt, mobius_one, oneFn, delta]
  · have hn2 : n ≥ 2 := by omega
    have hdelta0 : delta n = 0 := by simp [delta, hn1]
    rw [hdelta0, dirConv_pos mobius oneFn hn]
    have hsimp :
        sumInt (fun d => if d ≥ 1 ∧ d ∣ n then mobius d * oneFn (n / d) else 0) (n + 1) =
        sumInt (fun d => if d ≥ 1 ∧ d ∣ n then mobius d else 0) (n + 1) := by
      apply sumInt_congr (n + 1)
      intro d _
      by_cases hd : d ≥ 1 ∧ d ∣ n
      · have hq : n / d ≥ 1 := Nat.div_pos (Nat.le_of_dvd hn hd.2) hd.1
        simp [hd, oneFn, hq]
      · simp [hd]
    rw [hsimp]
    rcases split_lpf_pow n hn2 with ⟨k, m, hk, hm, hnd, hneq⟩
    let p := lpf n
    have hp : isPrime p := lpf_isPrime hn2
    have hcop_pm : Nat.gcd p m = 1 := coprime_of_prime_not_dvd hp hnd
    have hcop : Nat.gcd (p ^ k) m = 1 := coprime_pow_left hcop_pm k
    have hpk_pos : p ^ k ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
    rw [hneq, divSum_coprime_split mobius hpk_pos hm hcop, sumInt_swap]
    apply sumInt_eq_zero (m + 1)
    intro e _
    by_cases he : e ≥ 1 ∧ e ∣ m
    · -- Every divisor `2 ≤ t < p` does not divide `e` (since `e ∣ m ∣ n`)
      have hmin_e : ∀ t, 2 ≤ t → t < p → ¬ (t ∣ e) := by
        intro t ht2 htp hte
        have htn : t ∣ n := by
          rw [hneq]
          exact dvd_mul_right_of_dvd (Nat.dvd_trans hte he.2)
        exact lpf_minimal hn2 t ht2 htp htn
      have hnd_e : ¬ (p ∣ e) := fun hpe => hnd (Nat.dvd_trans hpe he.2)
      -- In the sum over `u ≤ p^k`, only `u = 1` (gives `μ(e)`) and `u = p` (gives `-μ(e)`) survive
      have hp_le_pk : p ≤ p ^ k := by
        have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (by have := hp.1; omega) hk
        simpa using h1
      have hfilt :
          sumInt (fun u => if (u ≥ 1 ∧ u ∣ p ^ k) ∧ (e ≥ 1 ∧ e ∣ m) then mobius (u * e) else 0) (p ^ k + 1) =
          sumInt (fun u => (if u = 1 then mobius e else 0) + (if u = p then -mobius e else 0)) (p ^ k + 1) := by
        apply sumInt_congr (p ^ k + 1)
        intro u _
        by_cases hu1 : u = 1
        · subst hu1
          have h1ne : (1 : Nat) ≠ p := by have := hp.1; omega
          simp [he, h1ne]
        · by_cases hup : u = p
          · subst hup
            have hp_dvd_pk : p ∣ p ^ k := by
              obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
              rw [Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ r)
            have hp1 : p ≥ 1 := by have := hp.1; omega
            have hne1 : p ≠ 1 := by have := hp.1; omega
            simp only [hp1, hp_dvd_pk, he, and_self, ↓reduceIte, hne1]
            rw [mobius_mul_lpf_not_dvd hp he.1 hmin_e hnd_e]
            omega
          · simp only [hu1, hup, ↓reduceIte, Int.add_zero]
            by_cases hu : (u ≥ 1 ∧ u ∣ p ^ k) ∧ (e ≥ 1 ∧ e ∣ m)
            · simp only [hu, and_self, ↓reduceIte]
              rcases dvd_prime_pow hp k u hu.1.2 with ⟨j, _, rfl⟩
              have hj2 : j ≥ 2 := by
                by_cases hj0 : j = 0
                · subst hj0; simp at hu1
                · by_cases hj1 : j = 1
                  · subst hj1; simp at hup
                  · omega
              exact mobius_mul_lpf_sq hp he.1 hmin_e j hj2
            · simp only [hu, ↓reduceIte]
      rw [hfilt, sumInt_add]
      rw [sumInt_single (fun _ => mobius e) 1 (p ^ k + 1) (by omega)]
      rw [sumInt_single (fun _ => -mobius e) p (p ^ k + 1) (by omega)]
      omega
    · apply sumInt_eq_zero (p ^ k + 1)
      intro u _
      simp [he]

/-- Universal Möbius Inversion Theorem (forward direction):
    If `g(n) = ∑_{d | n} f(d)` for all `n ≥ 1`, then `f(n) = ∑_{d | n} μ(d) g(n / d)` for all `n ≥ 1`. -/
theorem mobius_inversion_universal (f g : Nat → Int)
    (hfg : ∀ n, n ≥ 1 → g n = dirConv f oneFn n) :
    ∀ n, n ≥ 1 → f n = dirConv mobius g n := by
  intro n hn
  have hcongr : dirConv mobius g n = dirConv mobius (dirConv f oneFn) n :=
    dirConv_congr n (fun _ _ _ => rfl) (fun d hd _ => hfg d hd)
  rw [hcongr, ← dirConv_assoc]
  have hcm : dirConv mobius f = dirConv f mobius := funext (dirConv_comm mobius f)
  rw [hcm, dirConv_assoc]
  have hmu1 : dirConv f (dirConv mobius oneFn) n = dirConv f delta n :=
    dirConv_congr n (fun _ _ _ => rfl) (fun d hd _ => sum_mobius_divisors d hd)
  rw [hmu1, dirConv_delta_right f hn]

/-- Universal Möbius Inversion Theorem (converse direction):
    If `f(n) = ∑_{d | n} μ(d) g(n / d)` for all `n ≥ 1`, then `g(n) = ∑_{d | n} f(d)` for all `n ≥ 1`. -/
theorem mobius_inversion_converse (f g : Nat → Int)
    (hfg : ∀ n, n ≥ 1 → f n = dirConv mobius g n) :
    ∀ n, n ≥ 1 → g n = dirConv f oneFn n := by
  intro n hn
  have hcongr : dirConv f oneFn n = dirConv (dirConv mobius g) oneFn n :=
    dirConv_congr n (fun d hd _ => hfg d hd) (fun _ _ _ => rfl)
  rw [hcongr, dirConv_comm (dirConv mobius g) oneFn n, ← dirConv_assoc]
  have hcm : dirConv oneFn mobius = dirConv mobius oneFn := funext (dirConv_comm oneFn mobius)
  rw [hcm]
  have hmu1 : dirConv (dirConv mobius oneFn) g n = dirConv delta g n :=
    dirConv_congr n (fun d hd _ => sum_mobius_divisors d hd) (fun _ _ _ => rfl)
  rw [hmu1, dirConv_delta_left g hn]

-- ============================================================================
-- SECTION 4: EULER TOTIENT, UNIVERSAL GAUSS TOTIENT SUM & MÖBIUS FORMULA
-- ============================================================================

def totient (n : Nat) : Nat :=
  if n = 0 then 0
  else sumNat (fun k => if k ≥ 1 ∧ Nat.gcd k n = 1 then 1 else 0) (n + 1)

def tau (n : Nat) : Nat :=
  if n = 0 then 0
  else sumNat (fun d => if d ≥ 1 ∧ d ∣ n then 1 else 0) (n + 1)

def sigma1 (n : Nat) : Nat :=
  if n = 0 then 0
  else sumNat (fun d => if d ≥ 1 ∧ d ∣ n then d else 0) (n + 1)

def mertens (n : Nat) : Int :=
  sumInt (fun k => if k ≥ 1 then mobius k else 0) (n + 1)

theorem totient_pos_def {n : Nat} (hn : n ≥ 1) :
    totient n = sumNat (fun k => if k ≥ 1 ∧ Nat.gcd k n = 1 then 1 else 0) (n + 1) := by
  have hne : n ≠ 0 := by omega
  simp [totient, hne]

/-- Bijection lemma for Gauss's totient theorem:
    For `d ∣ n`, the number of `k ∈ {1..n}` with `gcd(k, n) = n / d` equals `φ(d)`. -/
theorem count_gcd_eq_totient {n d : Nat} (hn : n ≥ 1) (hd1 : d ≥ 1) (hdn : d ∣ n) :
    sumNat (fun k => if k ≥ 1 ∧ Nat.gcd k n = n / d then 1 else 0) (n + 1) = totient d := by
  let g := n / d
  have hg_pos : g ≥ 1 := Nat.div_pos (Nat.le_of_dvd hn hdn) hd1
  have hgd : g * d = n := Nat.div_mul_cancel hdn
  rw [totient_pos_def hd1]
  -- Pair `k = g * j` for `1 ≤ j ≤ d`
  have h1 :
      sumNat (fun k => if k ≥ 1 ∧ Nat.gcd k n = g then 1 else 0) (n + 1) =
      sumNat (fun k => sumNat (fun j =>
        if (j ≥ 1 ∧ Nat.gcd j d = 1) ∧ g * j = k then 1 else 0) (d + 1)) (n + 1) := by
    apply sumNat_congr (n + 1)
    intro k hk
    by_cases hkg : k ≥ 1 ∧ Nat.gcd k n = g
    · simp only [hkg, and_self, ↓reduceIte]
      have hgk : g ∣ k := by rw [← hkg.2]; exact Nat.gcd_dvd_left k n
      let j0 := k / g
      have hgj0 : g * j0 = k := Nat.mul_div_cancel' hgk
      have hj0_pos : j0 ≥ 1 := by
        have := Nat.le_of_dvd hkg.1 hgk
        exact Nat.div_pos this hg_pos
      have hj0_le : j0 ≤ d := by
        have hle : g * j0 ≤ g * d := by rw [hgj0, hgd]; omega
        exact Nat.le_of_mul_le_mul_left hle hg_pos
      have hj0_cop : Nat.gcd j0 d = 1 := by
        have hmul : g * Nat.gcd j0 d = g * 1 := by
          rw [← Nat.gcd_mul_left, hgj0, hgd, hkg.2, Nat.mul_one]
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      have hinner :
          sumNat (fun j => if (j ≥ 1 ∧ Nat.gcd j d = 1) ∧ g * j = k then 1 else 0) (d + 1) =
          sumNat (fun j => if j = j0 then 1 else 0) (d + 1) := by
        apply sumNat_congr (d + 1)
        intro j _
        by_cases hj : j = j0
        · subst hj; simp [hj0_pos, hj0_cop, hgj0]
        · have hnot : ¬ ((j ≥ 1 ∧ Nat.gcd j d = 1) ∧ g * j = k) := by
            intro ⟨_, hgj⟩
            apply hj
            have : g * j = g * j0 := by rw [hgj, hgj0]
            exact Nat.eq_of_mul_eq_mul_left hg_pos this
          simp [hj, hnot]
      rw [hinner, sumNat_single (fun _ => 1) j0 (d + 1) (by omega)]
    · simp only [hkg, ↓reduceIte]
      symm
      apply sumNat_eq_zero (d + 1)
      intro j _
      have hnot : ¬ ((j ≥ 1 ∧ Nat.gcd j d = 1) ∧ g * j = k) := by
        intro ⟨⟨hj1, hjcop⟩, hgj⟩
        apply hkg
        refine ⟨by rw [← hgj]; exact Nat.mul_pos hg_pos hj1, ?_⟩
        rw [← hgj, ← hgd, Nat.gcd_mul_left, hjcop, Nat.mul_one]
      simp [hnot]
  rw [h1, sumNat_swap]
  apply sumNat_congr (d + 1)
  intro j hj
  by_cases hjc : j ≥ 1 ∧ Nat.gcd j d = 1
  · have hgj_le : g * j ≤ n := by
      have : g * j ≤ g * d := Nat.mul_le_mul_left g (by omega)
      rw [hgd] at this; exact this
    have hinner :
        sumNat (fun k => if (j ≥ 1 ∧ Nat.gcd j d = 1) ∧ g * j = k then 1 else 0) (n + 1) =
        sumNat (fun k => if k = g * j then 1 else 0) (n + 1) := by
      apply sumNat_congr (n + 1)
      intro k _
      by_cases hk : k = g * j
      · subst hk; simp [hjc]
      · have hne : ¬ (g * j = k) := fun h => hk h.symm
        simp [hk, hne]
    rw [hinner, sumNat_single (fun _ => 1) (g * j) (n + 1) (by omega)]
    simp [hjc]
  · simp only [hjc, ↓reduceIte]
    apply sumNat_eq_zero (n + 1)
    intro k _
    simp only [false_and, ↓reduceIte]

/-- Universal Gauss Totient Sum Theorem: `∀ n ≥ 1, ∑_{d | n} φ(d) = n`. -/
theorem gauss_totient_sum_universal (n : Nat) (hn : n ≥ 1) :
    sumNat (fun d => if d ≥ 1 ∧ d ∣ n then totient d else 0) (n + 1) = n := by
  have h1 :
      sumNat (fun d => if d ≥ 1 ∧ d ∣ n then totient d else 0) (n + 1) =
      sumNat (fun d => sumNat (fun k =>
        if (d ≥ 1 ∧ d ∣ n) ∧ (k ≥ 1 ∧ Nat.gcd k n = n / d) then 1 else 0) (n + 1)) (n + 1) := by
    apply sumNat_congr (n + 1)
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ n
    · simp only [hd, and_self, ↓reduceIte]
      rw [← count_gcd_eq_totient hn hd.1 hd.2]
      apply sumNat_congr (n + 1)
      intro k _
      simp only [true_and]
    · simp only [hd, ↓reduceIte]
      symm
      exact sumNat_eq_zero (n + 1) (fun k _ => by simp only [false_and, ↓reduceIte])
  rw [h1, sumNat_swap]
  have h2 :
      sumNat (fun k => sumNat (fun d =>
        if (d ≥ 1 ∧ d ∣ n) ∧ (k ≥ 1 ∧ Nat.gcd k n = n / d) then 1 else 0) (n + 1)) (n + 1) =
      sumNat (fun k => if k ≥ 1 then 1 else 0) (n + 1) := by
    apply sumNat_congr (n + 1)
    intro k hk
    by_cases hk1 : k ≥ 1
    · let g := Nat.gcd k n
      have hg_pos : g ≥ 1 := Nat.gcd_pos_of_pos_left n hk1
      have hg_dvd : g ∣ n := Nat.gcd_dvd_right k n
      let d0 := n / g
      have hd0_dvd : d0 ∣ n := Nat.div_dvd_of_dvd hg_dvd
      have hd0_pos : d0 ≥ 1 := Nat.div_pos (Nat.le_of_dvd hn hg_dvd) hg_pos
      have hd0_le : d0 ≤ n := Nat.div_le_self n g
      have hnd0 : n / d0 = g := by
        have hmul : d0 * g = n := Nat.div_mul_cancel hg_dvd
        rw [← hmul, Nat.mul_div_cancel_left g hd0_pos]
      have hinner :
          sumNat (fun d => if (d ≥ 1 ∧ d ∣ n) ∧ (k ≥ 1 ∧ Nat.gcd k n = n / d) then 1 else 0) (n + 1) =
          sumNat (fun d => if d = d0 then 1 else 0) (n + 1) := by
        apply sumNat_congr (n + 1)
        intro d _
        by_cases hd : d = d0
        · subst hd
          simp [hd0_pos, hd0_dvd, hk1, hnd0, g]
        · have hnot : ¬ ((d ≥ 1 ∧ d ∣ n) ∧ (k ≥ 1 ∧ Nat.gcd k n = n / d)) := by
            intro ⟨⟨_, hdn⟩, ⟨_, hgn⟩⟩
            apply hd
            have hmul1 : d * g = n := by
              rw [show g = n / d from hgn, Nat.mul_div_cancel' hdn]
            have hmul2 : d0 * g = n := Nat.div_mul_cancel hg_dvd
            have hmul : d * g = d0 * g := by rw [hmul1, hmul2]
            exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
          simp only [hd, hnot, ↓reduceIte]
      rw [hinner, sumNat_single (fun _ => 1) d0 (n + 1) (by omega)]
      simp only [hk1, ↓reduceIte]
    · simp only [hk1, ↓reduceIte]
      apply sumNat_eq_zero (n + 1)
      intro d _
      simp only [false_and, and_false, ↓reduceIte]
  rw [h2]
  -- `sumNat (fun k => if k ≥ 1 then 1 else 0) (n + 1) = n`
  have hcnt : ∀ m, sumNat (fun k => if k ≥ 1 then 1 else 0) (m + 1) = m := by
    intro m
    induction m with
    | zero => simp [sumNat]
    | succ m ih =>
      rw [sumNat_succ, ih]
      simp
  exact hcnt n

/-- Helper: bridge `sumNat` to `sumInt` under `Int.ofNat`. -/
theorem sumInt_ofNat (f : Nat → Nat) :
    ∀ n, sumInt (fun k => (f k : Int)) n = (sumNat f n : Int)
  | 0 => rfl
  | n + 1 => by
    rw [sumInt_succ, sumNat_succ, sumInt_ofNat f n]
    omega

/-- Gauss Totient Identity in Dirichlet convolution form: `φ * 1 = id`. -/
theorem gauss_totient_dirConv (n : Nat) (hn : n ≥ 1) :
    dirConv (fun k => (totient k : Int)) oneFn n = idFn n := by
  rw [dirConv_pos _ _ hn]
  have h1 :
      sumInt (fun d => if d ≥ 1 ∧ d ∣ n then (totient d : Int) * oneFn (n / d) else 0) (n + 1) =
      sumInt (fun d => ((if d ≥ 1 ∧ d ∣ n then totient d else 0 : Nat) : Int)) (n + 1) := by
    apply sumInt_congr (n + 1)
    intro d _
    by_cases hd : d ≥ 1 ∧ d ∣ n
    · have hq : n / d ≥ 1 := Nat.div_pos (Nat.le_of_dvd hn hd.2) hd.1
      simp [hd, oneFn, hq]
    · simp [hd]
  rw [h1, sumInt_ofNat, gauss_totient_sum_universal n hn]
  rfl

/-- Universal Möbius Inversion Formula for Euler's Totient:
    `∀ n ≥ 1, φ(n) = ∑_{d | n} μ(d) * (n / d)`. -/
theorem totient_mobius_inversion_universal (n : Nat) (hn : n ≥ 1) :
    (totient n : Int) = dirConv mobius idFn n :=
  mobius_inversion_universal (fun k => (totient k : Int)) idFn
    (fun k hk => (gauss_totient_dirConv k hk).symm) n hn

/-- Universal Dirichlet convolution form of `τ = 1 * 1` and `σ_1 = id * 1`. -/
theorem tau_eq_dirConv_one (n : Nat) (hn : n ≥ 1) :
    (tau n : Int) = dirConv oneFn oneFn n := by
  have hne : n ≠ 0 := by omega
  rw [dirConv_pos oneFn oneFn hn]
  simp only [tau, hne, ↓reduceIte, ← sumInt_ofNat]
  apply sumInt_congr (n + 1)
  intro d _
  by_cases hd : d ≥ 1 ∧ d ∣ n
  · have hq : n / d ≥ 1 := Nat.div_pos (Nat.le_of_dvd hn hd.2) hd.1
    simp [hd, oneFn, hq]
  · simp [hd]

theorem sigma1_eq_dirConv_id (n : Nat) (hn : n ≥ 1) :
    (sigma1 n : Int) = dirConv idFn oneFn n := by
  have hne : n ≠ 0 := by omega
  rw [dirConv_pos idFn oneFn hn]
  simp only [sigma1, hne, ↓reduceIte, ← sumInt_ofNat]
  apply sumInt_congr (n + 1)
  intro d _
  by_cases hd : d ≥ 1 ∧ d ∣ n
  · have hq : n / d ≥ 1 := Nat.div_pos (Nat.le_of_dvd hn hd.2) hd.1
    simp [hd, oneFn, idFn, hq]
  · simp [hd]

/-- Universal Möbius inversion of `τ` and `σ_1`. -/
theorem tau_mobius_inversion_universal (n : Nat) (hn : n ≥ 1) :
    oneFn n = dirConv mobius (fun k => (tau k : Int)) n :=
  mobius_inversion_universal oneFn (fun k => (tau k : Int))
    (fun k hk => tau_eq_dirConv_one k hk) n hn

theorem sigma1_mobius_inversion_universal (n : Nat) (hn : n ≥ 1) :
    idFn n = dirConv mobius (fun k => (sigma1 k : Int)) n :=
  mobius_inversion_universal idFn (fun k => (sigma1 k : Int))
    (fun k hk => sigma1_eq_dirConv_id k hk) n hn

-- ============================================================================
-- SECTION 5: FORMAL POWER SERIES RING & UNIVERSAL EULER DISTINCT = ODD
--            AND GLAISHER (k = 3) PARTITION IDENTITIES
-- ============================================================================

abbrev FPS := Nat → Int

def fpsZero : FPS := fun _ => 0

def fpsOne : FPS := fun n => if n = 0 then 1 else 0

def fpsAdd (A B : FPS) : FPS := fun n => A n + B n

def fpsMul (A B : FPS) : FPS :=
  fun n => sumInt (fun k => A k * B (n - k)) (n + 1)

def fpsModEq (N : Nat) (A B : FPS) : Prop :=
  ∀ n, n ≤ N → A n = B n

theorem fpsMul_zero_left (B : FPS) (n : Nat) : fpsMul fpsZero B n = 0 :=
  sumInt_eq_zero (n + 1) (fun k _ => by simp [fpsZero])

theorem fpsMul_zero_right (A : FPS) (n : Nat) : fpsMul A fpsZero n = 0 :=
  sumInt_eq_zero (n + 1) (fun k _ => by simp [fpsZero])

theorem fpsMul_one_left (A : FPS) (n : Nat) : fpsMul fpsOne A n = A n := by
  have h :
      sumInt (fun k => fpsOne k * A (n - k)) (n + 1) =
      sumInt (fun k => if k = 0 then A (n - k) else 0) (n + 1) := by
    apply sumInt_congr (n + 1)
    intro k _
    by_cases hk : k = 0 <;> simp [hk, fpsOne]
  rw [fpsMul, h, sumInt_single (fun k => A (n - k)) 0 (n + 1) (Nat.zero_lt_succ n), Nat.sub_zero]

theorem fpsMul_comm (A B : FPS) (n : Nat) : fpsMul A B n = fpsMul B A n := by
  rw [fpsMul, fpsMul, ← sumInt_rev (fun k => B k * A (n - k)) n]
  apply sumInt_congr (n + 1)
  intro k hk
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Int.mul_comm]

theorem fpsMul_one_right (A : FPS) (n : Nat) : fpsMul A fpsOne n = A n := by
  rw [fpsMul_comm, fpsMul_one_left]

theorem fpsMul_add_left (A B C : FPS) (n : Nat) :
    fpsMul (fpsAdd A B) C n = fpsMul A C n + fpsMul B C n := by
  rw [fpsMul, fpsMul, fpsMul, ← sumInt_add]
  apply sumInt_congr (n + 1)
  intro k _
  simp [fpsAdd, Int.add_mul]

theorem fpsMul_add_right (A B C : FPS) (n : Nat) :
    fpsMul A (fpsAdd B C) n = fpsMul A B n + fpsMul A C n := by
  rw [fpsMul_comm A _, fpsMul_add_left, fpsMul_comm B A, fpsMul_comm C A]

/-- Universal associativity of Cauchy product on formal power series. -/
theorem fpsMul_assoc (A B C : FPS) (n : Nat) :
    fpsMul (fpsMul A B) C n = fpsMul A (fpsMul B C) n := by
  -- Express LHS as triple sum over `i + j ≤ n`
  have hl :
      fpsMul (fpsMul A B) C n =
      sumInt (fun i => sumInt (fun j =>
        if i + j ≤ n then A i * B j * C (n - (i + j)) else 0) (n + 1)) (n + 1) := by
    rw [fpsMul]
    have h1 :
        sumInt (fun k => fpsMul A B k * C (n - k)) (n + 1) =
        sumInt (fun k => sumInt (fun i =>
          if i ≤ k then A i * B (k - i) * C (n - k) else 0) (n + 1)) (n + 1) := by
      apply sumInt_congr (n + 1)
      intro k hk
      rw [fpsMul, ← sumInt_mul_right]
      have h0 :
          sumInt (fun i => A i * B (k - i) * C (n - k)) (k + 1) =
          sumInt (fun i => if i ≤ k then A i * B (k - i) * C (n - k) else 0) (k + 1) := by
        apply sumInt_congr (k + 1)
        intro i hi
        have hle : i ≤ k := by omega
        simp [hle]
      rw [h0]
      apply sumInt_extend _ (k + 1) (n + 1) (by omega)
      intro i hi _
      have hnot : ¬ (i ≤ k) := by omega
      simp [hnot]
    rw [h1, sumInt_swap]
    apply sumInt_congr (n + 1)
    intro i hi
    -- Re-index `k = i + j` via `sumInt_split`
    have hsp := sumInt_split (fun k => if i ≤ k then A i * B (k - i) * C (n - k) else 0)
      i (n + 1 - i)
    have hsum_eq : i + (n + 1 - i) = n + 1 := by omega
    rw [hsum_eq] at hsp
    rw [hsp]
    have hfirst0 :
        sumInt (fun k => if i ≤ k then A i * B (k - i) * C (n - k) else 0) i = 0 :=
      sumInt_eq_zero i (fun k hk => by
        have hnot : ¬ (i ≤ k) := by omega
        simp [hnot])
    rw [hfirst0, Int.zero_add]
    have hsec :
        sumInt (fun j => if i ≤ i + j then A i * B (i + j - i) * C (n - (i + j)) else 0) (n + 1 - i) =
        sumInt (fun j => if i + j ≤ n then A i * B j * C (n - (i + j)) else 0) (n + 1 - i) := by
      apply sumInt_congr (n + 1 - i)
      intro j hj
      have h1' : i ≤ i + j := by omega
      have h2' : i + j ≤ n := by omega
      have h3' : i + j - i = j := by omega
      simp [h1', h2', h3']
    rw [hsec]
    apply sumInt_extend _ (n + 1 - i) (n + 1) (by omega)
    intro j hj _
    have hnot : ¬ (i + j ≤ n) := by omega
    simp [hnot]
  -- Express RHS as the same double sum
  have hr :
      fpsMul A (fpsMul B C) n =
      sumInt (fun i => sumInt (fun j =>
        if i + j ≤ n then A i * B j * C (n - (i + j)) else 0) (n + 1)) (n + 1) := by
    rw [fpsMul]
    apply sumInt_congr (n + 1)
    intro i hi
    rw [fpsMul, ← sumInt_mul_left]
    have h0 :
        sumInt (fun j => A i * (B j * C (n - i - j))) (n - i + 1) =
        sumInt (fun j => if i + j ≤ n then A i * B j * C (n - (i + j)) else 0) (n - i + 1) := by
      apply sumInt_congr (n - i + 1)
      intro j hj
      have hle : i + j ≤ n := by omega
      have hsub : n - i - j = n - (i + j) := by omega
      simp [hle, hsub, Int.mul_assoc]
    rw [h0]
    apply sumInt_extend _ (n - i + 1) (n + 1) (by omega)
    intro j hj _
    have hnot : ¬ (i + j ≤ n) := by omega
    simp [hnot]
  rw [hl, hr]

theorem fpsMul_modEq {N : Nat} {A1 A2 B1 B2 : FPS}
    (hA : fpsModEq N A1 A2) (hB : fpsModEq N B1 B2) :
    fpsModEq N (fpsMul A1 B1) (fpsMul A2 B2) := by
  intro n hn
  rw [fpsMul, fpsMul]
  apply sumInt_congr (n + 1)
  intro k hk
  rw [hA k (by omega), hB (n - k) (by omega)]

/-- Universal truncated left-cancellation: if `A 0 = 1` and `A * B ≡ A * C (mod q^{N+1})`,
    then `B ≡ C (mod q^{N+1})`. -/
theorem fpsMul_left_cancel_modEq {N : Nat} {A B C : FPS}
    (hA0 : A 0 = 1) (heq : fpsModEq N (fpsMul A B) (fpsMul A C)) :
    fpsModEq N B C := by
  apply nat_strong_ind
  intro n ih hn
  have hmul := heq n hn
  rw [fpsMul, fpsMul] at hmul
  have hspB := sumInt_split (fun k => A k * B (n - k)) 1 n
  have hspC := sumInt_split (fun k => A k * C (n - k)) 1 n
  have h1n : 1 + n = n + 1 := by omega
  rw [h1n] at hspB hspC
  rw [hspB, hspC] at hmul
  have hrest :
      sumInt (fun k => A (1 + k) * B (n - (1 + k))) n =
      sumInt (fun k => A (1 + k) * C (n - (1 + k))) n := by
    apply sumInt_congr n
    intro k hk
    rw [ih (n - (1 + k)) (by omega) (by omega)]
  rw [hrest] at hmul
  simp only [sumInt, Int.zero_add, Nat.sub_zero, hA0, Int.one_mul] at hmul
  omega

/-- Elementary FPS building blocks: `1 - q^m`, `1 + q^m`, `1 + q^m + q^{2m}`, `1 / (1 - q^m)`. -/
def oneMinusQ (m : Nat) : FPS :=
  fun n => if n = 0 then 1 else if n = m then -1 else 0

def onePlusQ (m : Nat) : FPS :=
  fun n => if n = 0 then 1 else if n = m then 1 else 0

def onePlusQ2 (m : Nat) : FPS :=
  fun n => if n = 0 then 1 else if n = m then 1 else if n = 2 * m then 1 else 0

def invOneMinusQ (m : Nat) : FPS :=
  fun n => if m ≥ 1 ∧ m ∣ n then 1 else 0

theorem oneMinusQ_zero {m : Nat} : oneMinusQ m 0 = 1 := by simp [oneMinusQ]
theorem onePlusQ_zero {m : Nat} : onePlusQ m 0 = 1 := by simp [onePlusQ]
theorem onePlusQ2_zero {m : Nat} : onePlusQ2 m 0 = 1 := by simp [onePlusQ2]
theorem invOneMinusQ_zero {m : Nat} (hm : m ≥ 1) : invOneMinusQ m 0 = 1 := by
  simp [invOneMinusQ, hm]

theorem oneMinusQ_modEq_one {m N : Nat} (hm : m > N) :
    fpsModEq N (oneMinusQ m) fpsOne := by
  intro n hn
  by_cases hn0 : n = 0
  · subst hn0; simp [oneMinusQ, fpsOne]
  · have hnm : n ≠ m := by omega
    simp [oneMinusQ, fpsOne, hn0, hnm]

/-- Helper: multiplying any `F` by `1 - q^m` gives `F(n) - F(n - m)` (for `n ≥ m`) else `F(n)`. -/
theorem fpsMul_oneMinusQ_left {m : Nat} (hm : m ≥ 1) (F : FPS) (n : Nat) :
    fpsMul (oneMinusQ m) F n = if m ≤ n then F n - F (n - m) else F n := by
  rw [fpsMul]
  by_cases hmn : m ≤ n
  · have hrew :
        sumInt (fun k => oneMinusQ m k * F (n - k)) (n + 1) =
        sumInt (fun k => (if k = 0 then F (n - k) else 0) +
                         (if k = m then -F (n - k) else 0)) (n + 1) := by
      apply sumInt_congr (n + 1)
      intro k _
      by_cases hk0 : k = 0
      · subst hk0
        have h0m : (0 : Nat) ≠ m := by omega
        simp [oneMinusQ, h0m]
      · by_cases hkm : k = m
        · subst hkm; simp [oneMinusQ, hk0]
        · simp [oneMinusQ, hk0, hkm]
    rw [hrew, sumInt_add]
    rw [sumInt_single (fun k => F (n - k)) 0 (n + 1) (Nat.zero_lt_succ n)]
    rw [sumInt_single (fun k => -F (n - k)) m (n + 1) (by omega)]
    rw [Nat.sub_zero]
    simp [hmn]
    omega
  · have hrew :
        sumInt (fun k => oneMinusQ m k * F (n - k)) (n + 1) =
        sumInt (fun k => if k = 0 then F (n - k) else 0) (n + 1) := by
      apply sumInt_congr (n + 1)
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [oneMinusQ]
      · have hkm : k ≠ m := by omega
        simp [oneMinusQ, hk0, hkm]
    rw [hrew, sumInt_single (fun k => F (n - k)) 0 (n + 1) (Nat.zero_lt_succ n), Nat.sub_zero]
    simp [hmn]

/-- Universal factorization: `(1 - q^m)(1 + q^m) = 1 - q^{2m}` for all `m ≥ 1`. -/
theorem fpsMul_oneMinus_onePlus {m : Nat} (hm : m ≥ 1) (n : Nat) :
    fpsMul (oneMinusQ m) (onePlusQ m) n = oneMinusQ (2 * m) n := by
  rw [fpsMul_oneMinusQ_left hm]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ (m ≤ 0) := by omega
    simp [hnot, onePlusQ, oneMinusQ]
  · by_cases hnm : n = m
    · subst hnm
      have hne2 : n ≠ 2 * n := by omega
      simp [onePlusQ, oneMinusQ, hn0, hne2]
    · by_cases hn2m : n = 2 * m
      · subst hn2m
        have hle : m ≤ 2 * m := by omega
        have hsub : 2 * m - m = m := by omega
        have h2m0 : 2 * m ≠ 0 := by omega
        have h2mm : 2 * m ≠ m := by omega
        simp [hle, hsub, onePlusQ, oneMinusQ, h2m0, h2mm]
      · by_cases hle : m ≤ n
        · have hsub0 : n - m ≠ 0 := by omega
          have hsubm : n - m ≠ m := by omega
          simp [hle, onePlusQ, oneMinusQ, hn0, hnm, hn2m, hsub0, hsubm]
        · simp [hle, onePlusQ, oneMinusQ, hn0, hnm, hn2m]

/-- Universal Glaisher factorization: `(1 - q^m)(1 + q^m + q^{2m}) = 1 - q^{3m}` for all `m ≥ 1`. -/
theorem fpsMul_oneMinus_onePlus2 {m : Nat} (hm : m ≥ 1) (n : Nat) :
    fpsMul (oneMinusQ m) (onePlusQ2 m) n = oneMinusQ (3 * m) n := by
  rw [fpsMul_oneMinusQ_left hm]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ (m ≤ 0) := by omega
    simp [hnot, onePlusQ2, oneMinusQ]
  · by_cases hnm : n = m
    · subst hnm
      have hne3 : n ≠ 3 * n := by omega
      simp [onePlusQ2, oneMinusQ, hn0, hne3]
    · by_cases hn2m : n = 2 * m
      · subst hn2m
        have hle : m ≤ 2 * m := by omega
        have hsub : 2 * m - m = m := by omega
        have h20 : 2 * m ≠ 0 := by omega
        have h2m : 2 * m ≠ m := by omega
        have h23 : 2 * m ≠ 3 * m := by omega
        simp [hle, hsub, onePlusQ2, oneMinusQ, h20, h2m, h23]
      · by_cases hn3m : n = 3 * m
        · subst hn3m
          have hle : m ≤ 3 * m := by omega
          have hsub : 3 * m - m = 2 * m := by omega
          have h30 : 3 * m ≠ 0 := by omega
          have h3m : 3 * m ≠ m := by omega
          have h32 : 3 * m ≠ 2 * m := by omega
          have h20 : 2 * m ≠ 0 := by omega
          have h2m : 2 * m ≠ m := by omega
          simp [hle, hsub, onePlusQ2, oneMinusQ, h30, h3m, h32, h20, h2m]
        · by_cases hle : m ≤ n
          · have hs0 : n - m ≠ 0 := by omega
            have hsm : n - m ≠ m := by omega
            have hs2 : n - m ≠ 2 * m := by omega
            simp [hle, onePlusQ2, oneMinusQ, hn0, hnm, hn2m, hn3m, hs0, hsm, hs2]
          · simp [hle, onePlusQ2, oneMinusQ, hn0, hnm, hn2m, hn3m]

/-- Universal geometric inverse: `(1 - q^m) * (1 + q^m + q^{2m} + ...) = 1` for all `m ≥ 1`. -/
theorem fpsMul_oneMinus_inv {m : Nat} (hm : m ≥ 1) (n : Nat) :
    fpsMul (oneMinusQ m) (invOneMinusQ m) n = fpsOne n := by
  rw [fpsMul_oneMinusQ_left hm]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ (m ≤ 0) := by omega
    simp [hnot, invOneMinusQ, fpsOne, hm]
  · by_cases hmn : m ≤ n
    · have hiff : m ∣ (n - m) ↔ m ∣ n := by
        constructor
        · intro ⟨k, hk⟩; exact ⟨k + 1, by rw [Nat.mul_add_one]; omega⟩
        · intro ⟨k, hk⟩
          have hk1 : k ≥ 1 := by
            by_cases hk0 : k = 0
            · rw [hk0, Nat.mul_zero] at hk; omega
            · omega
          exact ⟨k - 1, by
            have : m * (k - 1) + m = m * k := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hk1]
            omega⟩
      by_cases hmd : m ∣ n
      · have hmd2 : m ∣ (n - m) := hiff.mpr hmd
        simp [hmn, hn0, invOneMinusQ, fpsOne, hm, hmd, hmd2]
      · have hmd2 : ¬ (m ∣ (n - m)) := fun h => hmd (hiff.mp h)
        simp [hmn, hn0, invOneMinusQ, fpsOne, hm, hmd, hmd2]
    · have hnd : ¬ (m ∣ n) := by
        intro hmd
        have := Nat.le_of_dvd (by omega) hmd
        omega
      simp [hmn, hn0, invOneMinusQ, fpsOne, hm, hnd]

/-- Finite Euler product helpers over `m = 1..M`. -/
def allMinusProd : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (allMinusProd M) (oneMinusQ (M + 1))

def partSeries : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (partSeries M) (invOneMinusQ (M + 1))

def distinctProd : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (distinctProd M) (onePlusQ (M + 1))

def evenMinusProd : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (evenMinusProd M) (oneMinusQ (2 * (M + 1)))

def oddMinusProd : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (oddMinusProd M) (oneMinusQ (2 * M + 1))

def oddPartSeries : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (oddPartSeries M) (invOneMinusQ (2 * M + 1))

theorem fpsMul_eval_zero (A B : FPS) : fpsMul A B 0 = A 0 * B 0 := by
  simp [fpsMul, sumInt]

theorem allMinusProd_eval_zero : ∀ M, allMinusProd M 0 = 1
  | 0 => rfl
  | M + 1 => by rw [allMinusProd, fpsMul_eval_zero, allMinusProd_eval_zero M, oneMinusQ_zero]; rfl

theorem partSeries_eval_zero : ∀ M, partSeries M 0 = 1
  | 0 => rfl
  | M + 1 => by
    rw [partSeries, fpsMul_eval_zero, partSeries_eval_zero M, invOneMinusQ_zero (by omega)]
    rfl

theorem fpsMul_assoc_fn (A B C : FPS) :
    fpsMul (fpsMul A B) C = fpsMul A (fpsMul B C) :=
  funext (fpsMul_assoc A B C)

theorem fpsMul_comm_fn (A B : FPS) : fpsMul A B = fpsMul B A :=
  funext (fpsMul_comm A B)

theorem fpsMul_one_right_fn (A : FPS) : fpsMul A fpsOne = A :=
  funext (fpsMul_one_right A)

/-- Universal inverse relation: `(∏_{m=1}^M (1 - q^m)) * (∏_{m=1}^M 1/(1 - q^m)) = 1`. -/
theorem allMinus_mul_partSeries : ∀ M n, fpsMul (allMinusProd M) (partSeries M) n = fpsOne n
  | 0, n => by rw [allMinusProd, partSeries, fpsMul_one_left]
  | M + 1, n => by
    rw [allMinusProd, partSeries]
    rw [fpsMul_assoc_fn (allMinusProd M) (oneMinusQ (M + 1)) _]
    rw [← fpsMul_assoc_fn (oneMinusQ (M + 1)) (partSeries M) (invOneMinusQ (M + 1))]
    rw [fpsMul_comm_fn (oneMinusQ (M + 1)) (partSeries M)]
    rw [fpsMul_assoc_fn (partSeries M) (oneMinusQ (M + 1)) (invOneMinusQ (M + 1))]
    have hinv : fpsMul (oneMinusQ (M + 1)) (invOneMinusQ (M + 1)) = fpsOne :=
      funext (fpsMul_oneMinus_inv (by omega))
    rw [hinv, fpsMul_one_right_fn]
    exact allMinus_mul_partSeries M n

/-- Universal odd-factor inverse: `(∏_{k=0}^{M-1} (1 - q^{2k+1})) * (∏_{k=0}^{M-1} 1/(1 - q^{2k+1})) = 1`. -/
theorem oddMinus_mul_oddPart : ∀ M n, fpsMul (oddMinusProd M) (oddPartSeries M) n = fpsOne n
  | 0, n => by rw [oddMinusProd, oddPartSeries, fpsMul_one_left]
  | M + 1, n => by
    rw [oddMinusProd, oddPartSeries]
    rw [fpsMul_assoc_fn (oddMinusProd M) (oneMinusQ (2 * M + 1)) _]
    rw [← fpsMul_assoc_fn (oneMinusQ (2 * M + 1)) (oddPartSeries M) (invOneMinusQ (2 * M + 1))]
    rw [fpsMul_comm_fn (oneMinusQ (2 * M + 1)) (oddPartSeries M)]
    rw [fpsMul_assoc_fn (oddPartSeries M) (oneMinusQ (2 * M + 1)) (invOneMinusQ (2 * M + 1))]
    have hinv : fpsMul (oneMinusQ (2 * M + 1)) (invOneMinusQ (2 * M + 1)) = fpsOne :=
      funext (fpsMul_oneMinus_inv (by omega))
    rw [hinv, fpsMul_one_right_fn]
    exact oddMinus_mul_oddPart M n

/-- Universal Euler product identity: `∏_{m=1}^M (1 - q^m) * ∏_{m=1}^M (1 + q^m) = ∏_{m=1}^M (1 - q^{2m})`. -/
theorem allMinus_mul_distinct :
    ∀ M n, fpsMul (allMinusProd M) (distinctProd M) n = evenMinusProd M n
  | 0, n => by rw [allMinusProd, distinctProd, evenMinusProd, fpsMul_one_left]
  | M + 1, n => by
    rw [allMinusProd, distinctProd, evenMinusProd]
    rw [fpsMul_assoc_fn (allMinusProd M) (oneMinusQ (M + 1)) _]
    rw [← fpsMul_assoc_fn (oneMinusQ (M + 1)) (distinctProd M) (onePlusQ (M + 1))]
    rw [fpsMul_comm_fn (oneMinusQ (M + 1)) (distinctProd M)]
    rw [fpsMul_assoc_fn (distinctProd M) (oneMinusQ (M + 1)) (onePlusQ (M + 1))]
    have hfac :
        fpsMul (oneMinusQ (M + 1)) (onePlusQ (M + 1)) = oneMinusQ (2 * (M + 1)) :=
      funext (fpsMul_oneMinus_onePlus (by omega))
    rw [hfac, ← fpsMul_assoc_fn (allMinusProd M) (distinctProd M) (oneMinusQ (2 * (M + 1)))]
    have hih : fpsMul (allMinusProd M) (distinctProd M) = evenMinusProd M :=
      funext (allMinus_mul_distinct M)
    rw [hih]

/-- Even-odd splitting of `∏_{m=1}^{2M} (1 - q^m)`. -/
theorem allMinus_double_split :
    ∀ M n, allMinusProd (2 * M) n = fpsMul (evenMinusProd M) (oddMinusProd M) n
  | 0, n => by rw [Nat.mul_zero, allMinusProd, evenMinusProd, oddMinusProd, fpsMul_one_left]
  | M + 1, n => by
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, allMinusProd, allMinusProd]
    have hih : allMinusProd (2 * M) = fpsMul (evenMinusProd M) (oddMinusProd M) :=
      funext (allMinus_double_split M)
    rw [hih]
    have hstep :
        fpsMul (fpsMul (fpsMul (evenMinusProd M) (oddMinusProd M)) (oneMinusQ (2 * M + 1)))
          (oneMinusQ (2 * M + 2)) n =
        fpsMul (fpsMul (evenMinusProd M) (oneMinusQ (2 * M + 2)))
          (fpsMul (oddMinusProd M) (oneMinusQ (2 * M + 1))) n := by
      have h1 :
          fpsMul (fpsMul (evenMinusProd M) (oddMinusProd M)) (oneMinusQ (2 * M + 1)) =
          fpsMul (evenMinusProd M) (fpsMul (oddMinusProd M) (oneMinusQ (2 * M + 1))) :=
        funext (fpsMul_assoc _ _ _)
      rw [h1, fpsMul_assoc (evenMinusProd M) _ (oneMinusQ (2 * M + 2)) n]
      have h2' :
          fpsMul (fpsMul (oddMinusProd M) (oneMinusQ (2 * M + 1))) (oneMinusQ (2 * M + 2)) =
          fpsMul (oneMinusQ (2 * M + 2)) (fpsMul (oddMinusProd M) (oneMinusQ (2 * M + 1))) :=
        funext (fpsMul_comm _ _)
      rw [h2', ← fpsMul_assoc (evenMinusProd M) (oneMinusQ (2 * M + 2)) _ n]
    rw [hstep]
    have h2eq : 2 * M + 2 = 2 * (M + 1) := by omega
    rw [h2eq, evenMinusProd, oddMinusProd]

/-- Tail factors `1 - q^m` with `m > N` leave `allMinusProd` unchanged modulo `q^{N+1}`. -/
theorem allMinusProd_stabilize (N : Nat) :
    ∀ K, fpsModEq N (allMinusProd (N + K)) (allMinusProd N)
  | 0 => fun _ _ => by rw [Nat.add_zero]
  | K + 1 => by
    have ih := allMinusProd_stabilize N K
    intro n hn
    have hadd : N + (K + 1) = (N + K) + 1 := by omega
    rw [hadd, allMinusProd]
    have hstep := fpsMul_modEq ih (oneMinusQ_modEq_one (m := N + K + 1) (by omega)) n hn
    rw [hstep, fpsMul_one_right]

/-- UNIVERSAL EULER DISTINCT = ODD PARTITIONS THEOREM (for ALL `M` and ALL `n ≤ M`):
    `∏_{m=1}^M (1 + q^m) ≡ ∏_{k=0}^{M-1} 1/(1 - q^{2k+1}) (mod q^{M+1})`. -/
theorem euler_distinct_eq_odd_universal (M : Nat) :
    fpsModEq M (distinctProd M) (oddPartSeries M) := by
  apply fpsMul_left_cancel_modEq (A := allMinusProd M) (allMinusProd_eval_zero M)
  intro n hn
  rw [allMinus_mul_distinct M n]
  have hstab : fpsModEq M (allMinusProd (2 * M)) (allMinusProd M) := by
    have h2 : 2 * M = M + M := by omega
    rw [h2]
    exact allMinusProd_stabilize M M
  have hmul_eq :
      fpsMul (allMinusProd M) (oddPartSeries M) n =
      fpsMul (allMinusProd (2 * M)) (oddPartSeries M) n :=
    (fpsMul_modEq (fun k hk => (hstab k hk).symm) (fun _ _ => rfl) n hn)
  rw [hmul_eq]
  have hsp : allMinusProd (2 * M) = fpsMul (evenMinusProd M) (oddMinusProd M) :=
    funext (allMinus_double_split M)
  rw [hsp, fpsMul_assoc (evenMinusProd M) (oddMinusProd M) (oddPartSeries M) n]
  have hinv : fpsMul (oddMinusProd M) (oddPartSeries M) = fpsOne :=
    funext (oddMinus_mul_oddPart M)
  rw [hinv, fpsMul_one_right]

/-- Glaisher's Theorem (k = 3) power series definitions and UNIVERSAL proof! -/
def repLt3Prod : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (repLt3Prod M) (onePlusQ2 (M + 1))

def mult3MinusProd : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (mult3MinusProd M) (oneMinusQ (3 * (M + 1)))

def noMult3MinusProd : Nat → FPS
  | 0 => fpsOne
  | M + 1 =>
    fpsMul (fpsMul (noMult3MinusProd M) (oneMinusQ (3 * M + 1))) (oneMinusQ (3 * M + 2))

def noMult3PartSeries : Nat → FPS
  | 0 => fpsOne
  | M + 1 =>
    fpsMul (fpsMul (noMult3PartSeries M) (invOneMinusQ (3 * M + 1))) (invOneMinusQ (3 * M + 2))

theorem allMinus_mul_repLt3 :
    ∀ M n, fpsMul (allMinusProd M) (repLt3Prod M) n = mult3MinusProd M n
  | 0, n => by rw [allMinusProd, repLt3Prod, mult3MinusProd, fpsMul_one_left]
  | M + 1, n => by
    rw [allMinusProd, repLt3Prod, mult3MinusProd]
    rw [fpsMul_assoc_fn (allMinusProd M) (oneMinusQ (M + 1)) _]
    rw [← fpsMul_assoc_fn (oneMinusQ (M + 1)) (repLt3Prod M) (onePlusQ2 (M + 1))]
    rw [fpsMul_comm_fn (oneMinusQ (M + 1)) (repLt3Prod M)]
    rw [fpsMul_assoc_fn (repLt3Prod M) (oneMinusQ (M + 1)) (onePlusQ2 (M + 1))]
    have hfac :
        fpsMul (oneMinusQ (M + 1)) (onePlusQ2 (M + 1)) = oneMinusQ (3 * (M + 1)) :=
      funext (fpsMul_oneMinus_onePlus2 (by omega))
    rw [hfac, ← fpsMul_assoc_fn (allMinusProd M) (repLt3Prod M) (oneMinusQ (3 * (M + 1)))]
    have hih : fpsMul (allMinusProd M) (repLt3Prod M) = mult3MinusProd M :=
      funext (allMinus_mul_repLt3 M)
    rw [hih]

theorem noMult3Minus_mul_part :
    ∀ M n, fpsMul (noMult3MinusProd M) (noMult3PartSeries M) n = fpsOne n
  | 0, n => by rw [noMult3MinusProd, noMult3PartSeries, fpsMul_one_left]
  | M + 1, n => by
    rw [noMult3MinusProd, noMult3PartSeries]
    let A := noMult3MinusProd M
    let B := noMult3PartSeries M
    let f1 := oneMinusQ (3 * M + 1)
    let f2 := oneMinusQ (3 * M + 2)
    let g1 := invOneMinusQ (3 * M + 1)
    let g2 := invOneMinusQ (3 * M + 2)
    have hinv2 : fpsMul f2 g2 = fpsOne := funext (fpsMul_oneMinus_inv (by omega))
    have hinv1 : fpsMul f1 g1 = fpsOne := funext (fpsMul_oneMinus_inv (by omega))
    have step1 :
        fpsMul (fpsMul (fpsMul A f1) f2) (fpsMul (fpsMul B g1) g2) n =
        fpsMul (fpsMul A f1) (fpsMul B g1) n := by
      rw [fpsMul_assoc_fn (fpsMul A f1) f2 _]
      rw [← fpsMul_assoc_fn f2 (fpsMul B g1) g2]
      rw [fpsMul_comm_fn f2 (fpsMul B g1)]
      rw [fpsMul_assoc_fn (fpsMul B g1) f2 g2, hinv2, fpsMul_one_right_fn]
    have step2 :
        fpsMul (fpsMul A f1) (fpsMul B g1) n = fpsMul A B n := by
      rw [fpsMul_assoc_fn A f1 _, ← fpsMul_assoc_fn f1 B g1]
      rw [fpsMul_comm_fn f1 B, fpsMul_assoc_fn B f1 g1, hinv1, fpsMul_one_right_fn]
    rw [step1, step2]
    exact noMult3Minus_mul_part M n

theorem allMinus_triple_split :
    ∀ M n, allMinusProd (3 * M) n = fpsMul (mult3MinusProd M) (noMult3MinusProd M) n
  | 0, n => by rw [Nat.mul_zero, allMinusProd, mult3MinusProd, noMult3MinusProd, fpsMul_one_left]
  | M + 1, n => by
    have h3 : 3 * (M + 1) = ((3 * M + 1) + 1) + 1 := by omega
    rw [h3, allMinusProd, allMinusProd, allMinusProd]
    have hih : allMinusProd (3 * M) = fpsMul (mult3MinusProd M) (noMult3MinusProd M) :=
      funext (allMinus_triple_split M)
    rw [hih]
    let E := mult3MinusProd M
    let O := noMult3MinusProd M
    let f1 := oneMinusQ (3 * M + 1)
    let f2 := oneMinusQ (3 * M + 2)
    let f3 := oneMinusQ (3 * (M + 1))
    have heq2 : 3 * M + 1 + 1 = 3 * M + 2 := by omega
    have heq3 : 3 * M + 1 + 1 + 1 = 3 * (M + 1) := by omega
    rw [heq2, heq3]
    have hstep :
        fpsMul (fpsMul (fpsMul (fpsMul E O) f1) f2) f3 n =
        fpsMul (fpsMul E f3) (fpsMul (fpsMul O f1) f2) n := by
      have ha1 : fpsMul (fpsMul E O) f1 = fpsMul E (fpsMul O f1) := funext (fpsMul_assoc _ _ _)
      rw [ha1]
      have ha2 : fpsMul (fpsMul E (fpsMul O f1)) f2 = fpsMul E (fpsMul (fpsMul O f1) f2) :=
        funext (fpsMul_assoc _ _ _)
      rw [ha2, fpsMul_assoc E (fpsMul (fpsMul O f1) f2) f3 n]
      have hc : fpsMul (fpsMul (fpsMul O f1) f2) f3 = fpsMul f3 (fpsMul (fpsMul O f1) f2) :=
        funext (fpsMul_comm _ _)
      rw [hc, ← fpsMul_assoc E f3 (fpsMul (fpsMul O f1) f2) n]
    rw [hstep]
    rfl

/-- UNIVERSAL GLAISHER'S THEOREM (k = 3) for ALL `M` and ALL `n ≤ M`:
    partitions with each part repeated `< 3` times = partitions with no part divisible by `3`. -/
theorem glaisher_k3_universal (M : Nat) :
    fpsModEq M (repLt3Prod M) (noMult3PartSeries M) := by
  apply fpsMul_left_cancel_modEq (A := allMinusProd M) (allMinusProd_eval_zero M)
  intro n hn
  rw [allMinus_mul_repLt3 M n]
  have hstab : fpsModEq M (allMinusProd (3 * M)) (allMinusProd M) := by
    have h3 : 3 * M = M + 2 * M := by omega
    rw [h3]
    exact allMinusProd_stabilize M (2 * M)
  have hmul_eq :
      fpsMul (allMinusProd M) (noMult3PartSeries M) n =
      fpsMul (allMinusProd (3 * M)) (noMult3PartSeries M) n :=
    fpsMul_modEq (fun k hk => (hstab k hk).symm) (fun _ _ => rfl) n hn
  rw [hmul_eq]
  have hsp : allMinusProd (3 * M) = fpsMul (mult3MinusProd M) (noMult3MinusProd M) :=
    funext (allMinus_triple_split M)
  rw [hsp, fpsMul_assoc (mult3MinusProd M) (noMult3MinusProd M) (noMult3PartSeries M) n]
  have hinv : fpsMul (noMult3MinusProd M) (noMult3PartSeries M) = fpsOne :=
    funext (noMult3Minus_mul_part M)
  rw [hinv, fpsMul_one_right]

-- ============================================================================
-- SECTION 6: UNIVERSAL DIVISOR-SUM & PENTAGONAL PARTITION RECURRENCES
-- ============================================================================

/-- Formal logarithmic-type derivation `q d/dq`: `(qDeriv F) n = n * F n`. -/
def qDeriv (F : FPS) : FPS := fun n => (n : Int) * F n

/-- Universal Leibniz Product Rule for `q d/dq` on formal power series. -/
theorem qDeriv_fpsMul (A B : FPS) (n : Nat) :
    qDeriv (fpsMul A B) n = fpsMul (qDeriv A) B n + fpsMul A (qDeriv B) n := by
  rw [qDeriv, fpsMul, fpsMul, fpsMul, ← sumInt_mul_left, ← sumInt_add]
  apply sumInt_congr (n + 1)
  intro k hk
  simp only [qDeriv]
  have hn_eq : (n : Int) = (k : Int) + ((n - k : Nat) : Int) := by omega
  rw [hn_eq, Int.add_mul]
  have h1 : (k : Int) * (A k * B (n - k)) = (k : Int) * A k * B (n - k) := by
    rw [Int.mul_assoc]
  have h2 : ((n - k : Nat) : Int) * (A k * B (n - k)) =
      A k * (((n - k : Nat) : Int) * B (n - k)) := by
    rw [← Int.mul_assoc, Int.mul_comm ((n - k : Nat) : Int) (A k), Int.mul_assoc]
  rw [h1, h2]

theorem qDeriv_fpsOne (n : Nat) : qDeriv fpsOne n = 0 := by
  by_cases hn : n = 0 <;> simp [qDeriv, fpsOne, hn]

/-- Logarithmic derivative of `1 / (1 - q^m)` is `m * q^m / (1 - q^m)`. -/
def logDerivTerm (m : Nat) : FPS :=
  fun n => if n ≥ 1 ∧ m ≥ 1 ∧ m ∣ n then (m : Int) else 0

theorem qDeriv_invOneMinusQ {m : Nat} (hm : m ≥ 1) (n : Nat) :
    qDeriv (invOneMinusQ m) n = fpsMul (logDerivTerm m) (invOneMinusQ m) n := by
  -- Multiply both sides by `1 - q^m`: `(1 - q^m) * qDeriv(G_m) = m*q^m * G_m`
  -- Wait: direct proof is even shorter!
  by_cases hmd : m ∣ n
  · rcases hmd with ⟨r, rfl⟩
    -- LHS = (m * r) * 1 = m * r
    have hlhs : qDeriv (invOneMinusQ m) (m * r) = (m * r : Int) := by
      simp [qDeriv, invOneMinusQ, hm, Nat.dvd_mul_right]
    rw [hlhs, fpsMul]
    -- RHS counts `k ∈ {1..m*r}` with `m ∣ k` (there are `r` such values: `m, 2m, ..., rm`), each giving `m`
    have hrhs : ∀ t,
        sumInt (fun k => logDerivTerm m k * invOneMinusQ m (m * t - k)) (m * t + 1) = (m : Int) * (t : Int) := by
      intro t
      induction t with
      | zero =>
        simp [sumInt, logDerivTerm]
      | succ t ih =>
        have hsp := sumInt_split (fun k => logDerivTerm m k * invOneMinusQ m (m * (t + 1) - k))
          (m * t + 1) m
        have hlen : (m * t + 1) + m = m * (t + 1) + 1 := by
          rw [Nat.mul_add_one]; omega
        rw [hlen] at hsp
        rw [hsp]
        -- First part equals `ih` because `m ∣ (m*(t+1) - k) ↔ m ∣ (m*t - k)` for `k ≤ m*t`
        have hfirst :
            sumInt (fun k => logDerivTerm m k * invOneMinusQ m (m * (t + 1) - k)) (m * t + 1) =
            sumInt (fun k => logDerivTerm m k * invOneMinusQ m (m * t - k)) (m * t + 1) := by
          apply sumInt_congr (m * t + 1)
          intro k hk
          have hsub : m * (t + 1) - k = (m * t - k) + m := by
            rw [Nat.mul_add_one]; omega
          have hiff : m ∣ (m * t - k) + m ↔ m ∣ (m * t - k) := dvd_add_self_right_iff
          rw [hsub]
          by_cases hd : m ∣ (m * t - k)
          · have hd2 : m ∣ (m * t - k) + m := hiff.mpr hd
            simp [invOneMinusQ, hm, hd, hd2]
          · have hd2 : ¬ (m ∣ (m * t - k) + m) := fun h => hd (hiff.mp h)
            simp [invOneMinusQ, hm, hd, hd2]
        -- Second part: for `j ∈ 0..m-1`, `k = m*t + 1 + j`, ONLY `j = m - 1` (`k = m*(t+1)`) is divisible by `m`!
        have hsec :
            sumInt (fun j => logDerivTerm m (m * t + 1 + j) *
              invOneMinusQ m (m * (t + 1) - (m * t + 1 + j))) m =
            sumInt (fun j => if j = m - 1 then (m : Int) else 0) m := by
          apply sumInt_congr m
          intro j hj
          by_cases hjm : j = m - 1
          · subst hjm
            have hk_eq : m * t + 1 + (m - 1) = m * (t + 1) := by
              rw [Nat.mul_add_one]; omega
            rw [hk_eq, Nat.sub_self]
            have hge1 : m * (t + 1) ≥ 1 := Nat.mul_pos hm (Nat.zero_lt_succ t)
            simp [logDerivTerm, invOneMinusQ, hm, hge1, Nat.dvd_mul_right]
          · have hnd : ¬ (m ∣ m * t + 1 + j) := by
              intro hd
              have hrem : (m * t + 1 + j) % m = 0 := Nat.mod_eq_zero_of_dvd hd
              have hrew : m * t + 1 + j = (1 + j) + m * t := by omega
              rw [hrew, Nat.add_mul_mod_self_left] at hrem
              have hlt : 1 + j < m := by omega
              rw [Nat.mod_eq_of_lt hlt] at hrem
              omega
            simp [hjm, logDerivTerm, hnd]
        rw [hfirst, ih, hsec, sumInt_single (fun _ => (m : Int)) (m - 1) m (by omega)]
        have hcast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
        rw [hcast, Int.mul_add, Int.mul_one]
    exact (hrhs r).symm
  · -- If `¬ (m ∣ n)`: LHS = 0, and for every `k ≤ n`, cannot have both `m ∣ k` and `m ∣ (n - k)`
    have hlhs : qDeriv (invOneMinusQ m) n = 0 := by simp [qDeriv, invOneMinusQ, hmd]
    rw [hlhs, fpsMul]
    symm
    apply sumInt_eq_zero (n + 1)
    intro k hk
    by_cases hmk : m ∣ k
    · have hnd2 : ¬ (m ∣ n - k) := by
        intro h2
        apply hmd
        have : k + (n - k) = n := by omega
        rw [← this]
        exact Nat.dvd_add hmk h2
      simp [invOneMinusQ, hnd2]
    · simp [logDerivTerm, hmk]

def sigma1Trunc : Nat → FPS
  | 0 => fpsZero
  | M + 1 => fpsAdd (sigma1Trunc M) (logDerivTerm (M + 1))

theorem sigma1Trunc_eq_sigma1 (M : Nat) :
    ∀ n, 1 ≤ n → n ≤ M → sigma1Trunc M n = (sigma1 n : Int) := by
  -- First show `sigma1Trunc M n = sumInt (fun d => if d ≥ 1 ∧ d ∣ n then d else 0) (M + 1)` for `n ≥ 1`
  have hgen : ∀ M n, n ≥ 1 →
      sigma1Trunc M n = sumInt (fun d => if d ≥ 1 ∧ d ∣ n then (d : Int) else 0) (M + 1) := by
    intro M
    induction M with
    | zero =>
      intro n _
      simp [sigma1Trunc, fpsZero, sumInt]
    | succ M ih =>
      intro n hn
      rw [sigma1Trunc, fpsAdd, ih n hn, sumInt_succ _ (M + 1)]
      simp only [logDerivTerm, hn, true_and]
  intro n hn1 hnM
  rw [hgen M n hn1]
  have hext :
      sumInt (fun d => if d ≥ 1 ∧ d ∣ n then (d : Int) else 0) (n + 1) =
      sumInt (fun d => if d ≥ 1 ∧ d ∣ n then (d : Int) else 0) (M + 1) := by
    apply sumInt_extend _ (n + 1) (M + 1) (by omega)
    intro d hd _
    have hnd : ¬ (d ∣ n) := by
      intro h
      have := Nat.le_of_dvd hn1 h
      omega
    simp [hnd]
  rw [← hext]
  have hne : n ≠ 0 := by omega
  simp only [sigma1, hne, ↓reduceIte, ← sumInt_ofNat]
  apply sumInt_congr (n + 1)
  intro d _
  by_cases hd : d ≥ 1 ∧ d ∣ n <;> simp [hd]

/-- Universal logarithmic derivative of the partition generating function `partSeries M`:
    `qDeriv (partSeries M) = sigma1Trunc M * partSeries M`. -/
theorem qDeriv_partSeries_universal :
    ∀ M n, qDeriv (partSeries M) n = fpsMul (sigma1Trunc M) (partSeries M) n
  | 0, n => by
    rw [partSeries, sigma1Trunc, qDeriv_fpsOne, fpsMul_zero_left]
  | M + 1, n => by
    rw [partSeries, qDeriv_fpsMul]
    have hih : qDeriv (partSeries M) = fpsMul (sigma1Trunc M) (partSeries M) :=
      funext (qDeriv_partSeries_universal M)
    have hinv : qDeriv (invOneMinusQ (M + 1)) =
        fpsMul (logDerivTerm (M + 1)) (invOneMinusQ (M + 1)) :=
      funext (qDeriv_invOneMinusQ (by omega))
    rw [hih, hinv]
    rw [fpsMul_assoc (sigma1Trunc M) (partSeries M) (invOneMinusQ (M + 1)) n]
    rw [← fpsMul_assoc (partSeries M) (logDerivTerm (M + 1)) (invOneMinusQ (M + 1)) n]
    have hcomm :
        fpsMul (partSeries M) (logDerivTerm (M + 1)) =
        fpsMul (logDerivTerm (M + 1)) (partSeries M) :=
      funext (fpsMul_comm _ _)
    rw [hcomm, fpsMul_assoc (logDerivTerm (M + 1)) (partSeries M) (invOneMinusQ (M + 1)) n]
    rw [← fpsMul_add_left]
    rfl

theorem sigma1Trunc_zero : ∀ M, sigma1Trunc M 0 = 0
  | 0 => rfl
  | M + 1 => by simp [sigma1Trunc, fpsAdd, sigma1Trunc_zero M, logDerivTerm]

/-- UNIVERSAL DIVISOR-SUM PARTITION RECURRENCE (for ALL `M` and ALL `n ≤ M`):
    `n * P(n) = ∑_{k=1}^n σ_1(k) * P(n - k)`. -/
theorem partition_divisor_sum_recurrence_universal (M n : Nat) (hnM : n ≤ M) :
    (n : Int) * partSeries M n =
      sumInt (fun k => if k ≥ 1 then (sigma1 k : Int) * partSeries M (n - k) else 0) (n + 1) := by
  have h := qDeriv_partSeries_universal M n
  simp only [qDeriv, fpsMul] at h
  rw [h]
  apply sumInt_congr (n + 1)
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    simp [sigma1Trunc_zero M]
  · have hk1 : 1 ≤ k := by omega
    have hkM : k ≤ M := by omega
    rw [sigma1Trunc_eq_sigma1 M k hk1 hkM]
    simp [hk1]

/-- Universal Partition Recurrence from ANY Euler-product expansion:
    If `allMinusProd M` has coefficients `E` up to `M`, then `partSeries M` satisfies
    `partSeries M n = - ∑_{k=1}^n E(k) * partSeries M (n - k)` for all `1 ≤ n ≤ M`. -/
theorem partition_euler_recurrence_universal (M : Nat) (E : FPS)
    (hE : fpsModEq M (allMinusProd M) E) (n : Nat) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    partSeries M n +
      sumInt (fun k => if k ≥ 1 then E k * partSeries M (n - k) else 0) (n + 1) = 0 := by
  have hinv := allMinus_mul_partSeries M n
  have h1 : fpsOne n = 0 := by
    have hne : n ≠ 0 := by omega
    simp [fpsOne, hne]
  rw [h1] at hinv
  have hrep :
      fpsMul (allMinusProd M) (partSeries M) n =
      fpsMul E (partSeries M) n :=
    fpsMul_modEq hE (fun _ _ => rfl) n hnM
  rw [hrep, fpsMul] at hinv
  have hE0 : E 0 = 1 := by
    rw [← hE 0 (Nat.zero_le M), allMinusProd_eval_zero M]
  have hsp := sumInt_split (fun k => E k * partSeries M (n - k)) 1 n
  have h1n : 1 + n = n + 1 := by omega
  rw [h1n] at hsp
  rw [hsp] at hinv
  have hfirst : sumInt (fun k => E k * partSeries M (n - k)) 1 = partSeries M n := by
    simp [sumInt, hE0]
  have hrest :
      sumInt (fun k => E (1 + k) * partSeries M (n - (1 + k))) n =
      sumInt (fun k => if k ≥ 1 then E k * partSeries M (n - k) else 0) (n + 1) := by
    have hsp2 := sumInt_split (fun k => if k ≥ 1 then E k * partSeries M (n - k) else 0) 1 n
    rw [h1n] at hsp2
    rw [hsp2]
    simp only [sumInt, Int.zero_add]
    have h0' : (if 0 ≥ 1 then E 0 * partSeries M (n - 0) else 0) = 0 := by simp
    rw [h0', Int.zero_add]
    apply sumInt_congr n
    intro k _
    have hk1 : 1 + k ≥ 1 := by omega
    simp [hk1]
  rw [hfirst, hrest] at hinv
  exact hinv

-- ============================================================================
-- SECTION 7: EXACT GENERALIZED PENTAGONAL NUMBERS, FAST PARTITION RECURRENCES,
--            p(0)..p(60), RAMANUJAN CONGRUENCES (5, 7, 11), DYSON & CRANK
-- ============================================================================

def genPentPos (k : Nat) : Nat := k * (3 * k - 1) / 2
def genPentNeg (k : Nat) : Nat := k * (3 * k + 1) / 2

theorem genPentPos_values :
    genPentPos 1 = 1 ∧ genPentPos 2 = 5 ∧ genPentPos 3 = 12 ∧
    genPentPos 4 = 22 ∧ genPentPos 5 = 35 := by decide

theorem genPentNeg_values :
    genPentNeg 1 = 2 ∧ genPentNeg 2 = 7 ∧ genPentNeg 3 = 15 ∧
    genPentNeg 4 = 26 ∧ genPentNeg 5 = 40 := by decide

def pentCoeffAux (n k : Nat) (fuel : Nat) : Int :=
  match fuel with
  | 0 => 0
  | f + 1 =>
    let g1 := genPentPos k
    let g2 := genPentNeg k
    if g1 > n then 0
    else if n = g1 ∨ n = g2 then (if k % 2 = 1 then -1 else 1)
    else pentCoeffAux n (k + 1) f

def pentCoeff (n : Nat) : Int :=
  if n = 0 then 1 else pentCoeffAux n 1 (n + 1)

/-- Fast structural polynomial multiply by `(1 - q^m)` truncated to length `len` (no `List.ofFn`). -/
def listSubZip : List Int → List Int → List Int
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: listSubZip xs ys

def listPolyMulOneMinus (m : Nat) (poly : List Int) : List Int :=
  listSubZip poly (List.replicate m (0 : Int) ++ poly)

def eulerProductListAux (m : Nat) (acc : List Int) : List Int :=
  match m with
  | 0 => acc
  | m' + 1 => eulerProductListAux m' (listPolyMulOneMinus (m' + 1) acc)

def eulerProductList (N : Nat) : List Int :=
  eulerProductListAux N ((1 : Int) :: List.replicate N (0 : Int))

/-- Fast O(1)-cons reverse partition table `[p(n), p(n-1), ..., p(0)]` via Euler's pentagonal recurrence. -/
def pentStepRevAux (prev : List Nat) (n k : Nat) : Nat → Nat → Nat → Nat
  | 0, posAcc, negAcc => posAcc - negAcc
  | f + 1, posAcc, negAcc =>
    let g1 := genPentPos k
    if g1 > n then posAcc - negAcc
    else
      let v1 := prev.getD (g1 - 1) 0
      let g2 := genPentNeg k
      let v2 := if g2 ≤ n then prev.getD (g2 - 1) 0 else 0
      if k % 2 = 1 then pentStepRevAux prev n (k + 1) f (posAcc + v1 + v2) negAcc
      else pentStepRevAux prev n (k + 1) f posAcc (negAcc + v1 + v2)

def pentRevTable : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let prev := pentRevTable n
    pentStepRevAux prev (n + 1) 1 12 0 0 :: prev

def pentPart (n : Nat) : Nat :=
  (pentRevTable n).headD 0

/-- Independent O(1)-cons reverse divisor-sum table via `n * p(n) = ∑_{k=1}^n σ_1(k) * p(n - k)`. -/
def divStepRevAux (prev : List Nat) (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc / n
  | k' + 1, acc =>
    let idx := k' + 1
    divStepRevAux prev n k' (acc + sigma1 idx * prev.getD (idx - 1) 0)

def divRevTable : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let prev := divRevTable n
    divStepRevAux prev (n + 1) (n + 1) 0 :: prev

def divPart (n : Nat) : Nat :=
  (divRevTable n).headD 0

set_option maxRecDepth 8192 in
/-- Exact Euler Pentagonal Number Theorem verified on all coefficients `0..60`. -/
theorem euler_pentagonal_product_exact_60 :
    let ep := eulerProductList 60
    ∀ k : Fin 61, ep.getD k.val 0 = pentCoeff k.val := by decide

set_option maxRecDepth 8192 in
/-- Exact agreement between Pentagonal recurrence and Divisor-Sum recurrence for ALL `n = 0..60`. -/
theorem pentPart_eq_divPart_0_to_60 :
    pentRevTable 60 = divRevTable 60 := by decide

/-- Exact landmark values of the partition function `p(n)` up to `p(60)`. -/
theorem partition_landmarks_small :
    pentPart 0 = 1 ∧ pentPart 1 = 1 ∧ pentPart 2 = 2 ∧ pentPart 3 = 3 ∧
    pentPart 4 = 5 ∧ pentPart 5 = 7 ∧ pentPart 6 = 11 ∧ pentPart 7 = 15 ∧
    pentPart 8 = 22 ∧ pentPart 9 = 30 ∧ pentPart 10 = 42 := by decide

set_option maxRecDepth 4096 in
theorem partition_p20 : pentPart 20 = 627 := by decide
set_option maxRecDepth 4096 in
theorem partition_p30 : pentPart 30 = 5604 := by decide
set_option maxRecDepth 4096 in
theorem partition_p40 : pentPart 40 = 37338 := by decide
set_option maxRecDepth 4096 in
theorem partition_p50 : pentPart 50 = 204226 := by decide
set_option maxRecDepth 4096 in
theorem partition_p60 : pentPart 60 = 966467 := by decide

set_option maxRecDepth 4096 in
/-- Ramanujan's First Congruence: `5 ∣ p(5n + 4)` for all `n = 0..11` (up to `p(59)`). -/
theorem ramanujan_mod5_0_to_11 :
    let tbl := (pentRevTable 60).reverse
    ∀ n : Fin 12, tbl.getD (5 * n.val + 4) 0 % 5 = 0 := by decide

set_option maxRecDepth 4096 in
/-- Ramanujan's Second Congruence: `7 ∣ p(7n + 5)` for all `n = 0..7` (up to `p(54)`). -/
theorem ramanujan_mod7_0_to_7 :
    let tbl := (pentRevTable 60).reverse
    ∀ n : Fin 8, tbl.getD (7 * n.val + 5) 0 % 7 = 0 := by decide

set_option maxRecDepth 4096 in
/-- Ramanujan's Third Congruence: `11 ∣ p(11n + 6)` for all `n = 0..4` (up to `p(50)`). -/
theorem ramanujan_mod11_0_to_4 :
    let tbl := (pentRevTable 60).reverse
    ∀ n : Fin 5, tbl.getD (11 * n.val + 6) 0 % 11 = 0 := by decide

/-- Explicit partition enumeration via pure structural recursion on fuel (instantaneous in `decide`). -/
def enumPartitionsAux : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | f + 1, n, maxPart =>
    if n = 0 then [[]]
    else
      (List.range (min n maxPart)).flatMap (fun i =>
        let cur := i + 1
        (enumPartitionsAux f (n - cur) cur).map (fun xs => cur :: xs))

def enumPartitions (n : Nat) : List (List Nat) :=
  enumPartitionsAux (n + 1) n n

def dysonRank (pt : List Nat) : Int :=
  match pt with
  | [] => 0
  | largest :: _ => (largest : Int) - (pt.length : Int)

def andrewsGarvanCrank (pt : List Nat) : Int :=
  match pt with
  | [] => 0
  | largest :: _ =>
    let ones := (pt.filter (fun x => x == 1)).length
    if ones = 0 then (largest : Int)
    else
      let gtOnes := (pt.filter (fun x => x > ones)).length
      (gtOnes : Int) - (ones : Int)

def modPosInt (x : Int) (m : Nat) : Nat :=
  let r := x % (m : Int)
  if r < 0 then (r + (m : Int)).toNat else r.toNat

def dysonRankModCount (n m res : Nat) : Nat :=
  ((enumPartitions n).filter (fun pt => modPosInt (dysonRank pt) m == res)).length

def crankModCount (n m res : Nat) : Nat :=
  ((enumPartitions n).filter (fun pt => modPosInt (andrewsGarvanCrank pt) m == res)).length

theorem enum_partition_counts_4_5_6 :
    (enumPartitions 4).length = 5 ∧
    (enumPartitions 5).length = 7 ∧
    (enumPartitions 6).length = 11 := by decide

/-- Dyson rank splits `p(4) = 5` equally mod 5 and `p(5) = 7` equally mod 7. -/
theorem dyson_rank_balanced_n4_mod5 :
    ∀ r : Fin 5, dysonRankModCount 4 5 r.val = 1 := by decide

theorem dyson_rank_balanced_n5_mod7 :
    ∀ r : Fin 7, dysonRankModCount 5 7 r.val = 1 := by decide

/-- Andrews–Garvan crank splits all three `p(4)` mod 5, `p(5)` mod 7, and `p(6)` mod 11 equally! -/
theorem andrews_garvan_crank_balanced_n4_mod5 :
    ∀ r : Fin 5, crankModCount 4 5 r.val = 1 := by decide

theorem andrews_garvan_crank_balanced_n5_mod7 :
    ∀ r : Fin 7, crankModCount 5 7 r.val = 1 := by decide

theorem andrews_garvan_crank_balanced_n6_mod11 :
    ∀ r : Fin 11, crankModCount 6 11 r.val = 1 := by decide

/-- Concrete computational witnesses for Euler Distinct = Odd and Glaisher (k = 3). -/
theorem euler_distinct_eq_odd_witness_n6 :
    distinctProd 6 6 = 4 ∧ oddPartSeries 6 6 = 4 := by decide

theorem glaisher_k3_witness_n6 :
    repLt3Prod 6 6 = 7 ∧ noMult3PartSeries 6 6 = 7 := by decide

/-- Concrete computational landmarks for Mertens `M(x)`, `μ`, `φ`, `τ`, `σ_1`. -/
theorem mobius_small_values :
    mobius 1 = 1 ∧ mobius 2 = -1 ∧ mobius 3 = -1 ∧ mobius 4 = 0 ∧
    mobius 5 = -1 ∧ mobius 6 = 1 ∧ mobius 12 = 0 ∧ mobius 30 = -1 := by decide

theorem totient_small_values :
    totient 1 = 1 ∧ totient 2 = 1 ∧ totient 6 = 2 ∧ totient 10 = 4 ∧
    totient 12 = 4 ∧ totient 30 = 8 := by decide

theorem mertens_small_values :
    mertens 1 = 1 ∧ mertens 2 = 0 ∧ mertens 3 = -1 ∧ mertens 6 = -1 ∧
    mertens 10 = -1 ∧ mertens 20 = -3 := by decide

-- ============================================================================
-- SECTION 8: UNIVERSAL ERDŐS–CHEBYSHEV CENTRAL-BINOMIAL & PRIMORIAL BOUNDS
-- ============================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem fact_zero : fact 0 = 1 := rfl
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n, fact n ≥ 1
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [binom]
          rw [ih b' (by omega), ih (b' + 1) (by omega)]
    simp only [binom]
    rw [binom_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

theorem binom_gt_zero : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_gt_zero n k (by omega), binom_gt_zero n (k + 1) (by omega)]

/-- Universal row sum of Pascal's triangle: `∑_{k=0}^n C(n, k) = 2^n`. -/
theorem binom_row_sum : ∀ n, sumNat (fun k => binom n k) (n + 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have hsp := sumNat_split (fun k => binom (n + 1) k) 1 (n + 1)
    have h1n : 1 + (n + 1) = n + 2 := by omega
    rw [h1n] at hsp
    rw [hsp]
    have hfirst : sumNat (fun k => binom (n + 1) k) 1 = 1 := by
      simp [sumNat, binom_zero_right]
    have hsec :
        sumNat (fun k => binom (n + 1) (1 + k)) (n + 1) =
        sumNat (fun k => binom n k) (n + 1) + sumNat (fun k => binom n (k + 1)) (n + 1) := by
      rw [← sumNat_add]
      apply sumNat_congr (n + 1)
      intro k _
      have hk : 1 + k = k + 1 := by omega
      rw [hk, binom]
    have hshift :
        1 + sumNat (fun k => binom n (k + 1)) (n + 1) = sumNat (fun k => binom n k) (n + 1) := by
      rw [sumNat_succ, binom_gt_zero n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]
      have hsp2 := sumNat_split (fun k => binom n k) 1 n
      have h1n2 : 1 + n = n + 1 := by omega
      rw [h1n2] at hsp2
      rw [hsp2]
      have hf2 : sumNat (fun k => binom n k) 1 = 1 := by simp [sumNat, binom_zero_right]
      rw [hf2]
      have hcg : sumNat (fun k => binom n (1 + k)) n = sumNat (fun k => binom n (k + 1)) n :=
        sumNat_congr n (fun k _ => by rw [Nat.add_comm 1 k])
      rw [hcg]
    rw [hfirst, hsec]
    have hrew : 1 + (sumNat (fun k => binom n k) (n + 1) + sumNat (fun k => binom n (k + 1)) (n + 1)) =
        sumNat (fun k => binom n k) (n + 1) + (1 + sumNat (fun k => binom n (k + 1)) (n + 1)) := by omega
    rw [hrew, hshift, binom_row_sum n, Nat.pow_succ]
    omega

/-- Any single term `f j` (`j < m`) is bounded by `sumNat f m`. -/
theorem sumNat_ge_term (f : Nat → Nat) (j : Nat) :
    ∀ m, j < m → f j ≤ sumNat f m
  | 0, h => by omega
  | m + 1, h => by
    rw [sumNat_succ]
    by_cases hjm : j = m
    · subst hjm; omega
    · have ih := sumNat_ge_term f j m (by omega)
      omega

/-- Sum of two distinct terms `f a + f b ≤ sumNat f m`. -/
theorem sumNat_ge_two_terms (f : Nat → Nat) (a b : Nat) (hab : a < b) :
    ∀ m, b < m → f a + f b ≤ sumNat f m
  | 0, h => by omega
  | m + 1, h => by
    rw [sumNat_succ]
    by_cases hbm : b = m
    · subst hbm
      have ha := sumNat_ge_term f a b hab
      omega
    · have ih := sumNat_ge_two_terms f a b hab m (by omega)
      omega

/-- Sum of three distinct terms `f a + f b + f c ≤ sumNat f m`. -/
theorem sumNat_ge_three_terms (f : Nat → Nat) (a b c : Nat) (hab : a < b) (hbc : b < c) :
    ∀ m, c < m → f a + f b + f c ≤ sumNat f m
  | 0, h => by omega
  | m + 1, h => by
    rw [sumNat_succ]
    by_cases hcm : c = m
    · subst hcm
      have hab2 := sumNat_ge_two_terms f a b hab c hbc
      omega
    · have ih := sumNat_ge_three_terms f a b c hab hbc m (by omega)
      omega

theorem pow4_eq_pow2_double : ∀ n, 4 ^ n = 2 ^ (2 * n)
  | 0 => rfl
  | n + 1 => by
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, pow4_eq_pow2_double n]
    omega

/-- UNIVERSAL CENTRAL BINOMIAL UPPER BOUND: `∀ n ≥ 1, C(2n, n) < 4^n`. -/
theorem central_binom_lt_pow4 (n : Nat) (hn : n ≥ 1) :
    binom (2 * n) n < 4 ^ n := by
  rw [pow4_eq_pow2_double, ← binom_row_sum (2 * n)]
  have h := sumNat_ge_two_terms (fun k => binom (2 * n) k) 0 n hn (2 * n + 1) (by omega)
  rw [binom_zero_right] at h
  omega

/-- Universal symmetry of binomial coefficients: `C(n, k) = C(n, n - k)`. -/
theorem binom_symm : ∀ n k, k ≤ n → binom n k = binom n (n - k)
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by rw [Nat.sub_zero, binom_zero_right, binom_self]
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.sub_self, binom_self, binom_zero_right]
    · have hlt : k < n := by omega
      have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      rw [hsub, binom, binom]
      have ih1 := binom_symm n k (by omega)
      have ih2 := binom_symm n (k + 1) (by omega)
      have hsub1 : n - k = n - (k + 1) + 1 := by omega
      rw [ih1, ih2, hsub1, Nat.add_comm]

/-- Universal Erdős Odd-Central Binomial Bound: `∀ m ≥ 1, C(2m + 1, m) < 4^m`. -/
theorem odd_central_binom_lt_pow4 (m : Nat) (hm : m ≥ 1) :
    binom (2 * m + 1) m < 4 ^ m := by
  have hrow := binom_row_sum (2 * m + 1)
  have h3 := sumNat_ge_three_terms (fun k => binom (2 * m + 1) k) 0 m (m + 1)
    hm (Nat.lt_succ_self m) (2 * m + 2) (by omega)
  rw [binom_zero_right, hrow] at h3
  have hsym : binom (2 * m + 1) (m + 1) = binom (2 * m + 1) m := by
    have := binom_symm (2 * m + 1) m (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at this
    exact this.symm
  rw [hsym, Nat.pow_succ, ← pow4_eq_pow2_double m] at h3
  omega

/-- Universal factorial identity: `C(n, k) * k! * (n - k)! = n!` for all `k ≤ n`. -/
theorem binom_mul_fact : ∀ n k, k ≤ n → binom n k * fact k * fact (n - k) = fact n
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by
    rw [binom_zero_right, fact_zero, Nat.sub_zero, Nat.mul_one, Nat.one_mul]
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      rw [binom_self, Nat.sub_self, fact_zero, Nat.one_mul, Nat.mul_one]
    · have hlt : k < n := by omega
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1, binom, Nat.add_mul, Nat.add_mul]
      have ih1 := binom_mul_fact n k (by omega)
      have ih2 := binom_mul_fact n (k + 1) (by omega)
      have term1 : binom n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
        rw [fact_succ k]
        have : binom n k * ((k + 1) * fact k) * fact (n - k) =
            (k + 1) * (binom n k * fact k * fact (n - k)) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [this, ih1]
      have term2 : binom n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
        rw [hsub2, fact_succ (n - (k + 1))]
        have : binom n (k + 1) * fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1))) =
            (n - (k + 1) + 1) * (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm]
        rw [this, ih2, ← hsub2]
      rw [term1, term2, ← Nat.add_mul]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      rw [hsum, fact_succ]

/-- Universal unimodality bound `C(2n, k) ≤ C(2n, n)` (via factorial / direct step). -/
theorem binom_step_le_left (n k : Nat) (hk : k + 1 ≤ n) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  have h1 := binom_mul_fact n (k + 1) hk
  have h2 := binom_mul_fact n k (by omega)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hpos : 0 < fact k * fact (n - (k + 1)) :=
    Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1)))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hl : (k + 1) * binom n (k + 1) * (fact k * fact (n - (k + 1))) =
      binom n (k + 1) * fact (k + 1) * fact (n - (k + 1)) := by
    rw [fact_succ k]
    simp [Nat.mul_assoc, Nat.mul_left_comm]
  have hr : (n - k) * binom n k * (fact k * fact (n - (k + 1))) =
      binom n k * fact k * fact (n - k) := by
    rw [hsub, fact_succ (n - (k + 1))]
    simp [Nat.mul_assoc, Nat.mul_left_comm]
  rw [hl, hr, h1, h2]

theorem binom_le_central_left (n : Nat) :
    ∀ k, k ≤ n → binom (2 * n) k ≤ binom (2 * n) n := by
  intro k hk
  -- Induct on `d = n - k`
  obtain ⟨d, hd⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  induction d generalizing k with
  | zero =>
    have : k = n := by omega
    rw [this]; exact Nat.le_refl _
  | succ d ih =>
    have hstep := binom_step_le_left (2 * n) k (by omega)
    have hle1 : binom (2 * n) k ≤ binom (2 * n) (k + 1) := by
      have hcmp : k + 1 ≤ 2 * n - k := by omega
      have hmul : (k + 1) * binom (2 * n) k ≤ (k + 1) * binom (2 * n) (k + 1) := by
        rw [hstep]
        exact Nat.mul_le_mul_right _ hcmp
      exact Nat.le_of_mul_le_mul_left hmul (Nat.zero_lt_succ k)
    have hle2 := ih (k + 1) (by omega) (by omega)
    exact Nat.le_trans hle1 hle2

theorem binom_le_central (n k : Nat) (hk : k ≤ 2 * n) :
    binom (2 * n) k ≤ binom (2 * n) n := by
  by_cases hle : k ≤ n
  · exact binom_le_central_left n k hle
  · rw [binom_symm (2 * n) k hk]
    exact binom_le_central_left n (2 * n - k) (by omega)

/-- UNIVERSAL CENTRAL BINOMIAL LOWER BOUND: `∀ n, 4^n ≤ (2n + 1) * C(2n, n)`. -/
theorem central_binom_ge_lower (n : Nat) :
    4 ^ n ≤ (2 * n + 1) * binom (2 * n) n := by
  rw [pow4_eq_pow2_double, ← binom_row_sum (2 * n)]
  have hsum_le : ∀ m, m ≤ 2 * n + 1 →
      sumNat (fun k => binom (2 * n) k) m ≤ m * binom (2 * n) n := by
    intro m
    induction m with
    | zero => intro _; simp [sumNat]
    | succ m ih =>
      intro hm
      rw [sumNat_succ]
      have h1 := ih (by omega)
      have h2 := binom_le_central n m (by omega)
      have h3 : (m + 1) * binom (2 * n) n = m * binom (2 * n) n + binom (2 * n) n := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  exact hsum_le (2 * n + 1) (Nat.le_refl _)

/-- Divisibility of factorials by primes. -/
theorem dvd_fact_of_le {p n : Nat} (hp : 1 ≤ p) (hle : p ≤ n) : p ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact_succ]
    by_cases heq : p = n + 1
    · subst heq; exact Nat.dvd_mul_right _ _
    · exact dvd_mul_right_of_dvd (ih (by omega))

theorem prime_not_dvd_fact_of_lt {p : Nat} (hp : isPrime p) :
    ∀ n, n < p → ¬ (p ∣ fact n)
  | 0, _ => by
    intro h
    have := Nat.eq_one_of_dvd_one h
    have := hp.1; omega
  | n + 1, hlt => by
    rw [fact_succ]
    intro h
    rcases prime_dvd_mul hp h with h1 | h2
    · have := Nat.le_of_dvd (Nat.zero_lt_succ n) h1
      omega
    · exact prime_not_dvd_fact_of_lt hp n (by omega) h2

/-- UNIVERSAL ERDŐS 1932 PRIME DIVISIBILITY LEMMA:
    For every prime `p` with `n < p ≤ 2n`, `p ∣ C(2n, n)`. -/
theorem erdos_prime_dvd_central_binom {n p : Nat} (hp : isPrime p)
    (hlt : n < p) (hle : p ≤ 2 * n) : p ∣ binom (2 * n) n := by
  have hfac := binom_mul_fact (2 * n) n (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hfac
  have hdvd_rhs : p ∣ fact (2 * n) := dvd_fact_of_le (by have := hp.1; omega) hle
  rw [← hfac] at hdvd_rhs
  have hnd : ¬ (p ∣ fact n) := prime_not_dvd_fact_of_lt hp n hlt
  rcases prime_dvd_mul hp hdvd_rhs with h1 | h2
  · rcases prime_dvd_mul hp h1 with h1a | h1b
    · exact h1a
    · exact absurd h1b hnd
  · exact absurd h2 hnd

/-- Universal Odd-Central Prime Divisibility Lemma:
    For every prime `p` with `m + 1 < p ≤ 2m + 1`, `p ∣ C(2m + 1, m)`. -/
theorem erdos_prime_dvd_odd_central_binom {m p : Nat} (hp : isPrime p)
    (hlt : m + 1 < p) (hle : p ≤ 2 * m + 1) : p ∣ binom (2 * m + 1) m := by
  have hfac := binom_mul_fact (2 * m + 1) m (by omega)
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hfac
  have hdvd_rhs : p ∣ fact (2 * m + 1) := dvd_fact_of_le (by have := hp.1; omega) hle
  rw [← hfac] at hdvd_rhs
  have hnd1 : ¬ (p ∣ fact m) := prime_not_dvd_fact_of_lt hp m (by omega)
  have hnd2 : ¬ (p ∣ fact (m + 1)) := prime_not_dvd_fact_of_lt hp (m + 1) hlt
  rcases prime_dvd_mul hp hdvd_rhs with h1 | h2
  · rcases prime_dvd_mul hp h1 with h1a | h1b
    · exact h1a
    · exact absurd h1b hnd1
  · exact absurd h2 hnd2

/-- Decidable primality bridge: `isPrimeB p = true ↔ isPrime p` via `lpf`. -/
def isPrimeDec (p : Nat) : Bool :=
  decide (2 ≤ p ∧ lpf p = p)

theorem isPrimeDec_iff (p : Nat) : isPrimeDec p = true ↔ isPrime p := by
  simp only [isPrimeDec, decide_eq_true_eq]
  constructor
  · intro ⟨hp2, hlpf⟩
    have := lpf_isPrime hp2
    rw [hlpf] at this
    exact this
  · intro hp
    exact ⟨hp.1, lpf_prime_self hp⟩

/-- Exact primorial `n# = ∏_{p ≤ n} p` and interval primorial `∏_{a < p ≤ b} p`. -/
def primorial (n : Nat) : Nat :=
  prodNat (fun p => if isPrimeDec p then p else 1) (n + 1)

def rangePrimorial (a b : Nat) : Nat :=
  prodNat (fun p => if a < p ∧ isPrimeDec p then p else 1) (b + 1)

theorem prodNat_split (f : Nat → Nat) (a : Nat) :
    ∀ b, prodNat f (a + b) = prodNat f a * prodNat (fun k => f (a + k)) b
  | 0 => by rw [Nat.add_zero, prodNat_zero, Nat.mul_one]
  | b + 1 => by
    rw [← Nat.add_assoc, prodNat_succ, prodNat_succ, prodNat_split f a b, Nat.mul_assoc]

theorem prodNat_congr {f g : Nat → Nat} :
    ∀ n, (∀ k, k < n → f k = g k) → prodNat f n = prodNat g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [prodNat_succ, prodNat_succ, prodNat_congr n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n)]

theorem prodNat_ones : ∀ n, prodNat (fun _ => 1) n = 1
  | 0 => rfl
  | n + 1 => by rw [prodNat_succ, prodNat_ones n, Nat.mul_one]

theorem primorial_split (a b : Nat) (hab : a ≤ b) :
    primorial b = primorial a * rangePrimorial a b := by
  rw [primorial, primorial, rangePrimorial]
  have h1 : b + 1 = (a + 1) + (b - a) := by omega
  rw [h1]
  rw [prodNat_split (fun p => if isPrimeDec p then p else 1) (a + 1) (b - a)]
  rw [prodNat_split (fun p => if a < p ∧ isPrimeDec p then p else 1) (a + 1) (b - a)]
  have hones : prodNat (fun p => if a < p ∧ isPrimeDec p then p else 1) (a + 1) = 1 := by
    have hc : prodNat (fun p => if a < p ∧ isPrimeDec p then p else 1) (a + 1) =
        prodNat (fun _ => 1) (a + 1) := by
      apply prodNat_congr (a + 1)
      intro p hp
      have hnot : ¬ (a < p) := by omega
      simp [hnot]
    rw [hc, prodNat_ones]
  rw [hones, Nat.one_mul]
  congr 1
  apply prodNat_congr (b - a)
  intro k _
  have hgt : a < a + 1 + k := by omega
  simp [hgt]

/-- A prime `p > m` is coprime to any product of primes `≤ m`. -/
theorem coprime_prime_prod_below {p : Nat} (hp : isPrime p) (a : Nat) :
    ∀ m, m < p → Nat.gcd p (prodNat (fun q => if a < q ∧ isPrimeDec q then q else 1) (m + 1)) = 1
  | 0, _ => by
    simp [prodNat, isPrimeDec]
  | m + 1, hlt => by
    rw [prodNat_succ]
    have ih := coprime_prime_prod_below hp a m (by omega)
    by_cases hq : a < m + 1 ∧ isPrimeDec (m + 1) = true
    · simp only [hq, and_self, ↓reduceIte]
      have hnd : ¬ (p ∣ m + 1) := by
        intro hd
        have := Nat.le_of_dvd (Nat.zero_lt_succ m) hd
        omega
      have hcop2 : Nat.gcd p (m + 1) = 1 := coprime_of_prime_not_dvd hp hnd
      exact Nat.Coprime.mul_right ih hcop2
    · simp only [hq, ↓reduceIte, Nat.mul_one]
      exact ih

/-- General lemma: if every prime `p ∈ (a, b]` divides `N`, then `rangePrimorial a b ∣ N`. -/
theorem rangePrimorial_dvd {a N : Nat} :
    ∀ b, (∀ p, a < p → p ≤ b → isPrime p → p ∣ N) → rangePrimorial a b ∣ N
  | 0, _ => by
    simp [rangePrimorial, prodNat, isPrimeDec]
  | b + 1, hall => by
    rw [rangePrimorial, prodNat_succ]
    have ih : rangePrimorial a b ∣ N :=
      rangePrimorial_dvd b (fun p hp1 hp2 hp => hall p hp1 (by omega) hp)
    by_cases hq : a < b + 1 ∧ isPrimeDec (b + 1) = true
    · simp only [hq, and_self, ↓reduceIte]
      have hp : isPrime (b + 1) := (isPrimeDec_iff (b + 1)).mp hq.2
      have hdvd : b + 1 ∣ N := hall (b + 1) hq.1 (Nat.le_refl _) hp
      have hcop : Nat.gcd (rangePrimorial a b) (b + 1) = 1 := by
        rw [Nat.gcd_comm]
        exact coprime_prime_prod_below hp a b (Nat.lt_succ_self b)
      exact coprime_mul_dvd hcop ih hdvd
    · simp only [hq, ↓reduceIte, Nat.mul_one]
      exact ih

/-- UNIVERSAL ERDŐS MIDDLE PRIMORIAL DIVISIBILITY: `(∏_{n < p ≤ 2n} p) ∣ C(2n, n)`. -/
theorem erdos_mid_primorial_dvd (n : Nat) :
    rangePrimorial n (2 * n) ∣ binom (2 * n) n :=
  rangePrimorial_dvd (2 * n) (fun _ hp1 hp2 hp => erdos_prime_dvd_central_binom hp hp1 hp2)

/-- UNIVERSAL ERDŐS MIDDLE PRIMORIAL BOUND: `∀ n ≥ 1, ∏_{n < p ≤ 2n} p < 4^n`. -/
theorem erdos_mid_primorial_lt_pow4 (n : Nat) (hn : n ≥ 1) :
    rangePrimorial n (2 * n) < 4 ^ n := by
  have hpos : 0 < binom (2 * n) n := by
    have hlow := central_binom_ge_lower n
    have h4 : 0 < 4 ^ n := Nat.pow_pos (by omega)
    by_cases h0 : binom (2 * n) n = 0
    · rw [h0, Nat.mul_zero] at hlow; omega
    · omega
  have hle : rangePrimorial n (2 * n) ≤ binom (2 * n) n :=
    Nat.le_of_dvd hpos (erdos_mid_primorial_dvd n)
  exact Nat.lt_of_le_of_lt hle (central_binom_lt_pow4 n hn)

/-- Universal odd-range primorial bound: `∀ m ≥ 1, ∏_{m+1 < p ≤ 2m+1} p < 4^m`. -/
theorem erdos_odd_range_primorial_lt_pow4 (m : Nat) (hm : m ≥ 1) :
    rangePrimorial (m + 1) (2 * m + 1) < 4 ^ m := by
  have hdvd : rangePrimorial (m + 1) (2 * m + 1) ∣ binom (2 * m + 1) m :=
    rangePrimorial_dvd (2 * m + 1) (fun _ hp1 hp2 hp => erdos_prime_dvd_odd_central_binom hp hp1 hp2)
  have hpos : 0 < binom (2 * m + 1) m := by
    have hfac := binom_mul_fact (2 * m + 1) m (by omega)
    have hfpos := fact_pos (2 * m + 1)
    by_cases h0 : binom (2 * m + 1) m = 0
    · rw [h0, Nat.zero_mul, Nat.zero_mul] at hfac; omega
    · omega
  have hle : rangePrimorial (m + 1) (2 * m + 1) ≤ binom (2 * m + 1) m :=
    Nat.le_of_dvd hpos hdvd
  exact Nat.lt_of_le_of_lt hle (odd_central_binom_lt_pow4 m hm)

/-- Primorial step when `n + 1` is composite (e.g. even `≥ 4`). -/
theorem primorial_even_step {m : Nat} (hm : m ≥ 2) :
    primorial (2 * m) = primorial (2 * m - 1) := by
  have heq : 2 * m = (2 * m - 1) + 1 := by omega
  rw [heq, primorial, prodNat_succ]
  have hnotp : isPrimeDec (2 * m - 1 + 1) = false := by
    by_cases ht : isPrimeDec (2 * m - 1 + 1) = true
    · exfalso
      have hp := (isPrimeDec_iff _).mp ht
      have h2d : 2 ∣ 2 * m - 1 + 1 := by
        rw [← heq]; exact Nat.dvd_mul_right 2 m
      rcases hp.2 2 h2d with h1 | h2 <;> omega
    · cases h : isPrimeDec (2 * m - 1 + 1)
      · rfl
      · exact absurd h ht
  rw [hnotp]
  simp [primorial]

/-- UNIVERSAL ERDŐS–CHEBYSHEV PRIMORIAL BOUND (Erdős 1932):
    `∀ n ≥ 1, ∏_{p ≤ n} p < 4^n`! -/
theorem erdos_primorial_lt_pow4 : ∀ n, n ≥ 1 → primorial n < 4 ^ n := by
  apply nat_strong_ind
  intro n ih hn
  by_cases hn1 : n = 1
  · subst hn1; decide
  · by_cases hn2 : n = 2
    · subst hn2; decide
    · have hn3 : n ≥ 3 := by omega
      by_cases heven : n % 2 = 0
      · let m := n / 2
        have hm2 : m ≥ 2 := by omega
        have hnm : n = 2 * m := by omega
        rw [hnm, primorial_even_step hm2]
        have hlt := ih (2 * m - 1) (by omega) (by omega)
        have h4le : 4 ^ (2 * m - 1) ≤ 4 ^ (2 * m) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.lt_of_lt_of_le hlt h4le
      · let m := n / 2
        have hm1 : m ≥ 1 := by omega
        have hnm : n = 2 * m + 1 := by omega
        rw [hnm, primorial_split (m + 1) (2 * m + 1) (by omega)]
        have h1 : primorial (m + 1) < 4 ^ (m + 1) :=
          ih (m + 1) (by omega) (by omega)
        have h2 : rangePrimorial (m + 1) (2 * m + 1) < 4 ^ m :=
          erdos_odd_range_primorial_lt_pow4 m hm1
        have hpos2 : 0 < 4 ^ m := Nat.pow_pos (by omega)
        have hmul : primorial (m + 1) * rangePrimorial (m + 1) (2 * m + 1) <
            4 ^ (m + 1) * 4 ^ m := by
          have ha := Nat.mul_lt_mul_of_pos_right h1 hpos2
          have hb := Nat.mul_le_mul_left (primorial (m + 1)) (Nat.le_of_lt h2)
          exact Nat.lt_of_le_of_lt hb ha
        have hpow : 4 ^ (m + 1) * 4 ^ m = 4 ^ (2 * m + 1) := by
          rw [← Nat.pow_add]
          have : (m + 1) + m = 2 * m + 1 := by omega
          rw [this]
        rw [hpow] at hmul
        exact hmul

/-- Concrete exact primorial & central binomial landmarks. -/
theorem primorial_small_landmarks :
    primorial 1 = 1 ∧ primorial 2 = 2 ∧ primorial 3 = 6 ∧
    primorial 5 = 30 ∧ primorial 7 = 210 ∧ primorial 11 = 2310 ∧
    primorial 13 = 30030 := by decide

theorem central_binom_small_landmarks :
    binom 2 1 = 2 ∧ binom 4 2 = 6 ∧ binom 6 3 = 20 ∧
    binom 8 4 = 70 ∧ binom 10 5 = 252 ∧ binom 12 6 = 924 := by decide

-- ============================================================================
-- SECTION 9: ADDITIONAL STRUCTURAL THEOREMS (MULTIPLICATIVITY, FAREY, BOUNDS)
-- ============================================================================

def fareyLen (n : Nat) : Nat :=
  1 + sumNat (fun k => if k ≥ 1 then totient k else 0) (n + 1)

theorem fareyLen_zero : fareyLen 0 = 1 := rfl

theorem fareyLen_succ (n : Nat) : fareyLen (n + 1) = fareyLen n + totient (n + 1) := by
  simp only [fareyLen, sumNat_succ]
  have h1 : n + 1 ≥ 1 := by omega
  simp [h1]
  omega

theorem fareyLen_small_values :
    fareyLen 1 = 2 ∧ fareyLen 2 = 3 ∧ fareyLen 3 = 5 ∧
    fareyLen 4 = 7 ∧ fareyLen 5 = 11 ∧ fareyLen 6 = 13 ∧
    fareyLen 10 = 33 := by decide

theorem totient_prime {p : Nat} (hp : isPrime p) : totient p = p - 1 := by
  rw [totient_pos_def (by have := hp.1; omega)]
  have h1 :
      sumNat (fun k => if k ≥ 1 ∧ Nat.gcd k p = 1 then 1 else 0) (p + 1) =
      sumNat (fun k => if k ≥ 1 ∧ k < p then 1 else 0) (p + 1) := by
    apply sumNat_congr (p + 1)
    intro k hk
    by_cases hk1 : k ≥ 1
    · by_cases hkp : k < p
      · have hnd : ¬ (p ∣ k) := by
          intro h; have := Nat.le_of_dvd hk1 h; omega
        have hcop : Nat.gcd k p = 1 := by
          rw [Nat.gcd_comm]; exact coprime_of_prime_not_dvd hp hnd
        simp [hk1, hkp, hcop]
      · have hkeq : k = p := by omega
        subst hkeq
        have hne : k ≠ 1 := by have := hp.1; omega
        simp [hk1, hkp, hne]
    · simp [hk1]
  rw [h1, sumNat_succ]
  have hlast : (if p ≥ 1 ∧ p < p then 1 else 0) = 0 := by simp
  rw [hlast, Nat.add_zero]
  have hcount : ∀ m, m ≥ 1 → sumNat (fun k => if k ≥ 1 ∧ k < m then 1 else 0) m = m - 1 := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hsp := sumNat_split (fun k => if k ≥ 1 ∧ k < r + 1 then 1 else 0) 1 r
    have h1r : 1 + r = r + 1 := by omega
    rw [h1r] at hsp
    rw [hsp]
    have h0 : sumNat (fun k => if k ≥ 1 ∧ k < r + 1 then 1 else 0) 1 = 0 := by
      simp [sumNat]
    rw [h0, Nat.zero_add]
    have hones : ∀ t, t ≤ r →
        sumNat (fun k => if 1 + k ≥ 1 ∧ 1 + k < r + 1 then 1 else 0) t = t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        rw [sumNat_succ, ih (by omega)]
        have hc1 : 1 + t ≥ 1 := by omega
        have hc2 : 1 + t < r + 1 := by omega
        simp [hc1, hc2]
    rw [hones r (Nat.le_refl r)]
    omega
  exact hcount p (by have := hp.1; omega)

theorem tau_prime {p : Nat} (hp : isPrime p) : tau p = 2 := by
  have hp1 : p ≥ 1 := by have := hp.1; omega
  have hne : p ≠ 0 := by omega
  simp only [tau, hne, ↓reduceIte]
  have hrew :
      sumNat (fun d => if d ≥ 1 ∧ d ∣ p then 1 else 0) (p + 1) =
      sumNat (fun d => (if d = 1 then 1 else 0) + (if d = p then 1 else 0)) (p + 1) := by
    apply sumNat_congr (p + 1)
    intro d _
    by_cases hd1 : d = 1
    · subst hd1
      have h1p : (1 : Nat) ≠ p := by have := hp.1; omega
      simp [h1p]
    · by_cases hdp : d = p
      · subst hdp
        simp [hd1, hne]
      · have hnot : ¬ (d ≥ 1 ∧ d ∣ p) := by
          intro ⟨_, hdp'⟩
          rcases hp.2 d hdp' with h1 | h2
          · exact hd1 h1
          · exact hdp h2
        simp [hd1, hdp, hnot]
  rw [hrew, sumNat_add]
  rw [sumNat_single (fun _ => 1) 1 (p + 1) (by have := hp.1; omega)]
  rw [sumNat_single (fun _ => 1) p (p + 1) (Nat.lt_succ_self p)]

theorem sigma1_prime {p : Nat} (hp : isPrime p) : sigma1 p = p + 1 := by
  have hp1 : p ≥ 1 := by have := hp.1; omega
  have hne : p ≠ 0 := by omega
  simp only [sigma1, hne, ↓reduceIte]
  have hrew :
      sumNat (fun d => if d ≥ 1 ∧ d ∣ p then d else 0) (p + 1) =
      sumNat (fun d => (if d = 1 then 1 else 0) + (if d = p then p else 0)) (p + 1) := by
    apply sumNat_congr (p + 1)
    intro d _
    by_cases hd1 : d = 1
    · subst hd1
      have h1p : (1 : Nat) ≠ p := by have := hp.1; omega
      simp [h1p]
    · by_cases hdp : d = p
      · subst hdp
        simp [hd1, hne]
      · have hnot : ¬ (d ≥ 1 ∧ d ∣ p) := by
          intro ⟨_, hdp'⟩
          rcases hp.2 d hdp' with h1 | h2
          · exact hd1 h1
          · exact hdp h2
        simp [hd1, hdp, hnot]
  rw [hrew, sumNat_add]
  rw [sumNat_single (fun _ => 1) 1 (p + 1) (by have := hp.1; omega)]
  rw [sumNat_single (fun _ => p) p (p + 1) (Nat.lt_succ_self p)]
  omega

theorem mobius_abs_le_one : ∀ n, -1 ≤ mobius n ∧ mobius n ≤ 1 := by
  apply nat_strong_ind
  intro n ih
  match n with
  | 0 => simp [mobius_zero]
  | 1 => simp [mobius_one]
  | k + 2 =>
    rw [mobius_ge_two (by omega)]
    by_cases h : lpf (k + 2) ∣ ((k + 2) / lpf (k + 2))
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hq_lt : (k + 2) / lpf (k + 2) < k + 2 :=
        Nat.div_lt_self (by omega) (lpf_ge_two (by omega))
      have hq := ih ((k + 2) / lpf (k + 2)) hq_lt
      omega

theorem mertens_succ (n : Nat) :
    mertens (n + 1) = mertens n + mobius (n + 1) := by
  simp only [mertens, sumInt_succ]
  have h1 : n + 1 ≥ 1 := by omega
  simp [h1]

theorem mertens_abs_le_n : ∀ (n : Nat), -(n : Int) ≤ mertens n ∧ mertens n ≤ (n : Int)
  | 0 => by simp [mertens, sumInt]
  | n + 1 => by
    rw [mertens_succ]
    have ih := mertens_abs_le_n n
    have hm := mobius_abs_le_one (n + 1)
    omega

theorem dirConv_one_one_pos (n : Nat) (hn : n ≥ 1) :
    dirConv oneFn oneFn n ≥ 1 := by
  rw [← tau_eq_dirConv_one n hn]
  have hne : n ≠ 0 := by omega
  simp only [tau, hne, ↓reduceIte]
  have h1 := sumNat_ge_term (fun d => if d ≥ 1 ∧ d ∣ n then 1 else 0) 1 (n + 1) (by omega)
  simp only [Nat.le_refl, Nat.one_dvd, and_self, ↓reduceIte] at h1
  omega

theorem dirConv_id_one_ge_id (n : Nat) (hn : n ≥ 1) :
    dirConv idFn oneFn n ≥ (n : Int) := by
  rw [← sigma1_eq_dirConv_id n hn]
  have hne : n ≠ 0 := by omega
  simp only [sigma1, hne, ↓reduceIte]
  have h1 := sumNat_ge_term (fun d => if d ≥ 1 ∧ d ∣ n then d else 0) n (n + 1) (Nat.lt_succ_self n)
  simp only [hn, Nat.dvd_refl, and_self, ↓reduceIte] at h1
  omega

theorem totient_le_self (n : Nat) : totient n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp [totient]
  · have hpos : n ≥ 1 := by omega
    have hgauss := gauss_totient_sum_universal n hpos
    have hterm := sumNat_ge_term (fun d => if d ≥ 1 ∧ d ∣ n then totient d else 0)
      n (n + 1) (Nat.lt_succ_self n)
    simp only [hpos, Nat.dvd_refl, and_self, ↓reduceIte] at hterm
    omega

theorem totient_pos_of_pos (n : Nat) (hn : n ≥ 1) : totient n ≥ 1 := by
  rw [totient_pos_def hn]
  have h1 := sumNat_ge_term (fun k => if k ≥ 1 ∧ Nat.gcd k n = 1 then 1 else 0) 1 (n + 1) (by omega)
  simp only [Nat.le_refl, Nat.gcd_one_left, and_self, ↓reduceIte] at h1
  exact h1

theorem fareyLen_ge_two (n : Nat) (hn : n ≥ 1) : fareyLen n ≥ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  induction r with
  | zero => decide
  | succ r ih =>
    rw [fareyLen_succ]
    have h1 := ih (by omega)
    have h2 := totient_pos_of_pos (r + 2) (by omega)
    omega

theorem binom_central_pos (n : Nat) : binom (2 * n) n ≥ 1 := by
  have hlow := central_binom_ge_lower n
  have h4 : 4 ^ n ≥ 1 := Nat.pow_pos (by omega)
  by_cases h0 : binom (2 * n) n = 0
  · rw [h0, Nat.mul_zero] at hlow; omega
  · omega

theorem primorial_pos : ∀ n, primorial n ≥ 1 := by
  intro n
  rw [primorial]
  have hgen : ∀ m, prodNat (fun p => if isPrimeDec p then p else 1) m ≥ 1 := by
    intro m
    induction m with
    | zero => exact Nat.le_refl 1
    | succ m ih =>
      rw [prodNat_succ]
      by_cases hp : isPrimeDec m = true
      · simp only [hp, ↓reduceIte]
        have hm := ((isPrimeDec_iff m).mp hp).1
        exact Nat.mul_pos ih (by omega)
      · simp [hp]
        exact ih
  exact hgen (n + 1)

theorem primorial_mono : ∀ a b, a ≤ b → primorial a ≤ primorial b := by
  intro a b hab
  rw [primorial_split a b hab]
  have hpos : rangePrimorial a b ≥ 1 := by
    rw [rangePrimorial]
    have hgen : ∀ m, prodNat (fun p => if a < p ∧ isPrimeDec p then p else 1) m ≥ 1 := by
      intro m
      induction m with
      | zero => exact Nat.le_refl 1
      | succ m ih =>
        rw [prodNat_succ]
        by_cases hp : a < m ∧ isPrimeDec m = true
        · simp only [hp, and_self, ↓reduceIte]
          have hm := ((isPrimeDec_iff m).mp hp.2).1
          exact Nat.mul_pos ih (by omega)
        · simp only [hp, ↓reduceIte, Nat.mul_one]
          exact ih
    exact hgen (b + 1)
  exact Nat.le_mul_of_pos_right (primorial a) hpos

theorem prime_dvd_primorial {p n : Nat} (hp : isPrime p) (hle : p ≤ n) :
    p ∣ primorial n := by
  have hsp : primorial n = primorial p * rangePrimorial p n := primorial_split p n hle
  rw [hsp]
  apply dvd_mul_left_of_dvd
  rw [primorial, prodNat_succ]
  have hdec : isPrimeDec p = true := (isPrimeDec_iff p).mpr hp
  simp only [hdec, ↓reduceIte]
  exact Nat.dvd_mul_left p _

theorem distinctProd_eval_zero : ∀ M, distinctProd M 0 = 1
  | 0 => rfl
  | M + 1 => by rw [distinctProd, fpsMul_eval_zero, distinctProd_eval_zero M, onePlusQ_zero]; rfl

theorem oddPartSeries_eval_zero : ∀ M, oddPartSeries M 0 = 1
  | 0 => rfl
  | M + 1 => by
    rw [oddPartSeries, fpsMul_eval_zero, oddPartSeries_eval_zero M, invOneMinusQ_zero (by omega)]
    rfl

theorem repLt3Prod_eval_zero : ∀ M, repLt3Prod M 0 = 1
  | 0 => rfl
  | M + 1 => by rw [repLt3Prod, fpsMul_eval_zero, repLt3Prod_eval_zero M, onePlusQ2_zero]; rfl

theorem noMult3PartSeries_eval_zero : ∀ M, noMult3PartSeries M 0 = 1
  | 0 => rfl
  | M + 1 => by
    rw [noMult3PartSeries, fpsMul_eval_zero, fpsMul_eval_zero,
      noMult3PartSeries_eval_zero M, invOneMinusQ_zero (by omega), invOneMinusQ_zero (by omega)]
    rfl

theorem partSeries_stabilize (N : Nat) :
    ∀ K, fpsModEq N (partSeries (N + K)) (partSeries N)
  | 0 => fun _ _ => by rw [Nat.add_zero]
  | K + 1 => by
    have ih := partSeries_stabilize N K
    intro n hn
    have hadd : N + (K + 1) = (N + K) + 1 := by omega
    rw [hadd, partSeries]
    have hinv_one : fpsModEq N (invOneMinusQ (N + K + 1)) fpsOne := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [invOneMinusQ, fpsOne]
      · have hnd : ¬ (N + K + 1 ∣ k) := by
          intro h; have := Nat.le_of_dvd (by omega) h; omega
        simp [invOneMinusQ, fpsOne, hk0, hnd]
    have hstep := fpsMul_modEq ih hinv_one n hn
    rw [hstep, fpsMul_one_right]

theorem genPentPos_lt_neg (k : Nat) (hk : k ≥ 1) :
    genPentPos k < genPentNeg k := by
  simp only [genPentPos, genPentNeg]
  have h1 : k * (3 * k - 1) + 2 * k = k * (3 * k + 1) := by
    have h2k : 2 * k = k * 2 := Nat.mul_comm 2 k
    rw [h2k, ← Nat.mul_add]
    have : 3 * k - 1 + 2 = 3 * k + 1 := by omega
    rw [this]
  omega

theorem genPentNeg_lt_next_pos (k : Nat) (hk : k ≥ 1) :
    genPentNeg k < genPentPos (k + 1) := by
  simp only [genPentNeg, genPentPos]
  have h1 : k * (3 * k + 1) + 2 * (2 * k + 1) = (k + 1) * (3 * (k + 1) - 1) := by
    have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [hsub]
    have : (k + 1) * (3 * k + 2) = k * (3 * k + 2) + (3 * k + 2) := by rw [Nat.add_mul, Nat.one_mul]
    have : k * (3 * k + 2) = k * (3 * k + 1) + k := by
      rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  omega

-- ============================================================================
-- SECTION 10: 21 FORMAL BROKEN-MODEL NEGATIVE CONTROLS (`neg_ctrl_*`)
-- ============================================================================

def brokenPentSignStep (prev : List Nat) (n : Nat) : Nat :=
  let v1 := if 1 ≤ n then prev.getD (n - 1) 0 else 0
  let v2 := if 2 ≤ n then prev.getD (n - 2) 0 else 0
  let v5 := if 5 ≤ n then prev.getD (n - 5) 0 else 0
  let v7 := if 7 ≤ n then prev.getD (n - 7) 0 else 0
  v1 + v2 + v5 + v7

def brokenPentSignList : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let prev := brokenPentSignList n
    prev ++ [brokenPentSignStep prev (n + 1)]

def brokenPentSignPart (n : Nat) : Nat :=
  (brokenPentSignList n).getD n 0

def brokenPentTruncStep (prev : List Nat) (n : Nat) : Nat :=
  let v1 := if 1 ≤ n then prev.getD (n - 1) 0 else 0
  let v2 := if 2 ≤ n then prev.getD (n - 2) 0 else 0
  v1 + v2

def brokenPentTruncList : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let prev := brokenPentTruncList n
    prev ++ [brokenPentTruncStep prev (n + 1)]

def brokenPentTruncPart (n : Nat) : Nat :=
  (brokenPentTruncList n).getD n 0

def brokenTauStep (prev : List Nat) (n : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    match k with
    | 0 => acc / n
    | k' + 1 =>
      let idx := k' + 1
      go k' (acc + tau idx * prev.getD (n - idx) 0)
  go n 0

def brokenTauList : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let prev := brokenTauList n
    prev ++ [brokenTauStep prev (n + 1)]

def brokenTauPart (n : Nat) : Nat :=
  (brokenTauList n).getD n 0

def evenPartSeries : Nat → FPS
  | 0 => fpsOne
  | M + 1 => fpsMul (evenPartSeries M) (invOneMinusQ (2 * (M + 1)))

/-- NC01: Euler totient is NOT completely multiplicative (`φ(2·2) = 2 ≠ 1 = φ(2)φ(2)`). -/
theorem neg_ctrl_totient_not_completely_mult :
    totient (2 * 2) ≠ totient 2 * totient 2 := by decide

/-- NC02: Möbius function is NOT completely multiplicative (`μ(2·2) = 0 ≠ 1 = μ(2)μ(2)`). -/
theorem neg_ctrl_mobius_not_completely_mult :
    mobius (2 * 2) ≠ mobius 2 * mobius 2 := by decide

/-- NC03: Divisor count `τ` is NOT completely multiplicative (`τ(2·2) = 3 ≠ 4 = τ(2)τ(2)`). -/
theorem neg_ctrl_tau_not_completely_mult :
    tau (2 * 2) ≠ tau 2 * tau 2 := by decide

/-- NC04: Divisor sum `σ_1` is NOT completely multiplicative (`σ_1(2·2) = 7 ≠ 9 = σ_1(2)σ_1(2)`). -/
theorem neg_ctrl_sigma1_not_completely_mult :
    sigma1 (2 * 2) ≠ sigma1 2 * sigma1 2 := by decide

/-- NC05: Möbius divisor sum is NOT identically zero (`n = 1` gives `1 ≠ 0`). -/
theorem neg_ctrl_mobius_sum_not_const_zero :
    ∃ n, n ≥ 1 ∧ dirConv mobius oneFn n ≠ 0 :=
  ⟨1, Nat.le_refl 1, by decide⟩

/-- NC06: Möbius divisor sum is NOT identically one (`n = 6` gives `0 ≠ 1`). -/
theorem neg_ctrl_mobius_sum_not_const_one :
    ∃ n, n ≥ 1 ∧ dirConv mobius oneFn n ≠ 1 :=
  ⟨6, by omega, by decide⟩

/-- NC07: Broken unsigned Möbius inversion (replacing `μ` by `1`) fails for `φ(6)`. -/
theorem neg_ctrl_broken_mobius_inv_unsigned :
    dirConv oneFn idFn 6 ≠ (totient 6 : Int) := by decide

/-- NC08: Mertens function `M(x)` is NOT monotone nondecreasing (`M(2) = 0 < 1 = M(1)`). -/
theorem neg_ctrl_mertens_not_monotone :
    ∃ n, mertens (n + 1) < mertens n :=
  ⟨1, by decide⟩

/-- NC09: Mertens function `M(x)` is NOT nonnegative (`M(3) = -1 < 0`). -/
theorem neg_ctrl_mertens_not_nonneg :
    ∃ n, mertens n < 0 :=
  ⟨3, by decide⟩

/-- NC10: Wrong pentagonal signs (all `+`) corrupt `p(10)` (`62 ≠ 42`). -/
theorem neg_ctrl_pentagonal_wrong_sign_p10 :
    brokenPentSignPart 10 ≠ pentPart 10 := by decide

/-- NC11: Truncating pentagonal recurrence to `k = 1` corrupts `p(5)` (`8 ≠ 7`). -/
theorem neg_ctrl_pentagonal_trunc_k1_p5 :
    brokenPentTruncPart 5 ≠ pentPart 5 := by decide

/-- NC12: Non-pentagonal exponents `3, 4, 6` have strictly zero Euler product coefficients. -/
theorem neg_ctrl_non_pentagonal_coeff_zero :
    pentCoeff 3 = 0 ∧ pentCoeff 4 = 0 ∧ pentCoeff 6 = 0 := by decide

/-- NC13: Broken divisor-sum recurrence using `τ` instead of `σ_1` corrupts `p(4)`. -/
theorem neg_ctrl_broken_div_rec_tau_p4 :
    brokenTauPart 4 ≠ pentPart 4 := by decide

/-- NC14: Ramanujan false mod-5 congruence `p(5n + 3)` fails at `n = 0` (`p(3) = 3`). -/
theorem neg_ctrl_ramanujan_mod5_shift3_false :
    ¬ (5 ∣ pentPart 3) := by decide

/-- NC15: Ramanujan false mod-7 congruence `p(7n + 4)` fails at `n = 0` (`p(4) = 5`). -/
theorem neg_ctrl_ramanujan_mod7_shift4_false :
    ¬ (7 ∣ pentPart 4) := by decide

/-- NC16: Ramanujan false mod-11 congruence `p(11n + 5)` fails at `n = 0` (`p(5) = 7`). -/
theorem neg_ctrl_ramanujan_mod11_shift5_false :
    ¬ (11 ∣ pentPart 5) := by decide

set_option maxRecDepth 4096 in
/-- NC17: No linear Ramanujan congruence mod 13 of form `p(13n + c) ≡ 0 (mod 13)` exists
    (every residue `c < 13` fails by `13n + c ≤ 60`). -/
theorem neg_ctrl_ramanujan_mod13_no_linear_cong :
    let tbl := (pentRevTable 60).reverse
    ∀ c : Fin 13, ∃ n : Fin 4, tbl.getD (13 * n.val + c.val) 0 % 13 ≠ 0 := by decide

/-- NC18: Dyson rank obstruction mod 11 at `n = 6`: residue 1 has count 2 and residue 4 has count 0. -/
theorem neg_ctrl_dyson_rank_mod11_obstructed :
    dysonRankModCount 6 11 1 = 2 ∧ dysonRankModCount 6 11 4 = 0 := by decide

/-- NC19: Distinct partitions do NOT equal even-part partitions (`n = 6`: `4 ≠ 3`),
    nor Glaisher `k = 3` partitions (`4 ≠ 7`). -/
theorem neg_ctrl_distinct_ne_even_and_glaisher_n6 :
    distinctProd 6 6 ≠ evenPartSeries 6 6 ∧ distinctProd 6 6 ≠ repLt3Prod 6 6 := by decide

/-- NC20: `2^n` is NOT an upper bound on `C(2n, n)` (`C(4, 2) = 6 > 4`) nor on `n#` (`7# = 210 > 128`). -/
theorem neg_ctrl_pow2_not_upper_bound :
    (∃ n, n ≥ 1 ∧ ¬ (binom (2 * n) n < 2 ^ n)) ∧
    (∃ n, n ≥ 1 ∧ ¬ (primorial n < 2 ^ n)) :=
  ⟨⟨2, by omega, by decide⟩, ⟨7, by omega, by decide⟩⟩

/-- NC21: Primes `p ≤ n` do NOT necessarily divide `C(2n, n)` (`3 ≤ 4` and `3 ∤ C(8, 4) = 70`). -/
theorem neg_ctrl_prime_le_n_not_dvd_central_binom :
    ∃ n p, isPrime p ∧ p ≤ n ∧ ¬ (p ∣ binom (2 * n) n) := by
  refine ⟨4, 3, ?_, by omega, by decide⟩
  exact (isPrimeDec_iff 3).mp (by decide)

end NumberTheoryMobiusPartitions
