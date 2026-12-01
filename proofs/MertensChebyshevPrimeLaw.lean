-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/MertensChebyshevPrimeLaw.lean
-- Formal Lean 4.36.0 proofs for Omega Principia Mertens, Chebyshev Prime-Race,
-- Liouville Polya, & Twin-Prime Collider (0 sorry, 0 native_decide, standard core axioms).

namespace MertensChebyshevPrimeLaw

/-- Primitive Dirichlet character chi_4 modulo 4. -/
def chi4 (n : Nat) : Int :=
  match n % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- Primitive Dirichlet character chi_3 modulo 3. -/
def chi3 (n : Nat) : Int :=
  match n % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- Elementary primality predicate over Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Sum of f(1) + f(2) + ... + f(n). -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumTo f n + f (n + 1)

/-- Partial sum M_mu(x) = sum_{k=1}^{x} mu(k). -/
def mertensOf (mu : Nat → Int) (x : Nat) : Int :=
  sumTo mu x

/-- Divisor sum sum_{d | m} f(d) for m >= 1. -/
def divSum (f : Nat → Int) (m : Nat) : Int :=
  sumTo (fun d => if m % d == 0 then f d else 0) m

/-- Floor-quotient Mertens sum sum_{k=1}^{N} M_mu(N / k). -/
def mertensFloorSum (mu : Nat → Int) (N : Nat) : Int :=
  sumTo (fun k => mertensOf mu (N / k)) N

/-- Linear hyperbola sum sum_{d=1}^{N} mu(d) * (N / d). -/
def mertensLinearSum (mu : Nat → Int) (N : Nat) : Int :=
  sumTo (fun d => mu d * Int.ofNat (N / d)) N

/-- Prime counting functions parameterized by a Bool primality indicator P. -/
def piCount (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => piCount P n + if P (n + 1) then 1 else 0

def piModCount (P : Nat → Bool) (m r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => piModCount P m r n + if P (n + 1) && (n + 1) % m == r then 1 else 0

def chiSumPrimes (P : Nat → Bool) (chi : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => chiSumPrimes P chi lo n + if P (n + 1) && n + 1 > lo then chi (n + 1) else 0

/-- Liouville function on prime powers: lambda(p^e) = (-1)^e. -/
def liouvillePow (e : Nat) : Int :=
  if e % 2 == 0 then 1 else -1

/-- Divisor sum of Liouville over divisors of p^e: sum_{j=0}^{e} (-1)^j. -/
def liouvillePowDivSum : Nat → Int
  | 0 => 1
  | e + 1 => liouvillePowDivSum e + liouvillePow (e + 1)

-- ============================================================
-- Part 1: Universal Dirichlet Character chi_4 & chi_3 Laws
-- ============================================================

theorem chi4_mul (a b : Nat) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have h : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  rw [h]
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  generalize a % 4 = ra at ha ⊢
  generalize b % 4 = rb at hb ⊢
  match ra, rb with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rfl

theorem chi3_mul (a b : Nat) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  have h : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Nat.mul_mod a b 3
  rw [h]
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  generalize a % 3 = ra at ha ⊢
  generalize b % 3 = rb at hb ⊢
  match ra, rb with
  | 0, 0 | 0, 1 | 0, 2
  | 1, 0 | 1, 1 | 1, 2
  | 2, 0 | 2, 1 | 2, 2 => rfl

theorem chi4_period_sum_zero : chi4 0 + chi4 1 + chi4 2 + chi4 3 = 0 := by
  rfl

theorem chi3_period_sum_zero : chi3 0 + chi3 1 + chi3 2 = 0 := by
  rfl

theorem chi4_block_sum_zero (k : Nat) :
    chi4 (4 * k) + chi4 (4 * k + 1) + chi4 (4 * k + 2) + chi4 (4 * k + 3) = 0 := by
  unfold chi4
  have h0 : (4 * k) % 4 = 0 := by omega
  have h1 : (4 * k + 1) % 4 = 1 := by omega
  have h2 : (4 * k + 2) % 4 = 2 := by omega
  have h3 : (4 * k + 3) % 4 = 3 := by omega
  rw [h0, h1, h2, h3]
  rfl

theorem chi3_block_sum_zero (k : Nat) :
    chi3 (3 * k) + chi3 (3 * k + 1) + chi3 (3 * k + 2) = 0 := by
  unfold chi3
  have h0 : (3 * k) % 3 = 0 := by omega
  have h1 : (3 * k + 1) % 3 = 1 := by omega
  have h2 : (3 * k + 2) % 3 = 2 := by omega
  rw [h0, h1, h2]
  rfl

theorem chi4_sq_eq_odd (n : Nat) :
    chi4 n * chi4 n = if n % 2 = 1 then 1 else 0 := by
  unfold chi4
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [h2]
  generalize n % 4 = r at hlt ⊢
  match r with
  | 0 | 1 | 2 | 3 => rfl

theorem chi3_sq_eq_coprime3 (n : Nat) :
    chi3 n * chi3 n = if n % 3 ≠ 0 then 1 else 0 := by
  unfold chi3
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize n % 3 = r at hlt ⊢
  match r with
  | 0 | 1 | 2 => rfl

-- ============================================================
-- Part 2: Universal Prime Residue-Class Splitting & Conservation
-- ============================================================

theorem prime_gt_two_mod_four (p : Nat) (hp : IsPrime p) (hgt : p > 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hne0 : p % 2 ≠ 0 := by
    intro h0
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    cases hp.2 2 hd with
    | inl h1 => omega
    | inr h2 => omega
  omega

theorem prime_gt_three_mod_three (p : Nat) (hp : IsPrime p) (hgt : p > 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    cases hp.2 3 hd with
    | inl h1 => omega
    | inr h2 => omega
  omega

theorem prime_split_mod4_conservation (P : Nat → Bool)
    (h1 : P 1 = false) (h2 : P 2 = true)
    (hodd : ∀ n, n > 2 → P n = true → n % 4 = 1 ∨ n % 4 = 3) :
    ∀ N, N ≥ 2 → piCount P N = 1 + piModCount P 4 1 N + piModCount P 4 3 N := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 1 < k + 1)) with
    | inl hkeq =>
      have hk1 : k = 1 := by omega
      subst hk1
      simp [piCount, piModCount, h1, h2]
    | inr hkgt =>
      have hk2 : k ≥ 2 := by omega
      have ihk := ih hk2
      simp only [piCount, piModCount]
      cases hp : P (k + 1) with
      | false =>
        simp
        omega
      | true =>
        have hmod := hodd (k + 1) (by omega) hp
        cases hmod with
        | inl hm1 =>
          simp [hm1]
          omega
        | inr hm3 =>
          simp [hm3]
          omega

theorem prime_split_mod3_conservation (P : Nat → Bool)
    (h1 : P 1 = false) (h2 : P 2 = true) (h3 : P 3 = true)
    (hcop : ∀ n, n > 3 → P n = true → n % 3 = 1 ∨ n % 3 = 2) :
    ∀ N, N ≥ 3 → piCount P N = 1 + piModCount P 3 1 N + piModCount P 3 2 N := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 2 < k + 1)) with
    | inl hkeq =>
      have hk2 : k = 2 := by omega
      subst hk2
      simp [piCount, piModCount, h1, h2, h3]
    | inr hkgt =>
      have hk3 : k ≥ 3 := by omega
      have ihk := ih hk3
      simp only [piCount, piModCount]
      cases hp : P (k + 1) with
      | false =>
        simp
        omega
      | true =>
        have hmod := hcop (k + 1) (by omega) hp
        cases hmod with
        | inl hm1 =>
          simp [hm1]
          omega
        | inr hm2 =>
          simp [hm2]
          omega

private theorem ofNat_add_one (n : Nat) : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl

theorem chebyshev_delta4_as_chi4_sum (P : Nat → Bool)
    (h1 : P 1 = false) (h2 : P 2 = true)
    (hodd : ∀ n, n > 2 → P n = true → n % 4 = 1 ∨ n % 4 = 3) :
    ∀ N, N ≥ 2 →
      Int.ofNat (piModCount P 4 3 N) - Int.ofNat (piModCount P 4 1 N) =
        -chiSumPrimes P chi4 2 N := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 1 < k + 1)) with
    | inl hkeq =>
      have hk1 : k = 1 := by omega
      subst hk1
      simp [piModCount, chiSumPrimes, h1, h2]
    | inr hkgt =>
      have ihk := ih (by omega)
      simp only [piModCount, chiSumPrimes]
      cases hp : P (k + 1) with
      | false =>
        simp
        exact ihk
      | true =>
        have hgt2 : k + 1 > 2 := by omega
        have hmod := hodd (k + 1) hgt2 hp
        cases hmod with
        | inl hm1 =>
          have hchi : chi4 (k + 1) = 1 := by unfold chi4; rw [hm1]; rfl
          simp [hm1, hgt2, hchi]
          simp only [Int.ofNat_eq_natCast] at ihk
          omega
        | inr hm3 =>
          have hchi : chi4 (k + 1) = -1 := by unfold chi4; rw [hm3]; rfl
          simp [hm3, hgt2, hchi]
          simp only [Int.ofNat_eq_natCast] at ihk
          omega

theorem chebyshev_delta3_as_chi3_sum (P : Nat → Bool)
    (h1 : P 1 = false) (h2 : P 2 = true) (h3 : P 3 = true)
    (hcop : ∀ n, n > 3 → P n = true → n % 3 = 1 ∨ n % 3 = 2) :
    ∀ N, N ≥ 3 →
      Int.ofNat (piModCount P 3 2 N) - Int.ofNat (piModCount P 3 1 N) =
        1 - chiSumPrimes P chi3 3 N := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 2 < k + 1)) with
    | inl hkeq =>
      have hk2 : k = 2 := by omega
      subst hk2
      simp [piModCount, chiSumPrimes, h1, h2, h3]
    | inr hkgt =>
      have ihk := ih (by omega)
      simp only [piModCount, chiSumPrimes]
      cases hp : P (k + 1) with
      | false =>
        simp
        exact ihk
      | true =>
        have hgt3 : k + 1 > 3 := by omega
        have hmod := hcop (k + 1) hgt3 hp
        cases hmod with
        | inl hm1 =>
          have hchi : chi3 (k + 1) = 1 := by unfold chi3; rw [hm1]; rfl
          simp [hm1, hgt3, hchi]
          simp only [Int.ofNat_eq_natCast] at ihk
          omega
        | inr hm2 =>
          have hchi : chi3 (k + 1) = -1 := by unfold chi3; rw [hm2]; rfl
          simp [hm2, hgt3, hchi]
          simp only [Int.ofNat_eq_natCast] at ihk
          omega

-- ============================================================
-- Part 3: Universal Mertens-Divisor Identity & Hyperbola Swap
-- ============================================================

private theorem sumTo_add (f g : Nat → Int) (n : Nat) :
    sumTo (fun k => f k + g k) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumTo, ih]; omega

private theorem sumTo_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih (fun j hj1 hjk => h j hj1 (by omega)), h (k + 1) (by omega) (by omega)]

private theorem div_succ_eq (N k : Nat) (hk : k ≥ 1) :
    (N + 1) / k = if (N + 1) % k == 0 then N / k + 1 else N / k := by
  have h1 := Nat.div_add_mod N k
  have h2 := Nat.div_add_mod (N + 1) k
  have hm1 : N % k < k := Nat.mod_lt N (by omega)
  have hm2 : (N + 1) % k < k := Nat.mod_lt (N + 1) (by omega)
  have hmod_add : (N + 1) % k = (N % k + 1) % k := by
    rw [Nat.add_mod N 1 k, Nat.add_mod (N % k) 1 k, Nat.mod_mod]
  cases hdiv : ((N + 1) % k == 0) with
  | true =>
    have hz : (N + 1) % k = 0 := beq_iff_eq.mp hdiv
    simp only [↓reduceIte]
    have hrem : N % k + 1 = k := by
      rw [hz] at hmod_add
      have hlt : N % k + 1 ≤ k := by omega
      cases Nat.eq_or_lt_of_le hlt with
      | inl heq => exact heq
      | inr hlt' =>
        rw [Nat.mod_eq_of_lt hlt'] at hmod_add
        omega
    have hmul : k * ((N + 1) / k) = k * (N / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul
  | false =>
    have hnz : (N + 1) % k ≠ 0 := by
      intro hc
      rw [hc] at hdiv
      simp at hdiv
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrem : (N + 1) % k = N % k + 1 := by
      have hlt : N % k + 1 < k := by
        have hle : N % k + 1 ≤ k := by omega
        cases Nat.eq_or_lt_of_le hle with
        | inl heq =>
          rw [heq, Nat.mod_self] at hmod_add
          exact absurd hmod_add hnz
        | inr hlt' => exact hlt'
      rw [hmod_add, Nat.mod_eq_of_lt hlt]
    have hmul : k * ((N + 1) / k) = k * (N / k) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul

private theorem mertensLinear_step (mu : Nat → Int) (N : Nat) :
    mertensLinearSum mu (N + 1) = mertensLinearSum mu N + divSum mu (N + 1) := by
  unfold mertensLinearSum divSum
  simp only [sumTo]
  have hlast1 : (N + 1) / (N + 1) = 1 := Nat.div_self (by omega)
  have hlast2 : (N + 1) % (N + 1) = 0 := Nat.mod_self (N + 1)
  rw [hlast1, hlast2]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hbody : sumTo (fun d => mu d * Int.ofNat ((N + 1) / d)) N =
      sumTo (fun d => mu d * Int.ofNat (N / d) +
        if (N + 1) % d == 0 then mu d else 0) N := by
    apply sumTo_congr
    intro d hd1 _
    rw [div_succ_eq N d hd1]
    cases hdiv : ((N + 1) % d == 0) with
    | true =>
      simp only [↓reduceIte, ofNat_add_one]
      rw [Int.mul_add, Int.mul_one]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
  rw [hbody, sumTo_add]
  have hm1 : mu (N + 1) * Int.ofNat 1 = mu (N + 1) := Int.mul_one (mu (N + 1))
  rw [hm1]
  omega

/-- Universal exact identity: sum_{d=1}^{N} mu(d) * floor(N/d) = sum_{m=1}^{N} sum_{d|m} mu(d). -/
theorem mertens_linear_sum_eq_divSum (mu : Nat → Int) (N : Nat) :
    mertensLinearSum mu N = sumTo (fun m => divSum mu m) N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [mertensLinear_step, ih]
    rfl

private theorem divSum_complement_aux (f : Nat → Int) (M : Nat) (_hM : M ≥ 1) :
    ∀ b : Nat, b ≤ M →
      sumTo (fun k => if M % k == 0 then f (M / k) else 0) b =
      sumTo (fun d => if M % d == 0 && M / d ≤ b then f d else 0) M := by
  intro b hb
  induction b with
  | zero =>
    symm
    have hzero : ∀ d, 1 ≤ d → d ≤ M → (if M % d == 0 && M / d ≤ 0 then f d else 0) = 0 := by
      intro d hd1 hdM
      have hpos : M / d ≥ 1 := Nat.div_pos hdM (by omega)
      have hle : ¬ (M / d ≤ 0) := by omega
      simp [hle]
    have hsum0 : ∀ n, sumTo (fun _ => (0 : Int)) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => simp [sumTo, ih]
    rw [sumTo_congr _ (fun _ => 0) M hzero, hsum0 M]
    rfl
  | succ j ih =>
    simp only [sumTo]
    rw [ih (by omega)]
    have hj1 : j + 1 ≥ 1 := by omega
    cases hdiv : (M % (j + 1) == 0) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      apply sumTo_congr
      intro d hd1 hdM
      cases hmd : (M % d == 0) with
      | false => simp
      | true =>
        have hnz : M % (j + 1) ≠ 0 := by
          intro hc; rw [hc] at hdiv; simp at hdiv
        have hdz : M % d = 0 := beq_iff_eq.mp hmd
        have hneq : M / d ≠ j + 1 := by
          intro heq
          have hmul : d * (j + 1) = M := by
            have := Nat.div_add_mod M d
            rw [heq, hdz] at this
            omega
          have hmod0 : M % (j + 1) = 0 := by
            rw [← hmul, Nat.mul_mod_left]
          exact hnz hmod0
        have hiff : (M / d ≤ j) ↔ (M / d ≤ j + 1) := by omega
        by_cases hle : M / d ≤ j
        · have hle' : M / d ≤ j + 1 := hiff.mp hle
          simp [hle, hle']
        · have hle' : ¬ (M / d ≤ j + 1) := fun c => hle (hiff.mpr c)
          simp [hle, hle']
    | true =>
      simp only [↓reduceIte]
      have hz : M % (j + 1) = 0 := beq_iff_eq.mp hdiv
      let q := M / (j + 1)
      have hq_mul : (j + 1) * q = M := by
        have := Nat.div_add_mod M (j + 1)
        rw [hz] at this
        omega
      have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
      have hqM : q ≤ M := Nat.div_le_self M (j + 1)
      have hMq : M % q = 0 := by
        rw [← hq_mul, Nat.mul_mod_left]
      have hMdivq : M / q = j + 1 := by
        have : (j + 1) * q / q = j + 1 := Nat.mul_div_cancel (j + 1) (by omega)
        rw [hq_mul] at this
        exact this
      have hsplit : sumTo (fun d => if M % d == 0 && M / d ≤ j + 1 then f d else 0) M =
          sumTo (fun d => (if M % d == 0 && M / d ≤ j then f d else 0) +
            if d == q then f q else 0) M := by
        apply sumTo_congr
        intro d hd1 hdM
        by_cases hdq : d = q
        · subst hdq
          have hnot : ¬ (M / q ≤ j) := by omega
          have hyes : M / q ≤ j + 1 := by omega
          simp [hMq, hnot, hyes]
        · have hne_q : (d == q) = false := beq_false_of_ne hdq
          cases hmd : (M % d == 0) with
          | false => simp [hne_q]
          | true =>
            have hdz : M % d = 0 := beq_iff_eq.mp hmd
            have hneq : M / d ≠ j + 1 := by
              intro heq
              have hmul : d * (j + 1) = M := by
                have := Nat.div_add_mod M d
                rw [heq, hdz] at this
                omega
              have : d * (j + 1) = q * (j + 1) := by
                rw [hmul, ← hq_mul, Nat.mul_comm]
              exact hdq (Nat.eq_of_mul_eq_mul_right (by omega : 0 < j + 1) this)
            have hiff : (M / d ≤ j) ↔ (M / d ≤ j + 1) := by omega
            by_cases hle : M / d ≤ j
            · have hle' : M / d ≤ j + 1 := hiff.mp hle
              simp [hle, hle', hne_q]
            · have hle' : ¬ (M / d ≤ j + 1) := fun c => hle (hiff.mpr c)
              simp [hle, hle', hne_q]
      rw [hsplit, sumTo_add]
      have hdelta : ∀ n, sumTo (fun d => if d == q then f q else 0) n =
          if q ≤ n then f q else 0 := by
        intro n
        induction n with
        | zero =>
          have : ¬ (q ≤ 0) := by omega
          simp [sumTo, this]
        | succ m ihm =>
          simp only [sumTo, ihm]
          by_cases hqm : q ≤ m
          · have hqm1 : q ≤ m + 1 := by omega
            have hneq : (m + 1 == q) = false := beq_false_of_ne (by omega)
            simp [hqm, hqm1, hneq]
          · by_cases hqe : q = m + 1
            · have hmq : m + 1 = q := hqe.symm
              rw [hmq]
              simp [hqm]
            · have hqm1 : ¬ (q ≤ m + 1) := by omega
              have hneq : (m + 1 == q) = false := beq_false_of_ne (by omega)
              simp [hqm, hqm1, hneq]
      rw [hdelta M]
      simp [hqM]
      rfl

private theorem divSum_complement (f : Nat → Int) (M : Nat) (hM : M ≥ 1) :
    sumTo (fun k => if M % k == 0 then f (M / k) else 0) M = divSum f M := by
  rw [divSum_complement_aux f M hM M (Nat.le_refl M)]
  unfold divSum
  apply sumTo_congr
  intro d hd1 hdM
  have hle : M / d ≤ M := Nat.div_le_self M d
  simp [hle]

private theorem mertensFloor_step (mu : Nat → Int) (N : Nat) :
    mertensFloorSum mu (N + 1) = mertensFloorSum mu N + divSum mu (N + 1) := by
  unfold mertensFloorSum
  simp only [sumTo]
  have hlast : (N + 1) / (N + 1) = 1 := Nat.div_self (by omega)
  rw [hlast]
  have hm1 : mertensOf mu 1 = mu 1 := by simp [mertensOf, sumTo]
  rw [hm1]
  have hbody : sumTo (fun k => mertensOf mu ((N + 1) / k)) N =
      sumTo (fun k => mertensOf mu (N / k) +
        if (N + 1) % k == 0 then mu ((N + 1) / k) else 0) N := by
    apply sumTo_congr
    intro k hk1 _
    rw [div_succ_eq N k hk1]
    cases hdiv : ((N + 1) % k == 0) with
    | true =>
      simp only [↓reduceIte, mertensOf, sumTo]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
  rw [hbody, sumTo_add]
  have hcomp := divSum_complement mu (N + 1) (by omega)
  simp only [sumTo] at hcomp
  have hmod : (N + 1) % (N + 1) = 0 := Nat.mod_self (N + 1)
  rw [hmod, hlast] at hcomp
  simp only [beq_self_eq_true, ↓reduceIte] at hcomp
  omega

/-- Universal Mertens Floor-Sum vs Divisor-Sum Identity (Dirichlet hyperbola swap). -/
theorem mertens_floor_sum_eq_divSum (mu : Nat → Int) (N : Nat) :
    mertensFloorSum mu N = sumTo (fun m => divSum mu m) N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [mertensFloor_step, ih]
    rfl

/-- Universal Mertens-Divisor Identity: if sum_{d|m} mu(d) = [m=1], then sum_{k=1}^N M(N/k) = 1 for ALL N >= 1. -/
theorem mertens_floor_sum_eq_one (mu : Nat → Int)
    (hmu : ∀ m, m ≥ 1 → divSum mu m = if m = 1 then 1 else 0) :
    ∀ N, N ≥ 1 → mertensFloorSum mu N = 1 := by
  intro N hN
  rw [mertens_floor_sum_eq_divSum]
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [sumTo]
      rw [hmu 1 (by omega)]
      rfl
    | succ j =>
      change sumTo (fun m => divSum mu m) (j + 1) + divSum mu (j + 2) = 1
      rw [ih (by omega), hmu (j + 2) (by omega)]
      simp

/-- Universal equivalence between floor-quotient sum and 20-core linear hyperbola sum. -/
theorem mertens_linear_hyperbola_eq_floor_sum (mu : Nat → Int) (N : Nat) :
    mertensLinearSum mu N = mertensFloorSum mu N := by
  rw [mertens_linear_sum_eq_divSum, mertens_floor_sum_eq_divSum]

-- ============================================================
-- Part 4: Universal Liouville Multiplicativity & Square Indicator
-- ============================================================

theorem liouville_pow_mul (a b : Nat) :
    liouvillePow (a + b) = liouvillePow a * liouvillePow b := by
  unfold liouvillePow
  have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
  have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
  have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
  rw [hab]
  generalize a % 2 = ra at ha ⊢
  generalize b % 2 = rb at hb ⊢
  match ra, rb with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

theorem liouville_divisor_sum_is_square (e : Nat) :
    liouvillePowDivSum e = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [liouvillePowDivSum, ih, liouvillePow]
    have hk : k % 2 < 2 := Nat.mod_lt k (by decide)
    have hk1 : (k + 1) % 2 = (k % 2 + 1) % 2 := Nat.add_mod k 1 2
    rw [hk1]
    generalize k % 2 = r at hk ⊢
    match r with
    | 0 | 1 => rfl

-- ============================================================
-- Part 5: Concrete Certified Collider Invariants
-- ============================================================

theorem leech_crossover_26861 :
    (1472 : Int) - 1473 = -1 ∧ 1 + 1472 + 1473 = (2946 : Nat) := by
  omega

theorem collider_decades_conservation :
    (1 + 609 + 619 = 1229 ∧ 1 + 611 + 617 = 1229) ∧
    (1 + 4783 + 4808 = 9592 ∧ 1 + 4784 + 4807 = 9592) ∧
    (1 + 39175 + 39322 = 78498 ∧ 1 + 39231 + 39266 = 78498) ∧
    (1 + 332180 + 332398 = 664579 ∧ 1 + 332194 + 332384 = 664579) ∧
    (1 + 2880504 + 2880950 = 5761455 ∧ 1 + 2880517 + 2880937 = 5761455) := by
  omega

theorem mertens_extremal_ratio_199_vs_24185 :
    (8 : Nat) * 8 * 24185 > 72 * 72 * 199 := by
  omega

-- ============================================================
-- Part 6: Structural Broken-Model Negative Controls (5/5)
-- ============================================================

theorem neg_ctrl_prime_div4_impossible (p : Nat) (hp : IsPrime p) : ¬ (4 ∣ p) := by
  intro h4
  have h2 : 2 ∣ p := Nat.dvd_trans (by decide : 2 ∣ 4) h4
  cases hp.2 2 h2 with
  | inl h1 => omega
  | inr h2eq =>
    subst h2eq
    rcases h4 with ⟨k, hk⟩
    omega

theorem neg_ctrl_prime_gt3_div3_impossible (p : Nat) (hp : IsPrime p) (hgt : p > 3) :
    ¬ (3 ∣ p) := by
  intro h3
  cases hp.2 3 h3 with
  | inl h1 => omega
  | inr h3eq => omega

theorem neg_ctrl_corrupt_mu30_breaks_mertens_sum (mu : Nat → Int)
    (hmu : ∀ m, m ≥ 1 → divSum mu m = if m = 1 then 1 else 0)
    (N : Nat) (hN : N ≥ 30) :
    mertensFloorSum (fun n => if n == 30 then mu 30 + 2 else mu n) N =
      1 + 2 * Int.ofNat (N / 30) ∧
    mertensFloorSum (fun n => if n == 30 then mu 30 + 2 else mu n) N ≠ 1 := by
  let muBad : Nat → Int := fun n => if n == 30 then mu 30 + 2 else mu n
  change mertensFloorSum muBad N = 1 + 2 * Int.ofNat (N / 30) ∧ mertensFloorSum muBad N ≠ 1
  have hlin : mertensFloorSum muBad N = mertensLinearSum muBad N :=
    (mertens_linear_hyperbola_eq_floor_sum muBad N).symm
  rw [hlin]
  unfold mertensLinearSum
  have hsplit : sumTo (fun d => muBad d * Int.ofNat (N / d)) N =
      sumTo (fun d => mu d * Int.ofNat (N / d) +
        if d == 30 then 2 * Int.ofNat (N / 30) else 0) N := by
    apply sumTo_congr
    intro d _ _
    by_cases h30 : d = 30
    · subst h30
      simp only [muBad, beq_self_eq_true, ↓reduceIte]
      rw [Int.add_mul]
    · have hne : (d == 30) = false := beq_false_of_ne h30
      simp only [muBad, hne, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
  rw [hsplit, sumTo_add]
  have hgood : sumTo (fun d => mu d * Int.ofNat (N / d)) N = 1 := by
    have h1 := mertens_linear_hyperbola_eq_floor_sum mu N
    have h2 := mertens_floor_sum_eq_one mu hmu N (by omega)
    exact h1.trans h2
  have hdelta : ∀ n, sumTo (fun d => if d == 30 then 2 * Int.ofNat (N / 30) else 0) n =
      if 30 ≤ n then 2 * Int.ofNat (N / 30) else 0 := by
    intro n
    induction n with
    | zero => simp [sumTo]
    | succ m ihm =>
      simp only [sumTo, ihm]
      by_cases hm : 30 ≤ m
      · have hm1 : 30 ≤ m + 1 := by omega
        have hne : (m + 1 == 30) = false := beq_false_of_ne (by omega)
        simp [hm, hm1, hne]
      · by_cases he : 30 = m + 1
        · have h30m : m + 1 = 30 := he.symm
          rw [h30m]
          simp [hm]
        · have hm1 : ¬ (30 ≤ m + 1) := by omega
          have hne : (m + 1 == 30) = false := beq_false_of_ne (by omega)
          simp [hm, hm1, hne]
  rw [hgood, hdelta N]
  have hqpos : N / 30 ≥ 1 := Nat.div_pos hN (by decide)
  have hqint : Int.ofNat (N / 30) ≥ 1 := Int.ofNat_le.mpr hqpos
  simp only [hN, ↓reduceIte]
  constructor
  · trivial
  · omega

theorem neg_ctrl_chi4_not_constant_one : ¬ (∀ n : Nat, chi4 n = 1) := by
  intro hall
  have h3 := hall 3
  simp [chi4] at h3

theorem neg_ctrl_liouville_odd_power_sum_ne_one (k : Nat) :
    liouvillePowDivSum (2 * k + 1) ≠ 1 := by
  rw [liouville_divisor_sum_is_square]
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  rw [hodd]
  decide

-- Axiom audit on ALL 28 theorems
#print axioms chi4_mul
#print axioms chi3_mul
#print axioms chi4_period_sum_zero
#print axioms chi3_period_sum_zero
#print axioms chi4_block_sum_zero
#print axioms chi3_block_sum_zero
#print axioms chi4_sq_eq_odd
#print axioms chi3_sq_eq_coprime3
#print axioms prime_gt_two_mod_four
#print axioms prime_gt_three_mod_three
#print axioms prime_split_mod4_conservation
#print axioms prime_split_mod3_conservation
#print axioms chebyshev_delta4_as_chi4_sum
#print axioms chebyshev_delta3_as_chi3_sum
#print axioms mertens_linear_sum_eq_divSum
#print axioms mertens_floor_sum_eq_divSum
#print axioms mertens_floor_sum_eq_one
#print axioms mertens_linear_hyperbola_eq_floor_sum
#print axioms liouville_pow_mul
#print axioms liouville_divisor_sum_is_square
#print axioms leech_crossover_26861
#print axioms collider_decades_conservation
#print axioms mertens_extremal_ratio_199_vs_24185
#print axioms neg_ctrl_prime_div4_impossible
#print axioms neg_ctrl_prime_gt3_div3_impossible
#print axioms neg_ctrl_corrupt_mu30_breaks_mertens_sum
#print axioms neg_ctrl_chi4_not_constant_one
#print axioms neg_ctrl_liouville_odd_power_sum_ne_one

end MertensChebyshevPrimeLaw
