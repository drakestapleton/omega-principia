/-
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
experiments/galois_cyclotomic_17gon/GaloisCyclotomic17GonLaw.lean

Standalone Zero-Mathlib Lean 4 Formalization (0 sorry, 0 native_decide, core axioms only):
  Part 1: Elementary Primality, Bezout, Euclid's Lemma, Abstract Commutative Fields (`CommField`),
          and Exact Rational Field `RatQ := Quot RatEq`.
  Part 2: Universal Rational Root Theorem for General & Monic Integer Cubics over `RatQ`,
          Universal Mod-2 Cubic Irreducibility Obstruction, Prime Non-Squareness in `RatQ`,
          and Exact Non-Root Theorems for x^3-2, 8x^3-6x-1, x^3+x^2-2x-1, x^3-3x+1.
  Part 3: Quadratic Field Extensions `QuadExt K d`, Multiplicative Field Norm `qNorm`,
          Cubic Root Descent Theorem (`QuadExt.cubic_root_descent`), Inductive Arbitrary-Depth
          Quadratic Tower `QuadTower`, and Wantzel's 1837 Master Impossibility Theorem
          (`wantzel_1837_cubic_tower_obstruction`) with all 4 Classical Greek Corollaries.
  Part 4: Universal Gauss 1796 Constructibility of the Regular 17-gon (`P_17(x) = Q_+(x) * Q_-(x)`),
          Explicit Depth-3 `QuadTower` over `RatQ` with Norm-Certified Non-Square Discriminants
          (`17`, `8 - t`, `u^2 - 4w`), Real Discriminant Positivity, and Regular Pentagon Depth-1 Tower.
  Part 5: Exact Polynomial Ring `ZPoly`, Universal `zeta^n = 1` Cyclotomic Root-of-Unity Laws,
          Exact Cyclotomic Factorizations `prod_{d|n} Phi_d(x) = x^n - 1` for n = 1..20 and
          Non-Flat `Phi_105(x)` (`c_7 = c_41 = -2`), plus Reciprocal `Psi_n` Identities (n = 5,7,9,13,17).
  Part 6: Fermat Numbers `F_n = 2^(2^n) + 1`, Universal Product Recursion `F_n = 2 + prod_{k<n} F_k`,
          Goldbach's Universal Pairwise Coprimality Theorem (`gcd(F_m, F_n) = 1`),
          Unconditional Primality of `F_0..F_4`, and Euler's 1732 Composite Proof `F_5 = 641 * 6700417`.
  Part 7: 18 Formal Broken-Model Negative Control Theorems (`neg_ctrl_*`).
-/

namespace GaloisCyclotomic17GonLaw

/-! ### Part 1: Elementary Number Theory, `CommField`, and Exact `RatQ` -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Fast sound odd-step trial-division checker for odd numbers `≥ 3`. -/
def noOddDivFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noOddDivFrom n (d + 2) fuel'

def isOddPrimeCheck (n fuel : Nat) : Bool :=
  decide (3 ≤ n) && decide (n % 2 == 1) && noOddDivFrom n 3 fuel

theorem noOddDivFrom_sound :
    ∀ (fuel n d : Nat), noOddDivFrom n d fuel = true →
      d % 2 = 1 →
      ∀ k : Nat, d ≤ k → k < d + 2 * fuel → k % 2 = 1 → k * k ≤ n → ¬ (k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d _ _ k hdk hlt _ _
    omega
  | succ fuel' ih =>
    intro n d hok hdodd k hdk hlt hkodd hsq hdvd
    unfold noOddDivFrom at hok
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at hok
      by_cases hmod : (n % d == 0) = true
      · simp only [hmod, ↓reduceIte] at hok
        contradiction
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hkeq : k = d
        · subst hkeq
          have hm : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have : (n % k == 0) = true := by simp only [hm, beq_self_eq_true]
          exact hmod this
        · exact ih n (d + 2) hok (by omega) k (by omega) (by omega) hkodd hsq hdvd

theorem isOddPrimeCheck_sound (n fuel : Nat)
    (h : isOddPrimeCheck n fuel = true)
    (hfuel : n < (3 + 2 * fuel) * (3 + 2 * fuel)) : IsPrime n := by
  unfold isOddPrimeCheck at h
  have h1 : decide (3 ≤ n) = true := by
    cases hd : decide (3 ≤ n)
    · rw [hd] at h; contradiction
    · rfl
  rw [h1] at h
  have h2 : decide (n % 2 == 1) = true := by
    cases hd : decide (n % 2 == 1)
    · rw [hd] at h; contradiction
    · rfl
  rw [h2] at h
  have hnd : noOddDivFrom n 3 fuel = true := h
  have hge3 : 3 ≤ n := of_decide_eq_true h1
  have hodd : n % 2 = 1 := by
    have := of_decide_eq_true h2
    exact beq_iff_eq.mp this
  refine ⟨by omega, fun d hdvd => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; rcases hdvd with ⟨q, hq⟩; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        rcases hdvd with ⟨q, hq⟩
        have hq_ge2 : 2 ≤ q := by
          by_cases hq2 : 2 ≤ q
          · exact hq2
          · have : q = 0 ∨ q = 1 := by omega
            rcases this with rfl | rfl <;> omega
        have hd_odd : d % 2 = 1 := by
          by_cases he : d % 2 = 0
          · have : (d * q) % 2 = 0 := by rw [Nat.mul_mod, he]; simp only [Nat.zero_mul, Nat.zero_mod]
            omega
          · omega
        have hq_odd : q % 2 = 1 := by
          by_cases he : q % 2 = 0
          · have : (d * q) % 2 = 0 := by rw [Nat.mul_mod, he]; simp only [Nat.mul_zero, Nat.zero_mod]
            omega
          · omega
        have hd_ge3 : 3 ≤ d := by omega
        have hq_ge3 : 3 ≤ q := by omega
        by_cases hsq : d * d ≤ n
        · have hdlt : d < 3 + 2 * fuel := by
            by_cases hlt : d < 3 + 2 * fuel
            · exact hlt
            · have : (3 + 2 * fuel) * (3 + 2 * fuel) ≤ d * d :=
                Nat.mul_le_mul (by omega) (by omega)
              omega
          exact noOddDivFrom_sound fuel n 3 hnd (by decide) d hd_ge3 hdlt hd_odd hsq ⟨q, hq⟩
        · have hqd : q < d := by
            by_cases hlt : q < d
            · exact hlt
            · have : d * d ≤ d * q := Nat.mul_le_mul_left d (by omega)
              omega
          have hqsq : q * q ≤ n := by
            have : q * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
            omega
          have hqlt : q < 3 + 2 * fuel := by
            by_cases hlt : q < 3 + 2 * fuel
            · exact hlt
            · have : (3 + 2 * fuel) * (3 + 2 * fuel) ≤ q * q :=
                Nat.mul_le_mul (by omega) (by omega)
              omega
          exact noOddDivFrom_sound fuel n 3 hnd (by decide) q hq_ge3 hqlt hq_odd hqsq
            ⟨d, by rw [Nat.mul_comm]; exact hq⟩

/-- Extended Euclidean Bezout coefficients on `Nat` yielding `s * a + t * b = gcd a b`. -/
def bezoutNat : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let q : Int := (a / (b + 1) : Nat)
    let p := bezoutNat (b + 1) (a % (b + 1))
    (p.2, p.1 - q * p.2)
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

theorem bezoutNat_spec_aux : ∀ (n b a : Nat), b ≤ n →
    let p := bezoutNat a b
    p.1 * (a : Int) + p.2 * (b : Int) = (Nat.gcd a b : Int) := by
  intro n
  induction n with
  | zero =>
    intro b a hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp only [bezoutNat, Nat.gcd_zero_right, Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.one_mul]
  | succ n' ih =>
    intro b a hb
    cases b with
    | zero =>
      simp only [bezoutNat, Nat.gcd_zero_right, Int.ofNat_zero, Int.mul_zero, Int.add_zero, Int.one_mul]
    | succ b' =>
      have hlt : a % (b' + 1) ≤ n' := by
        have hmod : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
        omega
      have hrec := ih (a % (b' + 1)) (b' + 1) hlt
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : (a : Int) = ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) +
          ((a % (b' + 1) : Nat) : Int) := by
        have hnat := Nat.div_add_mod a (b' + 1)
        rw [Nat.mul_comm] at hnat
        omega
      unfold bezoutNat
      dsimp only
      rw [hgcd, ← hrec, hdiv]
      let s := (bezoutNat (b' + 1) (a % (b' + 1))).1
      let t := (bezoutNat (b' + 1) (a % (b' + 1))).2
      let q : Int := ((a / (b' + 1) : Nat) : Int)
      let r : Int := ((a % (b' + 1) : Nat) : Int)
      let bb : Int := ((b' + 1 : Nat) : Int)
      change t * (q * bb + r) + (s - q * t) * bb = s * bb + t * r
      rw [Int.mul_add, Int.sub_mul]
      have hcomm : t * (q * bb) = q * t * bb := by ac_rfl
      omega

theorem bezoutNat_spec (a b : Nat) :
    let p := bezoutNat a b
    p.1 * (a : Int) + p.2 * (b : Int) = (Nat.gcd a b : Int) :=
  bezoutNat_spec_aux b b a (Nat.le_refl b)

theorem nat_coprime_dvd_mul_right {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  rcases hdvd with ⟨k, hk⟩
  have hbez := bezoutNat_spec a b
  rw [hcop] at hbez
  let s := (bezoutNat a b).1
  let t := (bezoutNat a b).2
  have hbez' : s * (a : Int) + t * (b : Int) = 1 := hbez
  have hmul : (c : Int) = (a : Int) * (s * (c : Int) + t * (k : Int)) := by
    have hbc : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by
      have : ((b * c : Nat) : Int) = ((a * k : Nat) : Int) := congrArg Int.ofNat hk
      simpa only [Int.natCast_mul] using this
    have hstep : (s * (a : Int) + t * (b : Int)) * (c : Int) = (c : Int) := by
      rw [hbez', Int.one_mul]
    calc (c : Int) = (s * (a : Int) + t * (b : Int)) * (c : Int) := hstep.symm
      _ = s * (a : Int) * (c : Int) + t * ((b : Int) * (c : Int)) := by rw [Int.add_mul, Int.mul_assoc t]
      _ = s * (a : Int) * (c : Int) + t * ((a : Int) * (k : Int)) := by rw [hbc]
      _ = (a : Int) * (s * (c : Int)) + (a : Int) * (t * (k : Int)) := by
          have hleft : s * (a : Int) * (c : Int) = (a : Int) * (s * (c : Int)) := by ac_rfl
          have hright : t * ((a : Int) * (k : Int)) = (a : Int) * (t * (k : Int)) := by ac_rfl
          rw [hleft, hright]
      _ = (a : Int) * (s * (c : Int) + t * (k : Int)) := (Int.mul_add _ _ _).symm
  have hdvdInt : (a : Int) ∣ (c : Int) := ⟨s * (c : Int) + t * (k : Int), hmul⟩
  exact Int.ofNat_dvd.mp hdvdInt

theorem nat_coprime_mul_right {a b c : Nat}
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 := by
  have hga : Nat.gcd a (b * c) ∣ a := Nat.gcd_dvd_left a (b * c)
  have hgbc : Nat.gcd a (b * c) ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hgb1 : Nat.gcd (Nat.gcd a (b * c)) b = 1 := by
    have hd1 : Nat.gcd (Nat.gcd a (b * c)) b ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hga
    have hd2 : Nat.gcd (Nat.gcd a (b * c)) b ∣ b := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (Nat.gcd a (b * c)) b ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
    rw [hb] at hd3
    exact Nat.dvd_one.mp hd3
  have hgc : Nat.gcd a (b * c) ∣ c := nat_coprime_dvd_mul_right hgb1 hgbc
  have hg1 : Nat.gcd a (b * c) ∣ Nat.gcd a c := Nat.dvd_gcd hga hgc
  rw [hc] at hg1
  exact Nat.dvd_one.mp hg1

theorem nat_coprime_pow_right {a b : Nat} (h : Nat.gcd a b = 1) :
    ∀ k : Nat, Nat.gcd a (b ^ k) = 1 := by
  intro k
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.gcd_one_right]
  | succ k' ih =>
    rw [Nat.pow_succ]
    exact nat_coprime_mul_right ih h

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hg with h1 | hp_eq
  · exact Or.inr (nat_coprime_dvd_mul_right h1 hdvd)
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

/-- Abstract Commutative Field structure (zero-Mathlib). -/
structure CommField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace CommField

variable {K : Type} (f : CommField K)

instance instAssocAdd : Std.Associative f.add := ⟨f.add_assoc⟩
instance instCommAdd  : Std.Commutative f.add := ⟨f.add_comm⟩
instance instAssocMul : Std.Associative f.mul := ⟨f.mul_assoc⟩
instance instCommMul  : Std.Commutative f.mul := ⟨f.mul_comm⟩

def sub (a b : K) : K := f.add a (f.neg b)

def ofNat : Nat → K
  | 0 => f.zero
  | n + 1 => f.add (ofNat n) f.one

def ofInt : Int → K
  | Int.ofNat n => f.ofNat n
  | Int.negSucc n => f.neg (f.ofNat (n + 1))

def pow (x : K) : Nat → K
  | 0 => f.one
  | n + 1 => f.mul (pow x n) x

theorem add_zero (a : K) : f.add a f.zero = a := by
  rw [f.add_comm, f.zero_add]

theorem neg_add (a : K) : f.add (f.neg a) a = f.zero := by
  rw [f.add_comm, f.add_neg]

theorem mul_one (a : K) : f.mul a f.one = a := by
  rw [f.mul_comm, f.one_mul]

theorem right_distrib (a b c : K) : f.mul (f.add a b) c = f.add (f.mul a c) (f.mul b c) := by
  rw [f.mul_comm, f.left_distrib, f.mul_comm c a, f.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : f.add a b = f.add a c) : b = c := by
  have h1 := congrArg (f.add (f.neg a)) h
  rw [← f.add_assoc, ← f.add_assoc, f.neg_add, f.zero_add, f.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : f.mul a f.zero = f.zero := by
  have h : f.add (f.mul a f.zero) (f.mul a f.zero) = f.add (f.mul a f.zero) f.zero := by
    rw [← f.left_distrib, f.zero_add, f.add_zero]
  exact f.add_left_cancel h

theorem zero_mul (a : K) : f.mul f.zero a = f.zero := by
  rw [f.mul_comm, f.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : f.add a b = f.zero) : b = f.neg a := by
  have h1 : f.add a b = f.add a (f.neg a) := by rw [h, f.add_neg]
  exact f.add_left_cancel h1

theorem neg_zero : f.neg f.zero = f.zero := by
  symm
  exact f.neg_eq_of_add_eq_zero (f.zero_add f.zero)

theorem neg_neg (a : K) : f.neg (f.neg a) = a := by
  symm
  exact f.neg_eq_of_add_eq_zero (f.neg_add a)

theorem neg_add_distrib (a b : K) : f.neg (f.add a b) = f.add (f.neg a) (f.neg b) := by
  symm
  apply f.neg_eq_of_add_eq_zero
  have h : f.add (f.add a b) (f.add (f.neg a) (f.neg b)) =
      f.add (f.add a (f.neg a)) (f.add b (f.neg b)) := by ac_rfl
  rw [h, f.add_neg, f.add_neg, f.zero_add]

theorem mul_neg (a b : K) : f.mul a (f.neg b) = f.neg (f.mul a b) := by
  apply f.neg_eq_of_add_eq_zero
  rw [← f.left_distrib, f.add_neg, f.mul_zero]

theorem neg_mul (a b : K) : f.mul (f.neg a) b = f.neg (f.mul a b) := by
  rw [f.mul_comm, f.mul_neg, f.mul_comm]

theorem neg_mul_neg (a b : K) : f.mul (f.neg a) (f.neg b) = f.mul a b := by
  rw [f.neg_mul, f.mul_neg, f.neg_neg]

theorem inv_mul_cancel {a : K} (ha : a ≠ f.zero) : f.mul (f.inv a) a = f.one := by
  rw [f.mul_comm, f.mul_inv_cancel a ha]

theorem mul_eq_zero {a b : K} (h : f.mul a b = f.zero) : a = f.zero ∨ b = f.zero := by
  by_cases ha : a = f.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (f.mul (f.inv a)) h
    rw [← f.mul_assoc, f.inv_mul_cancel ha, f.one_mul, f.mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ f.zero) (hb : b ≠ f.zero) : f.mul a b ≠ f.zero := by
  intro h
  rcases f.mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem sub_eq_zero_iff (a b : K) : f.sub a b = f.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => f.add x b) h
    dsimp only [sub] at h1
    rw [f.add_assoc, f.neg_add, f.add_zero, f.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact f.add_neg a

theorem eq_neg_of_add_eq_zero {a b : K} (h : f.add a b = f.zero) : a = f.neg b := by
  rw [f.add_comm] at h
  exact f.neg_eq_of_add_eq_zero h

theorem ofNat_add (m n : Nat) : f.ofNat (m + n) = f.add (f.ofNat m) (f.ofNat n) := by
  induction n with
  | zero => simp only [Nat.add_zero, ofNat, f.add_zero]
  | succ n' ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, f.add_assoc]

theorem ofNat_mul (m n : Nat) : f.ofNat (m * n) = f.mul (f.ofNat m) (f.ofNat n) := by
  induction n with
  | zero => simp only [Nat.mul_zero, ofNat, f.mul_zero]
  | succ n' ih =>
    rw [Nat.mul_succ, f.ofNat_add, ih]
    simp only [ofNat]
    rw [f.left_distrib, f.mul_one]

theorem ofInt_zero : f.ofInt 0 = f.zero := rfl

theorem ofInt_one : f.ofInt 1 = f.one := by
  change f.add f.zero f.one = f.one
  exact f.zero_add f.one

theorem ofInt_neg (z : Int) : f.ofInt (-z) = f.neg (f.ofInt z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change f.ofInt 0 = f.neg f.zero
      rw [f.ofInt_zero, f.neg_zero]
    | succ n' => rfl
  | negSucc n =>
    change f.ofNat (n + 1) = f.neg (f.neg (f.ofNat (n + 1)))
    exact (f.neg_neg _).symm

theorem ofInt_sub_ofNat (m n : Nat) :
    f.ofInt ((m : Int) - (n : Int)) = f.sub (f.ofNat m) (f.ofNat n) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hsub : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [hsub]
    change f.ofNat (m - n) = f.add (f.ofNat m) (f.neg (f.ofNat n))
    conv => rhs; rw [hm, f.ofNat_add, f.add_assoc, f.add_neg, f.add_zero]
  · have hlt : m < n := Nat.lt_of_not_ge h
    have hn : n = m + ((n - m - 1) + 1) := by omega
    have hsub : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [hsub]
    change f.neg (f.ofNat (n - m - 1 + 1)) = f.add (f.ofNat m) (f.neg (f.ofNat n))
    conv => rhs; rw [hn, f.ofNat_add, f.neg_add_distrib, ← f.add_assoc, f.add_neg, f.zero_add]

theorem ofInt_add (a b : Int) : f.ofInt (a + b) = f.add (f.ofInt a) (f.ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change f.ofNat (m + n) = f.add (f.ofNat m) (f.ofNat n)
      exact f.ofNat_add m n
    | negSucc n =>
      have h : (Int.ofNat m) + (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + (-(n + 1 : Nat)) = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h, f.ofInt_sub_ofNat]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) + (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
        change (-(m + 1 : Nat)) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, f.ofInt_sub_ofNat]
      change f.add (f.ofNat n) (f.neg (f.ofNat (m + 1))) = f.add (f.neg (f.ofNat (m + 1))) (f.ofNat n)
      exact f.add_comm _ _
    | negSucc n =>
      have h : (Int.negSucc m) + (Int.negSucc n) = Int.negSucc (m + n + 1) := by
        change (-(m + 1 : Nat)) + (-(n + 1 : Nat)) = -((m + n + 1 + 1 : Nat) : Int); omega
      rw [h]
      change f.neg (f.ofNat (m + n + 1 + 1)) = f.add (f.neg (f.ofNat (m + 1))) (f.neg (f.ofNat (n + 1)))
      have heq : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [heq, f.ofNat_add, f.neg_add_distrib]

theorem ofInt_mul (a b : Int) : f.ofInt (a * b) = f.mul (f.ofInt a) (f.ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change f.ofNat (m * n) = f.mul (f.ofNat m) (f.ofNat n)
      exact f.ofNat_mul m n
    | negSucc n =>
      have h : (Int.ofNat m) * (Int.negSucc n) = -(((m * (n + 1) : Nat) : Int)) := by
        change (m : Int) * (-((n + 1 : Nat) : Int)) = -(((m * (n + 1) : Nat) : Int))
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, f.ofInt_neg]
      change f.neg (f.ofNat (m * (n + 1))) = f.mul (f.ofNat m) (f.neg (f.ofNat (n + 1)))
      rw [f.ofNat_mul, f.mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) * (Int.ofNat n) = -((((m + 1) * n : Nat) : Int)) := by
        change (-((m + 1 : Nat) : Int)) * (n : Int) = -((((m + 1) * n : Nat) : Int))
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, f.ofInt_neg]
      change f.neg (f.ofNat ((m + 1) * n)) = f.mul (f.neg (f.ofNat (m + 1))) (f.ofNat n)
      rw [f.ofNat_mul, f.neg_mul]
    | negSucc n =>
      have h : (Int.negSucc m) * (Int.negSucc n) = (((m + 1) * (n + 1) : Nat) : Int) := by
        change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      change f.ofNat ((m + 1) * (n + 1)) = f.mul (f.neg (f.ofNat (m + 1))) (f.neg (f.ofNat (n + 1)))
      rw [f.ofNat_mul, f.neg_mul_neg]

end CommField

/-- Exact rational representation `(num, den)` with `0 < den`. -/
structure RatRep where
  num : Int
  den : Nat
  hden : 0 < den

/-- Rational equivalence relation `a/b = c/d ↔ a*d = c*b`. -/
def RatEq (x y : RatRep) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

/-- The exact field of rational numbers `ℚ` constructed as a quotient. -/
def RatQ : Type := Quot RatEq

def ratMk (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  Quot.mk RatEq ⟨n, d, hd⟩

def ratOfInt (z : Int) : RatQ :=
  ratMk z 1 Nat.zero_lt_one

theorem ratEq_sound {x y : RatRep} (h : RatEq x y) : Quot.mk RatEq x = Quot.mk RatEq y :=
  Quot.sound h

theorem ratEq_exact {x y : RatRep} (h : Quot.mk RatEq x = Quot.mk RatEq y) : RatEq x y := by
  let P : RatQ → Prop := Quot.lift (fun z => RatEq x z) (by
    intro a b hab
    apply propext
    constructor
    · intro hxa
      unfold RatEq at *
      have h1 : x.num * (b.den : Int) * (a.den : Int) = b.num * (x.den : Int) * (a.den : Int) := by
        calc x.num * (b.den : Int) * (a.den : Int)
            = (x.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
          _ = (a.num * (x.den : Int)) * (b.den : Int) := by rw [hxa]
          _ = (a.num * (b.den : Int)) * (x.den : Int) := by ac_rfl
          _ = (b.num * (a.den : Int)) * (x.den : Int) := by rw [hab]
          _ = b.num * (x.den : Int) * (a.den : Int) := by ac_rfl
      have ha0 : (a.den : Int) ≠ 0 := by have := a.hden; omega
      exact Int.eq_of_mul_eq_mul_right ha0 h1
    · intro hxb
      unfold RatEq at *
      have h1 : x.num * (a.den : Int) * (b.den : Int) = a.num * (x.den : Int) * (b.den : Int) := by
        calc x.num * (a.den : Int) * (b.den : Int)
            = (x.num * (b.den : Int)) * (a.den : Int) := by ac_rfl
          _ = (b.num * (x.den : Int)) * (a.den : Int) := by rw [hxb]
          _ = (b.num * (a.den : Int)) * (x.den : Int) := by ac_rfl
          _ = (a.num * (b.den : Int)) * (x.den : Int) := by rw [hab]
          _ = a.num * (x.den : Int) * (b.den : Int) := by ac_rfl
      have hb0 : (b.den : Int) ≠ 0 := by have := b.hden; omega
      exact Int.eq_of_mul_eq_mul_right hb0 h1)
  have hpx : P (Quot.mk RatEq x) := rfl
  rw [h] at hpx
  exact hpx

private def ratRepAdd (x y : RatRep) : RatRep :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.hden y.hden⟩

private def ratRepNeg (x : RatRep) : RatRep :=
  ⟨-x.num, x.den, x.hden⟩

private def ratRepMul (x y : RatRep) : RatRep :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

private def ratRepInv (x : RatRep) : RatRep :=
  if h : x.num > 0 then ⟨(x.den : Int), x.num.natAbs, by omega⟩
  else if h2 : x.num < 0 then ⟨-(x.den : Int), x.num.natAbs, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

private theorem ratAdd_wd_left (x x' y : RatRep) (hx : RatEq x x') :
    RatEq (ratRepAdd x y) (ratRepAdd x' y) := by
  unfold RatEq ratRepAdd at *
  dsimp only
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : x.num * (y.den : Int) * ((x'.den : Int) * (y.den : Int)) =
      x'.num * (y.den : Int) * ((x.den : Int) * (y.den : Int)) := by
    calc x.num * (y.den : Int) * ((x'.den : Int) * (y.den : Int))
        = (x.num * (x'.den : Int)) * ((y.den : Int) * (y.den : Int)) := by ac_rfl
      _ = (x'.num * (x.den : Int)) * ((y.den : Int) * (y.den : Int)) := by rw [hx]
      _ = x'.num * (y.den : Int) * ((x.den : Int) * (y.den : Int)) := by ac_rfl
  have h2 : y.num * (x.den : Int) * ((x'.den : Int) * (y.den : Int)) =
      y.num * (x'.den : Int) * ((x.den : Int) * (y.den : Int)) := by ac_rfl
  rw [h1, h2]

private theorem ratAdd_wd_right (x y y' : RatRep) (hy : RatEq y y') :
    RatEq (ratRepAdd x y) (ratRepAdd x y') := by
  have hcomm : ∀ a b, RatEq (ratRepAdd a b) (ratRepAdd b a) := by
    intro a b
    unfold RatEq ratRepAdd; dsimp only
    rw [Int.add_comm, Nat.mul_comm a.den b.den]
  have h1 : Quot.mk RatEq (ratRepAdd x y) = Quot.mk RatEq (ratRepAdd y x) := ratEq_sound (hcomm x y)
  have h2 : Quot.mk RatEq (ratRepAdd y x) = Quot.mk RatEq (ratRepAdd y' x) := ratEq_sound (ratAdd_wd_left y y' x hy)
  have h3 : Quot.mk RatEq (ratRepAdd y' x) = Quot.mk RatEq (ratRepAdd x y') := ratEq_sound (hcomm y' x)
  exact ratEq_exact (h1.trans (h2.trans h3))

def ratAdd : RatQ → RatQ → RatQ :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk RatEq (ratRepAdd x y))
      (fun y y' hy => ratEq_sound (ratAdd_wd_right x y y' hy)))
    (fun x x' hx => by
      funext q
      induction q using Quot.ind with
      | _ y => exact ratEq_sound (ratAdd_wd_left x x' y hx))

def ratNeg : RatQ → RatQ :=
  Quot.lift (fun x => Quot.mk RatEq (ratRepNeg x)) (by
    intro x y hxy
    apply ratEq_sound
    unfold RatEq ratRepNeg at *; dsimp only
    rw [Int.neg_mul, Int.neg_mul, hxy])

private theorem ratMul_wd_left (x x' y : RatRep) (hx : RatEq x x') :
    RatEq (ratRepMul x y) (ratRepMul x' y) := by
  unfold RatEq ratRepMul at *; dsimp only
  simp only [Int.natCast_mul]
  calc x.num * y.num * ((x'.den : Int) * (y.den : Int))
      = (x.num * (x'.den : Int)) * (y.num * (y.den : Int)) := by ac_rfl
    _ = (x'.num * (x.den : Int)) * (y.num * (y.den : Int)) := by rw [hx]
    _ = x'.num * y.num * ((x.den : Int) * (y.den : Int)) := by ac_rfl

private theorem ratMul_wd_right (x y y' : RatRep) (hy : RatEq y y') :
    RatEq (ratRepMul x y) (ratRepMul x y') := by
  have hcomm : ∀ a b, RatEq (ratRepMul a b) (ratRepMul b a) := by
    intro a b
    unfold RatEq ratRepMul; dsimp only
    rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]
  have h1 := ratEq_sound (hcomm x y)
  have h2 := ratEq_sound (ratMul_wd_left y y' x hy)
  have h3 := ratEq_sound (hcomm y' x)
  exact ratEq_exact (h1.trans (h2.trans h3))

def ratMul : RatQ → RatQ → RatQ :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk RatEq (ratRepMul x y))
      (fun y y' hy => ratEq_sound (ratMul_wd_right x y y' hy)))
    (fun x x' hx => by
      funext q
      induction q using Quot.ind with
      | _ y => exact ratEq_sound (ratMul_wd_left x x' y hx))

private theorem ratRepInv_spec (x : RatRep) (hx : x.num ≠ 0) :
    (ratRepInv x).num * x.num = (x.den : Int) * ((ratRepInv x).den : Int) := by
  unfold ratRepInv
  by_cases hpos : x.num > 0
  · simp only [hpos, ↓reduceDIte]
    have habs : (x.num.natAbs : Int) = x.num := by omega
    rw [habs]
  · simp only [hpos, ↓reduceDIte]
    have hneg : x.num < 0 := by omega
    simp only [hneg, ↓reduceDIte]
    have habs : (x.num.natAbs : Int) = -x.num := by omega
    rw [habs, Int.neg_mul, Int.mul_neg]

def ratInv : RatQ → RatQ :=
  Quot.lift (fun x => Quot.mk RatEq (ratRepInv x)) (by
    intro x y hxy
    apply ratEq_sound
    unfold RatEq at hxy
    by_cases hx0 : x.num = 0
    · have hy0 : y.num = 0 := by
        rw [hx0, Int.zero_mul] at hxy
        have hxd : (x.den : Int) ≠ 0 := by have := x.hden; omega
        rcases Int.mul_eq_zero.mp hxy.symm with h | h
        · exact h
        · exact absurd h hxd
      unfold ratRepInv
      have h1 : ¬ (x.num > 0) := by omega
      have h2 : ¬ (x.num < 0) := by omega
      have h3 : ¬ (y.num > 0) := by omega
      have h4 : ¬ (y.num < 0) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      rfl
    · have hy0 : y.num ≠ 0 := by
        intro h
        rw [h, Int.zero_mul] at hxy
        have hyd : (y.den : Int) ≠ 0 := by have := y.hden; omega
        rcases Int.mul_eq_zero.mp hxy with hx' | hy'
        · exact hx0 hx'
        · exact hyd hy'
      have hix := ratRepInv_spec x hx0
      have hiy := ratRepInv_spec y hy0
      unfold RatEq
      have hprod : (ratRepInv x).num * ((ratRepInv y).den : Int) * (x.num * y.num) =
          (ratRepInv y).num * ((ratRepInv x).den : Int) * (x.num * y.num) := by
        calc (ratRepInv x).num * ((ratRepInv y).den : Int) * (x.num * y.num)
            = ((ratRepInv x).num * x.num) * (((ratRepInv y).den : Int) * y.num) := by ac_rfl
          _ = ((x.den : Int) * ((ratRepInv x).den : Int)) * (((ratRepInv y).den : Int) * y.num) := by rw [hix]
          _ = (y.num * (x.den : Int)) * (((ratRepInv x).den : Int) * ((ratRepInv y).den : Int)) := by ac_rfl
          _ = (x.num * (y.den : Int)) * (((ratRepInv x).den : Int) * ((ratRepInv y).den : Int)) := by rw [← hxy]
          _ = ((y.den : Int) * ((ratRepInv y).den : Int)) * (((ratRepInv x).den : Int) * x.num) := by ac_rfl
          _ = ((ratRepInv y).num * y.num) * (((ratRepInv x).den : Int) * x.num) := by rw [← hiy]
          _ = (ratRepInv y).num * ((ratRepInv x).den : Int) * (x.num * y.num) := by ac_rfl
      have hxy0 : x.num * y.num ≠ 0 := by
        intro h0
        rcases Int.mul_eq_zero.mp h0 with h | h
        · exact hx0 h
        · exact hy0 h
      exact Int.eq_of_mul_eq_mul_right hxy0 hprod)

/-- The exact field `ℚ = RatQ`. -/
def ratQField : CommField RatQ where
  zero := ratOfInt 0
  one := ratOfInt 1
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  add_assoc := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply ratEq_sound
    unfold RatEq ratRepAdd; dsimp only
    simp only [Int.natCast_mul, Int.add_mul, Nat.mul_assoc]
    have h1 : x.num * (y.den : Int) * (z.den : Int) = x.num * ((y.den : Int) * (z.den : Int)) := by ac_rfl
    have h2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
    have h3 : z.num * ((x.den : Int) * (y.den : Int)) = z.num * (y.den : Int) * (x.den : Int) := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc]
  add_comm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply ratEq_sound
    unfold RatEq ratRepAdd; dsimp only
    rw [Int.add_comm, Nat.mul_comm x.den y.den]
  zero_add := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply ratEq_sound
    unfold RatEq ratRepAdd; dsimp only
    simp only [Int.zero_mul, Int.zero_add, Nat.one_mul, Int.ofNat_one, Int.mul_one]
  add_neg := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply ratEq_sound
    unfold RatEq ratRepAdd ratRepNeg; dsimp only
    simp only [Int.neg_mul, Int.add_right_neg, Int.zero_mul]
  mul_assoc := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply ratEq_sound
    unfold RatEq ratRepMul; dsimp only
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den]
  mul_comm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply ratEq_sound
    unfold RatEq ratRepMul; dsimp only
    rw [Int.mul_comm x.num y.num, Nat.mul_comm x.den y.den]
  one_mul := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply ratEq_sound
    unfold RatEq ratRepMul; dsimp only
    simp only [Int.one_mul, Nat.one_mul]
  left_distrib := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply ratEq_sound
    unfold RatEq ratRepAdd ratRepMul; dsimp only
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have hL1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
        x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have hL2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
        x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    rw [hL1, hL2]
  one_ne_zero := by
    intro h
    have heq := ratEq_exact h
    unfold RatEq at heq; dsimp only at heq
    omega
  mul_inv_cancel := by
    intro a
    induction a using Quot.ind with | _ x =>
    intro hx
    have hx0 : x.num ≠ 0 := by
      intro h0
      apply hx
      apply ratEq_sound
      unfold RatEq; dsimp only
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply ratEq_sound
    unfold RatEq ratRepMul; dsimp only
    simp only [Int.one_mul, Int.natCast_mul, Int.ofNat_one, Int.mul_one]
    have hsp := ratRepInv_spec x hx0
    rw [Int.mul_comm x.num (ratRepInv x).num, hsp]

private theorem ratQField_ofNat_eq (n : Nat) : ratQField.ofNat n = ratOfInt (n : Int) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change ratAdd (ratQField.ofNat n') (ratOfInt 1) = ratOfInt ((n' + 1 : Nat) : Int)
    rw [ih]
    apply ratEq_sound; unfold RatEq ratRepAdd; dsimp only; omega

theorem ratQField_ofInt_eq (z : Int) : ratQField.ofInt z = ratOfInt z := by
  cases z with
  | ofNat n => exact ratQField_ofNat_eq n
  | negSucc n =>
    change ratNeg (ratQField.ofNat (n + 1)) = ratOfInt (Int.negSucc n)
    rw [ratQField_ofNat_eq (n + 1)]
    apply ratEq_sound; unfold RatEq ratRepNeg; dsimp only
    change -((n + 1 : Nat) : Int) * 1 = (-(n + 1 : Nat) : Int) * 1
    omega

theorem ratOfInt_injective {a b : Int} (h : ratOfInt a = ratOfInt b) : a = b := by
  have heq := ratEq_exact h
  unfold RatEq at heq; dsimp only at heq; omega

theorem ratQ_two_ne_zero : ratQField.add ratQField.one ratQField.one ≠ ratQField.zero := by
  intro h
  have h2 : ratOfInt 2 = ratOfInt 0 := by
    rw [← ratQField_ofInt_eq 2, ← ratQField_ofInt_eq 0]
    exact h
  have := ratOfInt_injective h2
  omega

/-! ### Part 2: Universal Rational Root Theorem & Wantzel Cubic Non-Roots over `ℚ` -/

/-- General cubic evaluation `a*x^3 + b*x^2 + c*x + e` in any `CommField K`. -/
def evalCubic {K : Type} (f : CommField K) (a b c e x : K) : K :=
  let x2 := f.mul x x
  let x3 := f.mul x2 x
  f.add (f.add (f.add (f.mul a x3) (f.mul b x2)) (f.mul c x)) e

/-- Homogeneous integer cubic evaluation `a*p^3 + b*p^2*d + c*p*d^2 + e*d^3`. -/
def evalCubicInt (a b c e p d : Int) : Int :=
  a * (p * p * p) + b * (p * p * d) + c * (p * d * d) + e * (d * d * d)

theorem ratQ_exists_reduced (q : RatQ) :
    ∃ (p : Int) (d : Nat) (hd : 0 < d), Nat.gcd p.natAbs d = 1 ∧ q = ratMk p d hd := by
  induction q using Quot.ind with | _ x =>
  let g := Nat.gcd x.num.natAbs x.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.num.natAbs x.hden
  have hg_num : g ∣ x.num.natAbs := Nat.gcd_dvd_left x.num.natAbs x.den
  have hg_den : g ∣ x.den := Nat.gcd_dvd_right x.num.natAbs x.den
  let d := x.den / g
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd x.hden hg_den) hg_pos
  have hdg : d * g = x.den := Nat.div_mul_cancel hg_den
  let p : Int := x.num / (g : Int)
  have hpg : p * (g : Int) = x.num := Int.ediv_mul_cancel (Int.ofNat_dvd_left.mpr hg_num)
  have hpabs : p.natAbs * g = x.num.natAbs := by
    have h := congrArg Int.natAbs hpg
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  have hcop : Nat.gcd p.natAbs d = 1 := by
    have hmul : Nat.gcd (p.natAbs * g) (d * g) = Nat.gcd p.natAbs d * g :=
      Nat.gcd_mul_right p.natAbs g d
    rw [hpabs, hdg] at hmul
    have h1 : 1 * g = Nat.gcd p.natAbs d * g := by rw [Nat.one_mul]; exact hmul
    exact (Nat.eq_of_mul_eq_mul_right hg_pos h1).symm
  refine ⟨p, d, hd_pos, hcop, ?_⟩
  apply ratEq_sound
  unfold RatEq; dsimp only
  calc x.num * (d : Int) = (p * (g : Int)) * (d : Int) := by rw [hpg]
    _ = p * ((d : Int) * (g : Int)) := by ac_rfl
    _ = p * ((d * g : Nat) : Int) := by rw [Int.natCast_mul]
    _ = p * (x.den : Int) := by rw [hdg]

theorem evalCubic_ratQ_eq_zero_iff (a b c e p : Int) (d : Nat) (hd : 0 < d) :
    evalCubic ratQField (ratOfInt a) (ratOfInt b) (ratOfInt c) (ratOfInt e) (ratMk p d hd) =
      ratQField.zero ↔ evalCubicInt a b c e p d = 0 := by
  have hnum : evalCubic ratQField (ratOfInt a) (ratOfInt b) (ratOfInt c) (ratOfInt e) (ratMk p d hd) =
      ratMk (evalCubicInt a b c e p d) (d * d * d) (Nat.mul_pos (Nat.mul_pos hd hd) hd) := by
    apply ratEq_sound
    unfold RatEq evalCubicInt ratRepAdd ratRepMul; dsimp only
    simp only [Int.natCast_mul, Nat.mul_one, Nat.one_mul, Int.ofNat_one, Int.mul_one, Int.add_mul]
    have s1 : a * (p * p * p) * ((d : Int) * (d : Int)) * (d : Int) * ((d : Int) * (d : Int) * (d : Int)) =
        a * (p * p * p) * ((d : Int) * (d : Int) * (d : Int) * ((d : Int) * (d : Int)) * (d : Int)) := by ac_rfl
    have s2 : b * (p * p) * ((d : Int) * (d : Int) * (d : Int)) * (d : Int) * ((d : Int) * (d : Int) * (d : Int)) =
        b * (p * p * (d : Int)) * ((d : Int) * (d : Int) * (d : Int) * ((d : Int) * (d : Int)) * (d : Int)) := by ac_rfl
    have s3 : c * p * ((d : Int) * (d : Int) * (d : Int) * ((d : Int) * (d : Int))) * ((d : Int) * (d : Int) * (d : Int)) =
        c * (p * (d : Int) * (d : Int)) * ((d : Int) * (d : Int) * (d : Int) * ((d : Int) * (d : Int)) * (d : Int)) := by ac_rfl
    have s4 : e * ((d : Int) * (d : Int) * (d : Int) * ((d : Int) * (d : Int)) * (d : Int)) * ((d : Int) * (d : Int) * (d : Int)) =
        e * ((d : Int) * (d : Int) * (d : Int)) * ((d : Int) * (d : Int) * (d : Int) * ((d : Int) * (d : Int)) * (d : Int)) := by ac_rfl
    rw [s1, s2, s3, s4]
  rw [hnum]
  constructor
  · intro hz
    have heq := ratEq_exact hz
    unfold RatEq at heq; dsimp only at heq
    have hd3 : ((d * d * d : Nat) : Int) ≠ 0 := by
      have : 0 < d * d * d := Nat.mul_pos (Nat.mul_pos hd hd) hd
      omega
    omega
  · intro hz
    apply ratEq_sound
    unfold RatEq; dsimp only
    rw [hz]; omega

/-- **Universal Rational Root Theorem (Degree 3):**
    Any rational root `q` of `a x^3 + b x^2 + c x + e = 0` reduces to
    coprime `p / d` (`d > 0`) with `p ∣ e` and `d ∣ a`. -/
theorem universal_rational_root_theorem_cubic (a b c e : Int) (q : RatQ)
    (hroot : evalCubic ratQField (ratOfInt a) (ratOfInt b) (ratOfInt c) (ratOfInt e) q =
      ratQField.zero) :
    ∃ (p : Int) (d : Nat), 0 < d ∧ Nat.gcd p.natAbs d = 1 ∧
      p ∣ e ∧ (d : Int) ∣ a ∧ evalCubicInt a b c e p d = 0 := by
  rcases ratQ_exists_reduced q with ⟨p, d, hd, hcop, rfl⟩
  have hhom : evalCubicInt a b c e p d = 0 :=
    (evalCubic_ratQ_eq_zero_iff a b c e p d hd).mp hroot
  have hpe : p ∣ e := by
    have hmul : p * (a * (p * p) + b * (p * (d : Int)) + c * ((d : Int) * (d : Int))) =
        -(e * ((d : Int) * (d : Int) * (d : Int))) := by
      unfold evalCubicInt at hhom
      have h1 : a * (p * p * p) + b * (p * p * (d : Int)) + c * (p * (d : Int) * (d : Int)) =
          p * (a * (p * p) + b * (p * (d : Int)) + c * ((d : Int) * (d : Int))) := by
        simp only [Int.mul_add]
        have t1 : a * (p * p * p) = p * (a * (p * p)) := by ac_rfl
        have t2 : b * (p * p * (d : Int)) = p * (b * (p * (d : Int))) := by ac_rfl
        have t3 : c * (p * (d : Int) * (d : Int)) = p * (c * ((d : Int) * (d : Int))) := by ac_rfl
        rw [t1, t2, t3]
      omega
    have hdvd_nat : p.natAbs ∣ (d ^ 3) * e.natAbs := by
      have h1 : p ∣ e * ((d : Int) * (d : Int) * (d : Int)) := by
        refine ⟨-(a * (p * p) + b * (p * (d : Int)) + c * ((d : Int) * (d : Int))), ?_⟩
        rw [Int.mul_neg, hmul, Int.neg_neg]
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h2
      have hpow : d * d * d = d ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [hpow, Nat.mul_comm e.natAbs (d ^ 3)] at h2
      exact h2
    exact Int.natAbs_dvd_natAbs.mp (nat_coprime_dvd_mul_right (nat_coprime_pow_right hcop 3) hdvd_nat)
  have hda : (d : Int) ∣ a := by
    have hmul : (d : Int) * (b * (p * p) + c * (p * (d : Int)) + e * ((d : Int) * (d : Int))) =
        -(a * (p * p * p)) := by
      unfold evalCubicInt at hhom
      have h1 : b * (p * p * (d : Int)) + c * (p * (d : Int) * (d : Int)) + e * ((d : Int) * (d : Int) * (d : Int)) =
          (d : Int) * (b * (p * p) + c * (p * (d : Int)) + e * ((d : Int) * (d : Int))) := by
        simp only [Int.mul_add]
        have t1 : b * (p * p * (d : Int)) = (d : Int) * (b * (p * p)) := by ac_rfl
        have t2 : c * (p * (d : Int) * (d : Int)) = (d : Int) * (c * (p * (d : Int))) := by ac_rfl
        have t3 : e * ((d : Int) * (d : Int) * (d : Int)) = (d : Int) * (e * ((d : Int) * (d : Int))) := by ac_rfl
        rw [t1, t2, t3]
      omega
    have hdvd_nat : d ∣ (p.natAbs ^ 3) * a.natAbs := by
      have h1 : (d : Int) ∣ a * (p * p * p) := by
        refine ⟨-(b * (p * p) + c * (p * (d : Int)) + e * ((d : Int) * (d : Int))), ?_⟩
        rw [Int.mul_neg, hmul, Int.neg_neg]
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h2
      have hpow : p.natAbs * p.natAbs * p.natAbs = p.natAbs ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [hpow, Nat.mul_comm a.natAbs (p.natAbs ^ 3)] at h2
      exact h2
    have hcop' : Nat.gcd d p.natAbs = 1 := by rw [Nat.gcd_comm]; exact hcop
    exact Int.ofNat_dvd_left.mpr (nat_coprime_dvd_mul_right (nat_coprime_pow_right hcop' 3) hdvd_nat)
  exact ⟨p, d, hd, hcop, hpe, hda, hhom⟩

/-- Every rational root of a monic integer cubic is an integer dividing the constant term. -/
theorem universal_monic_rational_root_is_int (b c e : Int) (q : RatQ)
    (hroot : evalCubic ratQField (ratOfInt 1) (ratOfInt b) (ratOfInt c) (ratOfInt e) q =
      ratQField.zero) :
    ∃ p : Int, p ∣ e ∧ p * p * p + b * (p * p) + c * p + e = 0 := by
  rcases universal_rational_root_theorem_cubic 1 b c e q hroot with ⟨p, d, _, _, hpe, hda, hhom⟩
  have hd1 : d = 1 := Nat.dvd_one.mp (Int.ofNat_dvd.mp hda)
  subst hd1
  unfold evalCubicInt at hhom
  simp only [Int.ofNat_one, Int.one_mul, Int.mul_one] at hhom
  exact ⟨p, hpe, hhom⟩

/-- **Universal Mod-2 Cubic Irreducibility Obstruction:**
    Any monic cubic `x^3 + b x^2 + c x + e` with `e` odd and `1 + b + c + e` odd has NO root in `ℚ`. -/
theorem universal_mod2_monic_cubic_no_rat_root (b c e : Int)
    (h0 : e % 2 ≠ 0) (h1 : (1 + b + c + e) % 2 ≠ 0) :
    ∀ q : RatQ, evalCubic ratQField (ratOfInt 1) (ratOfInt b) (ratOfInt c) (ratOfInt e) q ≠
      ratQField.zero := by
  intro q hroot
  rcases universal_monic_rational_root_is_int b c e q hroot with ⟨p, _, heq⟩
  have hmod : (p * p * p + b * (p * p) + c * p + e) % 2 = 0 := by rw [heq]; rfl
  have hp2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases hp2 with hpe | hpo
  · have hpp : (p * p) % 2 = 0 := by rw [Int.mul_emod, hpe]; rfl
    have hppp : (p * p * p) % 2 = 0 := by rw [Int.mul_emod, hpp, hpe]; rfl
    have hbp : (b * (p * p)) % 2 = 0 := by rw [Int.mul_emod, hpp]; simp only [Int.mul_zero, Int.zero_emod]
    have hcp : (c * p) % 2 = 0 := by rw [Int.mul_emod, hpe]; simp only [Int.mul_zero, Int.zero_emod]
    omega
  · have hpp : (p * p) % 2 = 1 := by rw [Int.mul_emod, hpo]; rfl
    have hppp : (p * p * p) % 2 = 1 := by rw [Int.mul_emod, hpp, hpo]; rfl
    have hbp : (b * (p * p)) % 2 = b % 2 := by rw [Int.mul_emod, hpp, Int.mul_one, Int.emod_emod]
    have hcp : (c * p) % 2 = c % 2 := by rw [Int.mul_emod, hpo, Int.mul_one, Int.emod_emod]
    omega

/-- `x^3 - 2 = 0` has no rational root (Delian cube doubling). -/
theorem cube_two_no_rat_root :
    ∀ q : RatQ, evalCubic ratQField (ratOfInt 1) (ratOfInt 0) (ratOfInt 0) (ratOfInt (-2)) q ≠
      ratQField.zero := by
  intro q hroot
  rcases universal_monic_rational_root_is_int 0 0 (-2) q hroot with ⟨p, hp2, heq⟩
  have hlt : p.natAbs ≤ 2 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hp2)
  have hcases : p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega

/-- `8 x^3 - 6 x - 1 = 0` has no rational root (`cos 20°` trisection of `60°`). -/
theorem trisect_60_no_rat_root :
    ∀ q : RatQ, evalCubic ratQField (ratOfInt 8) (ratOfInt 0) (ratOfInt (-6)) (ratOfInt (-1)) q ≠
      ratQField.zero := by
  intro q hroot
  rcases universal_rational_root_theorem_cubic 8 0 (-6) (-1) q hroot with ⟨p, d, _, _, hp1, hd8, hhom⟩
  unfold evalCubicInt at hhom
  have hp_cases : p = 1 ∨ p = -1 := by
    have h1 := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hp1)
    omega
  have hd_nat : d ∣ 8 := Int.ofNat_dvd.mp hd8
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
    rcases hd_nat with ⟨k, hk⟩
    have hd_le : d ≤ 8 := Nat.le_of_dvd (by decide) ⟨k, hk⟩
    have hk_le : k ≤ 8 := Nat.le_of_dvd (by decide) ⟨d, by rw [Nat.mul_comm]; exact hk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hp_cases with rfl | rfl <;> rcases hd_cases with rfl | rfl | rfl | rfl <;> omega

/-- `x^3 + x^2 - 2 x - 1 = 0` has no rational root (regular 7-gon). -/
theorem heptagon_cubic_no_rat_root :
    ∀ q : RatQ, evalCubic ratQField (ratOfInt 1) (ratOfInt 1) (ratOfInt (-2)) (ratOfInt (-1)) q ≠
      ratQField.zero :=
  universal_mod2_monic_cubic_no_rat_root 1 (-2) (-1) (by decide) (by decide)

/-- `x^3 - 3 x + 1 = 0` has no rational root (regular 9-gon). -/
theorem nonagon_cubic_no_rat_root :
    ∀ q : RatQ, evalCubic ratQField (ratOfInt 1) (ratOfInt 0) (ratOfInt (-3)) (ratOfInt 1) q ≠
      ratQField.zero :=
  universal_mod2_monic_cubic_no_rat_root 0 (-3) 1 (by decide) (by decide)

/-- **Universal Irrationality of `√p` for Every Prime `p`:** no `q ∈ ℚ` satisfies `q^2 = p`. -/
theorem not_sq_in_ratQ_of_prime (p : Nat) (hp : IsPrime p) :
    ∀ q : RatQ, ratQField.mul q q ≠ ratOfInt p := by
  intro q hsq
  rcases ratQ_exists_reduced q with ⟨a, b, _, hcop, rfl⟩
  have heq := ratEq_exact hsq
  unfold RatEq ratRepMul at heq; dsimp only at heq
  simp only [Int.natCast_mul] at heq
  have hnat : a.natAbs * a.natAbs = p * (b * b) := by
    have h1 := congrArg Int.natAbs heq
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_one] at h1
    exact h1
  have hpa : p ∣ a.natAbs := by
    rcases prime_dvd_mul_nat hp ⟨b * b, hnat⟩ with h | h <;> exact h
  rcases hpa with ⟨k, hk⟩
  have hpb2 : p * (b * b) = p * (p * (k * k)) := by
    calc p * (b * b) = a.natAbs * a.natAbs := hnat.symm
      _ = (p * k) * (p * k) := by rw [hk]
      _ = p * (p * (k * k)) := by ac_rfl
  have hp_pos : 0 < p := by have := hp.1; omega
  have hb2 : b * b = p * (k * k) := Nat.eq_of_mul_eq_mul_left hp_pos hpb2
  have hpb : p ∣ b := by
    rcases prime_dvd_mul_nat hp ⟨k * k, hb2⟩ with h | h <;> exact h
  have hpg : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd ⟨k, hk⟩ hpb
  rw [hcop] at hpg
  have hp1 := Nat.dvd_one.mp hpg
  have := hp.1; omega

theorem prime_5 : IsPrime 5 := isOddPrimeCheck_sound 5 3 (by decide) (by decide)
theorem prime_17 : IsPrime 17 := isOddPrimeCheck_sound 17 3 (by decide) (by decide)

theorem not_sq_5_ratQ : ∀ q : RatQ, ratQField.mul q q ≠ ratOfInt 5 :=
  not_sq_in_ratQ_of_prime 5 prime_5

theorem not_sq_17_ratQ : ∀ q : RatQ, ratQField.mul q q ≠ ratOfInt 17 :=
  not_sq_in_ratQ_of_prime 17 prime_17

/-! ### Part 3: Quadratic Extensions `QuadExt`, Norm, `QuadTower`, and Wantzel's 1837 Master Theorem -/

/-- Elements of the quadratic extension `K(√d) = { re + im * √d }`. -/
structure QuadExt (K : Type) (d : K) where
  re : K
  im : K

namespace QuadExt

variable {K : Type} (f : CommField K) (d : K)

def qZero : QuadExt K d := ⟨f.zero, f.zero⟩
def qOne : QuadExt K d := ⟨f.one, f.zero⟩
def qEmb (a : K) : QuadExt K d := ⟨a, f.zero⟩
def qSqrt : QuadExt K d := ⟨f.zero, f.one⟩
def qConj (z : QuadExt K d) : QuadExt K d := ⟨z.re, f.neg z.im⟩

def qAdd (z w : QuadExt K d) : QuadExt K d :=
  ⟨f.add z.re w.re, f.add z.im w.im⟩

def qNeg (z : QuadExt K d) : QuadExt K d :=
  ⟨f.neg z.re, f.neg z.im⟩

def qMul (z w : QuadExt K d) : QuadExt K d :=
  ⟨f.add (f.mul z.re w.re) (f.mul d (f.mul z.im w.im)),
   f.add (f.mul z.re w.im) (f.mul z.im w.re)⟩

/-- Relative field norm `N_{K(√d)/K}(x + y√d) = x^2 - d y^2`. -/
def qNorm (z : QuadExt K d) : K :=
  f.sub (f.mul z.re z.re) (f.mul d (f.mul z.im z.im))

def qInv (z : QuadExt K d) : QuadExt K d :=
  let ninv := f.inv (qNorm f d z)
  ⟨f.mul z.re ninv, f.mul (f.neg z.im) ninv⟩

theorem ext {z w : QuadExt K d} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; dsimp only at hre him; subst hre; subst him; rfl

theorem qSqrt_sq : qMul f d (qSqrt f d) (qSqrt f d) = qEmb f d d := by
  apply ext
  · dsimp only [qMul, qSqrt, qEmb]
    rw [f.mul_zero, f.zero_add, f.mul_one, f.mul_one]
  · dsimp only [qMul, qSqrt, qEmb]
    rw [f.zero_mul, f.mul_zero, f.zero_add]

theorem qNorm_ne_zero (hns : ∀ r : K, f.mul r r ≠ d) {z : QuadExt K d}
    (hz : z ≠ qZero f d) : qNorm f d z ≠ f.zero := by
  intro hnz
  have heq : f.mul z.re z.re = f.mul d (f.mul z.im z.im) :=
    (f.sub_eq_zero_iff _ _).mp hnz
  by_cases him : z.im = f.zero
  · rw [him, f.mul_zero, f.mul_zero] at heq
    have hre : z.re = f.zero := by
      rcases f.mul_eq_zero heq with h | h <;> exact h
    exact hz (ext d hre him)
  · apply hns (f.mul z.re (f.inv z.im))
    have h1 : f.mul (f.mul z.re (f.inv z.im)) (f.mul z.re (f.inv z.im)) =
        f.mul (f.mul z.re z.re) (f.mul (f.inv z.im) (f.inv z.im)) := by ac_rfl
    rw [h1, heq, f.mul_assoc d (f.mul z.im z.im)]
    have hinv2 : f.mul (f.mul z.im z.im) (f.mul (f.inv z.im) (f.inv z.im)) = f.one := by
      have hr : f.mul (f.mul z.im z.im) (f.mul (f.inv z.im) (f.inv z.im)) =
          f.mul (f.mul z.im (f.inv z.im)) (f.mul z.im (f.inv z.im)) := by ac_rfl
      rw [hr, f.mul_inv_cancel z.im him, f.one_mul]
    rw [hinv2, f.mul_one]

/-- Every quadratic extension `K(√d)` with `d` non-square in `K` is a `CommField`. -/
def field (hns : ∀ r : K, f.mul r r ≠ d) : CommField (QuadExt K d) where
  zero := qZero f d
  one := qOne f d
  add := qAdd f d
  neg := qNeg f d
  mul := qMul f d
  inv := qInv f d
  add_assoc := by intro a b c; apply ext <;> exact f.add_assoc _ _ _
  add_comm := by intro a b; apply ext <;> exact f.add_comm _ _
  zero_add := by intro a; apply ext <;> exact f.zero_add _
  add_neg := by intro a; apply ext <;> exact f.add_neg _
  mul_assoc := by
    intro a b c
    apply ext
    · dsimp only [qMul]
      rw [f.right_distrib, f.right_distrib, f.left_distrib, f.left_distrib, f.left_distrib, f.left_distrib]
      have s1 : f.mul (f.mul a.re b.re) c.re = f.mul a.re (f.mul b.re c.re) := by ac_rfl
      have s2 : f.mul (f.mul d (f.mul a.im b.im)) c.re = f.mul d (f.mul a.im (f.mul b.im c.re)) := by ac_rfl
      have s3 : f.mul d (f.mul (f.mul a.re b.im) c.im) = f.mul a.re (f.mul d (f.mul b.im c.im)) := by ac_rfl
      have s4 : f.mul d (f.mul (f.mul a.im b.re) c.im) = f.mul d (f.mul a.im (f.mul b.re c.im)) := by ac_rfl
      rw [s1, s2, s3, s4]; ac_rfl
    · dsimp only [qMul]
      rw [f.right_distrib, f.right_distrib, f.left_distrib, f.left_distrib]
      have s1 : f.mul (f.mul a.re b.re) c.im = f.mul a.re (f.mul b.re c.im) := by ac_rfl
      have s2 : f.mul (f.mul d (f.mul a.im b.im)) c.im = f.mul a.im (f.mul d (f.mul b.im c.im)) := by ac_rfl
      have s3 : f.mul (f.mul a.re b.im) c.re = f.mul a.re (f.mul b.im c.re) := by ac_rfl
      have s4 : f.mul (f.mul a.im b.re) c.re = f.mul a.im (f.mul b.re c.re) := by ac_rfl
      rw [s1, s2, s3, s4]; ac_rfl
  mul_comm := by
    intro a b
    apply ext
    · dsimp only [qMul]; rw [f.mul_comm a.re b.re, f.mul_comm a.im b.im]
    · dsimp only [qMul]; rw [f.mul_comm a.re b.im, f.mul_comm a.im b.re, f.add_comm]
  one_mul := by
    intro a
    apply ext
    · dsimp only [qMul, qOne]; rw [f.one_mul, f.zero_mul, f.mul_zero, f.add_zero]
    · dsimp only [qMul, qOne]; rw [f.one_mul, f.zero_mul, f.add_zero]
  left_distrib := by
    intro a b c
    apply ext
    · dsimp only [qMul, qAdd]
      rw [f.left_distrib, f.left_distrib, f.left_distrib]; ac_rfl
    · dsimp only [qMul, qAdd]
      rw [f.left_distrib, f.left_distrib]; ac_rfl
  one_ne_zero := by
    intro h
    exact f.one_ne_zero (congrArg QuadExt.re h)
  mul_inv_cancel := by
    intro a ha
    have hn0 : qNorm f d a ≠ f.zero := qNorm_ne_zero f d hns ha
    apply ext
    · dsimp only [qMul, qInv, qOne]
      have t1 : f.mul a.re (f.mul a.re (f.inv (qNorm f d a))) =
          f.mul (f.mul a.re a.re) (f.inv (qNorm f d a)) := by ac_rfl
      have t2 : f.mul d (f.mul a.im (f.mul (f.neg a.im) (f.inv (qNorm f d a)))) =
          f.mul (f.neg (f.mul d (f.mul a.im a.im))) (f.inv (qNorm f d a)) := by
        rw [f.neg_mul, f.mul_neg, f.mul_neg, f.neg_mul]; congr 1; ac_rfl
      rw [t1, t2, ← f.right_distrib]
      exact f.mul_inv_cancel (qNorm f d a) hn0
    · dsimp only [qMul, qInv, qOne]
      have t1 : f.mul a.re (f.mul (f.neg a.im) (f.inv (qNorm f d a))) =
          f.neg (f.mul (f.mul a.re a.im) (f.inv (qNorm f d a))) := by
        rw [f.neg_mul, f.mul_neg]; congr 1; ac_rfl
      have t2 : f.mul a.im (f.mul a.re (f.inv (qNorm f d a))) =
          f.mul (f.mul a.re a.im) (f.inv (qNorm f d a)) := by ac_rfl
      rw [t1, t2, f.neg_add]

theorem qNorm_mul (z w : QuadExt K d) :
    qNorm f d (qMul f d z w) = f.mul (qNorm f d z) (qNorm f d w) := by
  dsimp only [qNorm, qMul, CommField.sub]
  let a := z.re; let b := z.im; let c := w.re; let e := w.im
  change f.add
      (f.mul (f.add (f.mul a c) (f.mul d (f.mul b e))) (f.add (f.mul a c) (f.mul d (f.mul b e))))
      (f.neg (f.mul d (f.mul (f.add (f.mul a e) (f.mul b c)) (f.add (f.mul a e) (f.mul b c))))) =
    f.mul (f.add (f.mul a a) (f.neg (f.mul d (f.mul b b))))
      (f.add (f.mul c c) (f.neg (f.mul d (f.mul e e))))
  have h1 : f.mul (f.add (f.mul a c) (f.mul d (f.mul b e)))
      (f.add (f.mul a c) (f.mul d (f.mul b e))) =
      f.add (f.add (f.mul (f.mul a a) (f.mul c c))
        (f.mul (f.mul d (f.mul b b)) (f.mul d (f.mul e e))))
        (f.add (f.mul d (f.mul (f.mul a c) (f.mul b e)))
          (f.mul d (f.mul (f.mul a c) (f.mul b e)))) := by
    rw [f.left_distrib, f.right_distrib, f.right_distrib]
    have t1 : f.mul (f.mul a c) (f.mul a c) = f.mul (f.mul a a) (f.mul c c) := by ac_rfl
    have t2 : f.mul (f.mul d (f.mul b e)) (f.mul d (f.mul b e)) =
        f.mul (f.mul d (f.mul b b)) (f.mul d (f.mul e e)) := by ac_rfl
    have t3 : f.mul (f.mul d (f.mul b e)) (f.mul a c) =
        f.mul d (f.mul (f.mul a c) (f.mul b e)) := by ac_rfl
    have t4 : f.mul (f.mul a c) (f.mul d (f.mul b e)) =
        f.mul d (f.mul (f.mul a c) (f.mul b e)) := by ac_rfl
    rw [t1, t2, t3, t4]; ac_rfl
  have h2 : f.mul d (f.mul (f.add (f.mul a e) (f.mul b c))
      (f.add (f.mul a e) (f.mul b c))) =
      f.add (f.add (f.mul (f.mul a a) (f.mul d (f.mul e e)))
        (f.mul (f.mul d (f.mul b b)) (f.mul c c)))
        (f.add (f.mul d (f.mul (f.mul a c) (f.mul b e)))
          (f.mul d (f.mul (f.mul a c) (f.mul b e)))) := by
    rw [f.left_distrib, f.right_distrib, f.right_distrib, f.left_distrib, f.left_distrib, f.left_distrib]
    have t1 : f.mul d (f.mul (f.mul a e) (f.mul a e)) = f.mul (f.mul a a) (f.mul d (f.mul e e)) := by ac_rfl
    have t2 : f.mul d (f.mul (f.mul b c) (f.mul b c)) = f.mul (f.mul d (f.mul b b)) (f.mul c c) := by ac_rfl
    have t3 : f.mul d (f.mul (f.mul b c) (f.mul a e)) = f.mul d (f.mul (f.mul a c) (f.mul b e)) := by ac_rfl
    have t4 : f.mul d (f.mul (f.mul a e) (f.mul b c)) = f.mul d (f.mul (f.mul a c) (f.mul b e)) := by ac_rfl
    rw [t1, t2, t3, t4]; ac_rfl
  rw [h1, h2]
  have hcancel : ∀ A B C D XX : K,
      f.add (f.add (f.add A B) XX) (f.neg (f.add (f.add C D) XX)) =
      f.add (f.add A B) (f.neg (f.add C D)) := by
    intro A B C D XX
    rw [f.neg_add_distrib]
    have hre : f.add (f.add (f.add A B) XX) (f.add (f.neg (f.add C D)) (f.neg XX)) =
        f.add (f.add (f.add A B) (f.neg (f.add C D))) (f.add XX (f.neg XX)) := by ac_rfl
    rw [hre, f.add_neg, f.add_zero]
  rw [hcancel]
  rw [f.right_distrib, f.left_distrib, f.left_distrib, f.mul_neg, f.neg_mul, f.neg_mul_neg,
      f.neg_add_distrib]
  ac_rfl

theorem qNorm_of_sq {z r : QuadExt K d} (h : qMul f d r r = z) :
    qNorm f d z = f.mul (qNorm f d r) (qNorm f d r) := by
  rw [← h, qNorm_mul]

theorem not_sq_of_norm_not_sq {z : QuadExt K d}
    (h : ∀ s : K, f.mul s s ≠ qNorm f d z) :
    ∀ r : QuadExt K d, qMul f d r r ≠ z := by
  intro r hr
  exact h (qNorm f d r) (qNorm_of_sq f d hr).symm

/-- **Wantzel Cubic Root Descent Lemma (Universal over ANY `CommField K`):**
    If a cubic polynomial over `K` (`a ≠ 0`) has a root in `K(√d)`, then it ALREADY has a root in `K`! -/
theorem cubic_root_descent (hns : ∀ r : K, f.mul r r ≠ d)
    (a b c e : K) (ha : a ≠ f.zero) (z : QuadExt K d)
    (hroot : evalCubic (field f d hns) (qEmb f d a) (qEmb f d b) (qEmb f d c) (qEmb f d e) z =
      qZero f d) :
    ∃ r : K, evalCubic f a b c e r = f.zero := by
  let x := z.re
  let y := z.im
  have hre_raw := congrArg QuadExt.re hroot
  have him_raw := congrArg QuadExt.im hroot
  dsimp only [evalCubic, field, qAdd, qMul, qEmb, qZero] at hre_raw him_raw
  have hre : f.add (f.add (f.add
      (f.mul a (f.add (f.mul (f.add (f.mul x x) (f.mul d (f.mul y y))) x)
        (f.mul d (f.mul (f.add (f.mul x y) (f.mul y x)) y))))
      (f.mul b (f.add (f.mul x x) (f.mul d (f.mul y y)))))
      (f.mul c x)) e = f.zero := by
    simpa only [f.zero_mul, f.mul_zero, f.add_zero] using hre_raw
  have him : f.add (f.add
      (f.mul a (f.add (f.mul (f.add (f.mul x x) (f.mul d (f.mul y y))) y)
        (f.mul (f.add (f.mul x y) (f.mul y x)) x)))
      (f.mul b (f.add (f.mul x y) (f.mul y x))))
      (f.mul c y) = f.zero := by
    simpa only [f.zero_mul, f.mul_zero, f.add_zero] using him_raw
  by_cases hy : y = f.zero
  · refine ⟨x, ?_⟩
    rw [hy] at hre
    simpa only [evalCubic, f.mul_zero, f.zero_mul, f.add_zero] using hre
  · have hxy_add : f.add (f.mul x y) (f.mul y x) = f.mul (f.mul (f.ofInt 2) x) y := by
      have h2x : f.mul (f.ofInt 2) x = f.add x x := by
        change f.mul (f.add (f.add f.zero f.one) f.one) x = f.add x x
        rw [f.zero_add, f.right_distrib, f.one_mul]
      rw [h2x, f.right_distrib, f.mul_comm y x]
    have h3xx : ∀ v : K, f.add v (f.mul (f.ofInt 2) v) = f.mul (f.ofInt 3) v := by
      intro v
      calc f.add v (f.mul (f.ofInt 2) v)
          = f.add (f.mul (f.ofInt 1) v) (f.mul (f.ofInt 2) v) := by rw [f.ofInt_one, f.one_mul]
        _ = f.mul (f.add (f.ofInt 1) (f.ofInt 2)) v := (f.right_distrib _ _ _).symm
        _ = f.mul (f.ofInt 3) v := by rw [← f.ofInt_add 1 2]; rfl
    let dy2 := f.mul d (f.mul y y)
    have hE2_mul_y : f.mul (f.add (f.add (f.mul a (f.add (f.mul (f.ofInt 3) (f.mul x x)) dy2))
        (f.mul b (f.mul (f.ofInt 2) x))) c) y = f.zero := by
      have heq : f.mul (f.add (f.add (f.mul a (f.add (f.mul (f.ofInt 3) (f.mul x x)) dy2))
          (f.mul b (f.mul (f.ofInt 2) x))) c) y =
          f.add (f.add
            (f.mul a (f.add (f.mul (f.add (f.mul x x) dy2) y)
              (f.mul (f.add (f.mul x y) (f.mul y x)) x)))
            (f.mul b (f.add (f.mul x y) (f.mul y x))))
            (f.mul c y) := by
        rw [hxy_add, f.right_distrib, f.right_distrib, f.mul_assoc a, f.mul_assoc b]
        congr 1; congr 1; congr 1
        rw [f.right_distrib, f.right_distrib]
        have hm : f.mul (f.mul (f.mul (f.ofInt 2) x) y) x = f.mul (f.mul (f.ofInt 2) (f.mul x x)) y := by ac_rfl
        rw [hm]
        have hrearr : f.add (f.add (f.mul (f.mul x x) y) (f.mul dy2 y)) (f.mul (f.mul (f.ofInt 2) (f.mul x x)) y) =
            f.add (f.mul (f.add (f.mul x x) (f.mul (f.ofInt 2) (f.mul x x))) y) (f.mul dy2 y) := by
          rw [f.right_distrib]; ac_rfl
        rw [hrearr, h3xx]
      rw [heq]; exact him
    have hE2 : f.add (f.add (f.mul a (f.add (f.mul (f.ofInt 3) (f.mul x x)) dy2))
        (f.mul b (f.mul (f.ofInt 2) x))) c = f.zero := by
      rcases f.mul_eq_zero hE2_mul_y with h | h
      · exact h
      · exact absurd h hy
    let S := f.add (f.add (f.mul a (f.mul (f.ofInt 3) (f.mul x x))) (f.mul b (f.mul (f.ofInt 2) x))) c
    have hady2 : f.mul a dy2 = f.neg S := by
      apply f.eq_neg_of_add_eq_zero
      rw [f.left_distrib] at hE2
      dsimp only [S]
      have hrearr : f.add (f.mul a dy2)
          (f.add (f.add (f.mul a (f.mul (f.ofInt 3) (f.mul x x))) (f.mul b (f.mul (f.ofInt 2) x))) c) =
          f.add (f.add (f.add (f.mul a (f.mul (f.ofInt 3) (f.mul x x))) (f.mul a dy2))
            (f.mul b (f.mul (f.ofInt 2) x))) c := by ac_rfl
      rw [hrearr]; exact hE2
    have hre2 : f.add (f.add (f.add (f.add (f.add (f.mul a (f.mul (f.mul x x) x))
        (f.mul (f.mul (f.ofInt 3) x) (f.mul a dy2)))
        (f.mul b (f.mul x x)))
        (f.mul b dy2))
        (f.mul c x)) e = f.zero := by
      have hterm1 : f.mul a (f.add (f.mul (f.add (f.mul x x) dy2) x)
          (f.mul d (f.mul (f.add (f.mul x y) (f.mul y x)) y))) =
          f.add (f.mul a (f.mul (f.mul x x) x)) (f.mul (f.mul (f.ofInt 3) x) (f.mul a dy2)) := by
        rw [hxy_add, f.right_distrib (f.mul x x) dy2 x, f.left_distrib, f.left_distrib, f.add_assoc]
        congr 1
        have ha1 : f.mul a (f.mul dy2 x) = f.mul x (f.mul a dy2) := by ac_rfl
        have ha2 : f.mul a (f.mul d (f.mul (f.mul (f.mul (f.ofInt 2) x) y) y)) =
            f.mul (f.mul (f.ofInt 2) x) (f.mul a dy2) := by
          change f.mul a (f.mul d (f.mul (f.mul (f.mul (f.ofInt 2) x) y) y)) =
            f.mul (f.mul (f.ofInt 2) x) (f.mul a (f.mul d (f.mul y y)))
          ac_rfl
        rw [ha1, ha2, ← f.right_distrib, h3xx]
      rw [hterm1, f.left_distrib b (f.mul x x) dy2] at hre
      have hassoc : f.add (f.add (f.add (f.add (f.mul a (f.mul (f.mul x x) x))
          (f.mul (f.mul (f.ofInt 3) x) (f.mul a dy2)))
          (f.add (f.mul b (f.mul x x)) (f.mul b dy2))) (f.mul c x)) e =
          f.add (f.add (f.add (f.add (f.add (f.mul a (f.mul (f.mul x x) x))
            (f.mul (f.mul (f.ofInt 3) x) (f.mul a dy2)))
            (f.mul b (f.mul x x))) (f.mul b dy2)) (f.mul c x)) e := by ac_rfl
      rw [← hassoc]; exact hre
    let r := f.neg (f.add (f.mul (f.ofInt 2) x) (f.mul (f.inv a) b))
    refine ⟨r, ?_⟩
    let R := f.neg (f.add (f.mul (f.mul (f.ofInt 2) a) x) b)
    have hRa : f.mul a r = R := by
      dsimp only [r, R]
      rw [f.mul_neg, f.left_distrib]
      have t1 : f.mul a (f.mul (f.ofInt 2) x) = f.mul (f.mul (f.ofInt 2) a) x := by ac_rfl
      have t2 : f.mul a (f.mul (f.inv a) b) = b := by
        rw [← f.mul_assoc, f.mul_inv_cancel a ha, f.one_mul]
      rw [t1, t2]
    have ha2_eval : f.mul (f.mul a a) (evalCubic f a b c e r) =
        f.add (f.add (f.add (f.mul (f.mul R R) R) (f.mul b (f.mul R R)))
          (f.mul (f.mul a c) R)) (f.mul (f.mul a a) e) := by
      dsimp only [evalCubic]
      rw [f.left_distrib, f.left_distrib, f.left_distrib]
      have p3 : f.mul (f.mul a a) (f.mul a (f.mul (f.mul r r) r)) = f.mul (f.mul R R) R := by
        rw [← hRa]; ac_rfl
      have p2 : f.mul (f.mul a a) (f.mul b (f.mul r r)) = f.mul b (f.mul R R) := by
        rw [← hRa]; ac_rfl
      have p1 : f.mul (f.mul a a) (f.mul c r) = f.mul (f.mul a c) R := by
        rw [← hRa]; ac_rfl
      rw [p3, p2, p1]
    -- Substitute hady2 after multiplying hre2 by a^2!
    let X := f.mul a x
    let aS := f.add (f.add (f.mul (f.ofInt 3) (f.mul X X)) (f.mul (f.mul (f.ofInt 2) b) X)) (f.mul a c)
    have haS_eq : f.mul a S = aS := by
      dsimp only [S, aS, X]
      rw [f.left_distrib, f.left_distrib]
      have q1 : f.mul a (f.mul a (f.mul (f.ofInt 3) (f.mul x x))) =
          f.mul (f.ofInt 3) (f.mul (f.mul a x) (f.mul a x)) := by ac_rfl
      have q2 : f.mul a (f.mul b (f.mul (f.ofInt 2) x)) =
          f.mul (f.mul (f.ofInt 2) b) (f.mul a x) := by ac_rfl
      rw [q1, q2]
    have hstep : f.add (f.add (f.add (f.add (f.add
        (f.mul (f.mul X X) X)
        (f.neg (f.mul (f.mul (f.ofInt 3) X) aS)))
        (f.mul b (f.mul X X)))
        (f.neg (f.mul b aS)))
        (f.mul (f.mul a c) X))
        (f.mul (f.mul a a) e) = f.zero := by
      have ha2_re : f.mul (f.mul a a) (f.add (f.add (f.add (f.add (f.add (f.mul a (f.mul (f.mul x x) x))
          (f.mul (f.mul (f.ofInt 3) x) (f.mul a dy2)))
          (f.mul b (f.mul x x)))
          (f.mul b dy2))
          (f.mul c x)) e) = f.zero := by rw [hre2, f.mul_zero]
      rw [f.left_distrib, f.left_distrib, f.left_distrib, f.left_distrib, f.left_distrib] at ha2_re
      have q1 : f.mul (f.mul a a) (f.mul a (f.mul (f.mul x x) x)) = f.mul (f.mul X X) X := by
        dsimp only [X]; ac_rfl
      have q2 : f.mul (f.mul a a) (f.mul (f.mul (f.ofInt 3) x) (f.mul a dy2)) =
          f.neg (f.mul (f.mul (f.ofInt 3) X) aS) := by
        rw [hady2, f.mul_neg, f.mul_neg, ← haS_eq]; congr 1; dsimp only [X]; ac_rfl
      have q3 : f.mul (f.mul a a) (f.mul b (f.mul x x)) = f.mul b (f.mul X X) := by
        dsimp only [X]; ac_rfl
      have q4 : f.mul (f.mul a a) (f.mul b dy2) = f.neg (f.mul b aS) := by
        have hr : f.mul (f.mul a a) (f.mul b dy2) = f.mul b (f.mul a (f.mul a dy2)) := by ac_rfl
        rw [hr, hady2, f.mul_neg, f.mul_neg, haS_eq]
      have q5 : f.mul (f.mul a a) (f.mul c x) = f.mul (f.mul a c) X := by
        dsimp only [X]; ac_rfl
      rw [q1, q2, q3, q4, q5] at ha2_re
      exact ha2_re
    -- Compare both expressions via canonical 6-term integer-scaled sum!
    have hscale : ∀ (m n : Int) (v : K),
        f.add (f.mul (f.ofInt m) v) (f.mul (f.ofInt n) v) = f.mul (f.ofInt (m + n)) v := by
      intro m n v; rw [f.ofInt_add, f.right_distrib]
    have hmul_sc : ∀ (m n : Int) (v : K),
        f.mul (f.ofInt m) (f.mul (f.ofInt n) v) = f.mul (f.ofInt (m * n)) v := by
      intro m n v; rw [← f.mul_assoc, ← f.ofInt_mul]
    have hneg_sc : ∀ (m : Int) (v : K),
        f.neg (f.mul (f.ofInt m) v) = f.mul (f.ofInt (-m)) v := by
      intro m v; rw [f.ofInt_neg, f.neg_mul]
    let X3 := f.mul (f.mul X X) X
    let bX2 := f.mul b (f.mul X X)
    let b2X := f.mul (f.mul b b) X
    let acX := f.mul (f.mul a c) X
    let bac := f.mul b (f.mul a c)
    let a2e := f.mul (f.mul a a) e
    have hR_eq_X : R = f.neg (f.add (f.mul (f.ofInt 2) X) b) := by
      dsimp only [R, X]; congr 1; congr 1; ac_rfl
    have hL_canon : f.add (f.add (f.add (f.mul (f.mul R R) R) (f.mul b (f.mul R R)))
        (f.mul (f.mul a c) R)) a2e =
        f.add (f.add (f.add (f.add (f.add
          (f.mul (f.ofInt (-8)) X3)
          (f.mul (f.ofInt (-8)) bX2))
          (f.mul (f.ofInt (-2)) b2X))
          (f.mul (f.ofInt (-2)) acX))
          (f.mul (f.ofInt (-1)) bac)) a2e := by
      have hR3b : f.add (f.mul (f.mul R R) R) (f.mul b (f.mul R R)) =
          f.neg (f.mul (f.mul (f.add (f.mul (f.ofInt 2) X) b) (f.add (f.mul (f.ofInt 2) X) b))
            (f.mul (f.ofInt 2) X)) := by
        rw [f.mul_comm b (f.mul R R), ← f.left_distrib (f.mul R R) R b]
        have hRb2 : f.add R b = f.neg (f.mul (f.ofInt 2) X) := by
          rw [hR_eq_X, f.neg_add_distrib, f.add_assoc, f.neg_add, f.add_zero]
        have hR2 : f.mul R R = f.mul (f.add (f.mul (f.ofInt 2) X) b) (f.add (f.mul (f.ofInt 2) X) b) := by
          rw [hR_eq_X, f.neg_mul_neg]
        rw [hRb2, hR2, f.mul_neg]
      rw [hR3b, hR_eq_X, f.mul_neg, f.left_distrib (f.mul a c), f.neg_add_distrib]
      have hac1 : f.neg (f.mul (f.mul a c) (f.mul (f.ofInt 2) X)) = f.mul (f.ofInt (-2)) acX := by
        have hr : f.mul (f.mul a c) (f.mul (f.ofInt 2) X) = f.mul (f.ofInt 2) acX := by dsimp only [acX]; ac_rfl
        rw [hr, hneg_sc]
      have hac2 : f.neg (f.mul (f.mul a c) b) = f.mul (f.ofInt (-1)) bac := by
        have hr : f.mul (f.mul a c) b = f.mul (f.ofInt 1) bac := by rw [f.ofInt_one, f.one_mul]; dsimp only [bac]; ac_rfl
        rw [hr, hneg_sc]
      have hsq : f.mul (f.add (f.mul (f.ofInt 2) X) b) (f.add (f.mul (f.ofInt 2) X) b) =
          f.add (f.add (f.mul (f.ofInt 4) (f.mul X X)) (f.mul (f.ofInt 4) (f.mul b X))) (f.mul b b) := by
        rw [f.left_distrib, f.right_distrib, f.right_distrib]
        have a1 : f.mul (f.mul (f.ofInt 2) X) (f.mul (f.ofInt 2) X) = f.mul (f.ofInt 4) (f.mul X X) := by
          have hr : f.mul (f.mul (f.ofInt 2) X) (f.mul (f.ofInt 2) X) =
              f.mul (f.ofInt 2) (f.mul (f.ofInt 2) (f.mul X X)) := by ac_rfl
          rw [hr, hmul_sc]; rfl
        have a2 : f.mul b (f.mul (f.ofInt 2) X) = f.mul (f.ofInt 2) (f.mul b X) := by ac_rfl
        have a3 : f.mul (f.mul (f.ofInt 2) X) b = f.mul (f.ofInt 2) (f.mul b X) := by ac_rfl
        rw [a1, a2, a3]
        have hr : f.add (f.add (f.mul (f.ofInt 4) (f.mul X X)) (f.mul (f.ofInt 2) (f.mul b X)))
            (f.add (f.mul (f.ofInt 2) (f.mul b X)) (f.mul b b)) =
            f.add (f.add (f.mul (f.ofInt 4) (f.mul X X))
              (f.add (f.mul (f.ofInt 2) (f.mul b X)) (f.mul (f.ofInt 2) (f.mul b X)))) (f.mul b b) := by ac_rfl
        rw [hr, hscale]; rfl
      rw [hsq, f.right_distrib, f.right_distrib, f.neg_add_distrib, f.neg_add_distrib]
      have c1 : f.neg (f.mul (f.mul (f.ofInt 4) (f.mul X X)) (f.mul (f.ofInt 2) X)) = f.mul (f.ofInt (-8)) X3 := by
        have hr : f.mul (f.mul (f.ofInt 4) (f.mul X X)) (f.mul (f.ofInt 2) X) =
            f.mul (f.ofInt 4) (f.mul (f.ofInt 2) X3) := by dsimp only [X3]; ac_rfl
        rw [hr, hmul_sc, hneg_sc]; rfl
      have c2 : f.neg (f.mul (f.mul (f.ofInt 4) (f.mul b X)) (f.mul (f.ofInt 2) X)) = f.mul (f.ofInt (-8)) bX2 := by
        have hr : f.mul (f.mul (f.ofInt 4) (f.mul b X)) (f.mul (f.ofInt 2) X) =
            f.mul (f.ofInt 4) (f.mul (f.ofInt 2) bX2) := by dsimp only [bX2]; ac_rfl
        rw [hr, hmul_sc, hneg_sc]; rfl
      have c3 : f.neg (f.mul (f.mul b b) (f.mul (f.ofInt 2) X)) = f.mul (f.ofInt (-2)) b2X := by
        have hr : f.mul (f.mul b b) (f.mul (f.ofInt 2) X) = f.mul (f.ofInt 2) b2X := by dsimp only [b2X]; ac_rfl
        rw [hr, hneg_sc]
      rw [c1, c2, c3, hac1, hac2]; ac_rfl
    have hS_canon : f.add (f.add (f.add (f.add (f.add
        X3
        (f.neg (f.mul (f.mul (f.ofInt 3) X) aS)))
        bX2)
        (f.neg (f.mul b aS)))
        acX) a2e =
        f.add (f.add (f.add (f.add (f.add
          (f.mul (f.ofInt (-8)) X3)
          (f.mul (f.ofInt (-8)) bX2))
          (f.mul (f.ofInt (-2)) b2X))
          (f.mul (f.ofInt (-2)) acX))
          (f.mul (f.ofInt (-1)) bac)) a2e := by
      dsimp only [aS]
      have e1 : f.neg (f.mul (f.mul (f.ofInt 3) X)
          (f.add (f.add (f.mul (f.ofInt 3) (f.mul X X)) (f.mul (f.mul (f.ofInt 2) b) X)) (f.mul a c))) =
          f.add (f.add (f.mul (f.ofInt (-9)) X3) (f.mul (f.ofInt (-6)) bX2)) (f.mul (f.ofInt (-3)) acX) := by
        rw [f.left_distrib, f.left_distrib, f.neg_add_distrib, f.neg_add_distrib]
        have p1 : f.neg (f.mul (f.mul (f.ofInt 3) X) (f.mul (f.ofInt 3) (f.mul X X))) = f.mul (f.ofInt (-9)) X3 := by
          have hr : f.mul (f.mul (f.ofInt 3) X) (f.mul (f.ofInt 3) (f.mul X X)) =
              f.mul (f.ofInt 3) (f.mul (f.ofInt 3) X3) := by dsimp only [X3]; ac_rfl
          rw [hr, hmul_sc, hneg_sc]; rfl
        have p2 : f.neg (f.mul (f.mul (f.ofInt 3) X) (f.mul (f.mul (f.ofInt 2) b) X)) = f.mul (f.ofInt (-6)) bX2 := by
          have hr : f.mul (f.mul (f.ofInt 3) X) (f.mul (f.mul (f.ofInt 2) b) X) =
              f.mul (f.ofInt 3) (f.mul (f.ofInt 2) bX2) := by dsimp only [bX2]; ac_rfl
          rw [hr, hmul_sc, hneg_sc]; rfl
        have p3 : f.neg (f.mul (f.mul (f.ofInt 3) X) (f.mul a c)) = f.mul (f.ofInt (-3)) acX := by
          have hr : f.mul (f.mul (f.ofInt 3) X) (f.mul a c) = f.mul (f.ofInt 3) acX := by dsimp only [acX]; ac_rfl
          rw [hr, hneg_sc]
        rw [p1, p2, p3]
      have e2 : f.neg (f.mul b
          (f.add (f.add (f.mul (f.ofInt 3) (f.mul X X)) (f.mul (f.mul (f.ofInt 2) b) X)) (f.mul a c))) =
          f.add (f.add (f.mul (f.ofInt (-3)) bX2) (f.mul (f.ofInt (-2)) b2X)) (f.mul (f.ofInt (-1)) bac) := by
        rw [f.left_distrib, f.left_distrib, f.neg_add_distrib, f.neg_add_distrib]
        have p1 : f.neg (f.mul b (f.mul (f.ofInt 3) (f.mul X X))) = f.mul (f.ofInt (-3)) bX2 := by
          have hr : f.mul b (f.mul (f.ofInt 3) (f.mul X X)) = f.mul (f.ofInt 3) bX2 := by dsimp only [bX2]; ac_rfl
          rw [hr, hneg_sc]
        have p2 : f.neg (f.mul b (f.mul (f.mul (f.ofInt 2) b) X)) = f.mul (f.ofInt (-2)) b2X := by
          have hr : f.mul b (f.mul (f.mul (f.ofInt 2) b) X) = f.mul (f.ofInt 2) b2X := by dsimp only [b2X]; ac_rfl
          rw [hr, hneg_sc]
        have p3 : f.neg (f.mul b (f.mul a c)) = f.mul (f.ofInt (-1)) bac := by
          have hr : f.mul b (f.mul a c) = f.mul (f.ofInt 1) bac := by rw [f.ofInt_one, f.one_mul]
          rw [hr, hneg_sc]
        rw [p1, p2, p3]
      rw [e1, e2]
      have hreg : f.add (f.add (f.add (f.add (f.add X3
          (f.add (f.add (f.mul (f.ofInt (-9)) X3) (f.mul (f.ofInt (-6)) bX2)) (f.mul (f.ofInt (-3)) acX)))
          bX2)
          (f.add (f.add (f.mul (f.ofInt (-3)) bX2) (f.mul (f.ofInt (-2)) b2X)) (f.mul (f.ofInt (-1)) bac)))
          acX) a2e =
          f.add (f.add (f.add (f.add (f.add
            (f.add X3 (f.mul (f.ofInt (-9)) X3))
            (f.add (f.add bX2 (f.mul (f.ofInt (-6)) bX2)) (f.mul (f.ofInt (-3)) bX2)))
            (f.mul (f.ofInt (-2)) b2X))
            (f.add acX (f.mul (f.ofInt (-3)) acX)))
            (f.mul (f.ofInt (-1)) bac)) a2e := by ac_rfl
      rw [hreg]
      have cX : f.add X3 (f.mul (f.ofInt (-9)) X3) = f.mul (f.ofInt (-8)) X3 := by
        calc f.add X3 (f.mul (f.ofInt (-9)) X3)
            = f.add (f.mul (f.ofInt 1) X3) (f.mul (f.ofInt (-9)) X3) := by rw [f.ofInt_one, f.one_mul]
          _ = f.mul (f.ofInt (1 + -9)) X3 := hscale 1 (-9) X3
          _ = f.mul (f.ofInt (-8)) X3 := rfl
      have cB : f.add (f.add bX2 (f.mul (f.ofInt (-6)) bX2)) (f.mul (f.ofInt (-3)) bX2) =
          f.mul (f.ofInt (-8)) bX2 := by
        calc f.add (f.add bX2 (f.mul (f.ofInt (-6)) bX2)) (f.mul (f.ofInt (-3)) bX2)
            = f.add (f.add (f.mul (f.ofInt 1) bX2) (f.mul (f.ofInt (-6)) bX2)) (f.mul (f.ofInt (-3)) bX2) := by
                rw [f.ofInt_one, f.one_mul]
          _ = f.add (f.mul (f.ofInt (1 + -6)) bX2) (f.mul (f.ofInt (-3)) bX2) := by rw [hscale 1 (-6)]
          _ = f.mul (f.ofInt (-5 + -3)) bX2 := hscale (-5) (-3) bX2
          _ = f.mul (f.ofInt (-8)) bX2 := rfl
      have cA : f.add acX (f.mul (f.ofInt (-3)) acX) = f.mul (f.ofInt (-2)) acX := by
        calc f.add acX (f.mul (f.ofInt (-3)) acX)
            = f.add (f.mul (f.ofInt 1) acX) (f.mul (f.ofInt (-3)) acX) := by rw [f.ofInt_one, f.one_mul]
          _ = f.mul (f.ofInt (1 + -3)) acX := hscale 1 (-3) acX
          _ = f.mul (f.ofInt (-2)) acX := rfl
      rw [cX, cB, cA]
    have hR0 : f.add (f.add (f.add (f.mul (f.mul R R) R) (f.mul b (f.mul R R)))
        (f.mul (f.mul a c) R)) a2e = f.zero := by
      rw [hL_canon, ← hS_canon]; exact hstep
    rw [hR0] at ha2_eval
    rcases f.mul_eq_zero ha2_eval with ha2 | heval0
    · exact absurd ha2 (f.mul_ne_zero ha ha)
    · exact heval0

end QuadExt

/-- **Inductive Iterated Quadratic Field Extension Tower (`QuadTower`):**
    Represents an arbitrary finite chain of quadratic field extensions
    `K_0 ↪ K_1 = K_0(√d_0) ↪ K_2 = K_1(√d_1) ↪ ... ↪ K_m = K_{m-1}(√d_{m-1})`
    of arbitrary depth `m : Nat` over any base field `(K0, f0)`. -/
inductive QuadTower {K0 : Type} (f0 : CommField K0) :
    (m : Nat) → (K : Type) → (fK : CommField K) → (K0 → K) → Type 1 where
  | base : QuadTower f0 0 K0 f0 id
  | step {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
      (T : QuadTower f0 m K fK emb)
      (d : K)
      (hns : ∀ r : K, fK.mul r r ≠ d) :
      QuadTower f0 (m + 1) (QuadExt K d) (QuadExt.field fK d hns)
        (fun x => QuadExt.qEmb fK d (emb x))

theorem tower_emb_zero {K0 : Type} {f0 : CommField K0}
    {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
    (T : QuadTower f0 m K fK emb) : emb f0.zero = fK.zero := by
  induction T with
  | base => rfl
  | step _ _ _ ih =>
    dsimp only [QuadExt.qEmb, QuadExt.field, QuadExt.qZero]; rw [ih]

theorem tower_emb_one {K0 : Type} {f0 : CommField K0}
    {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
    (T : QuadTower f0 m K fK emb) : emb f0.one = fK.one := by
  induction T with
  | base => rfl
  | step _ _ _ ih =>
    dsimp only [QuadExt.qEmb, QuadExt.field, QuadExt.qOne]; rw [ih]

theorem tower_emb_add {K0 : Type} {f0 : CommField K0}
    {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
    (T : QuadTower f0 m K fK emb) (a b : K0) :
    emb (f0.add a b) = fK.add (emb a) (emb b) := by
  induction T with
  | base => rfl
  | step _ _ _ ih =>
    dsimp only [QuadExt.qEmb, QuadExt.field, QuadExt.qAdd]
    rw [ih, CommField.zero_add]

theorem tower_emb_mul {K0 : Type} {f0 : CommField K0}
    {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
    (T : QuadTower f0 m K fK emb) (a b : K0) :
    emb (f0.mul a b) = fK.mul (emb a) (emb b) := by
  induction T with
  | base => rfl
  | step _ _ _ ih =>
    dsimp only [QuadExt.qEmb, QuadExt.field, QuadExt.qMul]
    rw [ih, CommField.mul_zero, CommField.mul_zero, CommField.zero_mul,
        CommField.add_zero, CommField.add_zero, CommField.mul_zero]

theorem tower_emb_injective {K0 : Type} {f0 : CommField K0}
    {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
    (T : QuadTower f0 m K fK emb) {a b : K0} (h : emb a = emb b) : a = b := by
  induction T with
  | base => exact h
  | step _ _ _ ih => exact ih (congrArg QuadExt.re h)

theorem tower_emb_ne_zero {K0 : Type} {f0 : CommField K0}
    {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
    (T : QuadTower f0 m K fK emb) {a : K0} (ha : a ≠ f0.zero) : emb a ≠ fK.zero := by
  intro hz
  rw [← tower_emb_zero T] at hz
  exact ha (tower_emb_injective T hz)

/-- **WANTZEL'S 1837 MASTER THEOREM (Universal Iterated Quadratic-Tower Obstruction):**
    If a cubic polynomial `a x^3 + b x^2 + c x + e` (`a ≠ 0`) over `K0` has NO root in `K0`,
    then it has NO root in ANY finite iterated quadratic extension tower `K_0 ↪ K_1 ↪ ... ↪ K_m`
    of arbitrary depth `m : Nat`! -/
theorem wantzel_1837_cubic_tower_obstruction
    {K0 : Type} {f0 : CommField K0}
    {m : Nat} {K : Type} {fK : CommField K} {emb : K0 → K}
    (T : QuadTower f0 m K fK emb)
    (a b c e : K0) (ha : a ≠ f0.zero)
    (hno : ∀ x : K0, evalCubic f0 a b c e x ≠ f0.zero) :
    ∀ z : K, evalCubic fK (emb a) (emb b) (emb c) (emb e) z ≠ fK.zero := by
  induction T with
  | base => exact hno
  | step T' d hns ih =>
    intro z hroot
    have ha' := tower_emb_ne_zero T' ha
    rcases QuadExt.cubic_root_descent _ d hns _ _ _ _ ha' z hroot with ⟨r, hr⟩
    exact ih r hr

/-- **Corollary 1 (Impossibility of Doubling the Cube):**
    `x^3 - 2 = 0` has NO root in ANY quadratic compass-and-straightedge tower over `ℚ`. -/
theorem wantzel_doubling_cube_impossible
    {m : Nat} {K : Type} {fK : CommField K} {emb : RatQ → K}
    (T : QuadTower ratQField m K fK emb) :
    ∀ z : K, evalCubic fK (emb (ratOfInt 1)) (emb (ratOfInt 0))
      (emb (ratOfInt 0)) (emb (ratOfInt (-2))) z ≠ fK.zero :=
  wantzel_1837_cubic_tower_obstruction T _ _ _ _ ratQField.one_ne_zero cube_two_no_rat_root

/-- **Corollary 2 (Impossibility of Trisecting 60°):**
    `8 x^3 - 6 x - 1 = 0` has NO root in ANY quadratic compass-and-straightedge tower over `ℚ`. -/
theorem wantzel_trisect_60deg_impossible
    {m : Nat} {K : Type} {fK : CommField K} {emb : RatQ → K}
    (T : QuadTower ratQField m K fK emb) :
    ∀ z : K, evalCubic fK (emb (ratOfInt 8)) (emb (ratOfInt 0))
      (emb (ratOfInt (-6))) (emb (ratOfInt (-1))) z ≠ fK.zero := by
  have h8 : ratOfInt 8 ≠ ratQField.zero := by
    intro h; have := ratOfInt_injective h; omega
  exact wantzel_1837_cubic_tower_obstruction T _ _ _ _ h8 trisect_60_no_rat_root

/-- **Corollary 3 (Impossibility of the Regular Heptagon / 7-gon):**
    `x^3 + x^2 - 2 x - 1 = 0` has NO root in ANY quadratic tower over `ℚ`. -/
theorem wantzel_regular_heptagon_impossible
    {m : Nat} {K : Type} {fK : CommField K} {emb : RatQ → K}
    (T : QuadTower ratQField m K fK emb) :
    ∀ z : K, evalCubic fK (emb (ratOfInt 1)) (emb (ratOfInt 1))
      (emb (ratOfInt (-2))) (emb (ratOfInt (-1))) z ≠ fK.zero :=
  wantzel_1837_cubic_tower_obstruction T _ _ _ _ ratQField.one_ne_zero heptagon_cubic_no_rat_root

/-- **Corollary 4 (Impossibility of the Regular Nonagon / 9-gon):**
    `x^3 - 3 x + 1 = 0` has NO root in ANY quadratic tower over `ℚ`. -/
theorem wantzel_regular_nonagon_impossible
    {m : Nat} {K : Type} {fK : CommField K} {emb : RatQ → K}
    (T : QuadTower ratQField m K fK emb) :
    ∀ z : K, evalCubic fK (emb (ratOfInt 1)) (emb (ratOfInt 0))
      (emb (ratOfInt (-3))) (emb (ratOfInt 1)) z ≠ fK.zero :=
  wantzel_1837_cubic_tower_obstruction T _ _ _ _ ratQField.one_ne_zero nonagon_cubic_no_rat_root

/-- **Universal Mod-2 Cubic Tower Impossibility:**
    Any monic integer cubic with odd constant term and odd value at `1` is non-constructible. -/
theorem wantzel_mod2_cubic_tower_impossible (b c e : Int)
    (h0 : e % 2 ≠ 0) (h1 : (1 + b + c + e) % 2 ≠ 0)
    {m : Nat} {K : Type} {fK : CommField K} {emb : RatQ → K}
    (T : QuadTower ratQField m K fK emb) :
    ∀ z : K, evalCubic fK (emb (ratOfInt 1)) (emb (ratOfInt b))
      (emb (ratOfInt c)) (emb (ratOfInt e)) z ≠ fK.zero :=
  wantzel_1837_cubic_tower_obstruction T _ _ _ _ ratQField.one_ne_zero
    (universal_mod2_monic_cubic_no_rat_root b c e h0 h1)

/-! ### Part 4: Gauss's 1796 Construction of the Regular 17-gon & Regular Pentagon -/

/-- Minimal polynomial `P_17(x) = x^8 + x^7 - 7x^6 - 6x^5 + 15x^4 + 10x^3 - 10x^2 - 4x + 1`
    of `2 cos(2π/17)` evaluated in any `CommField K`. -/
def evalP17 {K : Type} (f : CommField K) (x : K) : K :=
  let c := f.ofInt
  let p := f.pow x
  f.add (f.add (f.add (f.add (f.add (f.add (f.add (f.add
    (p 8) (p 7))
    (f.mul (c (-7)) (p 6)))
    (f.mul (c (-6)) (p 5)))
    (f.mul (c 15) (p 4)))
    (f.mul (c 10) (p 3)))
    (f.mul (c (-10)) (p 2)))
    (f.mul (c (-4)) x))
    f.one

/-- First Galois quartic factor `Q_+(t, x) = x^4 - t x^3 - (t+2) x^2 + (2t+3) x - 1`. -/
def evalQp17 {K : Type} (f : CommField K) (t x : K) : K :=
  let c := f.ofInt
  let p := f.pow x
  f.add (f.add (f.add (f.add
    (p 4)
    (f.mul (f.neg t) (p 3)))
    (f.mul (f.neg (f.add t (c 2))) (p 2)))
    (f.mul (f.add (f.mul (c 2) t) (c 3)) x))
    (c (-1))

/-- Second Galois quartic factor `Q_-(t, x) = x^4 + (t+1) x^3 + (t-1) x^2 - (2t-1) x - 1`. -/
def evalQm17 {K : Type} (f : CommField K) (t x : K) : K :=
  let c := f.ofInt
  let p := f.pow x
  f.add (f.add (f.add (f.add
    (p 4)
    (f.mul (f.add t f.one) (p 3)))
    (f.mul (f.add t (c (-1))) (p 2)))
    (f.mul (f.add (f.mul (c (-2)) t) f.one) x))
    (c (-1))

/-- Regular Pentagon Depth-1 `QuadTower` over `ℚ` (`K_1 = ℚ(√5)`). -/
abbrev PentK1 := QuadExt RatQ (ratOfInt 5)
abbrev pentF1 : CommField PentK1 := QuadExt.field ratQField (ratOfInt 5) not_sq_5_ratQ

def pentagonTower : QuadTower ratQField 1 PentK1 pentF1 (QuadExt.qEmb ratQField (ratOfInt 5)) :=
  QuadTower.step QuadTower.base (ratOfInt 5) not_sq_5_ratQ

/-- **Regular Pentagon Constructibility Theorem:**
    Inside the depth-1 quadratic tower `ℚ(√5)`, `x_5 = (-1 + √5)/2` satisfies `x_5^2 + x_5 - 1 = 0`. -/
theorem pentagon_constructible_in_depth1_quad_tower :
    ∃ x : PentK1, pentF1.add (pentF1.add (pentF1.mul x x) x) (pentF1.neg pentF1.one) = pentF1.zero := by
  let x : PentK1 := ⟨ratMk (-1) 2 (by decide), ratMk 1 2 (by decide)⟩
  refine ⟨x, ?_⟩
  apply QuadExt.ext
  · apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega
  · apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega

/-- Univariate polynomial evaluation of `List Int` (low-to-high) in any `CommField K`. -/
def zpEvalField {K : Type} (f : CommField K) : List Int → K → K
  | [], _ => f.zero
  | c :: cs, x => f.add (f.ofInt c) (f.mul x (zpEvalField f cs x))

def zpAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zpAdd p q

def zpScale (s : Int) : List Int → List Int
  | [] => []
  | a :: p => (s * a) :: zpScale s p

def zpMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q =>
    if a == 0 then 0 :: zpMul p q
    else zpAdd (zpScale a q) (0 :: zpMul p q)

theorem zpEvalField_add {K : Type} (f : CommField K) :
    ∀ (p q : List Int) (x : K),
      zpEvalField f (zpAdd p q) x = f.add (zpEvalField f p x) (zpEvalField f q x) := by
  intro p
  induction p with
  | nil => intro q x; simp only [zpAdd, zpEvalField, f.zero_add]
  | cons a ps ih =>
    intro q x
    cases q with
    | nil => simp only [zpAdd, zpEvalField, f.add_zero]
    | cons b qs =>
      simp only [zpAdd, zpEvalField, ih, f.ofInt_add, f.left_distrib]; ac_rfl

theorem zpEvalField_scale {K : Type} (f : CommField K) (s : Int) :
    ∀ (p : List Int) (x : K),
      zpEvalField f (zpScale s p) x = f.mul (f.ofInt s) (zpEvalField f p x) := by
  intro p
  induction p with
  | nil => intro x; simp only [zpScale, zpEvalField, f.mul_zero]
  | cons a ps ih =>
    intro x
    simp only [zpScale, zpEvalField, ih, f.ofInt_mul, f.left_distrib]
    congr 1; ac_rfl

theorem zpEvalField_mul {K : Type} (f : CommField K) :
    ∀ (p q : List Int) (x : K),
      zpEvalField f (zpMul p q) x = f.mul (zpEvalField f p x) (zpEvalField f q x) := by
  intro p
  induction p with
  | nil => intro q x; simp only [zpMul, zpEvalField, f.zero_mul]
  | cons a ps ih =>
    intro q x
    unfold zpMul
    by_cases ha : (a == 0) = true
    · simp only [ha, ↓reduceIte, zpEvalField, ih]
      have ha0 : a = 0 := beq_iff_eq.mp ha
      rw [ha0, f.ofInt_zero, f.zero_add, f.zero_add, f.mul_assoc]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, zpEvalField_add, zpEvalField_scale,
        zpEvalField, f.ofInt_zero, f.zero_add, ih]
      rw [f.right_distrib, f.mul_assoc]

/-- Exact evaluation of `List K` polynomials (low-to-high) in `CommField K`. -/
def kPolyEval {K : Type} (f : CommField K) : List K → K → K
  | [], _ => f.zero
  | c :: cs, x => f.add c (f.mul x (kPolyEval f cs x))

def kPolyAdd {K : Type} (f : CommField K) : List K → List K → List K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => f.add a b :: kPolyAdd f p q

def kPolyScale {K : Type} (f : CommField K) (s : K) : List K → List K
  | [] => []
  | a :: p => f.mul s a :: kPolyScale f s p

def kPolyMul {K : Type} (f : CommField K) : List K → List K → List K
  | [], _ => []
  | a :: p, q => kPolyAdd f (kPolyScale f a q) (f.zero :: kPolyMul f p q)

theorem kPolyEval_add {K : Type} (f : CommField K) :
    ∀ (p q : List K) (x : K),
      kPolyEval f (kPolyAdd f p q) x = f.add (kPolyEval f p x) (kPolyEval f q x) := by
  intro p
  induction p with
  | nil => intro q x; simp only [kPolyAdd, kPolyEval, f.zero_add]
  | cons a ps ih =>
    intro q x
    cases q with
    | nil => simp only [kPolyAdd, kPolyEval, f.add_zero]
    | cons b qs =>
      simp only [kPolyAdd, kPolyEval, ih, f.left_distrib]; ac_rfl

theorem kPolyEval_scale {K : Type} (f : CommField K) (s : K) :
    ∀ (p : List K) (x : K),
      kPolyEval f (kPolyScale f s p) x = f.mul s (kPolyEval f p x) := by
  intro p
  induction p with
  | nil => intro x; simp only [kPolyScale, kPolyEval, f.mul_zero]
  | cons a ps ih =>
    intro x
    simp only [kPolyScale, kPolyEval, ih, f.left_distrib]
    congr 1; ac_rfl

theorem kPolyEval_mul {K : Type} (f : CommField K) :
    ∀ (p q : List K) (x : K),
      kPolyEval f (kPolyMul f p q) x = f.mul (kPolyEval f p x) (kPolyEval f q x) := by
  intro p
  induction p with
  | nil => intro q x; simp only [kPolyMul, kPolyEval, f.zero_mul]
  | cons a ps ih =>
    intro q x
    simp only [kPolyMul, kPolyEval_add, kPolyEval_scale, kPolyEval, f.zero_add, ih]
    rw [f.right_distrib, f.mul_assoc]

theorem gauss17_t_sq {K : Type} (f : CommField K) {t : K}
    (ht : f.add (f.add (f.mul t t) t) (f.ofInt (-4)) = f.zero) :
    f.mul t t = f.add (f.ofInt 4) (f.neg t) := by
  have h1 : f.add (f.mul t t) (f.add t (f.ofInt (-4))) = f.zero := by
    rw [← f.add_assoc]; exact ht
  have h2 := f.eq_neg_of_add_eq_zero h1
  rw [h2, f.neg_add_distrib, f.add_comm]
  congr 1; rw [← f.ofInt_neg]; rfl

/-- Helper: linear-in-`t` algebra under `t^2 + t - 4 = 0`. -/
private theorem g17_lin_mul {K : Type} (f : CommField K) {t : K}
    (htsq : f.mul t t = f.add (f.ofInt 4) (f.neg t)) (a b c d : Int) :
    f.mul (f.add (f.ofInt a) (f.mul (f.ofInt b) t)) (f.add (f.ofInt c) (f.mul (f.ofInt d) t)) =
    f.add (f.ofInt (a * c + 4 * b * d)) (f.mul (f.ofInt (a * d + b * c - b * d)) t) := by
  rw [f.left_distrib, f.right_distrib, f.right_distrib, ← f.ofInt_mul a c]
  have t1 : f.mul (f.mul (f.ofInt b) t) (f.ofInt c) = f.mul (f.ofInt (b * c)) t := by
    have hr : f.mul (f.mul (f.ofInt b) t) (f.ofInt c) = f.mul (f.mul (f.ofInt b) (f.ofInt c)) t := by ac_rfl
    rw [hr, ← f.ofInt_mul]
  have t2 : f.mul (f.ofInt a) (f.mul (f.ofInt d) t) = f.mul (f.ofInt (a * d)) t := by
    rw [← f.mul_assoc, ← f.ofInt_mul]
  have t3 : f.mul (f.mul (f.ofInt b) t) (f.mul (f.ofInt d) t) =
      f.add (f.ofInt (4 * b * d)) (f.mul (f.ofInt (-(b * d))) t) := by
    have hr : f.mul (f.mul (f.ofInt b) t) (f.mul (f.ofInt d) t) =
        f.mul (f.mul (f.ofInt b) (f.ofInt d)) (f.mul t t) := by ac_rfl
    rw [hr, htsq, ← f.ofInt_mul b d, f.left_distrib, ← f.ofInt_mul (b * d) 4, f.mul_neg,
        ← f.neg_mul, ← f.ofInt_neg (b * d)]
    have h4 : b * d * 4 = 4 * b * d := by ac_rfl
    rw [h4]
  rw [t1, t2, t3]
  have hre : f.add (f.add (f.ofInt (a * c)) (f.mul (f.ofInt (b * c)) t))
      (f.add (f.mul (f.ofInt (a * d)) t) (f.add (f.ofInt (4 * b * d)) (f.mul (f.ofInt (-(b * d))) t))) =
      f.add (f.add (f.ofInt (a * c)) (f.ofInt (4 * b * d)))
        (f.add (f.add (f.mul (f.ofInt (a * d)) t) (f.mul (f.ofInt (b * c)) t)) (f.mul (f.ofInt (-(b * d))) t)) := by ac_rfl
  rw [hre, ← f.ofInt_add (a * c) (4 * b * d), ← f.right_distrib, ← f.right_distrib,
      ← f.ofInt_add (a * d) (b * c), ← f.ofInt_add (a * d + b * c) (-(b * d))]
  rfl

private theorem g17_lin_add {K : Type} (f : CommField K) (t : K) (a b c d : Int) :
    f.add (f.add (f.ofInt a) (f.mul (f.ofInt b) t)) (f.add (f.ofInt c) (f.mul (f.ofInt d) t)) =
    f.add (f.ofInt (a + c)) (f.mul (f.ofInt (b + d)) t) := by
  have hr : f.add (f.add (f.ofInt a) (f.mul (f.ofInt b) t)) (f.add (f.ofInt c) (f.mul (f.ofInt d) t)) =
      f.add (f.add (f.ofInt a) (f.ofInt c)) (f.add (f.mul (f.ofInt b) t) (f.mul (f.ofInt d) t)) := by ac_rfl
  rw [hr, ← f.ofInt_add a c, ← f.right_distrib, ← f.ofInt_add b d]

private theorem kPolyEval_4 {K : Type} (f : CommField K) (c0 c1 c2 c3 c4 x : K) :
    kPolyEval f [c0, c1, c2, c3, c4] x =
    f.add (f.add (f.add (f.add (f.mul c4 (f.pow x 4)) (f.mul c3 (f.pow x 3)))
      (f.mul c2 (f.pow x 2))) (f.mul c1 x)) c0 := by
  simp only [kPolyEval, CommField.pow, f.mul_zero, f.add_zero, f.one_mul, f.left_distrib]
  have t1 : f.mul x c1 = f.mul c1 x := by ac_rfl
  have t2 : f.mul x (f.mul x c2) = f.mul c2 (f.mul x x) := by ac_rfl
  have t3 : f.mul x (f.mul x (f.mul x c3)) = f.mul c3 (f.mul (f.mul x x) x) := by ac_rfl
  have t4 : f.mul x (f.mul x (f.mul x (f.mul x c4))) = f.mul c4 (f.mul (f.mul (f.mul x x) x) x) := by ac_rfl
  rw [t1, t2, t3, t4]; ac_rfl

private theorem kPolyEval_8 {K : Type} (f : CommField K) (c0 c1 c2 c3 c4 c5 c6 c7 c8 x : K) :
    kPolyEval f [c0, c1, c2, c3, c4, c5, c6, c7, c8] x =
    f.add (f.add (f.add (f.add (f.add (f.add (f.add (f.add
      (f.mul c8 (f.pow x 8)) (f.mul c7 (f.pow x 7)))
      (f.mul c6 (f.pow x 6))) (f.mul c5 (f.pow x 5)))
      (f.mul c4 (f.pow x 4))) (f.mul c3 (f.pow x 3)))
      (f.mul c2 (f.pow x 2))) (f.mul c1 x)) c0 := by
  simp only [kPolyEval, CommField.pow, f.mul_zero, f.add_zero, f.one_mul, f.left_distrib]
  have e1 : f.mul x c1 = f.mul c1 x := by ac_rfl
  have e2 : f.mul x (f.mul x c2) = f.mul c2 (f.mul x x) := by ac_rfl
  have e3 : f.mul x (f.mul x (f.mul x c3)) = f.mul c3 (f.mul (f.mul x x) x) := by ac_rfl
  have e4 : f.mul x (f.mul x (f.mul x (f.mul x c4))) = f.mul c4 (f.mul (f.mul (f.mul x x) x) x) := by ac_rfl
  have e5 : f.mul x (f.mul x (f.mul x (f.mul x (f.mul x c5)))) =
      f.mul c5 (f.mul (f.mul (f.mul (f.mul x x) x) x) x) := by ac_rfl
  have e6 : f.mul x (f.mul x (f.mul x (f.mul x (f.mul x (f.mul x c6))))) =
      f.mul c6 (f.mul (f.mul (f.mul (f.mul (f.mul x x) x) x) x) x) := by ac_rfl
  have e7 : f.mul x (f.mul x (f.mul x (f.mul x (f.mul x (f.mul x (f.mul x c7)))))) =
      f.mul c7 (f.mul (f.mul (f.mul (f.mul (f.mul (f.mul x x) x) x) x) x) x) := by ac_rfl
  have e8 : f.mul x (f.mul x (f.mul x (f.mul x (f.mul x (f.mul x (f.mul x (f.mul x c8))))))) =
      f.mul c8 (f.mul (f.mul (f.mul (f.mul (f.mul (f.mul (f.mul x x) x) x) x) x) x) x) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8]; ac_rfl

private theorem cf_neg_ofInt_neg1 {K : Type} (f : CommField K) : f.neg (f.ofInt (-1)) = f.one := by
  rw [← f.ofInt_neg (-1)]; exact f.ofInt_one

private theorem cf_neg_eq_mul_neg1 {K : Type} (f : CommField K) (a : K) :
    f.neg a = f.mul (f.ofInt (-1)) a := by
  calc f.neg a = f.neg (f.mul f.one a) := by rw [f.one_mul]
    _ = f.neg (f.mul (f.ofInt 1) a) := by rw [f.ofInt_one]
    _ = f.mul (f.neg (f.ofInt 1)) a := (f.neg_mul (f.ofInt 1) a).symm
    _ = f.mul (f.ofInt (-1)) a := by rw [← f.ofInt_neg 1]

/-- **Universal Gauss Stage-2 Coupling Law:**
    Over ANY field `K` (`2 ≠ 0`), `t^2 + t - 4 = 0`, `u^2 - t u - 1 = 0`, and
    `2 w = (t + 1) u - t - 3` imply `w^2 + (t + 1) w - 1 = 0`! -/
theorem gauss17_w_satisfies_conj_quad {K : Type} (f : CommField K)
    (h2 : f.ofInt 2 ≠ f.zero) {t u w : K}
    (ht : f.add (f.add (f.mul t t) t) (f.ofInt (-4)) = f.zero)
    (hu : f.add (f.add (f.mul u u) (f.neg (f.mul t u))) (f.ofInt (-1)) = f.zero)
    (hw : f.mul (f.ofInt 2) w =
      f.add (f.add (f.mul (f.add t f.one) u) (f.neg t)) (f.ofInt (-3))) :
    f.add (f.add (f.mul w w) (f.mul (f.add t f.one) w)) (f.ofInt (-1)) = f.zero := by
  have h4ne : f.mul (f.ofInt 2) (f.ofInt 2) ≠ f.zero := f.mul_ne_zero h2 h2
  have htsq := gauss17_t_sq f ht
  have husq : f.mul u u = f.add (f.mul t u) f.one := by
    have h1 : f.add (f.mul u u) (f.add (f.neg (f.mul t u)) (f.ofInt (-1))) = f.zero := by
      rw [← f.add_assoc]; exact hu
    have h2' := f.eq_neg_of_add_eq_zero h1
    rw [h2', f.neg_add_distrib, f.neg_neg, cf_neg_ofInt_neg1]
  let L (a b : Int) : K := f.add (f.ofInt a) (f.mul (f.ofInt b) t)
  have hL_add : ∀ a b c d, f.add (L a b) (L c d) = L (a + c) (b + d) := g17_lin_add f t
  have hL_mul : ∀ a b c d, f.mul (L a b) (L c d) = L (a * c + 4 * b * d) (a * d + b * c - b * d) :=
    g17_lin_mul f htsq
  have hL0 : L 0 0 = f.zero := by dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero]
  have hLc : ∀ n : Int, L n 0 = f.ofInt n := by
    intro n; dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero]
  have hA : f.add t f.one = L 1 1 := by
    dsimp only [L]; rw [f.ofInt_one, f.one_mul, f.add_comm]
  have hB : f.add (f.neg t) (f.ofInt (-3)) = L (-3) (-1) := by
    dsimp only [L]; rw [f.add_comm, cf_neg_eq_mul_neg1]
  have hT : t = L 0 1 := by
    dsimp only [L]; rw [f.ofInt_zero, f.zero_add, f.ofInt_one, f.one_mul]
  have h2w : f.mul (f.ofInt 2) w = f.add (f.mul (L 1 1) u) (L (-3) (-1)) := by
    rw [hw, f.add_assoc, hA, hB]
  have h4eq : f.mul (f.ofInt 4) (f.add (f.add (f.mul w w) (f.mul (f.add t f.one) w)) (f.ofInt (-1))) =
      f.add (f.add (f.mul (f.mul (f.ofInt 2) w) (f.mul (f.ofInt 2) w))
        (f.mul (f.mul (f.ofInt 2) (f.add t f.one)) (f.mul (f.ofInt 2) w))) (f.ofInt (-4)) := by
    have h4 : f.ofInt 4 = f.mul (f.ofInt 2) (f.ofInt 2) := f.ofInt_mul 2 2
    rw [f.left_distrib, f.left_distrib, ← f.ofInt_mul]
    congr 1; congr 1
    · rw [h4]; ac_rfl
    · rw [h4]; ac_rfl
  have hrhs0 : f.add (f.add (f.mul (f.mul (f.ofInt 2) w) (f.mul (f.ofInt 2) w))
      (f.mul (f.mul (f.ofInt 2) (f.add t f.one)) (f.mul (f.ofInt 2) w))) (f.ofInt (-4)) = f.zero := by
    rw [h2w, hA, ← hLc 2, ← hLc (-4), hL_mul]
    have h2A : L (2 * 1 + 4 * 0 * 1) (2 * 1 + 0 * 1 - 0 * 1) = L 2 2 := rfl
    rw [h2A]
    have p1 : f.mul (f.mul (L 1 1) u) (f.mul (L 1 1) u) =
        f.add (f.mul (L 4 4) u) (L 5 1) := by
      have hr : f.mul (f.mul (L 1 1) u) (f.mul (L 1 1) u) =
          f.mul (f.mul (L 1 1) (L 1 1)) (f.mul u u) := by ac_rfl
      rw [hr, husq, hL_mul, f.left_distrib, f.mul_one, ← f.mul_assoc, hT, hL_mul]; rfl
    have p2 : f.mul (L (-3) (-1)) (f.mul (L 1 1) u) = f.mul (L (-7) (-3)) u := by
      have hr : f.mul (L (-3) (-1)) (f.mul (L 1 1) u) = f.mul (f.mul (L (-3) (-1)) (L 1 1)) u := by ac_rfl
      rw [hr, hL_mul]; rfl
    have p3 : f.mul (f.mul (L 1 1) u) (L (-3) (-1)) = f.mul (L (-7) (-3)) u := by
      have hr : f.mul (f.mul (L 1 1) u) (L (-3) (-1)) = f.mul (f.mul (L 1 1) (L (-3) (-1))) u := by ac_rfl
      rw [hr, hL_mul]; rfl
    have p4 : f.mul (L (-3) (-1)) (L (-3) (-1)) = L 13 5 := hL_mul (-3) (-1) (-3) (-1)
    have p5 : f.mul (L 2 2) (f.mul (L 1 1) u) = f.mul (L 10 2) u := by
      rw [← f.mul_assoc, hL_mul]; rfl
    have p6 : f.mul (L 2 2) (L (-3) (-1)) = L (-14) (-6) := hL_mul 2 2 (-3) (-1)
    have hexp1 : f.mul (f.add (f.mul (L 1 1) u) (L (-3) (-1))) (f.add (f.mul (L 1 1) u) (L (-3) (-1))) =
        f.add (f.add (f.add (f.mul (L 4 4) u) (L 5 1)) (f.mul (L (-7) (-3)) u))
          (f.add (f.mul (L (-7) (-3)) u) (L 13 5)) := by
      rw [f.right_distrib,
          f.left_distrib (f.mul (L 1 1) u) (f.mul (L 1 1) u) (L (-3) (-1)),
          f.left_distrib (L (-3) (-1)) (f.mul (L 1 1) u) (L (-3) (-1)),
          p1, p2, p3, p4]
    have hexp2 : f.mul (L 2 2) (f.add (f.mul (L 1 1) u) (L (-3) (-1))) =
        f.add (f.mul (L 10 2) u) (L (-14) (-6)) := by
      rw [f.left_distrib, p5, p6]
    rw [hexp1, hexp2]
    have hrearr : f.add (f.add (f.add (f.add (f.add (f.mul (L 4 4) u) (L 5 1)) (f.mul (L (-7) (-3)) u))
        (f.add (f.mul (L (-7) (-3)) u) (L 13 5)))
        (f.add (f.mul (L 10 2) u) (L (-14) (-6)))) (L (-4) 0) =
        f.add (f.mul (f.add (f.add (f.add (L 4 4) (L (-7) (-3))) (L (-7) (-3))) (L 10 2)) u)
          (f.add (f.add (f.add (L 5 1) (L 13 5)) (L (-14) (-6))) (L (-4) 0)) := by
      simp only [f.right_distrib]; ac_rfl
    rw [hrearr, hL_add, hL_add, hL_add, hL_add, hL_add, hL_add]
    have hz1 : L (4 + -7 + -7 + 10) (4 + -3 + -3 + 2) = f.zero := hL0
    have hz2 : L (5 + 13 + -14 + -4) (1 + 5 + -6 + 0) = f.zero := hL0
    rw [hz1, hz2, f.zero_mul, f.zero_add]
  rw [hrhs0] at h4eq
  have h4eq' : f.mul (f.mul (f.ofInt 2) (f.ofInt 2))
      (f.add (f.add (f.mul w w) (f.mul (f.add t f.one) w)) (f.ofInt (-1))) = f.zero := by
    rw [← f.ofInt_mul 2 2]; exact h4eq
  rcases f.mul_eq_zero h4eq' with h4z | hres
  · exact absurd h4z h4ne
  · exact hres

/-- **Universal Gauss Stage-3 Quartic Factorization:**
    `(x^2 - u x + w)(x^2 - (t - u) x + (-1 - t - w)) = Q_+(t, x)`! -/
theorem gauss17_quartic_factor {K : Type} (f : CommField K)
    (h2 : f.ofInt 2 ≠ f.zero) {t u w : K}
    (ht : f.add (f.add (f.mul t t) t) (f.ofInt (-4)) = f.zero)
    (hu : f.add (f.add (f.mul u u) (f.neg (f.mul t u))) (f.ofInt (-1)) = f.zero)
    (hw : f.mul (f.ofInt 2) w =
      f.add (f.add (f.mul (f.add t f.one) u) (f.neg t)) (f.ofInt (-3))) (x : K) :
    f.mul (f.add (f.add (f.mul x x) (f.mul (f.neg u) x)) w)
      (f.add (f.add (f.mul x x) (f.mul (f.neg (f.sub t u)) x))
        (f.add (f.add (f.ofInt (-1)) (f.neg t)) (f.neg w))) =
    evalQp17 f t x := by
  have hwq := gauss17_w_satisfies_conj_quad f h2 ht hu hw
  let u2 := f.sub t u
  let w2 := f.add (f.add (f.ofInt (-1)) (f.neg t)) (f.neg w)
  have hL : f.mul (f.add (f.add (f.mul x x) (f.mul (f.neg u) x)) w)
      (f.add (f.add (f.mul x x) (f.mul (f.neg u2) x)) w2) =
      kPolyEval f (kPolyMul f [w, f.neg u, f.one] [w2, f.neg u2, f.one]) x := by
    rw [kPolyEval_mul]
    have hp : ∀ (a b : K), kPolyEval f [b, f.neg a, f.one] x =
        f.add (f.add (f.mul x x) (f.mul (f.neg a) x)) b := by
      intro a b
      simp only [kPolyEval, f.mul_zero, f.add_zero, f.mul_one, f.left_distrib]
      rw [f.mul_comm x (f.neg a)]; ac_rfl
    rw [hp u w, hp u2 w2]
  have hR : evalQp17 f t x =
      kPolyEval f [f.ofInt (-1), f.add (f.mul (f.ofInt 2) t) (f.ofInt 3),
        f.neg (f.add t (f.ofInt 2)), f.neg t, f.one] x := by
    rw [kPolyEval_4, f.one_mul]; rfl
  rw [hL, hR]; congr 1
  dsimp only [kPolyMul, kPolyAdd, kPolyScale]
  simp only [f.add_zero, f.one_mul, f.mul_one]
  have hc0 : f.mul w w2 = f.ofInt (-1) := by
    dsimp only [w2]
    have hw2_eq : f.add (f.add (f.ofInt (-1)) (f.neg t)) (f.neg w) =
        f.neg (f.add (f.add t f.one) w) := by
      rw [f.neg_add_distrib, f.neg_add_distrib, ← f.ofInt_one, ← f.ofInt_neg]; ac_rfl
    rw [hw2_eq, f.mul_neg, f.left_distrib, f.mul_comm w (f.add t f.one), f.add_comm]
    have hsum : f.add (f.mul w w) (f.mul (f.add t f.one) w) = f.one := by
      have := f.eq_neg_of_add_eq_zero hwq
      rw [this, cf_neg_ofInt_neg1]
    rw [hsum, ← f.ofInt_one, ← f.ofInt_neg]
  have hc3 : f.add (f.neg u) (f.neg u2) = f.neg t := by
    dsimp only [u2, CommField.sub]
    rw [f.neg_add_distrib, f.neg_neg]
    have hr : f.add (f.neg u) (f.add (f.neg t) u) = f.add (f.add (f.neg u) u) (f.neg t) := by ac_rfl
    rw [hr, f.neg_add, f.zero_add]
  have hc2 : f.add w (f.add (f.mul (f.neg u) (f.neg u2)) w2) = f.neg (f.add t (f.ofInt 2)) := by
    have huu2 : f.mul (f.neg u) (f.neg u2) = f.ofInt (-1) := by
      dsimp only [u2, CommField.sub]
      rw [f.neg_mul_neg, f.left_distrib, f.mul_neg, f.mul_comm u t]
      have h1 : f.add (f.mul u u) (f.neg (f.mul t u)) = f.one := by
        have := f.eq_neg_of_add_eq_zero hu
        rw [this, cf_neg_ofInt_neg1]
      have h2' := congrArg f.neg h1
      rw [f.neg_add_distrib, f.neg_neg, f.add_comm, ← f.ofInt_one, ← f.ofInt_neg] at h2'
      exact h2'
    dsimp only [w2]
    rw [huu2]
    have hr : f.add w (f.add (f.ofInt (-1)) (f.add (f.add (f.ofInt (-1)) (f.neg t)) (f.neg w))) =
        f.add (f.add w (f.neg w)) (f.add (f.neg t) (f.add (f.ofInt (-1)) (f.ofInt (-1)))) := by ac_rfl
    rw [hr, f.add_neg, f.zero_add, ← f.ofInt_add (-1) (-1), f.neg_add_distrib, ← f.ofInt_neg 2]; rfl
  have hc1 : f.add (f.mul w (f.neg u2)) (f.mul (f.neg u) w2) =
      f.add (f.mul (f.ofInt 2) t) (f.ofInt 3) := by
    have h2eq : f.mul (f.ofInt 2) (f.add (f.mul w (f.neg u2)) (f.mul (f.neg u) w2)) =
        f.mul (f.ofInt 2) (f.add (f.mul (f.ofInt 2) t) (f.ofInt 3)) := by
      have hsimp : f.add (f.mul w (f.neg u2)) (f.mul (f.neg u) w2) =
          f.add (f.add (f.mul (f.mul (f.ofInt 2) w) u) (f.mul (f.neg t) w))
            (f.mul (f.add t f.one) u) := by
        dsimp only [u2, w2, CommField.sub]
        simp only [f.neg_add_distrib, f.neg_neg, f.left_distrib, f.neg_mul, f.mul_neg]
        have hu1 : f.neg (f.mul u (f.ofInt (-1))) = u := by
          rw [← f.mul_neg, cf_neg_ofInt_neg1, f.mul_one]
        rw [hu1]
        have h2wu : f.add (f.mul w u) (f.mul u w) = f.mul (f.mul (f.ofInt 2) w) u := by
          have h2w' : f.mul (f.ofInt 2) w = f.add w w := by
            change f.mul (f.add (f.add f.zero f.one) f.one) w = f.add w w
            rw [f.zero_add, f.right_distrib, f.one_mul]
          rw [h2w', f.right_distrib, f.mul_comm u w]
        have htu : f.add u (f.mul u t) = f.mul (f.add t f.one) u := by
          rw [f.right_distrib, f.one_mul, f.mul_comm u t, f.add_comm]
        have hwt : f.neg (f.mul w t) = f.neg (f.mul t w) := by rw [f.mul_comm w t]
        have hre : f.add (f.add (f.neg (f.mul w t)) (f.mul w u))
            (f.add (f.add u (f.mul u t)) (f.mul u w)) =
            f.add (f.add (f.add (f.mul w u) (f.mul u w)) (f.neg (f.mul w t))) (f.add u (f.mul u t)) := by ac_rfl
        rw [hre, h2wu, htu, hwt]
      rw [hsimp, f.left_distrib, f.left_distrib]
      have hm1 : f.mul (f.ofInt 2) (f.mul (f.neg t) w) = f.mul (f.neg t) (f.mul (f.ofInt 2) w) := by ac_rfl
      rw [hm1, hw]
      have htsq := gauss17_t_sq f ht
      have husq : f.mul u u = f.add (f.mul t u) f.one := by
        have h1 : f.add (f.mul u u) (f.add (f.neg (f.mul t u)) (f.ofInt (-1))) = f.zero := by
          rw [← f.add_assoc]; exact hu
        have h2' := f.eq_neg_of_add_eq_zero h1
        rw [h2', f.neg_add_distrib, f.neg_neg, cf_neg_ofInt_neg1]
      let L (a b : Int) : K := f.add (f.ofInt a) (f.mul (f.ofInt b) t)
      have hL_add : ∀ a b c d, f.add (L a b) (L c d) = L (a + c) (b + d) := g17_lin_add f t
      have hL_mul : ∀ a b c d, f.mul (L a b) (L c d) = L (a * c + 4 * b * d) (a * d + b * c - b * d) :=
        g17_lin_mul f htsq
      have hL0 : L 0 0 = f.zero := by dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero]
      have hLc : ∀ n : Int, L n 0 = f.ofInt n := by
        intro n; dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero]
      have hA : f.add t f.one = L 1 1 := by dsimp only [L]; rw [f.ofInt_one, f.one_mul, f.add_comm]
      have hB : f.add (f.neg t) (f.ofInt (-3)) = L (-3) (-1) := by
        dsimp only [L]; rw [f.add_comm, cf_neg_eq_mul_neg1]
      have hNT : f.neg t = L 0 (-1) := by
        dsimp only [L]; rw [f.ofInt_zero, f.zero_add, cf_neg_eq_mul_neg1]
      have hT : t = L 0 1 := by dsimp only [L]; rw [f.ofInt_zero, f.zero_add, f.ofInt_one, f.one_mul]
      rw [f.add_assoc (f.mul (f.add t f.one) u), hA, hB, hNT]
      have p1 : f.mul (L 2 0) (f.mul (f.mul (L 1 1) u) u) = f.add (f.mul (L 8 0) u) (L 2 2) := by
        have hr : f.mul (L 2 0) (f.mul (f.mul (L 1 1) u) u) =
            f.mul (f.mul (L 2 0) (L 1 1)) (f.mul u u) := by ac_rfl
        rw [hr, husq, hL_mul, f.left_distrib, f.mul_one, ← f.mul_assoc, hT, hL_mul]; rfl
      have p2 : f.mul (L 2 0) (f.mul (L (-3) (-1)) u) = f.mul (L (-6) (-2)) u := by
        rw [← f.mul_assoc, hL_mul]; rfl
      have p3 : f.mul (L 0 (-1)) (f.mul (L 1 1) u) = f.mul (L (-4) 0) u := by
        rw [← f.mul_assoc, hL_mul]; rfl
      have p4 : f.mul (L 0 (-1)) (L (-3) (-1)) = L 4 2 := hL_mul 0 (-1) (-3) (-1)
      have p5 : f.mul (L 2 0) (f.mul (L 1 1) u) = f.mul (L 2 2) u := by
        rw [← f.mul_assoc, hL_mul]; rfl
      have hexp1 : f.mul (L 2 0) (f.mul (f.add (f.mul (L 1 1) u) (L (-3) (-1))) u) =
          f.add (f.add (f.mul (L 8 0) u) (L 2 2)) (f.mul (L (-6) (-2)) u) := by
        rw [f.right_distrib (f.mul (L 1 1) u) (L (-3) (-1)) u, f.left_distrib (L 2 0), p1, p2]
      have hexp2 : f.mul (L 0 (-1)) (f.add (f.mul (L 1 1) u) (L (-3) (-1))) =
          f.add (f.mul (L (-4) 0) u) (L 4 2) := by
        rw [f.left_distrib (L 0 (-1)), p3, p4]
      have hlhs : f.add (f.add (f.mul (f.ofInt 2) (f.mul (f.add (f.mul (L 1 1) u) (L (-3) (-1))) u))
          (f.mul (L 0 (-1)) (f.add (f.mul (L 1 1) u) (L (-3) (-1)))))
          (f.mul (f.ofInt 2) (f.mul (L 1 1) u)) = L 6 4 := by
        rw [← hLc 2, hexp1, hexp2, p5]
        have hrearr : f.add (f.add (f.add (f.add (f.mul (L 8 0) u) (L 2 2)) (f.mul (L (-6) (-2)) u))
            (f.add (f.mul (L (-4) 0) u) (L 4 2))) (f.mul (L 2 2) u) =
            f.add (f.mul (f.add (f.add (f.add (L 8 0) (L (-6) (-2))) (L (-4) 0)) (L 2 2)) u)
              (f.add (L 2 2) (L 4 2)) := by
          simp only [f.right_distrib]; ac_rfl
        rw [hrearr, hL_add, hL_add, hL_add, hL_add]
        have hz : L (8 + -6 + -4 + 2) (0 + -2 + 0 + 2) = f.zero := hL0
        rw [hz, f.zero_mul, f.zero_add]; rfl
      have hrhs : f.mul (f.ofInt 2) (f.add (f.mul (f.ofInt 2) t) (f.ofInt 3)) = L 6 4 := by
        have h32 : f.add (f.mul (f.ofInt 2) t) (f.ofInt 3) = L 3 2 := by dsimp only [L]; ac_rfl
        rw [h32, ← hLc 2, hL_mul]; rfl
      rw [hlhs, hrhs]
    have hdiff : f.mul (f.ofInt 2) (f.sub (f.add (f.mul w (f.neg u2)) (f.mul (f.neg u) w2))
        (f.add (f.mul (f.ofInt 2) t) (f.ofInt 3))) = f.zero := by
      dsimp only [CommField.sub]
      rw [f.left_distrib, f.mul_neg (f.ofInt 2), h2eq, f.add_neg]
    rcases f.mul_eq_zero hdiff with hz | hsub
    · exact absurd hz h2
    · exact (f.sub_eq_zero_iff _ _).mp hsub
  rw [hc0, hc1, hc2, hc3]

/-- **Universal Gauss Stage-1 Octic Factorization:**
    Over ANY `CommField K`, if `t^2 + t - 4 = 0`, then `Q_+(t, x) * Q_-(t, x) = P_17(x)`! -/
theorem gauss17_octic_factor {K : Type} (f : CommField K) {t : K}
    (ht : f.add (f.add (f.mul t t) t) (f.ofInt (-4)) = f.zero) (x : K) :
    f.mul (evalQp17 f t x) (evalQm17 f t x) = evalP17 f x := by
  have htsq := gauss17_t_sq f ht
  have hlin := g17_lin_mul f htsq
  have hadd_lin := g17_lin_add f t
  let L (a b : Int) : K := f.add (f.ofInt a) (f.mul (f.ofInt b) t)
  have hQp : evalQp17 f t x = kPolyEval f [L (-1) 0, L 3 2, L (-2) (-1), L 0 (-1), L 1 0] x := by
    have hL0 : L (-1) 0 = f.ofInt (-1) := by dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero]
    have hL1 : L 3 2 = f.add (f.mul (f.ofInt 2) t) (f.ofInt 3) := by dsimp only [L]; ac_rfl
    have hL2 : L (-2) (-1) = f.neg (f.add t (f.ofInt 2)) := by
      dsimp only [L]; rw [f.neg_add_distrib, f.add_comm, ← f.ofInt_neg 2, cf_neg_eq_mul_neg1]
    have hL3 : L 0 (-1) = f.neg t := by
      dsimp only [L]; rw [f.ofInt_zero, f.zero_add, cf_neg_eq_mul_neg1]
    have hL4 : L 1 0 = f.one := by dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero, f.ofInt_one]
    rw [hL0, hL1, hL2, hL3, hL4, kPolyEval_4, f.one_mul]; rfl
  have hQm : evalQm17 f t x = kPolyEval f [L (-1) 0, L 1 (-2), L (-1) 1, L 1 1, L 1 0] x := by
    have hL0 : L (-1) 0 = f.ofInt (-1) := by dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero]
    have hL1 : L 1 (-2) = f.add (f.mul (f.ofInt (-2)) t) f.one := by dsimp only [L]; rw [f.ofInt_one]; ac_rfl
    have hL2 : L (-1) 1 = f.add t (f.ofInt (-1)) := by dsimp only [L]; rw [f.ofInt_one, f.one_mul]; ac_rfl
    have hL3 : L 1 1 = f.add t f.one := by dsimp only [L]; rw [f.ofInt_one, f.one_mul]; ac_rfl
    have hL4 : L 1 0 = f.one := by dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero, f.ofInt_one]
    rw [hL0, hL1, hL2, hL3, hL4, kPolyEval_4, f.one_mul]; rfl
  have hP17 : evalP17 f x =
      kPolyEval f [L 1 0, L (-4) 0, L (-10) 0, L 10 0, L 15 0, L (-6) 0, L (-7) 0, L 1 0, L 1 0] x := by
    have hLc : ∀ n : Int, L n 0 = f.ofInt n := by
      intro n; dsimp only [L]; rw [f.ofInt_zero, f.zero_mul, f.add_zero]
    simp only [hLc]
    rw [kPolyEval_8, f.ofInt_one, f.one_mul, f.one_mul]; rfl
  rw [hQp, hQm, hP17, ← kPolyEval_mul]
  congr 1
  dsimp only [kPolyMul, kPolyAdd, kPolyScale]
  simp only [f.add_zero, L, hlin, hadd_lin]
  rfl

/-- **Universal Gauss 1796 Tower Elimination Theorem:**
    Over ANY `CommField K` (`2 ≠ 0`), any solution `(t, u, w, x)` to Gauss's 3-stage
    quadratic tower automatically satisfies the exact degree-8 minimal polynomial `P_17(x) = 0`! -/
theorem gauss17_universal_tower_satisfies_minpoly {K : Type} (f : CommField K)
    (h2 : f.ofInt 2 ≠ f.zero) {t u w x : K}
    (ht : f.add (f.add (f.mul t t) t) (f.ofInt (-4)) = f.zero)
    (hu : f.add (f.add (f.mul u u) (f.neg (f.mul t u))) (f.ofInt (-1)) = f.zero)
    (hw : f.mul (f.ofInt 2) w =
      f.add (f.add (f.mul (f.add t f.one) u) (f.neg t)) (f.ofInt (-3)))
    (hx : f.add (f.add (f.mul x x) (f.mul (f.neg u) x)) w = f.zero) :
    evalP17 f x = f.zero := by
  have hqp : evalQp17 f t x = f.zero := by
    rw [← gauss17_quartic_factor f h2 ht hu hw x, hx, f.zero_mul]
  rw [← gauss17_octic_factor f ht x, hqp, f.zero_mul]

/-- Explicit Stage-1 field `K_1 = ℚ(√17)` of Gauss's 17-gon tower (compact reduced coordinates). -/
abbrev G17K1 := QuadExt RatQ (ratOfInt 17)
abbrev g17F1 : CommField G17K1 := QuadExt.field ratQField (ratOfInt 17) not_sq_17_ratQ

def g17_t  : G17K1 := ⟨ratMk (-1) 2 (by decide), ratMk 1 2 (by decide)⟩
def g17_d1 : G17K1 := ⟨ratMk 17 2 (by decide), ratMk (-1) 2 (by decide)⟩

theorem g17_d1_eq_8_sub_t : g17_d1 = g17F1.sub (g17F1.ofInt 8) g17_t := by
  apply QuadExt.ext
  · apply ratEq_sound; unfold RatEq ratRepAdd ratRepNeg; dsimp only; omega
  · apply ratEq_sound; unfold RatEq ratRepAdd ratRepNeg; dsimp only; omega

theorem g17_t_satisfies_quad :
    g17F1.add (g17F1.add (g17F1.mul g17_t g17_t) g17_t) (g17F1.ofInt (-4)) = g17F1.zero := by
  apply QuadExt.ext
  · apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega
  · apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega

/-- Relative norm `N_{K_1/ℚ}(8 - t) = 68 = 4 * 17`. -/
theorem g17_d1_norm_eq_68 : QuadExt.qNorm ratQField (ratOfInt 17) g17_d1 = ratOfInt 68 := by
  apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega

/-- Discriminant `d_1 = 8 - t` is NOT a square in `K_1 = ℚ(√17)`. -/
theorem g17_d1_not_sq : ∀ r : G17K1, g17F1.mul r r ≠ g17_d1 := by
  apply QuadExt.not_sq_of_norm_not_sq
  rw [g17_d1_norm_eq_68]
  intro s hs
  apply not_sq_17_ratQ (ratQField.mul s (ratMk 1 2 (by decide)))
  have h4 : ratQField.mul (ratMk 1 2 (by decide)) (ratMk 1 2 (by decide)) =
      ratMk 1 4 (by decide) := by
    apply ratEq_sound; unfold RatEq ratRepMul; dsimp only; omega
  have h1 : ratQField.mul (ratQField.mul s (ratMk 1 2 (by decide)))
      (ratQField.mul s (ratMk 1 2 (by decide))) =
      ratQField.mul (ratQField.mul s s) (ratMk 1 4 (by decide)) := by
    have hr : ratQField.mul (ratQField.mul s (ratMk 1 2 (by decide)))
        (ratQField.mul s (ratMk 1 2 (by decide))) =
        ratQField.mul (ratQField.mul s s) (ratQField.mul (ratMk 1 2 (by decide)) (ratMk 1 2 (by decide))) := by ac_rfl
    rw [hr, h4]
  rw [h1, hs]
  apply ratEq_sound; unfold RatEq ratRepMul; dsimp only; omega

/-- Explicit Stage-2 field `K_2 = K_1(√(8 - t))` of Gauss's 17-gon tower. -/
abbrev G17K2 := QuadExt G17K1 g17_d1
abbrev g17F2 : CommField G17K2 := QuadExt.field g17F1 g17_d1 g17_d1_not_sq

def g17_t2 : G17K2 := QuadExt.qEmb g17F1 g17_d1 g17_t
def g17_u  : G17K2 :=
  ⟨⟨ratMk (-1) 4 (by decide), ratMk 1 4 (by decide)⟩,
   ⟨ratMk 1 2 (by decide), ratOfInt 0⟩⟩
def g17_w  : G17K2 :=
  ⟨⟨ratMk (-1) 4 (by decide), ratMk (-1) 4 (by decide)⟩,
   ⟨ratMk 1 8 (by decide), ratMk 1 8 (by decide)⟩⟩
def g17_d2 : G17K2 :=
  ⟨⟨ratMk 17 4 (by decide), ratMk 3 4 (by decide)⟩,
   ⟨ratMk (-3) 4 (by decide), ratMk (-1) 4 (by decide)⟩⟩

theorem g17_u_satisfies_quad :
    g17F2.add (g17F2.add (g17F2.mul g17_u g17_u) (g17F2.neg (g17F2.mul g17_t2 g17_u)))
      (g17F2.ofInt (-1)) = g17F2.zero := by
  apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega))

theorem g17_w_satisfies_coupling :
    g17F2.mul (g17F2.ofInt 2) g17_w =
      g17F2.add (g17F2.add (g17F2.mul (g17F2.add g17_t2 g17F2.one) g17_u) (g17F2.neg g17_t2))
        (g17F2.ofInt (-3)) := by
  apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega))

theorem g17_d2_eq_u2_sub_4w :
    g17_d2 = g17F2.sub (g17F2.mul g17_u g17_u) (g17F2.mul (g17F2.ofInt 4) g17_w) := by
  apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega))

/-- Relative norm `N_{K_2/K_1}(d_2) = 17 + 4 √17 = 21 + 8 t`. -/
theorem g17_d2_norm_K1 :
    QuadExt.qNorm g17F1 g17_d1 g17_d2 = ⟨ratOfInt 17, ratOfInt 4⟩ := by
  apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega)

/-- Iterated tower norm `N_{K_2/ℚ}(d_2) = 17^2 - 17 * 4^2 = 17`! -/
theorem g17_d2_norm_Q :
    QuadExt.qNorm ratQField (ratOfInt 17) (QuadExt.qNorm g17F1 g17_d1 g17_d2) = ratOfInt 17 := by
  rw [g17_d2_norm_K1]
  apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul ratRepNeg; dsimp only; omega

/-- Discriminant `d_2 = u^2 - 4 w` is NOT a square in `K_2` (norm down to `ℚ` equals `17`!). -/
theorem g17_d2_not_sq : ∀ r : G17K2, g17F2.mul r r ≠ g17_d2 := by
  apply QuadExt.not_sq_of_norm_not_sq
  apply QuadExt.not_sq_of_norm_not_sq
  rw [g17_d2_norm_Q]
  exact not_sq_17_ratQ

/-- Explicit Stage-3 field `K_3 = K_2(√(u^2 - 4 w))` of Gauss's 17-gon tower. -/
abbrev G17K3 := QuadExt G17K2 g17_d2
abbrev g17F3 : CommField G17K3 := QuadExt.field g17F2 g17_d2 g17_d2_not_sq

/-- **Explicit Depth-3 Quadratic Extension Tower `ℚ ↪ K_1 ↪ K_2 ↪ K_3` for the Regular 17-gon!** -/
def gauss17Tower :
    QuadTower ratQField 3 G17K3 g17F3
      (fun x => QuadExt.qEmb g17F2 g17_d2 (QuadExt.qEmb g17F1 g17_d1 (QuadExt.qEmb ratQField (ratOfInt 17) x))) :=
  QuadTower.step
    (QuadTower.step
      (QuadTower.step QuadTower.base (ratOfInt 17) not_sq_17_ratQ)
      g17_d1 g17_d1_not_sq)
    g17_d2 g17_d2_not_sq

private theorem qEmb_add {K : Type} (f : CommField K) (d : K) (hns : ∀ r, f.mul r r ≠ d) (a b : K) :
    QuadExt.qEmb f d (f.add a b) = (QuadExt.field f d hns).add (QuadExt.qEmb f d a) (QuadExt.qEmb f d b) := by
  apply QuadExt.ext
  · rfl
  · exact (f.zero_add f.zero).symm

private theorem qEmb_neg {K : Type} (f : CommField K) (d : K) (hns : ∀ r, f.mul r r ≠ d) (a : K) :
    QuadExt.qEmb f d (f.neg a) = (QuadExt.field f d hns).neg (QuadExt.qEmb f d a) := by
  apply QuadExt.ext
  · rfl
  · exact f.neg_zero.symm

private theorem qEmb_mul {K : Type} (f : CommField K) (d : K) (hns : ∀ r, f.mul r r ≠ d) (a b : K) :
    QuadExt.qEmb f d (f.mul a b) = (QuadExt.field f d hns).mul (QuadExt.qEmb f d a) (QuadExt.qEmb f d b) := by
  apply QuadExt.ext
  · dsimp only [QuadExt.qEmb, QuadExt.field, QuadExt.qMul]
    rw [f.mul_zero, f.mul_zero, f.add_zero]
  · dsimp only [QuadExt.qEmb, QuadExt.field, QuadExt.qMul]
    rw [f.mul_zero, f.zero_mul, f.add_zero]

private theorem qEmb_ofNat {K : Type} (f : CommField K) (d : K) (hns : ∀ r, f.mul r r ≠ d) (n : Nat) :
    QuadExt.qEmb f d (f.ofNat n) = (QuadExt.field f d hns).ofNat n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change QuadExt.qEmb f d (f.add (f.ofNat n') f.one) =
      (QuadExt.field f d hns).add ((QuadExt.field f d hns).ofNat n') (QuadExt.qEmb f d f.one)
    rw [qEmb_add f d hns, ih]

private theorem qEmb_ofInt {K : Type} (f : CommField K) (d : K) (hns : ∀ r, f.mul r r ≠ d) (z : Int) :
    QuadExt.qEmb f d (f.ofInt z) = (QuadExt.field f d hns).ofInt z := by
  cases z with
  | ofNat n => exact qEmb_ofNat f d hns n
  | negSucc n =>
    change QuadExt.qEmb f d (f.neg (f.ofNat (n + 1))) =
      (QuadExt.field f d hns).neg ((QuadExt.field f d hns).ofNat (n + 1))
    rw [qEmb_neg f d hns, qEmb_ofNat f d hns]

/-- **LANDMARK GAUSS 1796 CONSTRUCTIBILITY THEOREM:**
    Inside the explicit depth-3 quadratic tower `gauss17Tower` over `ℚ`, the element
    `x_17 = (u + √(u^2 - 4 w)) / 2` satisfies the EXACT minimal polynomial
    `x^8 + x^7 - 7x^6 - 6x^5 + 15x^4 + 10x^3 - 10x^2 - 4x + 1 = 0` of `2 cos(2π/17)`! -/
theorem gauss17_constructible_in_depth3_quad_tower :
    ∃ x : G17K3, evalP17 g17F3 x = g17F3.zero := by
  let half2 : G17K2 := ⟨⟨ratMk 1 2 (by decide), ratOfInt 0⟩, ⟨ratOfInt 0, ratOfInt 0⟩⟩
  let x17 : G17K3 := ⟨g17F2.mul half2 g17_u, half2⟩
  refine ⟨x17, ?_⟩
  let t3 : G17K3 := QuadExt.qEmb g17F2 g17_d2 g17_t2
  let u3 : G17K3 := QuadExt.qEmb g17F2 g17_d2 g17_u
  let w3 : G17K3 := QuadExt.qEmb g17F2 g17_d2 g17_w
  have h2 : g17F3.ofInt 2 ≠ g17F3.zero := by
    intro hz
    rw [← qEmb_ofInt g17F2 g17_d2 g17_d2_not_sq 2,
        ← qEmb_ofInt g17F1 g17_d1 g17_d1_not_sq 2,
        ← qEmb_ofInt ratQField (ratOfInt 17) not_sq_17_ratQ 2] at hz
    have h0 := ratEq_exact (congrArg (fun z : G17K3 => z.re.re.re) hz)
    unfold RatEq ratRepAdd at h0; dsimp only at h0; omega
  have ht2 : g17F2.add (g17F2.add (g17F2.mul g17_t2 g17_t2) g17_t2) (g17F2.ofInt (-4)) = g17F2.zero := by
    dsimp only [g17_t2]
    rw [← qEmb_ofInt g17F1 g17_d1 g17_d1_not_sq (-4),
        ← qEmb_mul g17F1 g17_d1 g17_d1_not_sq,
        ← qEmb_add g17F1 g17_d1 g17_d1_not_sq,
        ← qEmb_add g17F1 g17_d1 g17_d1_not_sq, g17_t_satisfies_quad]; rfl
  have ht3 : g17F3.add (g17F3.add (g17F3.mul t3 t3) t3) (g17F3.ofInt (-4)) = g17F3.zero := by
    rw [← qEmb_ofInt g17F2 g17_d2 g17_d2_not_sq (-4),
        ← qEmb_mul g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_add g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_add g17F2 g17_d2 g17_d2_not_sq, ht2]; rfl
  have hu3 : g17F3.add (g17F3.add (g17F3.mul u3 u3) (g17F3.neg (g17F3.mul t3 u3)))
      (g17F3.ofInt (-1)) = g17F3.zero := by
    rw [← qEmb_ofInt g17F2 g17_d2 g17_d2_not_sq (-1),
        ← qEmb_mul g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_mul g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_neg g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_add g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_add g17F2 g17_d2 g17_d2_not_sq, g17_u_satisfies_quad]; rfl
  have hw3 : g17F3.mul (g17F3.ofInt 2) w3 =
      g17F3.add (g17F3.add (g17F3.mul (g17F3.add t3 g17F3.one) u3) (g17F3.neg t3))
        (g17F3.ofInt (-3)) := by
    change g17F3.mul (g17F3.ofInt 2) (QuadExt.qEmb g17F2 g17_d2 g17_w) =
      g17F3.add (g17F3.add (g17F3.mul (g17F3.add (QuadExt.qEmb g17F2 g17_d2 g17_t2) (QuadExt.qEmb g17F2 g17_d2 g17F2.one))
        (QuadExt.qEmb g17F2 g17_d2 g17_u)) (g17F3.neg (QuadExt.qEmb g17F2 g17_d2 g17_t2))) (g17F3.ofInt (-3))
    rw [← qEmb_ofInt g17F2 g17_d2 g17_d2_not_sq 2,
        ← qEmb_ofInt g17F2 g17_d2 g17_d2_not_sq (-3),
        ← qEmb_mul g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_add g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_mul g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_neg g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_add g17F2 g17_d2 g17_d2_not_sq,
        ← qEmb_add g17F2 g17_d2 g17_d2_not_sq, g17_w_satisfies_coupling]
  have hx3 : g17F3.add (g17F3.add (g17F3.mul x17 x17) (g17F3.mul (g17F3.neg u3) x17)) w3 = g17F3.zero := by
    have h4h : g17F2.mul (g17F2.ofInt 4) (g17F2.mul half2 half2) = g17F2.one := by
      apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul; dsimp only; omega))
    have hhh : g17F2.add (g17F2.mul half2 half2) (g17F2.mul half2 half2) = half2 := by
      apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd ratRepMul; dsimp only; omega))
    apply QuadExt.ext
    · dsimp only [g17F3, QuadExt.field, QuadExt.qAdd, QuadExt.qMul, QuadExt.qNeg, QuadExt.qEmb,
        QuadExt.qZero, x17, u3, w3]
      rw [g17F2.neg_zero, g17F2.zero_mul, g17F2.mul_zero, g17F2.add_zero, g17_d2_eq_u2_sub_4w]
      dsimp only [CommField.sub]
      have h1 : g17F2.mul (g17F2.mul half2 g17_u) (g17F2.mul half2 g17_u) =
          g17F2.mul (g17F2.mul half2 half2) (g17F2.mul g17_u g17_u) := by ac_rfl
      have h2' : g17F2.mul (g17F2.add (g17F2.mul g17_u g17_u) (g17F2.neg (g17F2.mul (g17F2.ofInt 4) g17_w)))
          (g17F2.mul half2 half2) =
          g17F2.add (g17F2.mul (g17F2.mul half2 half2) (g17F2.mul g17_u g17_u)) (g17F2.neg g17_w) := by
        rw [g17F2.right_distrib, g17F2.mul_comm (g17F2.mul g17_u g17_u), g17F2.neg_mul]
        congr 1; congr 1
        have hr : g17F2.mul (g17F2.mul (g17F2.ofInt 4) g17_w) (g17F2.mul half2 half2) =
            g17F2.mul (g17F2.mul (g17F2.ofInt 4) (g17F2.mul half2 half2)) g17_w := by ac_rfl
        rw [hr, h4h, g17F2.one_mul]
      have h3 : g17F2.mul (g17F2.neg g17_u) (g17F2.mul half2 g17_u) =
          g17F2.neg (g17F2.mul half2 (g17F2.mul g17_u g17_u)) := by
        rw [g17F2.neg_mul]; congr 1; ac_rfl
      rw [h1, h2', h3]
      have hre : g17F2.add (g17F2.add (g17F2.add (g17F2.mul (g17F2.mul half2 half2) (g17F2.mul g17_u g17_u))
          (g17F2.add (g17F2.mul (g17F2.mul half2 half2) (g17F2.mul g17_u g17_u)) (g17F2.neg g17_w)))
          (g17F2.neg (g17F2.mul half2 (g17F2.mul g17_u g17_u)))) g17_w =
          g17F2.add (g17F2.add (g17F2.mul (g17F2.add (g17F2.mul half2 half2) (g17F2.mul half2 half2))
            (g17F2.mul g17_u g17_u)) (g17F2.neg (g17F2.mul half2 (g17F2.mul g17_u g17_u))))
            (g17F2.add (g17F2.neg g17_w) g17_w) := by
        rw [g17F2.right_distrib]; ac_rfl
      rw [hre, hhh, g17F2.add_neg, g17F2.neg_add, g17F2.zero_add]
    · dsimp only [g17F3, QuadExt.field, QuadExt.qAdd, QuadExt.qMul, QuadExt.qNeg, QuadExt.qEmb,
        QuadExt.qZero, x17, u3, w3]
      rw [g17F2.neg_zero, g17F2.zero_mul, g17F2.add_zero, g17F2.add_zero]
      have s1 : g17F2.mul (g17F2.mul half2 g17_u) half2 = g17F2.mul (g17F2.mul half2 half2) g17_u := by ac_rfl
      have s2 : g17F2.mul half2 (g17F2.mul half2 g17_u) = g17F2.mul (g17F2.mul half2 half2) g17_u := by ac_rfl
      rw [s1, s2, ← g17F2.right_distrib, hhh, g17F2.neg_mul, g17F2.mul_comm g17_u half2, g17F2.add_neg]
  exact gauss17_universal_tower_satisfies_minpoly g17F3 h2 ht3 hu3 hw3 hx3

/-- **Real Discriminant Positivity Theorem for Gauss's 17-gon Construction:**
    Exact integer-scaled proof that all 3 nested square-root discriminants are strictly positive:
    `17 > 0`, `d_1 = 8 - t > 6 > 0`, and `d_2 = u^2 - 4 w > 2 > 0` (at `S = 1000`). -/
theorem gauss17_real_discriminants_pos :
    (17 > 0) ∧
    (∀ t1000 : Int, 1561 ≤ t1000 → t1000 ≤ 1562 → 8000 - t1000 > 6000) ∧
    (∀ t1000 u1000 : Int, 1561 ≤ t1000 → t1000 ≤ 1562 → 2049 ≤ u1000 → u1000 ≤ 2050 →
      u1000 * u1000 - 2 * ((t1000 + 1000) * u1000 - 1000 * t1000 - 3000000) > 2800000) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro t1000 _ _; omega
  · intro t1000 u1000 ht1 ht2 hu1 hu2
    have ht_cases : t1000 = 1561 ∨ t1000 = 1562 := by omega
    have hu_cases : u1000 = 2049 ∨ u1000 = 2050 := by omega
    rcases ht_cases with rfl | rfl <;> rcases hu_cases with rfl | rfl <;> omega

/-! ### Part 5: Universal Cyclotomic Algebra, `Φ_1..Φ_20`, Non-Flat `Φ_105`, and `Ψ_n` -/

/-- Geometric sum `∑_{k=0}^{n-1} x^k` in any `CommField K`. -/
def geomSum {K : Type} (f : CommField K) (x : K) : Nat → K
  | 0 => f.zero
  | n + 1 => f.add (geomSum f x n) (f.pow x n)

/-- **Universal Geometric Telescoping Identity:** `(x - 1) * ∑_{k=0}^{n-1} x^k = x^n - 1`. -/
theorem geomSum_telescope {K : Type} (f : CommField K) (x : K) (n : Nat) :
    f.mul (f.sub x f.one) (geomSum f x n) = f.sub (f.pow x n) f.one := by
  induction n with
  | zero =>
    simp only [geomSum, CommField.pow, CommField.sub, f.mul_zero, f.add_neg]
  | succ n' ih =>
    simp only [geomSum, CommField.pow]
    rw [f.left_distrib, ih]
    dsimp only [CommField.sub]
    rw [f.right_distrib, f.neg_mul, f.one_mul, f.mul_comm x (f.pow x n')]
    have hr : f.add (f.add (f.pow x n') (f.neg f.one)) (f.add (f.mul (f.pow x n') x) (f.neg (f.pow x n'))) =
        f.add (f.add (f.pow x n') (f.neg (f.pow x n'))) (f.add (f.mul (f.pow x n') x) (f.neg f.one)) := by ac_rfl
    rw [hr, f.add_neg, f.zero_add]

/-- **Universal Cyclotomic Root-of-Unity Law:**
    Over ANY `CommField K`, if `∑_{k=0}^{n-1} ζ^k = 0`, then `ζ^n = 1`! -/
theorem cyclotomic_sum_implies_root_of_unity {K : Type} (f : CommField K) (ζ : K) (n : Nat)
    (hsum : geomSum f ζ n = f.zero) : f.pow ζ n = f.one := by
  have ht := geomSum_telescope f ζ n
  rw [hsum, f.mul_zero] at ht
  exact (f.sub_eq_zero_iff _ _).mp ht.symm

/-- **Converse Cyclotomic Root Law:**
    If `ζ^n = 1` and `ζ ≠ 1`, then `∑_{k=0}^{n-1} ζ^k = 0`! -/
theorem root_of_unity_ne_one_implies_sum_zero {K : Type} (f : CommField K) (ζ : K) (n : Nat)
    (hpow : f.pow ζ n = f.one) (hne : ζ ≠ f.one) : geomSum f ζ n = f.zero := by
  have ht := geomSum_telescope f ζ n
  rw [hpow] at ht
  have hz : f.sub f.one f.one = f.zero := f.add_neg f.one
  rw [hz] at ht
  rcases f.mul_eq_zero ht with hsub | hsum
  · exact absurd ((f.sub_eq_zero_iff _ _).mp hsub) hne
  · exact hsum

def zpXnm1 (n : Nat) : List Int :=
  (-1) :: (List.replicate (n - 1) 0 ++ [1])

def zpCoeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: ps, k + 1 => zpCoeff ps k

def zpEval : List Int → Int → Int
  | [], _ => 0
  | a :: ps, x => a + x * zpEval ps x

def zpDeg (p : List Int) : Nat := p.length - 1

/-- Standalone direct definition of `Φ_21`, `Φ_35`, `Φ_105` to avoid unary `Nat` match depth. -/
def phi21Poly : List Int := [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]
def phi35Poly : List Int :=
  [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1]
def phi105Poly : List Int :=
  [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1,
   0, -1, 0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]

/-- Exact Cyclotomic Polynomials `Φ_n(x)` for `n = 1..20`, `21, 35`, and non-flat `Φ_105(x)`. -/
def phiPoly : Nat → List Int
  | 1  => [-1, 1]
  | 2  => [1, 1]
  | 3  => [1, 1, 1]
  | 4  => [1, 0, 1]
  | 5  => [1, 1, 1, 1, 1]
  | 6  => [1, -1, 1]
  | 7  => [1, 1, 1, 1, 1, 1, 1]
  | 8  => [1, 0, 0, 0, 1]
  | 9  => [1, 0, 0, 1, 0, 0, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 11 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 12 => [1, 0, -1, 0, 1]
  | 13 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 14 => [1, -1, 1, -1, 1, -1, 1]
  | 15 => [1, -1, 0, 1, -1, 1, 0, -1, 1]
  | 16 => [1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 17 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 18 => [1, 0, 0, -1, 0, 0, 1]
  | 19 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 20 => [1, 0, -1, 0, 1, 0, -1, 0, 1]
  | 21 => phi21Poly
  | 35 => phi35Poly
  | 105 => phi105Poly
  | _  => [1]

def zpProd : List (List Int) → List Int
  | [] => [1]
  | p :: ps => zpMul p (zpProd ps)

theorem phi_prod_1  : zpProd [phiPoly 1] = zpXnm1 1 := rfl
theorem phi_prod_2  : zpProd [phiPoly 1, phiPoly 2] = zpXnm1 2 := rfl
theorem phi_prod_3  : zpProd [phiPoly 1, phiPoly 3] = zpXnm1 3 := rfl
theorem phi_prod_4  : zpProd [phiPoly 1, phiPoly 2, phiPoly 4] = zpXnm1 4 := rfl
theorem phi_prod_5  : zpProd [phiPoly 1, phiPoly 5] = zpXnm1 5 := rfl
theorem phi_prod_6  : zpProd [phiPoly 1, phiPoly 2, phiPoly 3, phiPoly 6] = zpXnm1 6 := rfl
theorem phi_prod_7  : zpProd [phiPoly 1, phiPoly 7] = zpXnm1 7 := rfl
theorem phi_prod_8  : zpProd [phiPoly 1, phiPoly 2, phiPoly 4, phiPoly 8] = zpXnm1 8 := rfl
theorem phi_prod_9  : zpProd [phiPoly 1, phiPoly 3, phiPoly 9] = zpXnm1 9 := rfl
theorem phi_prod_10 : zpProd [phiPoly 1, phiPoly 2, phiPoly 5, phiPoly 10] = zpXnm1 10 := rfl
theorem phi_prod_11 : zpProd [phiPoly 1, phiPoly 11] = zpXnm1 11 := rfl
theorem phi_prod_12 : zpProd [phiPoly 1, phiPoly 2, phiPoly 3, phiPoly 4, phiPoly 6, phiPoly 12] = zpXnm1 12 := rfl
theorem phi_prod_13 : zpProd [phiPoly 1, phiPoly 13] = zpXnm1 13 := rfl
theorem phi_prod_14 : zpProd [phiPoly 1, phiPoly 2, phiPoly 7, phiPoly 14] = zpXnm1 14 := rfl
theorem phi_prod_15 : zpProd [phiPoly 1, phiPoly 3, phiPoly 5, phiPoly 15] = zpXnm1 15 := rfl
theorem phi_prod_16 : zpProd [phiPoly 1, phiPoly 2, phiPoly 4, phiPoly 8, phiPoly 16] = zpXnm1 16 := rfl
theorem phi_prod_17 : zpProd [phiPoly 1, phiPoly 17] = zpXnm1 17 := rfl
theorem phi_prod_18 : zpProd [phiPoly 1, phiPoly 2, phiPoly 3, phiPoly 6, phiPoly 9, phiPoly 18] = zpXnm1 18 := rfl
theorem phi_prod_19 : zpProd [phiPoly 1, phiPoly 19] = zpXnm1 19 := rfl
theorem phi_prod_20 : zpProd [phiPoly 1, phiPoly 2, phiPoly 4, phiPoly 5, phiPoly 10, phiPoly 20] = zpXnm1 20 := rfl

/-- Exact Factorization of `x^105 - 1 = Φ_1 Φ_3 Φ_5 Φ_7 Φ_15 Φ_21 Φ_35 Φ_105` via sparse
    classical cyclotomic decomposition:
      (1) `Φ_1 Φ_5 Φ_7 Φ_35 = x^35 - 1`
      (2) `Φ_3 Φ_15 = x^10 + x^5 + 1`
      (3) `Φ_21 * Φ_105 = Φ_21(x^5)` (sparse 9-term polynomial of degree 60)
      (4) `(x^10 + x^5 + 1) * Φ_21(x^5) = x^70 + x^35 + 1`
      (5) `(x^35 - 1) * (x^70 + x^35 + 1) = x^105 - 1`. -/
def phi21_x5_poly : List Int :=
  [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1]

def poly_x10_x5_1 : List Int := [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
def poly_x70_x35_1 : List Int := 1 :: (List.replicate 34 0 ++ (1 :: (List.replicate 34 0 ++ [1])))

theorem phi_prod_35 : zpProd [phiPoly 1, phiPoly 5, phiPoly 7, phi35Poly] = zpXnm1 35 := rfl
theorem phi_prod_3_15 : zpMul (phiPoly 3) (phiPoly 15) = poly_x10_x5_1 := rfl
theorem phi_prod_21_105 : zpMul phi21Poly phi105Poly = phi21_x5_poly := rfl
theorem phi_prod_105_quot : zpMul poly_x10_x5_1 phi21_x5_poly = poly_x70_x35_1 := rfl
theorem phi_prod_105_full : zpMul (zpXnm1 35) poly_x70_x35_1 = zpXnm1 105 := rfl

/-- **Universal Evaluation of `x^105 - 1 = Φ_1 Φ_3 Φ_5 Φ_7 Φ_15 Φ_21 Φ_35 Φ_105`**
    over EVERY `CommField K` and EVERY `x : K`! -/
theorem phi_prod_105_field {K : Type} (f : CommField K) (x : K) :
    f.mul (f.mul (f.mul (f.mul (f.mul (f.mul (f.mul
      (zpEvalField f (phiPoly 1) x) (zpEvalField f (phiPoly 3) x))
      (zpEvalField f (phiPoly 5) x)) (zpEvalField f (phiPoly 7) x))
      (zpEvalField f (phiPoly 15) x)) (zpEvalField f phi21Poly x))
      (zpEvalField f phi35Poly x)) (zpEvalField f phi105Poly x) =
    zpEvalField f (zpXnm1 105) x := by
  have h1 : zpEvalField f (zpProd [phiPoly 1, phiPoly 5, phiPoly 7, phi35Poly]) x =
      zpEvalField f (zpXnm1 35) x := congrArg (fun p => zpEvalField f p x) phi_prod_35
  have h2 : zpEvalField f (zpMul (phiPoly 3) (phiPoly 15)) x =
      zpEvalField f poly_x10_x5_1 x := congrArg (fun p => zpEvalField f p x) phi_prod_3_15
  have h3 : zpEvalField f (zpMul phi21Poly phi105Poly) x =
      zpEvalField f phi21_x5_poly x := congrArg (fun p => zpEvalField f p x) phi_prod_21_105
  have h4 : zpEvalField f (zpMul poly_x10_x5_1 phi21_x5_poly) x =
      zpEvalField f poly_x70_x35_1 x := congrArg (fun p => zpEvalField f p x) phi_prod_105_quot
  have h5 : zpEvalField f (zpMul (zpXnm1 35) poly_x70_x35_1) x =
      zpEvalField f (zpXnm1 105) x := congrArg (fun p => zpEvalField f p x) phi_prod_105_full
  simp only [zpProd, zpEvalField_mul, zpEvalField, f.ofInt_one, f.mul_zero, f.add_zero, f.mul_one] at h1 h2 h3 h4 h5
  rw [← h5, ← h1, ← h4, ← h2, ← h3]; ac_rfl

/-- **Non-Flatness of `Φ_105(x)` (Smallest Non-Flat Cyclotomic Polynomial):**
    Degree 48, `Φ_105(1) = 1`, palindromic, and exact `-2` coefficients at `x^7` and `x^41`! -/
theorem phi105_deg_eq_48 : zpDeg phi105Poly = 48 := rfl
theorem phi105_c7_eq_neg2 : zpCoeff phi105Poly 7 = -2 := rfl
theorem phi105_c41_eq_neg2 : zpCoeff phi105Poly 41 = -2 := rfl
def zpSumAux (acc : Int) : List Int → Int
  | [] => acc
  | a :: ps => zpSumAux (acc + a) ps

theorem zpSumAux_shift (acc : Int) : ∀ ps : List Int, zpSumAux acc ps = acc + zpEval ps 1 := by
  intro ps
  induction ps generalizing acc with
  | nil => simp only [zpSumAux, zpEval, Int.add_zero]
  | cons a rest ih =>
    simp only [zpSumAux, zpEval, Int.one_mul]
    rw [ih (acc + a), Int.add_assoc]

theorem zpEval_one_eq_sum (p : List Int) : zpEval p 1 = zpSumAux 0 p := by
  rw [zpSumAux_shift 0 p, Int.zero_add]

theorem phi105_eval1_eq_1 : zpEval phi105Poly 1 = 1 := by
  rw [zpEval_one_eq_sum]; rfl
theorem phi105_palindromic : phi105Poly = phi105Poly.reverse := rfl

def zpPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => zpMul p (zpPow p k)

def zpShift (k : Nat) (p : List Int) : List Int :=
  List.replicate k 0 ++ p

def zpRecipLiftAux (m : Nat) : Nat → List Int → List Int
  | _, [] => []
  | k, c :: cs =>
    zpAdd (zpScale c (zpShift (m - k) (zpPow [1, 0, 1] k))) (zpRecipLiftAux m (k + 1) cs)

def zpRecipLift (psi : List Int) : List Int :=
  zpRecipLiftAux (zpDeg psi) 0 psi

def psi5Poly  : List Int := [-1, 1, 1]
def psi7Poly  : List Int := [-1, -2, 1, 1]
def psi9Poly  : List Int := [1, -3, 0, 1]
def psi13Poly : List Int := [-1, 3, 6, -4, -5, 1, 1]
def psi17Poly : List Int := [1, -4, -10, 10, 15, -6, -7, 1, 1]

theorem psi5_recip_eq_phi5   : zpRecipLift psi5Poly = phiPoly 5 := rfl
theorem psi7_recip_eq_phi7   : zpRecipLift psi7Poly = phiPoly 7 := rfl
theorem psi9_recip_eq_phi9   : zpRecipLift psi9Poly = phiPoly 9 := rfl
theorem psi13_recip_eq_phi13 : zpRecipLift psi13Poly = phiPoly 13 := rfl
theorem psi17_recip_eq_phi17 : zpRecipLift psi17Poly = phiPoly 17 := rfl

/-! ### Part 6: Fermat Numbers `F_n = 2^(2^n) + 1`, Goldbach's Theorem, and Euler's `F_5` -/

def fermatNum (n : Nat) : Nat := 2 ^ (2 ^ n) + 1

def fermatProd : Nat → Nat
  | 0 => 1
  | n + 1 => fermatProd n * fermatNum n

/-- **Universal Fermat Product Recursion:** `∏_{k=0}^{n-1} F_k + 2 = F_n` for ALL `n : Nat`. -/
theorem fermat_prod_recursion : ∀ n : Nat, fermatProd n + 2 = fermatNum n := by
  intro n
  induction n with
  | zero => rfl
  | succ n' ih =>
    change fermatProd n' * fermatNum n' + 2 = fermatNum (n' + 1)
    unfold fermatNum at *
    have hpow : 2 ^ (2 ^ (n' + 1)) = (2 ^ (2 ^ n')) * (2 ^ (2 ^ n')) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    have hprod : fermatProd n' = 2 ^ (2 ^ n') - 1 := by omega
    have ha : 1 ≤ 2 ^ (2 ^ n') := Nat.one_le_pow _ _ (by decide)
    rw [hprod, hpow]
    have hdiff : ∀ m : Nat, 1 ≤ m → (m - 1) * (m + 1) + 1 = m * m := by
      intro m hm
      cases m with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
    have := hdiff (2 ^ (2 ^ n')) ha
    omega

theorem fermatNum_dvd_prod_of_lt {m n : Nat} (h : m < n) : fermatNum m ∣ fermatProd n := by
  induction n with
  | zero => omega
  | succ n' ih =>
    unfold fermatProd
    by_cases hEq : m = n'
    · subst hEq
      exact ⟨fermatProd m, by rw [Nat.mul_comm]⟩
    · rcases ih (by omega) with ⟨k, hk⟩
      exact ⟨k * fermatNum n', by rw [hk, Nat.mul_assoc]⟩

theorem fermatNum_odd (n : Nat) : fermatNum n % 2 = 1 := by
  unfold fermatNum
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have heven : 2 ^ (2 ^ n) % 2 = 0 := by
    cases hk : 2 ^ n with
    | zero => omega
    | succ k' =>
      rw [Nat.pow_succ]
      omega
  omega

/-- **Goldbach's 1730 Universal Pairwise Coprimality Theorem:**
    For ALL `m < n`, `gcd(F_m, F_n) = 1`! -/
theorem fermat_pairwise_coprime {m n : Nat} (h : m < n) :
    Nat.gcd (fermatNum m) (fermatNum n) = 1 := by
  have hgm : Nat.gcd (fermatNum m) (fermatNum n) ∣ fermatNum m := Nat.gcd_dvd_left _ _
  have hgn : Nat.gcd (fermatNum m) (fermatNum n) ∣ fermatNum n := Nat.gcd_dvd_right _ _
  have hgprod : Nat.gcd (fermatNum m) (fermatNum n) ∣ fermatProd n :=
    Nat.dvd_trans hgm (fermatNum_dvd_prod_of_lt h)
  have hg2 : Nat.gcd (fermatNum m) (fermatNum n) ∣ 2 := by
    have hrec := fermat_prod_recursion n
    rcases hgn with ⟨a, ha⟩
    rcases hgprod with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
    omega
  have hg_cases : Nat.gcd (fermatNum m) (fermatNum n) = 1 ∨
      Nat.gcd (fermatNum m) (fermatNum n) = 2 := by
    have hle : Nat.gcd (fermatNum m) (fermatNum n) ≤ 2 := Nat.le_of_dvd (by decide) hg2
    have hm_pos : 0 < fermatNum m := by unfold fermatNum; exact Nat.succ_pos _
    have hpos : 0 < Nat.gcd (fermatNum m) (fermatNum n) :=
      Nat.gcd_pos_of_pos_left _ hm_pos
    omega
  rcases hg_cases with h1 | h2
  · exact h1
  · exfalso
    rw [h2] at hgm
    have hmod := Nat.mod_eq_zero_of_dvd hgm
    have hodd := fermatNum_odd m
    omega

theorem fermat0_prime : IsPrime (fermatNum 0) := isOddPrimeCheck_sound 3 1 (by decide) (by decide)
theorem fermat1_prime : IsPrime (fermatNum 1) := isOddPrimeCheck_sound 5 2 (by decide) (by decide)
theorem fermat2_prime : IsPrime (fermatNum 2) := isOddPrimeCheck_sound 17 3 (by decide) (by decide)
theorem fermat3_prime : IsPrime (fermatNum 3) := isOddPrimeCheck_sound 257 9 (by decide) (by decide)
set_option maxRecDepth 8192 in
theorem fermat4_prime : IsPrime (fermatNum 4) := isOddPrimeCheck_sound 65537 128 (by decide) (by decide)

/-- **Euler's 1732 Factorization of `F_5 = 2^32 + 1 = 641 * 6700417`.** -/
theorem fermat5_euler_factorization : fermatNum 5 = 641 * 6700417 := rfl

theorem prime_641 : IsPrime 641 := isOddPrimeCheck_sound 641 13 (by decide) (by decide)

theorem fermat5_not_prime : ¬ IsPrime (fermatNum 5) := by
  intro hp
  have hdvd : 641 ∣ fermatNum 5 := ⟨6700417, fermat5_euler_factorization⟩
  rcases hp.2 641 hdvd with h1 | h2
  · omega
  · unfold fermatNum at h2; omega

/-! ### Part 7: 18 Formal Broken-Model Negative Control Theorems (`neg_ctrl_*`) -/

/-- NC 1: Refutes false claim that `x^3 - 2` has a rational root. -/
theorem neg_ctrl_cube_two_has_rat_root :
    ¬ (∃ q : RatQ, evalCubic ratQField (ratOfInt 1) (ratOfInt 0) (ratOfInt 0) (ratOfInt (-2)) q =
      ratQField.zero) := by
  rintro ⟨q, hq⟩; exact cube_two_no_rat_root q hq

/-- NC 2: Refutes false claim that `x^3 - 2` has a root in the depth-3 Gauss 17-gon tower. -/
theorem neg_ctrl_cube_two_in_gauss17_tower :
    ¬ (∃ z : G17K3, evalCubic g17F3 (g17F3.ofInt 1) (g17F3.ofInt 0) (g17F3.ofInt 0) (g17F3.ofInt (-2)) z =
      g17F3.zero) := by
  rintro ⟨z, hz⟩
  have h := wantzel_doubling_cube_impossible gauss17Tower z
  have h1 : QuadExt.qEmb g17F2 g17_d2 (QuadExt.qEmb g17F1 g17_d1 (QuadExt.qEmb ratQField (ratOfInt 17) (ratOfInt 1))) = g17F3.ofInt 1 := by
    apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd; dsimp only; omega)))
  have h0 : QuadExt.qEmb g17F2 g17_d2 (QuadExt.qEmb g17F1 g17_d1 (QuadExt.qEmb ratQField (ratOfInt 17) (ratOfInt 0))) = g17F3.ofInt 0 := rfl
  have hm2 : QuadExt.qEmb g17F2 g17_d2 (QuadExt.qEmb g17F1 g17_d1 (QuadExt.qEmb ratQField (ratOfInt 17) (ratOfInt (-2)))) = g17F3.ofInt (-2) := by
    apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply QuadExt.ext <;> (apply ratEq_sound; unfold RatEq ratRepAdd ratRepNeg; dsimp only; omega)))
  rw [h1, h0, hm2] at h
  exact h hz

/-- NC 3: Refutes false claim that `8x^3 - 6x - 1` (`cos 20°`) has a rational root. -/
theorem neg_ctrl_trisect_60_has_rat_root :
    ¬ (∃ q : RatQ, evalCubic ratQField (ratOfInt 8) (ratOfInt 0) (ratOfInt (-6)) (ratOfInt (-1)) q =
      ratQField.zero) := by
  rintro ⟨q, hq⟩; exact trisect_60_no_rat_root q hq

/-- NC 4: Refutes false claim that the regular 7-gon cubic `x^3 + x^2 - 2x - 1` has a rational root. -/
theorem neg_ctrl_heptagon_has_rat_root :
    ¬ (∃ q : RatQ, evalCubic ratQField (ratOfInt 1) (ratOfInt 1) (ratOfInt (-2)) (ratOfInt (-1)) q =
      ratQField.zero) := by
  rintro ⟨q, hq⟩; exact heptagon_cubic_no_rat_root q hq

/-- NC 5: Refutes false claim that the regular 9-gon cubic `x^3 - 3x + 1` has a rational root. -/
theorem neg_ctrl_nonagon_has_rat_root :
    ¬ (∃ q : RatQ, evalCubic ratQField (ratOfInt 1) (ratOfInt 0) (ratOfInt (-3)) (ratOfInt 1) q =
      ratQField.zero) := by
  rintro ⟨q, hq⟩; exact nonagon_cubic_no_rat_root q hq

/-- NC 6: Refutes Fermat's false conjecture that `F_5 = 2^32 + 1` is prime. -/
theorem neg_ctrl_fermat5_is_prime : ¬ IsPrime (fermatNum 5) := fermat5_not_prime

/-- NC 7: Refutes perturbed `F_5` factorization `641 * 6700419`. -/
theorem neg_ctrl_fermat5_wrong_factor : fermatNum 5 ≠ 641 * 6700419 := by decide

/-- NC 8: Refutes the false conjecture that ALL cyclotomic polynomials are flat (`|c_k| ≤ 1`). -/
theorem neg_ctrl_all_cyclotomic_flat :
    ¬ (∀ k : Nat, -1 ≤ zpCoeff phi105Poly k ∧ zpCoeff phi105Poly k ≤ 1) := by
  intro hall
  have h7 := (hall 7).1
  have hc7 : zpCoeff phi105Poly 7 = -2 := rfl
  omega

/-- NC 9: Refutes perturbed `Φ_17(x)` (`c_0 = 2`) satisfying `Φ_1 * Φ_17 = x^17 - 1`. -/
theorem neg_ctrl_phi17_perturbed_c0 :
    zpMul (phiPoly 1) (2 :: (phiPoly 17).tail) ≠ zpXnm1 17 := by decide

/-- NC 10: Refutes perturbed `Φ_12(x) = x^4 + x^2 + 1` satisfying `∏_{d|12} Φ_d = x^12 - 1`. -/
theorem neg_ctrl_phi12_perturbed_c2 :
    zpProd [phiPoly 1, phiPoly 2, phiPoly 3, phiPoly 4, phiPoly 6, [1, 0, 1, 0, 1]] ≠ zpXnm1 12 := by
  decide

/-- NC 11: Refutes false degree claim `deg(Φ_20) = 10` (true `φ(20) = 8`). -/
theorem neg_ctrl_phi20_wrong_deg : zpDeg (phiPoly 20) ≠ 10 := by decide

/-- NC 12: Refutes false evaluation claim `Φ_16(1) = 1` (true `= 2`). -/
theorem neg_ctrl_phi16_wrong_eval1 : zpEval (phiPoly 16) 1 ≠ 1 := by decide

/-- NC 13: Refutes false evaluation claim `Φ_15(1) = 3` (true `= 1`). -/
theorem neg_ctrl_phi15_wrong_eval1 : zpEval (phiPoly 15) 1 ≠ 3 := by decide

/-- NC 14: Refutes perturbed `P_17(x)` (`c_4 = 14`) matching `Φ_17(x)` under reciprocal lift. -/
theorem neg_ctrl_p17_perturbed_c4 :
    zpRecipLift [1, -4, -10, 10, 14, -6, -7, 1, 1] ≠ phiPoly 17 := by decide

/-- NC 15: Refutes perturbed `P_17(x)` (`c_1 = -3`) matching `Φ_17(x)` under reciprocal lift. -/
theorem neg_ctrl_p17_perturbed_c1 :
    zpRecipLift [1, -3, -10, 10, 15, -6, -7, 1, 1] ≠ phiPoly 17 := by decide

/-- NC 16: Refutes false claim that `√17` is rational. -/
theorem neg_ctrl_17_is_rat_square : ¬ (∃ q : RatQ, ratQField.mul q q = ratOfInt 17) := by
  rintro ⟨q, hq⟩; exact not_sq_17_ratQ q hq

/-- NC 17: Refutes false claim that `√5` is rational. -/
theorem neg_ctrl_5_is_rat_square : ¬ (∃ q : RatQ, ratQField.mul q q = ratOfInt 5) := by
  rintro ⟨q, hq⟩; exact not_sq_5_ratQ q hq

/-- NC 18: Refutes false claim that Gauss's 17-gon collapses to degree 2 (`d_1 = 8 - t` is a square in `ℚ(√17)`). -/
theorem neg_ctrl_gauss17_collapses_deg2 : ¬ (∃ r : G17K1, g17F1.mul r r = g17_d1) := by
  rintro ⟨r, hr⟩; exact g17_d1_not_sq r hr

end GaloisCyclotomic17GonLaw
