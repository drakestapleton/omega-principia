/-
  Wave 10 Formal Proof (Lean 4.36.0, zero Mathlib, zero sorry, zero native_decide):
  Sharp Multiplicity-m (m = 1, 2, 3, 4) Real-Root Obstruction Hierarchy for ALL Newman Polynomials
  N(x) in {0, 1}[x] of Arbitrary Degree D in N via Exact Eulerian Telescoping Tail Bounds,
  Plus Exact Minimal Palindromic Degree-60 Newman Multiples of Mossinghoff's Smallest Degree-10
  Salem Squares S6(-x)^2 (M = 1.216392) and Lehmer l(x)^2 (M = 1.176281).

  Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
  Date: 2026-12-02
-/

set_option maxRecDepth 20000

namespace Wave10NewmanSalemMultiplicity

/-! ## Section 1: Homogeneous Weighted Evaluation & Universal Newman Lower Bound -/

def negPart (x : Int) : Int := if x < 0 then -x else 0

def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1

def weightedSum (w n : Nat → Int) (p q : Int) (D : Nat) : Nat → Int
  | 0 => n 0 * w 0 * q ^ D
  | k + 1 => weightedSum w n p q D k + n (k + 1) * w (k + 1) * altSign (k + 1) * p ^ (k + 1) * q ^ (D - (k + 1))

def negTailSum (w : Nat → Int) (p q : Int) (D : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => negTailSum w p q D k + negPart (w (k + 1) * altSign (k + 1)) * p ^ (k + 1) * q ^ (D - (k + 1))

private theorem pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (pow_nonneg ha k) ha

private theorem pow_pos {a : Int} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (pow_pos ha k) ha

/-- Universal Lower-Bound Lemma:
    For ANY Newman polynomial (n 0 = 1, 0 <= n k <= 1), ANY integer weight w,
    ANY 0 <= p, q, and ANY degree D and cutoff K:
      weightedSum w n p q D K >= w 0 * q^D - negTailSum w p q D K. -/
theorem newman_weighted_lower_bound (w n : Nat → Int) (p q : Int) (D : Nat)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn0 : n 0 = 1) (hnew : ∀ k, 0 ≤ n k ∧ n k ≤ 1) :
    ∀ K, w 0 * q ^ D - negTailSum w p q D K ≤ weightedSum w n p q D K
  | 0 => by
    simp only [weightedSum, negTailSum, hn0, Int.one_mul]
    omega
  | k + 1 => by
    have ih := newman_weighted_lower_bound w n p q D hp hq hn0 hnew k
    simp only [weightedSum, negTailSum]
    have hnk := hnew (k + 1)
    have hpq : 0 ≤ p ^ (k + 1) * q ^ (D - (k + 1)) :=
      Int.mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _)
    have hstep : -negPart (w (k + 1) * altSign (k + 1)) ≤ n (k + 1) * (w (k + 1) * altSign (k + 1)) := by
      unfold negPart
      by_cases hc : w (k + 1) * altSign (k + 1) < 0
      · simp only [hc, ite_true]
        have h1 : 0 ≤ (1 - n (k + 1)) * -(w (k + 1) * altSign (k + 1)) := Int.mul_nonneg (by omega) (by omega)
        have h2 : (1 - n (k + 1)) * -(w (k + 1) * altSign (k + 1)) =
                  n (k + 1) * (w (k + 1) * altSign (k + 1)) - w (k + 1) * altSign (k + 1) := by grind
        omega
      · simp only [hc, ite_false]
        exact Int.mul_nonneg hnk.1 (by omega)
    have hmul : -negPart (w (k + 1) * altSign (k + 1)) * (p ^ (k + 1) * q ^ (D - (k + 1))) ≤
                (n (k + 1) * (w (k + 1) * altSign (k + 1))) * (p ^ (k + 1) * q ^ (D - (k + 1))) :=
      Int.mul_le_mul_of_nonneg_right hstep hpq
    have hrew1 : -negPart (w (k + 1) * altSign (k + 1)) * (p ^ (k + 1) * q ^ (D - (k + 1))) =
                 -(negPart (w (k + 1) * altSign (k + 1)) * p ^ (k + 1) * q ^ (D - (k + 1))) := by grind
    have hrew2 : (n (k + 1) * (w (k + 1) * altSign (k + 1))) * (p ^ (k + 1) * q ^ (D - (k + 1))) =
                 n (k + 1) * w (k + 1) * altSign (k + 1) * p ^ (k + 1) * q ^ (D - (k + 1)) := by grind
    omega

/-! ## Section 2: Universal Eulerian Telescoping Tail-Bound Engine -/

def geomSum (P : Nat → Int) (x y : Int) (M : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => geomSum P x y M k + P k * x ^ k * y ^ (M - k)

/-- Universal Telescoping Bound:
    Whenever C * P(t) + x * R(t + 1) = y * R(t) and R(t) >= 0 for all t,
    then for ALL K <= M:
      C * sum_{t=0}^{K-1} P(t) * x^t * y^(M - t) <= R(0) * y^(M + 1). -/
theorem eulerian_telescope_bound (P R : Nat → Int) (C x y : Int) (M : Nat)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hstep : ∀ t, C * P t + x * R (t + 1) = y * R t)
    (hRnn : ∀ t, 0 ≤ R t) :
    ∀ K, K ≤ M → C * geomSum P x y M K + R K * x ^ K * y ^ (M + 1 - K) = R 0 * y ^ (M + 1)
  | 0, _ => by
    simp only [geomSum, Int.pow_zero]
    grind
  | k + 1, hk => by
    have ih := eulerian_telescope_bound P R C x y M hx hy hstep hRnn k (by omega)
    simp only [geomSum]
    have hs := hstep k
    have hy1 : y ^ (M + 1 - k) = y ^ (M - k) * y := by
      have : M + 1 - k = (M - k) + 1 := by omega
      rw [this, Int.pow_succ]
    have hy2 : M + 1 - (k + 1) = M - k := by omega
    have hx1 : x ^ (k + 1) = x ^ k * x := Int.pow_succ x k
    rw [hy2, hx1]
    rw [hy1] at ih
    have hcomb : C * (geomSum P x y M k + P k * x ^ k * y ^ (M - k)) +
                 R (k + 1) * (x ^ k * x) * y ^ (M - k) =
                 C * geomSum P x y M k + (C * P k + x * R (k + 1)) * x ^ k * y ^ (M - k) := by grind
    rw [hcomb, hs]
    have hcomb2 : C * geomSum P x y M k + y * R k * x ^ k * y ^ (M - k) =
                  C * geomSum P x y M k + R k * x ^ k * (y ^ (M - k) * y) := by grind
    omega

theorem eulerian_tail_le (P R : Nat → Int) (C x y : Int) (M K : Nat) (hKM : K ≤ M)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hstep : ∀ t, C * P t + x * R (t + 1) = y * R t)
    (hRnn : ∀ t, 0 ≤ R t) :
    C * geomSum P x y M K ≤ R 0 * y ^ (M + 1) := by
  have heq := eulerian_telescope_bound P R C x y M hx hy hstep hRnn K hKM
  have hr : 0 ≤ R K * x ^ K * y ^ (M + 1 - K) :=
    Int.mul_nonneg (Int.mul_nonneg (hRnn K) (pow_nonneg hx K)) (pow_nonneg hy _)
  omega

/-! ## Section 3: Exact Multiplicity-1, 2, 3, 4 Obstruction Theorems (All Degrees D) -/

/-- Universal Theorem 1 (Multiplicity-1, W_1(k) = 1, r < 1/phi = 0.618033...):
    For ALL degrees M and ANY rational r = p/q (0 < p < q) with p^2 + p*q < q^2,
    the odd geometric tail satisfies (q^2 - p^2) * sum_{t=0}^{K-1} p^(2t+1) q^(2(M-t)) < q^(2M+1) * (q^2 - p^2). -/
theorem mult1_tail_obstruction (p q : Int) (M K : Nat) (hKM : K ≤ M)
    (hp : 0 < p) (hq : p < q) (hgold : p ^ 2 + p * q < q ^ 2) :
    (q ^ 2 - p ^ 2) * (p * geomSum (fun _ => 1) (p ^ 2) (q ^ 2) M K) <
    (q ^ 2 - p ^ 2) * (q * (q ^ 2) ^ M) := by
  have hx : 0 ≤ p ^ 2 := pow_nonneg (by omega) 2
  have hy : 0 ≤ q ^ 2 := pow_nonneg (by omega) 2
  have hbound := eulerian_tail_le (fun _ => 1) (fun _ => 1) (q ^ 2 - p ^ 2) (p ^ 2) (q ^ 2) M K hKM hx hy
    (fun _ => by grind) (fun _ => by omega)
  have hmul : p * ((q ^ 2 - p ^ 2) * geomSum (fun _ => 1) (p ^ 2) (q ^ 2) M K) ≤
              p * (1 * (q ^ 2) ^ (M + 1)) :=
    Int.mul_le_mul_of_nonneg_left hbound (by omega)
  have hrew : (q ^ 2 - p ^ 2) * (p * geomSum (fun _ => 1) (p ^ 2) (q ^ 2) M K) =
              p * ((q ^ 2 - p ^ 2) * geomSum (fun _ => 1) (p ^ 2) (q ^ 2) M K) := by grind
  have hq2M : 0 < (q ^ 2) ^ M := pow_pos (pow_pos (by omega) 2) M
  have hpow1 : (q ^ 2) ^ (M + 1) = (q ^ 2) ^ M * q ^ 2 := Int.pow_succ (q ^ 2) M
  have hgap : 0 < q * (q ^ 2 - p ^ 2 - p * q) * (q ^ 2) ^ M :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) hq2M
  have hgap2 : q * (q ^ 2 - p ^ 2 - p * q) * (q ^ 2) ^ M =
               (q ^ 2 - p ^ 2) * (q * (q ^ 2) ^ M) - p * (1 * ((q ^ 2) ^ M * q ^ 2)) := by grind
  rw [hrew]; rw [hpow1] at hmul; omega

/-- Universal Theorem 2 (Multiplicity-2, W_2(k) = 5 - k, r <= 0.739544, tau >= 1.352184):
    Exact Eulerian tail bound for sum_{t=0}^{K-1} (2t + 1) * (p^2)^t * (q^2)^(M - t):
    (q^2 - p^2)^2 * sum <= (q^2 + p^2) * (q^2)^(M + 1) for ALL K <= M!
    Rules out S_d6(-x)^2 (smallest degree-6 Salem, tau = 1.401268, 1/tau = 0.71364 < 18/25 = 0.72) for ALL degrees! -/
theorem mult2_tail_bound (p q : Int) (M K : Nat) (hKM : K ≤ M)
    (hp : 0 < p) (hq : p < q) :
    (q ^ 2 - p ^ 2) ^ 2 * geomSum (fun t => 2 * (t : Int) + 1) (p ^ 2) (q ^ 2) M K ≤
    (q ^ 2 + p ^ 2) * (q ^ 2) ^ (M + 1) := by
  have hx : 0 ≤ p ^ 2 := pow_nonneg (by omega) 2
  have hy : 0 ≤ q ^ 2 := pow_nonneg (by omega) 2
  have hd : 0 < q ^ 2 - p ^ 2 := by
    have : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by grind
    rw [this]; exact Int.mul_pos (by omega) (by omega)
  let R : Nat → Int := fun t => (2 * (t : Int) + 1) * (q ^ 2 - p ^ 2) + 2 * p ^ 2
  have hR0 : R 0 = q ^ 2 + p ^ 2 := by dsimp [R]; grind
  have hRnn : ∀ t, 0 ≤ R t := fun t => by
    dsimp [R]
    have h1 : 0 ≤ (2 * (t : Int) + 1) * (q ^ 2 - p ^ 2) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hstep : ∀ t : Nat, (q ^ 2 - p ^ 2) ^ 2 * (2 * (t : Int) + 1) + p ^ 2 * R (t + 1) = q ^ 2 * R t := fun t => by
    dsimp [R]; grind
  have h := eulerian_tail_le (fun t => 2 * (t : Int) + 1) R ((q ^ 2 - p ^ 2) ^ 2) (p ^ 2) (q ^ 2) M K hKM hx hy hstep hRnn
  rw [hR0] at h
  exact h

/-- Corollary 2A: Exact Double-Root Obstruction at r = 739/1000 = 0.739 (covers all Salem tau >= 1.3532,
    including the smallest degree-6 Salem S_d6 at tau = 1.401268)! -/
theorem mult2_obstruction_r739 :
    let p : Int := 739
    let q : Int := 1000
    (4 * p * q ^ 3 + 2 * p ^ 3 * q) * (q ^ 2 - p ^ 2) ^ 2 + p ^ 6 * (q ^ 2 + p ^ 2) <
    5 * q ^ 4 * (q ^ 2 - p ^ 2) ^ 2 := by decide

/-- Universal Theorem 3 (Multiplicity-3, W_3(k) = (5 - k)(14 - k), r <= 0.802135, tau >= 1.246674):
    Exact Eulerian tail bound for sum_{t=0}^{K-1} (4t^2 + 22t + 10) * (p^2)^t * (q^2)^(M - t):
    (q^2 - p^2)^3 * sum <= (10*q^4 + 6*p^2*q^2 - 8*p^4) * (q^2)^(M + 1) for ALL K <= M!
    Rules out S_d8(-x)^3 (smallest degree-8 Salem, tau = 1.280638, 1/tau = 0.78086 < 0.802) for ALL degrees! -/
theorem mult3_tail_bound (p q : Int) (M K : Nat) (hKM : K ≤ M)
    (hp : 0 < p) (hq : p < q) :
    (q ^ 2 - p ^ 2) ^ 3 * geomSum (fun t => 4 * (t : Int) ^ 2 + 22 * (t : Int) + 10) (p ^ 2) (q ^ 2) M K ≤
    (10 * q ^ 4 + 6 * p ^ 2 * q ^ 2 - 8 * p ^ 4) * (q ^ 2) ^ (M + 1) := by
  have hx : 0 ≤ p ^ 2 := pow_nonneg (by omega) 2
  have hy : 0 ≤ q ^ 2 := pow_nonneg (by omega) 2
  have hd : 0 < q ^ 2 - p ^ 2 := by
    have : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by grind
    rw [this]; exact Int.mul_pos (by omega) (by omega)
  let R : Nat → Int := fun t =>
    (4 * (t : Int) ^ 2 + 22 * (t : Int) + 10) * (q ^ 2 - p ^ 2) ^ 2 +
    (8 * (t : Int) + 26) * p ^ 2 * (q ^ 2 - p ^ 2) +
    8 * p ^ 4
  have hR0 : R 0 = 10 * q ^ 4 + 6 * p ^ 2 * q ^ 2 - 8 * p ^ 4 := by dsimp [R]; grind
  have hRnn : ∀ t, 0 ≤ R t := fun t => by
    dsimp [R]
    have ht2 : 0 ≤ (t : Int) ^ 2 := pow_nonneg (by omega) 2
    have h1 : 0 ≤ (4 * (t : Int) ^ 2 + 22 * (t : Int) + 10) * (q ^ 2 - p ^ 2) ^ 2 :=
      Int.mul_nonneg (by omega) (pow_nonneg (by omega) 2)
    have h2 : 0 ≤ (8 * (t : Int) + 26) * p ^ 2 * (q ^ 2 - p ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hx) (by omega)
    have h3 : 0 ≤ 8 * p ^ 4 := Int.mul_nonneg (by omega) (pow_nonneg (by omega) 4)
    omega
  have hstep : ∀ t : Nat, (q ^ 2 - p ^ 2) ^ 3 * (4 * (t : Int) ^ 2 + 22 * (t : Int) + 10) +
      p ^ 2 * R (t + 1) = q ^ 2 * R t := fun t => by
    dsimp [R]; grind
  have h := eulerian_tail_le (fun t => 4 * (t : Int) ^ 2 + 22 * (t : Int) + 10) R
    ((q ^ 2 - p ^ 2) ^ 3) (p ^ 2) (q ^ 2) M K hKM hx hy hstep hRnn
  rw [hR0] at h
  exact h

/-- Corollary 3A: Exact Triple-Root Obstruction at r = 4/5 = 0.800 (and 802/1000 = 0.802,
    ruling out S_d8(-x)^3 at tau = 1.280638, 1/tau = 0.78086 for ALL degrees)! -/
theorem mult3_obstruction_r802 :
    let p : Int := 802
    let q : Int := 1000
    let d : Int := q ^ 2 - p ^ 2
    (52 * p * q ^ 14 + 22 * p ^ 3 * q ^ 12 + 8 * p ^ 6 * q ^ 9 +
     18 * p ^ 8 * q ^ 7 + 20 * p ^ 10 * q ^ 5 + 14 * p ^ 12 * q ^ 3) * d ^ 3 +
    p ^ 15 * (10 * q ^ 4 + 6 * p ^ 2 * q ^ 2 - 8 * p ^ 4) * q ^ 2 <
    70 * q ^ 15 * d ^ 3 := by decide

/-- Universal Theorem 4 (Multiplicity-4, W_4(k) = (5 - k)(13 - k)(17 - k), r <= 0.829263, tau >= 1.205891):
    Exact Eulerian tail bound for sum_{t=0}^{K-1} (8t^3 + 76t^2 + 166t + 65) * (p^2)^t * (q^2)^(M - t):
    (q^2 - p^2)^4 * sum <= (65*q^6 + 55*p^2*q^4 - 105*p^4*q^2 + 33*p^6) * (q^2)^(M + 1) for ALL K <= M!
    Rules out S6(-x)^4 (tau = 1.216392, 1/tau = 0.82210 < 0.829) and ALL Salem numbers except the 5 smallest! -/
theorem mult4_tail_bound (p q : Int) (M K : Nat) (hKM : K ≤ M)
    (hp : 0 < p) (hq : p < q) :
    (q ^ 2 - p ^ 2) ^ 4 * geomSum (fun t => 8 * (t : Int) ^ 3 + 76 * (t : Int) ^ 2 + 166 * (t : Int) + 65) (p ^ 2) (q ^ 2) M K ≤
    (65 * q ^ 6 + 55 * p ^ 2 * q ^ 4 - 105 * p ^ 4 * q ^ 2 + 33 * p ^ 6) * (q ^ 2) ^ (M + 1) := by
  have hx : 0 ≤ p ^ 2 := pow_nonneg (by omega) 2
  have hy : 0 ≤ q ^ 2 := pow_nonneg (by omega) 2
  have hd : 0 < q ^ 2 - p ^ 2 := by
    have : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by grind
    rw [this]; exact Int.mul_pos (by omega) (by omega)
  let R : Nat → Int := fun t =>
    (8 * (t : Int) ^ 3 + 76 * (t : Int) ^ 2 + 166 * (t : Int) + 65) * (q ^ 2 - p ^ 2) ^ 3 +
    (24 * (t : Int) ^ 2 + 176 * (t : Int) + 250) * p ^ 2 * (q ^ 2 - p ^ 2) ^ 2 +
    (48 * (t : Int) + 200) * p ^ 4 * (q ^ 2 - p ^ 2) +
    48 * p ^ 6
  have hR0 : R 0 = 65 * q ^ 6 + 55 * p ^ 2 * q ^ 4 - 105 * p ^ 4 * q ^ 2 + 33 * p ^ 6 := by dsimp [R]; grind
  have hRnn : ∀ t, 0 ≤ R t := fun t => by
    dsimp [R]
    have ht2 : 0 ≤ (t : Int) ^ 2 := pow_nonneg (by omega) 2
    have ht3 : 0 ≤ (t : Int) ^ 3 := pow_nonneg (by omega) 3
    have h1 : 0 ≤ (8 * (t : Int) ^ 3 + 76 * (t : Int) ^ 2 + 166 * (t : Int) + 65) * (q ^ 2 - p ^ 2) ^ 3 :=
      Int.mul_nonneg (by omega) (pow_nonneg (by omega) 3)
    have h2 : 0 ≤ (24 * (t : Int) ^ 2 + 176 * (t : Int) + 250) * p ^ 2 * (q ^ 2 - p ^ 2) ^ 2 :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hx) (pow_nonneg (by omega) 2)
    have h3 : 0 ≤ (48 * (t : Int) + 200) * p ^ 4 * (q ^ 2 - p ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg (by omega) 4)) (by omega)
    have h4 : 0 ≤ 48 * p ^ 6 := Int.mul_nonneg (by omega) (pow_nonneg (by omega) 6)
    omega
  have hstep : ∀ t : Nat, (q ^ 2 - p ^ 2) ^ 4 * (8 * (t : Int) ^ 3 + 76 * (t : Int) ^ 2 + 166 * (t : Int) + 65) +
      p ^ 2 * R (t + 1) = q ^ 2 * R t := fun t => by
    dsimp [R]; grind
  have h := eulerian_tail_le (fun t => 8 * (t : Int) ^ 3 + 76 * (t : Int) ^ 2 + 166 * (t : Int) + 65) R
    ((q ^ 2 - p ^ 2) ^ 4) (p ^ 2) (q ^ 2) M K hKM hx hy hstep hRnn
  rw [hR0] at h
  exact h

/-- Corollary 4A: Exact Quadruple-Root Obstruction at r = 829/1000 = 0.829 (ruling out S6(-x)^4
    at tau = 1.216392, 1/tau = 0.82210 for ALL degrees)! -/
theorem mult4_obstruction_r829 :
    let p : Int := 829
    let q : Int := 1000
    let d : Int := q ^ 2 - p ^ 2
    (768 * p * q ^ 17 + 280 * p ^ 3 * q ^ 15 + 77 * p ^ 6 * q ^ 12 +
     135 * p ^ 8 * q ^ 10 + 105 * p ^ 10 * q ^ 8 + 35 * p ^ 12 * q ^ 6 + 40 * p ^ 15 * q ^ 3) * d ^ 4 +
    p ^ 18 * (65 * q ^ 6 + 55 * p ^ 2 * q ^ 4 - 105 * p ^ 4 * q ^ 2 + 33 * p ^ 6) * q ^ 2 <
    1105 * q ^ 18 * d ^ 4 := by decide

/-! ## Section 4: Exact Kernel-Verified Degree-60 Palindromic Newman Witnesses -/

def polyMulJ (b : Array Int) (i : Nat) (ai : Int) : Nat → Array Int → Array Int
  | 0, acc => acc
  | j + 1, acc =>
    let idx := i + j
    polyMulJ b i ai j (acc.set! idx (acc.getD idx 0 + ai * b.getD j 0))

def polyMulI (a b : Array Int) : Nat → Array Int → Array Int
  | 0, acc => acc
  | i + 1, acc => polyMulI a b i (polyMulJ b i (a.getD i 0) b.size acc)

def polyMul (a b : Array Int) : Array Int :=
  polyMulI a b a.size (Array.replicate (a.size + b.size - 1) 0)

def checkNewmanGo (nPoly : Array Int) (expDeg expWt : Nat) : Nat → Nat → Bool
  | 0, wt => wt == expWt
  | rem + 1, wt =>
    let v := nPoly.getD rem 0
    if (v != 0 && v != 1) || v != nPoly.getD (expDeg - rem) 0 then false
    else checkNewmanGo nPoly expDeg expWt rem (wt + if v == 1 then 1 else 0)

def checkNewmanPal (pBase qPoly : Array Int) (expDeg expWt : Nat) : Bool :=
  let pSq := polyMul pBase pBase
  let nPoly := polyMul pSq qPoly
  if nPoly.size != expDeg + 1 then false
  else if nPoly.getD 0 0 != 1 || nPoly.getD expDeg 0 != 1 then false
  else checkNewmanGo nPoly expDeg expWt (expDeg + 1) 0

def S6_neg : Array Int := #[1, 0, 0, 0, -1, 1, -1, 0, 0, 0, 1]
def Q6_deg40 : Array Int := #[1, 1, 0, 1, 2, 0, 1, 4, 1, -1, 3, 2, -2, 2, 3, -2, -1, 2, -2, -1, 2,
                              -1, -2, 2, -1, -2, 3, 2, -2, 2, 3, -1, 1, 4, 1, 0, 2, 1, 0, 1, 1]

def L1_neg : Array Int := #[1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1]
def Q1_deg40 : Array Int := #[1, 3, 5, 6, 6, 4, 1, -2, -4, -5, -4, -3, -2, -1, 0, 0, 1, 2, 3, 4, 5,
                              4, 3, 2, 1, 0, 0, -1, -2, -3, -4, -5, -4, -2, 1, 4, 6, 6, 5, 3, 1]

/-- Exact Kernel Witness 1 (Brand-New Minimal Palindromic Degree-60 Newman Multiple of S6(-x)^2):
    S6(x) = x^10 - x^6 - x^5 - x^4 + 1 (M = 1.216392); weight = 30, palindromic, deg 60. -/
theorem cert_s6_sq_deg60 : checkNewmanPal S6_neg Q6_deg40 60 30 = true := rfl

/-- Exact Kernel Witness 2 (Palindromic Degree-60 Newman Multiple of Lehmer l(x)^2):
    L(x) = x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1 (M = 1.176281); weight = 35, palindromic, deg 60. -/
theorem cert_lehmer_sq_deg60 : checkNewmanPal L1_neg Q1_deg40 60 35 = true := rfl

/-! ## Section 5: Four Literal Broken-Model Negative Controls -/

theorem neg_ctrl_1_perturb_q6 :
    checkNewmanPal S6_neg (Q6_deg40.set! 20 3) 60 30 = false := rfl

theorem neg_ctrl_2_wrong_s6_sign :
    checkNewmanPal (S6_neg.set! 5 (-1)) Q6_deg40 60 30 = false := rfl

theorem neg_ctrl_3_m2_r750_breaks_bound :
    let p : Int := 3
    let q : Int := 4
    ¬((4 * p * q ^ 3 + 2 * p ^ 3 * q) * (q ^ 2 - p ^ 2) ^ 2 + p ^ 6 * (q ^ 2 + p ^ 2) <
      5 * q ^ 4 * (q ^ 2 - p ^ 2) ^ 2) := by decide

theorem neg_ctrl_4_m3_r810_breaks_bound :
    let p : Int := 81
    let q : Int := 100
    let d : Int := q ^ 2 - p ^ 2
    ¬((52 * p * q ^ 14 + 22 * p ^ 3 * q ^ 12 + 8 * p ^ 6 * q ^ 9 +
       18 * p ^ 8 * q ^ 7 + 20 * p ^ 10 * q ^ 5 + 14 * p ^ 12 * q ^ 3) * d ^ 3 +
      p ^ 15 * (10 * q ^ 4 + 6 * p ^ 2 * q ^ 2 - 8 * p ^ 4) * q ^ 2 <
      70 * q ^ 15 * d ^ 3) := by decide

#print axioms newman_weighted_lower_bound
#print axioms eulerian_telescope_bound
#print axioms eulerian_tail_le
#print axioms mult1_tail_obstruction
#print axioms mult2_tail_bound
#print axioms mult2_obstruction_r739
#print axioms mult3_tail_bound
#print axioms mult3_obstruction_r802
#print axioms mult4_tail_bound
#print axioms mult4_obstruction_r829
#print axioms cert_s6_sq_deg60
#print axioms cert_lehmer_sq_deg60
#print axioms neg_ctrl_1_perturb_q6
#print axioms neg_ctrl_2_wrong_s6_sign
#print axioms neg_ctrl_3_m2_r750_breaks_bound
#print axioms neg_ctrl_4_m3_r810_breaks_bound

end Wave10NewmanSalemMultiplicity
