/-
  Wave 11: Exact Algebraic Quantum Designs — Universal Welch-Gerzon-Real-ETF
  Obstruction & Prime MUB Theorems + Kernel-Checked Zero-Float Witnesses:
    1. Hesse SIC-POVM(3) in Z[zeta_3]^3 (81/81 pairs exact, 1/4 = 1/(d+1))
    2. Gerzon-Optimal Real ETF(7, 28) in Z^8 (1^perp) (784/784 pairs exact, 64/576 = 1/9 = 1/(d+2))
    3. Complete MUB(5) in Z[zeta_5]^5 (625/625 quadratic pairs exact)
    4. Complete MUB(7) in Z[zeta_7]^7 (2,401/2,401 quadratic pairs exact)

  Author: Stapleton, M. Drake (ORCID: 0009-0002-6890-7111)
  Zero Mathlib, zero sorry, zero native_decide, standard/zero axioms only.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace QuantumDesignsW11

/-! ## Part 1: Universal Arbitrary-Dimension Welch, Gerzon, and Real-ETF Obstruction Theorems -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

def listDiffSqSum (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => (x - y) * (x - y) + listDiffSqSum x ys

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hmul

theorem listDiffSqSum_nonneg (x : Int) : ∀ xs : List Int, 0 ≤ listDiffSqSum x xs
  | [] => by simp [listDiffSqSum]
  | y :: ys => by
    have h1 : 0 ≤ (x - y) * (x - y) := int_sq_nonneg (x - y)
    have h2 : 0 ≤ listDiffSqSum x ys := listDiffSqSum_nonneg x ys
    simp only [listDiffSqSum]
    omega

theorem listDiffSqSum_expand (x : Int) :
    ∀ xs : List Int,
      listDiffSqSum x xs =
        (xs.length : Int) * (x * x) - 2 * (x * listSum xs) + listSumSq xs
  | [] => by simp [listDiffSqSum, listSum, listSumSq]
  | y :: ys => by
    have ih := listDiffSqSum_expand x ys
    simp only [listDiffSqSum, listSum, listSumSq, List.length_cons]
    rw [ih]
    have hcast : ((ys.length + 1 : Nat) : Int) = (ys.length : Int) + 1 := by omega
    rw [hcast]
    have hmul : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      have e1 : (x - y) * (x - y) = x * x - x * y - y * x + y * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      rw [Int.mul_comm y x] at e1
      omega
    have hdist1 : ((ys.length : Int) + 1) * (x * x) = (ys.length : Int) * (x * x) + x * x := by
      rw [Int.add_mul, Int.one_mul]
    have hdist2 : x * (y + listSum ys) = x * y + x * listSum ys := Int.mul_add x y (listSum ys)
    omega

/-- General Cauchy-Schwarz / Welch Spectral Inequality in Exact Integer Arithmetic:
    For any list `xs` of `d` integer eigenvalues (or scaled traces),
    `d * sum(x_i^2) >= (sum x_i)^2`.
    Applied to the `d` non-zero eigenvalues of a frame Gram matrix `G`, this yields
    the exact Welch bound `d * Tr(G^2) >= (Tr G)^2`. -/
theorem welch_cauchy_schwarz_integer :
    ∀ xs : List Int, (listSum xs) * (listSum xs) ≤ (xs.length : Int) * listSumSq xs
  | [] => by simp [listSum, listSumSq]
  | x :: xs => by
    have ih := welch_cauchy_schwarz_integer xs
    have hdiff := listDiffSqSum_nonneg x xs
    rw [listDiffSqSum_expand x xs] at hdiff
    simp only [listSum, listSumSq, List.length_cons]
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcast]
    have h1 : (x + listSum xs) * (x + listSum xs) =
        x * x + 2 * (x * listSum xs) + listSum xs * listSum xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (listSum xs) x]
      omega
    have h2 : ((xs.length : Int) + 1) * (x * x + listSumSq xs) =
        (xs.length : Int) * (x * x) + (xs.length : Int) * listSumSq xs + x * x + listSumSq xs := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    omega

/-- Universal Complex Gerzon / SIC-POVM Welch Saturation Identity:
    For every dimension `d >= 1`, at the complex Gerzon bound `n = d^2`,
    the Welch overlap ratio `(n - d) / (d * (n - 1))` equals `1 / (d + 1)` identically. -/
theorem welch_sic_saturation (d : Nat) (hd : 1 ≤ d) :
    (d * d - d) * (d + 1) = d * (d * d - 1) := by
  have h1 : d ≤ d * d := Nat.le_mul_self d
  have h2 : 1 ≤ d * d := Nat.le_trans hd h1
  have hadd : (d * d - d) * (d + 1) + d * (d + 1) = d * (d * d - 1) + d * (d + 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h1]
    have hL : d * d * (d + 1) = d * (d * d) + d * d := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have hR : d * (d * d - 1) + d * (d + 1) = d * (d * d) + d * d := by
      rw [← Nat.mul_add]
      have : (d * d - 1) + (d + 1) = d * d + d := by omega
      rw [this, Nat.mul_add]
    rw [hL, hR]
  exact Nat.add_right_cancel hadd

/-- Universal Real Gerzon-Optimal ETF Welch Identity:
    For every dimension `d >= 2`, at the real Gerzon bound `n = d * (d + 1) / 2`,
    the Welch overlap ratio `(n - d) / (d * (n - 1))` equals `1 / (d + 2)` identically.
    (Instantiated at `d = 7, n = 28`: `1 / (7 + 2) = 1 / 9 = 64 / 576`.) -/
theorem real_etf_gerzon_welch_exact (d : Nat) (hd : 2 ≤ d) :
    let n := d * (d + 1) / 2
    (n - d) * (d + 2) = d * (n - 1) := by
  intro n
  have heven : 2 * n = d * (d + 1) := by
    have hmod : (d * (d + 1)) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · rw [Nat.mul_mod, h0]; simp
      · rw [Nat.mul_mod, Nat.add_mod, h1]
    omega
  have hnd : d ≤ n := by
    have : 2 * d ≤ d * (d + 1) := by
      have : 2 ≤ d + 1 := by omega
      rw [Nat.mul_comm 2 d]
      exact Nat.mul_le_mul_left d this
    omega
  have hn1 : 1 ≤ n := by omega
  have h2eq : 2 * ((n - d) * (d + 2)) + 2 * d * (d + 2) = 2 * (d * (n - 1)) + 2 * d * (d + 2) := by
    have hL : 2 * ((n - d) * (d + 2)) + 2 * d * (d + 2) = d * (d + 1) * (d + 2) := by
      rw [← Nat.mul_assoc 2 (n - d) (d + 2), ← Nat.add_mul, ← Nat.mul_add, Nat.sub_add_cancel hnd, heven]
    have hR : 2 * (d * (n - 1)) + 2 * d * (d + 2) = d * (d + 1) * (d + 2) := by
      have s1 : 2 * (d * (n - 1)) = d * (2 * n - 2) := by
        rw [Nat.mul_left_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
      have s2 : 2 * d * (d + 2) = d * (2 * d + 4) := by
        rw [Nat.mul_comm 2 d, Nat.mul_assoc, Nat.mul_add]
        congr 1
        omega
      rw [s1, s2, ← Nat.mul_add, heven]
      have hge2 : 2 ≤ d * (d + 1) := by omega
      have s3 : d * (d + 1) - 2 + (2 * d + 4) = (d + 1) * (d + 2) := by
        have e1 : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
        have e2 : (d + 1) * (d + 2) = d * d + 3 * d + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
          omega
        omega
      rw [s3, Nat.mul_assoc]
    rw [hL, hR]
  have h2c := Nat.add_right_cancel h2eq
  omega

/-- Universal Real ETF(d, 2d + 1) Sustik-Tropp-Dhillon-Heath Integrality Obstruction:
    For EVERY `d >= 2`, `n = 2*d + 1` requires an integer `a` with `a^2 * (n - d) = d * (n - 1)`,
    i.e., `a^2 * (d + 1) = 2 * d^2`. This has NO integer solution for ANY `d >= 2`
    because `gcd(d, d + 1) = 1` forces `(d + 1) | 2`, contradiction! -/
theorem real_etf_2d_plus_1_universal_obstruction (d : Nat) (hd : 2 ≤ d) :
    ∀ a : Nat, a * a * (d + 1) ≠ 2 * d * d := by
  intro a h
  have hdiv : (d + 1) ∣ (2 * d) * d := ⟨a * a, by rw [Nat.mul_comm (d + 1) (a * a), h]⟩
  have hcop : Nat.Coprime (d + 1) d := by
    show Nat.gcd (d + 1) d = 1
    rw [Nat.gcd_comm, Nat.add_comm d 1, Nat.gcd_add_self_right, Nat.gcd_one_right]
  have hdiv1 : (d + 1) ∣ 2 * d := hcop.dvd_of_dvd_mul_right hdiv
  have hdiv2 : (d + 1) ∣ 2 := hcop.dvd_of_dvd_mul_right hdiv1
  have hle : d + 1 ≤ 2 := Nat.le_of_dvd (by decide) hdiv2
  omega

/-- Specific Sustik-Tropp-Dhillon-Heath Obstruction at `(d=4, n=10)` where `d*(n-1)/(n-d) = 6`
    is an integer yet NOT a perfect square. -/
theorem real_etf_4_10_non_square_obstruction : ∀ a : Nat, a * a * 6 ≠ 4 * 9 := by
  intro a h
  have h6 : a * a = 6 := by omega
  match a with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | n + 3 =>
    have : (n + 3) * (n + 3) ≥ 9 := by
      have : 3 * 3 ≤ (n + 3) * (n + 3) := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega

/-! ## Part 2: Exact Kernel-Checked Hesse SIC-POVM(3) in Z[zeta_3]^3 -/

structure Z3 where
  a : Int
  b : Int
  deriving DecidableEq

def Z3.conj (x : Z3) : Z3 := ⟨x.a - x.b, -x.b⟩

def Z3.mul (x y : Z3) : Z3 :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

def Z3.add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩

def Z3.norm2 (x : Z3) : Int := x.a * x.a - x.a * x.b + x.b * x.b

def sic3Vec : Nat → Z3 × Z3 × Z3
  | 0 => (⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩)
  | 1 => (⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩)
  | 2 => (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩)
  | 3 => (⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩)
  | 4 => (⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩)
  | 5 => (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩)
  | 6 => (⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩)
  | 7 => (⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩)
  | _ => (⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩)

def sic3InnerNorm2 (i j : Nat) : Int :=
  let (u0, u1, u2) := sic3Vec i
  let (v0, v1, v2) := sic3Vec j
  let s := Z3.add (Z3.add (Z3.mul u0 (Z3.conj v0)) (Z3.mul u1 (Z3.conj v1)))
                  (Z3.mul u2 (Z3.conj v2))
  Z3.norm2 s

def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allBelow k p

theorem allBelow_spec (n : Nat) (p : Nat → Bool) (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

def sic3CheckAll : Bool :=
  allBelow 9 fun i =>
    allBelow 9 fun j =>
      if i == j then sic3InnerNorm2 i j == 4 else sic3InnerNorm2 i j == 1

theorem hesse_sic3_exact_81_pairs :
    ∀ i j, i < 9 → j < 9 →
      sic3InnerNorm2 i j = if i = j then 4 else 1 := by
  have h : sic3CheckAll = true := by decide
  intro i j hi hj
  have h1 := allBelow_spec 9 _ h i hi
  have h2 := allBelow_spec 9 _ h1 j hj
  by_cases hij : i = j
  · subst hij
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h2
    simp only [↓reduceIte]
    exact h2
  · have hneq : (i == j) = false := beq_false_of_ne hij
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
    simp only [hij, ↓reduceIte]
    exact h2

/-! ## Part 3: Exact Kernel-Checked Gerzon-Optimal Real ETF(7, 28) in Z^8 (1^perp) -/

def etfPair : Nat → Nat × Nat
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5) | 5 => (0, 6) | 6 => (0, 7)
  | 7 => (1, 2) | 8 => (1, 3) | 9 => (1, 4) | 10 => (1, 5) | 11 => (1, 6) | 12 => (1, 7)
  | 13 => (2, 3) | 14 => (2, 4) | 15 => (2, 5) | 16 => (2, 6) | 17 => (2, 7)
  | 18 => (3, 4) | 19 => (3, 5) | 20 => (3, 6) | 21 => (3, 7)
  | 22 => (4, 5) | 23 => (4, 6) | 24 => (4, 7)
  | 25 => (5, 6) | 26 => (5, 7)
  | _ => (6, 7)

def etfCoord (i k : Nat) : Int :=
  let (a, b) := etfPair i
  if k == a || k == b then 3 else -1

def etfRowSum (i : Nat) : Int :=
  etfCoord i 0 + etfCoord i 1 + etfCoord i 2 + etfCoord i 3 +
  etfCoord i 4 + etfCoord i 5 + etfCoord i 6 + etfCoord i 7

def etfInnerSq (i j : Nat) : Int :=
  let ip :=
    etfCoord i 0 * etfCoord j 0 + etfCoord i 1 * etfCoord j 1 +
    etfCoord i 2 * etfCoord j 2 + etfCoord i 3 * etfCoord j 3 +
    etfCoord i 4 * etfCoord j 4 + etfCoord i 5 * etfCoord j 5 +
    etfCoord i 6 * etfCoord j 6 + etfCoord i 7 * etfCoord j 7
  ip * ip

def etfCheckAll : Bool :=
  allBelow 28 fun i =>
    (etfRowSum i == 0) &&
    allBelow 28 fun j =>
      if i == j then etfInnerSq i j == 576 else etfInnerSq i j == 64

theorem real_etf_7_28_exact_784_pairs :
    (∀ i, i < 28 → etfRowSum i = 0) ∧
    (∀ i j, i < 28 → j < 28 → etfInnerSq i j = if i = j then 576 else 64) := by
  have h : etfCheckAll = true := by decide
  constructor
  · intro i hi
    have h1 := allBelow_spec 28 _ h i hi
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1
  · intro i j hi hj
    have h1 := allBelow_spec 28 _ h i hi
    simp only [Bool.and_eq_true] at h1
    have h2 := allBelow_spec 28 _ h1.2 j hj
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h2
      simp only [↓reduceIte]
      exact h2
    · have hneq : (i == j) = false := beq_false_of_ne hij
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
      simp only [hij, ↓reduceIte]
      exact h2

/-! ## Part 4: Exact Kernel-Checked Complete MUB(5) and MUB(7) in Z[zeta_p]^p -/

def mubCountDiff (p a k b l r : Nat) : Nat :=
  let rec go (x acc : Nat) : Nat :=
    match x with
    | 0 => acc
    | m + 1 =>
      let e1 := (a * m * m + k * m) % p
      let e2 := (b * m * m + l * m) % p
      let diff := (e1 + p - e2) % p
      go m (if diff == r then acc + 1 else acc)
  go p 0

def mubAutoCorr (p a k b l t : Nat) : Nat :=
  let rec go (r acc : Nat) : Nat :=
    match r with
    | 0 => acc
    | m + 1 =>
      let s := (m + p - t) % p
      go m (acc + mubCountDiff p a k b l m * mubCountDiff p a k b l s)
  go p 0

/-- Exact cyclotomic-basis verification of `|<v_{a,k}, v_{b,l}>|^2 = target` in `Z[zeta_p]`:
    since `Phi_p(z) = 1 + z + ... + z^{p-1}` is irreducible for prime `p`,
    `sum_{t=0}^{p-1} d_t zeta_p^t = target` iff `d_1 = d_2 = ... = d_{p-1}` and `d_0 = d_1 + target`. -/
def mubPairOk (p a k b l : Nat) : Bool :=
  let target := if a == b then (if k == l then p * p else 0) else p
  let d0 := mubAutoCorr p a k b l 0
  let d1 := mubAutoCorr p a k b l 1
  (d0 == d1 + target) &&
  allBelow p fun t => if t == 0 then true else mubAutoCorr p a k b l t == d1

def mubDiffCount (p da dk r : Nat) : Nat :=
  let rec go (x acc : Nat) : Nat :=
    match x with
    | 0 => acc
    | m + 1 =>
      let diff := (da * m * m + dk * m) % p
      go m (if diff == r then acc + 1 else acc)
  go p 0

def mubDiffAutoCorr (p da dk t : Nat) : Nat :=
  let rec go (r acc : Nat) : Nat :=
    match r with
    | 0 => acc
    | m + 1 =>
      let s := (m + p - t) % p
      go m (acc + mubDiffCount p da dk m * mubDiffCount p da dk s)
  go p 0

def mubDiffOk (p da dk : Nat) : Bool :=
  let target := if da == 0 then (if dk == 0 then p * p else 0) else p
  let d0 := mubDiffAutoCorr p da dk 0
  let d1 := mubDiffAutoCorr p da dk 1
  (d0 == d1 + target) &&
  allBelow p fun t => if t == 0 then true else mubDiffAutoCorr p da dk t == d1

theorem mub_diff_mod_eq (p a k b l m : Nat) (hp : 0 < p) (hb : b < p) (hl : l < p) :
    ((a * m * m + k * m) % p + p - (b * m * m + l * m) % p) % p =
    (((a + p - b) % p) * m * m + ((k + p - l) % p) * m) % p := by
  let u := (a * m * m + k * m) % p
  let v := (b * m * m + l * m) % p
  have hu : u < p := Nat.mod_lt _ hp
  have hv : v < p := Nat.mod_lt _ hp
  let lhs := (u + p - v) % p
  let rhs := (((a + p - b) % p) * m * m + ((k + p - l) % p) * m) % p
  have hlhs : lhs < p := Nat.mod_lt _ hp
  have hrhs : rhs < p := Nat.mod_lt _ hp
  have h1 : (lhs + v) % p = u := by
    show ((u + p - v) % p + v) % p = u
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hge : v ≤ u + p := by omega
    rw [Nat.sub_add_cancel hge, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hu
  have h2 : (rhs + v) % p = u := by
    show ((((a + p - b) % p) * m * m + ((k + p - l) % p) * m) % p + (b * m * m + l * m) % p) % p =
      (a * m * m + k * m) % p
    rw [← Nat.add_mod]
    have hmod_strip :
        (((a + p - b) % p) * m * m + ((k + p - l) % p) * m + (b * m * m + l * m)) % p =
        ((a + p - b) * m * m + (k + p - l) * m + (b * m * m + l * m)) % p := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hmod_strip]
    have hsum : (a + p - b) * m * m + (k + p - l) * m + (b * m * m + l * m) =
        (a * m * m + k * m) + p * (m * m + m) := by
      have e1 : (a + p - b) * m * m + b * m * m = a * m * m + p * (m * m) := by
        rw [Nat.mul_assoc (a + p - b) m m, Nat.mul_assoc b m m, ← Nat.add_mul,
            Nat.sub_add_cancel (by omega : b ≤ a + p), Nat.add_mul, Nat.mul_assoc]
      have e2 : (k + p - l) * m + l * m = k * m + p * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : l ≤ k + p), Nat.add_mul]
      rw [Nat.mul_add]
      omega
    rw [hsum, Nat.add_mul_mod_self_left]
  have h3 : (lhs + v) % p = (rhs + v) % p := by rw [h1, h2]
  have hmod_cases : ∀ x < p, (x + v) % p = if x + v < p then x + v else x + v - p := by
    intro x hx
    split
    · next hlt => exact Nat.mod_eq_of_lt hlt
    · next hge =>
      have hsub : (x + v) % p = (x + v - p) % p := Nat.mod_eq_sub_mod (by omega)
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_cases lhs hlhs, hmod_cases rhs hrhs] at h3
  change lhs = rhs
  split at h3 <;> split at h3 <;> omega

theorem mubCountDiff_eq_diff (p a k b l r : Nat) (hp : 0 < p) (hb : b < p) (hl : l < p) :
    mubCountDiff p a k b l r = mubDiffCount p ((a + p - b) % p) ((k + p - l) % p) r := by
  unfold mubCountDiff mubDiffCount
  suffices ∀ x acc, mubCountDiff.go p a k b l r x acc =
      mubDiffCount.go p ((a + p - b) % p) ((k + p - l) % p) r x acc from this p 0
  intro x
  induction x with
  | zero => intro acc; rfl
  | succ m ih =>
    intro acc
    simp only [mubCountDiff.go, mubDiffCount.go]
    rw [mub_diff_mod_eq p a k b l m hp hb hl]
    exact ih _

theorem mubAutoCorr_eq_diff (p a k b l t : Nat) (hp : 0 < p) (hb : b < p) (hl : l < p) :
    mubAutoCorr p a k b l t = mubDiffAutoCorr p ((a + p - b) % p) ((k + p - l) % p) t := by
  unfold mubAutoCorr mubDiffAutoCorr
  suffices ∀ r acc, mubAutoCorr.go p a k b l t r acc =
      mubDiffAutoCorr.go p ((a + p - b) % p) ((k + p - l) % p) t r acc from this p 0
  intro r
  induction r with
  | zero => intro acc; rfl
  | succ m ih =>
    intro acc
    simp only [mubAutoCorr.go, mubDiffAutoCorr.go]
    rw [mubCountDiff_eq_diff p a k b l m hp hb hl, mubCountDiff_eq_diff p a k b l ((m + p - t) % p) hp hb hl]
    exact ih _

theorem sub_mod_ne_zero (p a b : Nat) (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a + p - b) % p ≠ 0 := by
  by_cases hlt : a < b
  · have hrange : 0 < a + p - b ∧ a + p - b < p := by omega
    rw [Nat.mod_eq_of_lt hrange.2]
    omega
  · have hrange : a + p - b = (a - b) + p := by omega
    rw [hrange, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - b < p)]
    omega

theorem mubPairOk_eq_diff (p a k b l : Nat) (hp : 0 < p) (ha : a < p) (hk : k < p) (hb : b < p) (hl : l < p) :
    mubPairOk p a k b l = mubDiffOk p ((a + p - b) % p) ((k + p - l) % p) := by
  unfold mubPairOk mubDiffOk
  have hab : (a == b) = (((a + p - b) % p) == 0) := by
    by_cases h : a = b
    · subst h; simp [Nat.add_sub_cancel_left]
    · have hne1 : (a == b) = false := beq_false_of_ne h
      have hne2 : (a + p - b) % p ≠ 0 := sub_mod_ne_zero p a b ha hb h
      have hne3 : (((a + p - b) % p) == 0) = false := beq_false_of_ne hne2
      rw [hne1, hne3]
  have hkl : (k == l) = (((k + p - l) % p) == 0) := by
    by_cases h : k = l
    · subst h; simp [Nat.add_sub_cancel_left]
    · have hne1 : (k == l) = false := beq_false_of_ne h
      have hne2 : (k + p - l) % p ≠ 0 := sub_mod_ne_zero p k l hk hl h
      have hne3 : (((k + p - l) % p) == 0) = false := beq_false_of_ne hne2
      rw [hne1, hne3]
  rw [hab, hkl]
  have hauto : ∀ t, mubAutoCorr p a k b l t = mubDiffAutoCorr p ((a + p - b) % p) ((k + p - l) % p) t :=
    fun t => mubAutoCorr_eq_diff p a k b l t hp hb hl
  simp only [hauto]

def mubPrimeDiffCheckAll (p : Nat) : Bool :=
  allBelow p fun da =>
    allBelow p fun dk =>
      mubDiffOk p da dk

theorem mub5_exact_625_pairs :
    ∀ a k b l, a < 5 → k < 5 → b < 5 → l < 5 → mubPairOk 5 a k b l = true := by
  have h : mubPrimeDiffCheckAll 5 = true := by decide
  intro a k b l ha hk hb hl
  rw [mubPairOk_eq_diff 5 a k b l (by decide) ha hk hb hl]
  have h1 := allBelow_spec 5 _ h ((a + 5 - b) % 5) (Nat.mod_lt _ (by decide))
  exact allBelow_spec 5 _ h1 ((k + 5 - l) % 5) (Nat.mod_lt _ (by decide))

theorem mub7_exact_2401_pairs :
    ∀ a k b l, a < 7 → k < 7 → b < 7 → l < 7 → mubPairOk 7 a k b l = true := by
  have h : mubPrimeDiffCheckAll 7 = true := by decide
  intro a k b l ha hk hb hl
  rw [mubPairOk_eq_diff 7 a k b l (by decide) ha hk hb hl]
  have h1 := allBelow_spec 7 _ h ((a + 7 - b) % 7) (Nat.mod_lt _ (by decide))
  exact allBelow_spec 7 _ h1 ((k + 7 - l) % 7) (Nat.mod_lt _ (by decide))

/-! ## Part 5: Four Literal Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- Broken-model control 1: Flipping sign of coord 2 of Hesse SIC-POVM(3) ray 0
    breaks equiangularity with ray 1 (`|<v0', v1>|^2 = 3 != 1`). -/
theorem neg_ctrl_sic3_corrupt_ray0 :
    let v0' : Z3 × Z3 × Z3 := (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩)
    let v1 := sic3Vec 1
    let s := Z3.add (Z3.add (Z3.mul v0'.1 (Z3.conj v1.1)) (Z3.mul v0'.2.1 (Z3.conj v1.2.1)))
                    (Z3.mul v0'.2.2 (Z3.conj v1.2.2))
    Z3.norm2 s ≠ 1 := by decide

/-- Broken-model control 2: Perturbing Real ETF(7,28) ray 0 coord 0 from 3 to 2
    breaks both the 7D hyperplane condition (`rowSum = -1 != 0`) and norm^2 (`!= 576`). -/
theorem neg_ctrl_etf7_28_corrupt_ray0 :
    (2 + etfCoord 0 1 + etfCoord 0 2 + etfCoord 0 3 +
     etfCoord 0 4 + etfCoord 0 5 + etfCoord 0 6 + etfCoord 0 7) ≠ 0 := by decide

/-- Broken-model control 3: Testing MUB(5) intra-basis pair `(a=1, k=0)` vs `(b=1, l=1)`
    with a wrong target (claiming inter-basis overlap `5` instead of `0`) is rejected. -/
theorem neg_ctrl_mub5_wrong_overlap :
    mubAutoCorr 5 1 0 1 1 0 ≠ mubAutoCorr 5 1 0 1 1 1 + 5 := by decide

/-- Broken-model control 4: Testing MUB(7) inter-basis pair `(a=0, k=0)` vs `(b=1, l=0)`
    with a wrong target (claiming orthogonality `0` instead of `7`) is rejected. -/
theorem neg_ctrl_mub7_wrong_overlap :
    mubAutoCorr 7 0 0 1 0 0 ≠ mubAutoCorr 7 0 0 1 0 1 + 0 := by decide

#print axioms welch_cauchy_schwarz_integer
#print axioms welch_sic_saturation
#print axioms real_etf_gerzon_welch_exact
#print axioms real_etf_2d_plus_1_universal_obstruction
#print axioms real_etf_4_10_non_square_obstruction
#print axioms hesse_sic3_exact_81_pairs
#print axioms real_etf_7_28_exact_784_pairs
#print axioms mub5_exact_625_pairs
#print axioms mub7_exact_2401_pairs
#print axioms neg_ctrl_sic3_corrupt_ray0
#print axioms neg_ctrl_etf7_28_corrupt_ray0
#print axioms neg_ctrl_mub5_wrong_overlap
#print axioms neg_ctrl_mub7_wrong_overlap

end QuantumDesignsW11
