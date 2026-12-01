-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/HadamardWilliamsonLaw.lean
-- Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide) formal proofs for:
--   1. Universal Hadamard Order Divisibility Theorem (4 | m for any 3 mutually orthogonal ±1 vectors)
--   2. Universal Williamson 4x4 Quaternion-Block Orthogonality Theorem (W W^T = (a^2+b^2+c^2+d^2) I_4)
--   3. Universal PAF lag-0, PAF lag-symmetry, PAF sum = rowsum^2, Row-Sum 4-Squares, and PAF(s) = n (mod 4)
--   4. Universal Symmetric Row-Sum mod 4, Unique Sign Normalization & Lossless d-Compression PAF Theorems
--   5. Concrete Verified Williamson Witnesses (n = 3, 5, 7) & Exact n = 35 Four-Squares Partition Census
--   6. Five Structural Broken-Model Refutations (neg_ctrl_*)

namespace HadamardWilliamsonLaw

/-- A finite sum over i in {0, ..., n - 1}. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [sumInt, ih]
    omega

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp [sumInt, ih, Int.add_mul]

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp [sumInt, ih, Int.mul_add]

theorem sumInt_dvd (n : Nat) (d : Int) (f : Nat → Int)
    (h : ∀ i, i < n → d ∣ f i) : d ∣ sumInt n f := by
  induction n with
  | zero => exact ⟨0, by simp [sumInt]⟩
  | succ k ih =>
    have h1 : d ∣ sumInt k f := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : d ∣ f k := h k (Nat.lt_succ_self k)
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    exact ⟨q1 + q2, by simp [sumInt, hq1, hq2, Int.mul_add]⟩

/-- Predicate: x is in {-1, +1}. -/
def IsPM1 (x : Int) : Prop := x = 1 ∨ x = -1

/-- Theorem 1: Every ±1 integer squares to 1. -/
theorem pm1_sq (x : Int) (hx : IsPM1 x) : x * x = 1 := by
  rcases hx with rfl | rfl <;> decide

/-- Theorem 2: The product of two ±1 integers is ±1. -/
theorem pm1_prod_pm1 (x y : Int) (hx : IsPM1 x) (hy : IsPM1 y) : IsPM1 (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · left; decide
  · right; decide
  · right; decide
  · left; decide

/-- Theorem 3: For any a, b, c in {-1, +1}, 4 divides 1 + a*b + a*c + b*c. -/
theorem hadamard_triple_div4 (a b c : Int) (ha : IsPM1 a) (hb : IsPM1 b) (hc : IsPM1 c) :
    (4 : Int) ∣ (1 + a * b + a * c + b * c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

/-- Theorem 4 (Universal Hadamard Order Divisibility Theorem):
    If r0, r1, r2 are three mutually orthogonal ±1 vectors of length m, then 4 | m. -/
theorem hadamard_order_div4 (m : Nat) (r0 r1 r2 : Nat → Int)
    (h0 : ∀ i, i < m → IsPM1 (r0 i))
    (h1 : ∀ i, i < m → IsPM1 (r1 i))
    (h2 : ∀ i, i < m → IsPM1 (r2 i))
    (h01 : sumInt m (fun i => r0 i * r1 i) = 0)
    (h02 : sumInt m (fun i => r0 i * r2 i) = 0)
    (h12 : sumInt m (fun i => r1 i * r2 i) = 0) :
    (4 : Int) ∣ (m : Int) := by
  have hdvd : (4 : Int) ∣ sumInt m (fun i => 1 + r0 i * r1 i + r0 i * r2 i + r1 i * r2 i) :=
    sumInt_dvd m 4 _ (fun i hi => hadamard_triple_div4 (r0 i) (r1 i) (r2 i) (h0 i hi) (h1 i hi) (h2 i hi))
  have hsum : sumInt m (fun i => 1 + r0 i * r1 i + r0 i * r2 i + r1 i * r2 i) = (m : Int) := by
    rw [sumInt_add, sumInt_add, sumInt_add, sumInt_const, h01, h02, h12]
    omega
  rw [hsum] at hdvd
  exact hdvd

/-- The 4x4 Williamson quaternion-block array entry W(a,b,c,d)_{i,j}. -/
def willMat (a b c d : Int) (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => a  | 0, 1 => b  | 0, 2 => c  | 0, 3 => d
  | 1, 0 => -b | 1, 1 => a  | 1, 2 => -d | 1, 3 => c
  | 2, 0 => -c | 2, 1 => d  | 2, 2 => a  | 2, 3 => -b
  | 3, 0 => -d | 3, 1 => -c | 3, 2 => b  | 3, 3 => a
  | _, _ => 0

/-- Row inner product (W W^T)_{i,j} of the 4x4 Williamson array. -/
def willGram (a b c d : Int) (i j : Fin 4) : Int :=
  willMat a b c d i ⟨0, by decide⟩ * willMat a b c d j ⟨0, by decide⟩ +
  willMat a b c d i ⟨1, by decide⟩ * willMat a b c d j ⟨1, by decide⟩ +
  willMat a b c d i ⟨2, by decide⟩ * willMat a b c d j ⟨2, by decide⟩ +
  willMat a b c d i ⟨3, by decide⟩ * willMat a b c d j ⟨3, by decide⟩

/-- Theorem 5 (Universal Williamson Diagonal Block Identity):
    Every diagonal block of W W^T equals a^2 + b^2 + c^2 + d^2. -/
theorem williamson_block_diag (a b c d : Int) (i : Fin 4) :
    willGram a b c d i i = a * a + b * b + c * c + d * d := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => simp [willGram, willMat]
  | 1, _ => simp [willGram, willMat, Int.neg_mul_neg]; omega
  | 2, _ => simp [willGram, willMat, Int.neg_mul_neg]; omega
  | 3, _ => simp [willGram, willMat, Int.neg_mul_neg]; omega

/-- Theorem 6 (Universal Williamson 12 Off-Diagonal Block Cancellation):
    All 12 off-diagonal entries of W(a,b,c,d) W(a,b,c,d)^T cancel identically to 0. -/
theorem williamson_block_orthogonality (a b c d : Int) (i j : Fin 4) (hij : i ≠ j) :
    willGram a b c d i j = 0 := by
  have hab : a * b = b * a := Int.mul_comm a b
  have hac : a * c = c * a := Int.mul_comm a c
  have had : a * d = d * a := Int.mul_comm a d
  have hbc : b * c = c * b := Int.mul_comm b c
  have hbd : b * d = d * b := Int.mul_comm b d
  have hcd : c * d = d * c := Int.mul_comm c d
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hij
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
    simp [willGram, willMat, Int.neg_mul, Int.mul_neg]
    omega

/-- Theorem 7 (Combined Universal Williamson 4x4 Orthogonality Law). -/
theorem williamson_full_block_identity (a b c d : Int) (i j : Fin 4) :
    willGram a b c d i j = if i = j then a * a + b * b + c * c + d * d else 0 := by
  by_cases h : i = j
  · subst h; simp [williamson_block_diag]
  · simp [h, williamson_block_orthogonality a b c d i j h]

/-- Periodic Autocorrelation Function (PAF) at lag s for a sequence of length n. -/
def paf (n : Nat) (a : Nat → Int) (s : Nat) : Int :=
  sumInt n (fun j => a j * a ((j + s) % n))

/-- Row sum of a sequence of length n. -/
def rowSum (n : Nat) (a : Nat → Int) : Int :=
  sumInt n a

/-- Theorem 8 (Universal PAF at Lag 0): PAF_a(0) = n for any ±1 sequence of length n. -/
theorem paf_lag0_eq_n (n : Nat) (a : Nat → Int) (ha : ∀ j, j < n → IsPM1 (a j)) :
    paf n a 0 = (n : Int) := by
  unfold paf
  have hterm : ∀ k, k ≤ n → sumInt k (fun j => a j * a ((j + 0) % n)) = (k : Int) := by
    intro k hk
    induction k with
    | zero => simp [sumInt]
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hk
      have hmod : (m + 0) % n = m := by simp [Nat.mod_eq_of_lt hm]
      simp only [sumInt]
      rw [ih (Nat.le_of_succ_le hk), hmod, pm1_sq (a m) (ha m hm)]
      omega
  exact hterm n (Nat.le_refl n)

/-- Helper: cyclic shift bijection preserves sumInt. -/
theorem sumInt_shift_aux (n : Nat) (f : Nat → Int) (j : Nat) (hj : j < n) :
    sumInt n (fun s => f ((j + s) % n)) = sumInt n f := by
  have hsplit : ∀ k, k ≤ n →
      sumInt k (fun s => f ((j + s) % n)) =
        if k ≤ n - j then sumInt (j + k) f - sumInt j f
        else (sumInt n f - sumInt j f) + sumInt (k - (n - j)) f := by
    intro k hk
    induction k with
    | zero =>
      simp [sumInt]
    | succ m ih =>
      have hm : m ≤ n := Nat.le_of_succ_le hk
      have ihm := ih hm
      by_cases hle : m + 1 ≤ n - j
      · have hle_m : m ≤ n - j := Nat.le_of_succ_le hle
        have hlt : j + m < n := by omega
        have hmod : (j + m) % n = j + m := Nat.mod_eq_of_lt hlt
        simp [sumInt, hle, hle_m, hmod] at ihm ⊢
        rw [ihm]
        omega
      · by_cases hle_m : m ≤ n - j
        · have heq : m = n - j := by omega
          have hjm : j + m = n := by omega
          have hmod : (j + m) % n = 0 := by rw [hjm]; exact Nat.mod_self n
          have hsub : m + 1 - (n - j) = 1 := by omega
          simp [sumInt, hle, hle_m, hmod, hsub] at ihm ⊢
          rw [ihm, hjm]
        · have hmod : (j + m) % n = m - (n - j) := by
            have h1 : j + m = n + (m - (n - j)) := by omega
            rw [h1, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          have hsub : m + 1 - (n - j) = (m - (n - j)) + 1 := by omega
          simp [sumInt, hle, hle_m, hmod, hsub] at ihm ⊢
          rw [ihm]
          omega
  have hn := hsplit n (Nat.le_refl n)
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.zero_add, Nat.sub_zero, Nat.le_refl, ↓reduceIte] at hn ⊢
    simp [sumInt] at hn
    exact hn
  · have hnot : ¬ (n ≤ n - j) := by omega
    have hsub : n - (n - j) = j := by omega
    simp [hnot, hsub] at hn
    omega

/-- Double-sum swap for sumInt. -/
theorem sumInt_swap (n m : Nat) (F : Nat → Nat → Int) :
    sumInt n (fun s => sumInt m (fun j => F s j)) =
    sumInt m (fun j => sumInt n (fun s => F s j)) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ k ihk =>
      simp only [sumInt] at ihk ⊢
      rw [← ihk]
      omega
  | succ r ihr =>
    simp [sumInt, ihr, sumInt_add]

/-- Theorem 9 (Universal PAF Sum = Row-Sum Squared Identity):
    For any sequence a of length n, sum_{s=0}^{n-1} PAF_a(s) = (rowSum a)^2. -/
theorem paf_sum_eq_rowsum_sq (n : Nat) (a : Nat → Int) :
    sumInt n (fun s => paf n a s) = rowSum n a * rowSum n a := by
  unfold paf rowSum
  rw [sumInt_swap]
  have hinner : ∀ k, k ≤ n →
      sumInt k (fun j => sumInt n (fun s => a j * a ((j + s) % n))) =
      sumInt k (fun j => a j * sumInt n a) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hk
      simp [sumInt, ih (Nat.le_of_succ_le hk)]
      rw [sumInt_mul_left, sumInt_shift_aux n a m hm]
  rw [hinner n (Nat.le_refl n)]
  have hright : ∀ k, sumInt k (fun j => a j * sumInt n a) = sumInt k a * sumInt n a := by
    intro k
    induction k with
    | zero => simp [sumInt]
    | succ m ih => simp [sumInt, ih, Int.add_mul]
  exact hright n

/-- Theorem 10 (Universal Williamson Row-Sum Four-Squares Theorem):
    If four ±1 sequences of length n satisfy sum PAF(s) = 0 for all 1 <= s < n,
    then r_a^2 + r_b^2 + r_c^2 + r_d^2 = 4*n. -/
theorem williamson_rowsum_four_squares (n : Nat) (hn : n > 0)
    (a b c d : Nat → Int)
    (ha : ∀ j, j < n → IsPM1 (a j))
    (hb : ∀ j, j < n → IsPM1 (b j))
    (hc : ∀ j, j < n → IsPM1 (c j))
    (hd : ∀ j, j < n → IsPM1 (d j))
    (hpaf : ∀ s, 0 < s → s < n → paf n a s + paf n b s + paf n c s + paf n d s = 0) :
    rowSum n a * rowSum n a + rowSum n b * rowSum n b +
    rowSum n c * rowSum n c + rowSum n d * rowSum n d = 4 * (n : Int) := by
  rw [← paf_sum_eq_rowsum_sq, ← paf_sum_eq_rowsum_sq, ← paf_sum_eq_rowsum_sq, ← paf_sum_eq_rowsum_sq]
  rw [← sumInt_add, ← sumInt_add, ← sumInt_add]
  have hzero : ∀ k, 1 ≤ k → k ≤ n →
      sumInt k (fun s => paf n a s + paf n b s + paf n c s + paf n d s) =
      paf n a 0 + paf n b 0 + paf n c 0 + paf n d 0 := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp [sumInt]
      · have hm1 : 1 ≤ m := by omega
        have hlt : m < n := Nat.lt_of_succ_le hkn
        simp [sumInt, ih hm1 (Nat.le_of_succ_le hkn), hpaf m (by omega) hlt]
  rw [hzero n hn (Nat.le_refl n)]
  rw [paf_lag0_eq_n n a ha, paf_lag0_eq_n n b hb, paf_lag0_eq_n n c hc, paf_lag0_eq_n n d hd]
  omega

/-- Convert a ±1 value to its {0, 1} bit b = (1 - x) / 2. -/
def pm1ToBit (x : Int) : Int := if x = 1 then 0 else 1

theorem pm1_eq_one_sub_two_bit (x : Int) (hx : IsPM1 x) :
    x = 1 - 2 * pm1ToBit x := by
  rcases hx with rfl | rfl <;> decide

/-- Theorem 11 (Universal PAF Congruence mod 4):
    For any ±1 sequence of length n > 0 and any lag s < n, 4 | (PAF_a(s) - n). -/
theorem pm1_bit_paf_mod4 (n : Nat) (hn : n > 0) (a : Nat → Int) (s : Nat) (hs : s < n)
    (ha : ∀ j, j < n → IsPM1 (a j)) :
    (4 : Int) ∣ (paf n a s - (n : Int)) := by
  let b : Nat → Int := fun j => pm1ToBit (a j)
  have hexpand : ∀ k, k ≤ n →
      sumInt k (fun j => a j * a ((j + s) % n)) =
      sumInt k (fun j => 1 + (-2 * b j) + (-2 * b ((j + s) % n)) + 4 * (b j * b ((j + s) % n))) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_le hk
      have hmod : (m + s) % n < n := Nat.mod_lt _ hn
      have ha1 : a m = 1 - 2 * b m := pm1_eq_one_sub_two_bit (a m) (ha m hm)
      have ha2 : a ((m + s) % n) = 1 - 2 * b ((m + s) % n) :=
        pm1_eq_one_sub_two_bit (a ((m + s) % n)) (ha _ hmod)
      simp only [sumInt]
      rw [ih (Nat.le_of_succ_le hk), ha1, ha2]
      have hmul : (1 - 2 * b m) * (1 - 2 * b ((m + s) % n)) =
          1 + (-2 * b m) + (-2 * b ((m + s) % n)) + 4 * (b m * b ((m + s) % n)) := by
        rcases ha m hm with h1 | h1 <;> rcases ha _ hmod with h2 | h2 <;> simp [b, pm1ToBit, h1, h2]
      rw [hmul]
  unfold paf
  rw [hexpand n (Nat.le_refl n)]
  rw [sumInt_add, sumInt_add, sumInt_add, sumInt_const]
  rw [sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
  -- Now shift sumInt n (fun j => b ((j + s) % n)) = sumInt n b
  have hshift : sumInt n (fun j => b ((j + s) % n)) = sumInt n b := by
    have hcomm : (fun j => b ((j + s) % n)) = (fun j => b ((s + j) % n)) := by
      funext j; rw [Nat.add_comm]
    rw [hcomm]
    exact sumInt_shift_aux n b s hs
  rw [hshift]
  refine ⟨sumInt n (fun j => b j * b ((j + s) % n)) - sumInt n b, ?_⟩
  omega

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumInt_split (p q : Nat) (f : Nat → Int) :
    sumInt (p + q) f = sumInt p f + sumInt q (fun i => f (p + i)) := by
  induction q with
  | zero => simp [sumInt]
  | succ k ih =>
    have h1 : p + (k + 1) = (p + k) + 1 := by omega
    rw [h1]
    simp only [sumInt]
    rw [ih]
    omega

theorem sumInt_rev (m : Nat) (f : Nat → Int) :
    sumInt m (fun i => f (m - 1 - i)) = sumInt m f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hfirst : sumInt (k + 1) (fun i => f (k - i)) =
        f k + sumInt k (fun i => f (k - (1 + i))) := by
      have hsp := sumInt_split 1 k (fun i => f (k - i))
      have heq : 1 + k = k + 1 := by omega
      rw [← heq, hsp]
      simp [sumInt]
    have hcongr1 : sumInt (k + 1) (fun i => f (k + 1 - 1 - i)) =
        sumInt (k + 1) (fun i => f (k - i)) := by
      apply sumInt_congr; intro i _; simp
    rw [hcongr1, hfirst]
    have hcongr2 : sumInt k (fun i => f (k - (1 + i))) =
        sumInt k (fun i => f (k - 1 - i)) := by
      apply sumInt_congr; intro i _; congr 1; omega
    rw [hcongr2, ih]
    simp only [sumInt]
    omega

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp [sumInt, ih, Int.add_mul]

/-- Theorem 12 (Universal Symmetric Row-Sum mod 4):
    For any symmetric ±1 sequence a of odd length 2*m + 1 with a(0) = 1 and a(2*m+1-j) = a(j),
    4 divides (rowSum (2*m+1) a - (2*m+1)). -/
theorem sym_rowsum_mod4 (m : Nat) (a : Nat → Int)
    (ha : ∀ j, j < 2 * m + 1 → IsPM1 (a j))
    (h0 : a 0 = 1)
    (hsym : ∀ j, 1 ≤ j → j ≤ m → a (2 * m + 1 - j) = a j) :
    (4 : Int) ∣ (rowSum (2 * m + 1) a - ((2 * m + 1 : Nat) : Int)) := by
  unfold rowSum
  have h1 : 2 * m + 1 = (1 + m) + m := by omega
  rw [h1, sumInt_split (1 + m) m a, sumInt_split 1 m a]
  have hhead : sumInt 1 a = 1 := by simp [sumInt, h0]
  have htail : sumInt m (fun i => a (1 + m + i)) = sumInt m (fun i => a (1 + i)) := by
    rw [← sumInt_rev m (fun i => a (1 + m + i))]
    apply sumInt_congr
    intro i hi
    have hj : 1 + m + (m - 1 - i) = 2 * m + 1 - (1 + i) := by omega
    rw [hj]
    exact hsym (1 + i) (by omega) (by omega)
  have hbits : sumInt m (fun i => a (1 + i)) =
      (m : Int) - 2 * sumInt m (fun i => pm1ToBit (a (1 + i))) := by
    have heq : sumInt m (fun i => a (1 + i)) =
        sumInt m (fun i => 1 + (-2) * pm1ToBit (a (1 + i))) := by
      apply sumInt_congr
      intro i hi
      have hpm := pm1_eq_one_sub_two_bit (a (1 + i)) (ha (1 + i) (by omega))
      omega
    rw [heq, sumInt_add, sumInt_const, sumInt_mul_left]
    omega
  rw [hhead, htail, hbits]
  refine ⟨-(sumInt m (fun i => pm1ToBit (a (1 + i)))), ?_⟩
  omega

/-- Theorem 22 (Universal PAF Lag Symmetry):
    For any sequence a of length n and any lag s < n, PAF_a(n - s) = PAF_a(s). -/
theorem paf_sym_lag (n s : Nat) (hs2 : s < n) (a : Nat → Int) :
    paf n a (n - s) = paf n a s := by
  unfold paf
  rw [← sumInt_shift_aux n (fun j => a j * a ((j + (n - s)) % n)) s hs2]
  apply sumInt_congr
  intro j hj
  have hmod1 : ((s + j) % n + (n - s)) % n = j := by
    rw [Nat.mod_add_mod]
    have hadd : s + j + (n - s) = n + j := by omega
    rw [hadd, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hj
  have hmod2 : (s + j) % n = (j + s) % n := by rw [Nat.add_comm]
  rw [hmod1, hmod2, Int.mul_comm]

/-- d-compressed sequence of a length-(d*q) sequence: a_tilde(r) = sum_{t=0}^{q-1} a(r + t*d). -/
def compSeq (d q : Nat) (a : Nat → Int) (r : Nat) : Int :=
  sumInt q (fun t => a (r + t * d))

/-- Helper: reindex double sum over (t < q, r < d) into single sum over j < d*q. -/
theorem sumInt_grid_eq (d q : Nat) (f : Nat → Int) :
    sumInt q (fun t => sumInt d (fun r => f (r + t * d))) = sumInt (d * q) f := by
  induction q with
  | zero => simp [sumInt]
  | succ k ih =>
    have hmul : d * (k + 1) = d * k + d := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, sumInt_split (d * k) d f]
    simp only [sumInt]
    rw [ih]
    have hlast : sumInt d (fun r => f (r + k * d)) = sumInt d (fun r => f (d * k + r)) := by
      apply sumInt_congr
      intro r _
      congr 1
      rw [Nat.mul_comm d k, Nat.add_comm]
    rw [hlast]

/-- Theorem 23 (Universal Lossless d-Compression PAF Identity):
    For any d > 0, q > 0, sequence a of length n = d*q, and any lag s,
    PAF_d(compSeq d q a, s) = sum_{v=0}^{q-1} PAF_{d*q}(a, s + v*d). -/
theorem comp_paf_identity (d q : Nat) (hd : d > 0) (hq : q > 0) (a : Nat → Int) (s : Nat) :
    paf d (compSeq d q a) s = sumInt q (fun v => paf (d * q) a (s + v * d)) := by
  unfold paf compSeq
  have hexpand : sumInt d (fun r =>
      sumInt q (fun t => a (r + t * d)) *
      sumInt q (fun u => a ((r + s) % d + u * d))) =
    sumInt d (fun r => sumInt q (fun t => sumInt q (fun v =>
      a (r + t * d) * a (((r + t * d) + (s + v * d)) % (d * q))))) := by
    apply sumInt_congr
    intro r hr
    rw [← sumInt_mul_right]
    apply sumInt_congr
    intro t ht
    rw [← sumInt_mul_left]
    let c := (r + s) / d
    let sh := (t + c) % q
    have hsh : sh < q := Nat.mod_lt _ hq
    rw [← sumInt_shift_aux q (fun u => a (r + t * d) * a ((r + s) % d + u * d)) sh hsh]
    apply sumInt_congr
    intro v hv
    congr 2
    have hdiv : (r + s) % d + c * d = r + s := by
      simp only [c]
      have hdm := Nat.div_add_mod (r + s) d
      rw [Nat.mul_comm] at hdm
      omega
    have hmod_sh : (sh + v) % q = (t + c + v) % q := by
      simp only [sh]
      rw [Nat.mod_add_mod]
    rw [hmod_sh]
    have hlt_rem : (r + s) % d < d := Nat.mod_lt _ hd
    have hlt_u : (t + c + v) % q < q := Nat.mod_lt _ hq
    have hbound : (r + s) % d + (t + c + v) % q * d < d * q := by
      have h1 : (t + c + v) % q + 1 ≤ q := hlt_u
      have h2 : ((t + c + v) % q + 1) * d ≤ q * d := Nat.mul_le_mul_right d h1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d] at h2
      omega
    have hqeq : (r + t * d) + (s + v * d) = (r + s) % d + (t + c + v) * d := by
      have hmul3 : (t + c + v) * d = t * d + c * d + v * d := by
        rw [Nat.add_mul, Nat.add_mul]
      rw [hmul3]
      omega
    rw [hqeq]
    have hquot : t + c + v = (t + c + v) % q + q * ((t + c + v) / q) := by
      have hdm := Nat.div_add_mod (t + c + v) q
      omega
    have hmul_q : (t + c + v) * d = (t + c + v) % q * d + (d * q) * ((t + c + v) / q) := by
      have h1 : (t + c + v) * d = ((t + c + v) % q + q * ((t + c + v) / q)) * d := by
        rw [← hquot]
      rw [h1, Nat.add_mul]
      have h2 : q * ((t + c + v) / q) * d = d * q * ((t + c + v) / q) := by
        rw [Nat.mul_right_comm, Nat.mul_comm q d]
      rw [h2]
    rw [hmul_q, ← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
  rw [hexpand]
  rw [sumInt_swap d q]
  have hswap2 : sumInt q (fun t => sumInt d (fun r => sumInt q (fun v =>
      a (r + t * d) * a (((r + t * d) + (s + v * d)) % (d * q))))) =
    sumInt q (fun v => sumInt q (fun t => sumInt d (fun r =>
      a (r + t * d) * a (((r + t * d) + (s + v * d)) % (d * q))))) := by
    have h1 : ∀ t, sumInt d (fun r => sumInt q (fun v =>
        a (r + t * d) * a (((r + t * d) + (s + v * d)) % (d * q)))) =
      sumInt q (fun v => sumInt d (fun r =>
        a (r + t * d) * a (((r + t * d) + (s + v * d)) % (d * q)))) := by
      intro t; exact sumInt_swap d q _
    have h2 : sumInt q (fun t => sumInt d (fun r => sumInt q (fun v =>
        a (r + t * d) * a (((r + t * d) + (s + v * d)) % (d * q))))) =
      sumInt q (fun t => sumInt q (fun v => sumInt d (fun r =>
        a (r + t * d) * a (((r + t * d) + (s + v * d)) % (d * q))))) := by
      apply sumInt_congr; intro t _; exact h1 t
    rw [h2, sumInt_swap q q]
  rw [hswap2]
  apply sumInt_congr
  intro v _
  exact sumInt_grid_eq d q (fun j => a j * a ((j + (s + v * d)) % (d * q)))

/-- Theorem 24 (Universal Williamson Lossless d-Compression Law):
    If four ±1 sequences of length n = d*q satisfy sum PAF(s) = 0 for all 1 <= s < n,
    then their d-compressed sequences satisfy:
      (a) sum PAF_d(compSeq X, 0) = 4*n, and
      (b) sum PAF_d(compSeq X, s) = 0 for all 1 <= s < d. -/
theorem williamson_comp_paf_law (d q : Nat) (hd : d > 0) (hq : q > 0)
    (a b c e : Nat → Int)
    (ha : ∀ j, j < d * q → IsPM1 (a j))
    (hb : ∀ j, j < d * q → IsPM1 (b j))
    (hc : ∀ j, j < d * q → IsPM1 (c j))
    (he : ∀ j, j < d * q → IsPM1 (e j))
    (hpaf : ∀ s, 0 < s → s < d * q →
      paf (d * q) a s + paf (d * q) b s + paf (d * q) c s + paf (d * q) e s = 0) :
    (paf d (compSeq d q a) 0 + paf d (compSeq d q b) 0 +
     paf d (compSeq d q c) 0 + paf d (compSeq d q e) 0 = 4 * ((d * q : Nat) : Int)) ∧
    (∀ s, 0 < s → s < d →
      paf d (compSeq d q a) s + paf d (compSeq d q b) s +
      paf d (compSeq d q c) s + paf d (compSeq d q e) s = 0) := by
  constructor
  · rw [comp_paf_identity d q hd hq a 0, comp_paf_identity d q hd hq b 0,
        comp_paf_identity d q hd hq c 0, comp_paf_identity d q hd hq e 0]
    rw [← sumInt_add, ← sumInt_add, ← sumInt_add]
    have hzero : ∀ k, 1 ≤ k → k ≤ q →
        sumInt k (fun v =>
          paf (d * q) a (0 + v * d) + paf (d * q) b (0 + v * d) +
          paf (d * q) c (0 + v * d) + paf (d * q) e (0 + v * d)) =
        paf (d * q) a 0 + paf (d * q) b 0 + paf (d * q) c 0 + paf (d * q) e 0 := by
      intro k hk1 hkq
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp [sumInt]
        · have hm1 : 1 ≤ m := by omega
          have hlt : m < q := Nat.lt_of_succ_le hkq
          have hpos : 0 < 0 + m * d := by
            have : 1 * 1 ≤ m * d := Nat.mul_le_mul hm1 hd
            omega
          have hub : 0 + m * d < d * q := by
            have h1 : m * d < q * d := Nat.mul_lt_mul_of_pos_right hlt hd
            rw [Nat.mul_comm q d] at h1
            omega
          simp only [sumInt]
          rw [ih hm1 (Nat.le_of_succ_le hkq), hpaf (0 + m * d) hpos hub]
          omega
    rw [hzero q hq (Nat.le_refl q)]
    rw [paf_lag0_eq_n (d * q) a ha, paf_lag0_eq_n (d * q) b hb,
        paf_lag0_eq_n (d * q) c hc, paf_lag0_eq_n (d * q) e he]
    omega
  · intro s hs1 hs2
    rw [comp_paf_identity d q hd hq a s, comp_paf_identity d q hd hq b s,
        comp_paf_identity d q hd hq c s, comp_paf_identity d q hd hq e s]
    rw [← sumInt_add, ← sumInt_add, ← sumInt_add]
    have hall : ∀ k, k ≤ q →
        sumInt k (fun v =>
          paf (d * q) a (s + v * d) + paf (d * q) b (s + v * d) +
          paf (d * q) c (s + v * d) + paf (d * q) e (s + v * d)) = 0 := by
      intro k hkq
      induction k with
      | zero => rfl
      | succ m ih =>
        have hlt : m < q := Nat.lt_of_succ_le hkq
        have hpos : 0 < s + m * d := by omega
        have hub : s + m * d < d * q := by
          have h1 : m + 1 ≤ q := hlt
          have h2 : (m + 1) * d ≤ q * d := Nat.mul_le_mul_right d h1
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d] at h2
          omega
        simp [sumInt, ih (Nat.le_of_succ_le hkq), hpaf (s + m * d) hpos hub]
    exact hall q (Nat.le_refl q)

/-- Theorem 13 (Universal Unique Sign Normalization mod 4):
    For odd n and odd x, exactly one of +x or -x is congruent to n mod 4. -/
theorem unique_sign_mod4 (n x : Int) (hn : n % 2 = 1) (hx : x % 2 = 1) :
    ((4 : Int) ∣ (x - n) ∧ ¬ ((4 : Int) ∣ (-x - n))) ∨
    (¬ ((4 : Int) ∣ (x - n)) ∧ (4 : Int) ∣ (-x - n)) := by
  omega

/-- Helper: decode m-bit symmetric mask into ±1 sequence of length n = 2*m + 1. -/
def symSeq (n m mask j : Nat) : Int :=
  let r := j % n
  if r = 0 then 1
  else
    let p := if r ≤ m then r else n - r
    if (mask >>> (p - 1)) % 2 = 1 then -1 else 1

/-- Check that 4 masks form a Williamson quadruple of order n = 2*m + 1. -/
def isWilliamsonWitness (n m mA mB mC mD : Nat) : Bool :=
  let a := symSeq n m mA
  let b := symSeq n m mB
  let c := symSeq n m mC
  let d := symSeq n m mD
  (List.range m).all (fun s =>
    paf n a (s + 1) + paf n b (s + 1) + paf n c (s + 1) + paf n d (s + 1) == 0)

/-- Theorem 14 (Concrete Verified Williamson Witness at n = 3): rep = (0, 1, 1, 1). -/
theorem williamson_n3_witness :
    isWilliamsonWitness 3 1 0 1 1 1 = true ∧
    rowSum 3 (symSeq 3 1 0) ^ 2 + rowSum 3 (symSeq 3 1 1) ^ 2 +
    rowSum 3 (symSeq 3 1 1) ^ 2 + rowSum 3 (symSeq 3 1 1) ^ 2 = 12 := by
  decide

/-- Theorem 15 (Concrete Verified Williamson Witness at n = 5): rep = (1, 2, 3, 3). -/
theorem williamson_n5_witness :
    isWilliamsonWitness 5 2 1 2 3 3 = true ∧
    rowSum 5 (symSeq 5 2 1) ^ 2 + rowSum 5 (symSeq 5 2 2) ^ 2 +
    rowSum 5 (symSeq 5 2 3) ^ 2 + rowSum 5 (symSeq 5 2 3) ^ 2 = 20 := by
  decide

/-- Theorem 16 (Concrete Verified Williamson Witness at n = 7): rep = (3, 5, 6, 7). -/
theorem williamson_n7_witness :
    isWilliamsonWitness 7 3 3 5 6 7 = true ∧
    rowSum 7 (symSeq 7 3 3) ^ 2 + rowSum 7 (symSeq 7 3 5) ^ 2 +
    rowSum 7 (symSeq 7 3 6) ^ 2 + rowSum 7 (symSeq 7 3 7) ^ 2 = 28 := by
  decide

/-- Theorem 17 (Exact Universal n = 35 Four-Squares Partition Classification):
    An ordered quadruple of odd natural numbers 1 <= x1 <= x2 <= x3 <= x4 satisfies
    x1^2 + x2^2 + x3^2 + x4^2 = 140 iff it is one of (1,3,3,11), (1,3,7,9), or (3,5,5,9). -/
theorem n35_four_squares_partitions (x1 x2 x3 x4 : Nat)
    (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (h34 : x3 ≤ x4)
    (ho1 : x1 % 2 = 1) (ho2 : x2 % 2 = 1) (ho3 : x3 % 2 = 1) (ho4 : x4 % 2 = 1) :
    x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = 140 ↔
    (x1 = 1 ∧ x2 = 3 ∧ x3 = 3 ∧ x4 = 11) ∨
    (x1 = 1 ∧ x2 = 3 ∧ x3 = 7 ∧ x4 = 9) ∨
    (x1 = 3 ∧ x2 = 5 ∧ x3 = 5 ∧ x4 = 9) := by
  constructor
  · intro hsum
    have hx4_le : x4 ≤ 11 := by
      by_cases h : x4 ≤ 11
      · exact h
      · have h12' : 12 ≤ x4 := by omega
        have hsq : 144 ≤ x4 * x4 := Nat.mul_le_mul h12' h12'
        omega
    have hx3_le : x3 ≤ 11 := by omega
    have hx2_le : x2 ≤ 11 := by omega
    have hx1_le : x1 ≤ 11 := by omega
    have hcases : ∀ x, x ≤ 11 → x % 2 = 1 → x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 ∨ x = 11 := by
      intro x hx hodd; omega
    rcases hcases x1 hx1_le ho1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases x2 hx2_le ho2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases x3 hx3_le ho3 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases x4 hx4_le ho4 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> decide

/-- Theorem 18 (Negative Control 1): No 3 mutually orthogonal ±1 vectors of length 6 exist. -/
theorem neg_ctrl_no_hadamard_6 :
    ¬ ∃ (r0 r1 r2 : Nat → Int),
      (∀ i, i < 6 → IsPM1 (r0 i)) ∧
      (∀ i, i < 6 → IsPM1 (r1 i)) ∧
      (∀ i, i < 6 → IsPM1 (r2 i)) ∧
      sumInt 6 (fun i => r0 i * r1 i) = 0 ∧
      sumInt 6 (fun i => r0 i * r2 i) = 0 ∧
      sumInt 6 (fun i => r1 i * r2 i) = 0 := by
  rintro ⟨r0, r1, r2, h0, h1, h2, h01, h02, h12⟩
  have hdiv : (4 : Int) ∣ (6 : Int) := hadamard_order_div4 6 r0 r1 r2 h0 h1 h2 h01 h02 h12
  omega

/-- Theorem 19 (Negative Control 2): No 3 mutually orthogonal ±1 vectors of length 10 exist. -/
theorem neg_ctrl_no_hadamard_10 :
    ¬ ∃ (r0 r1 r2 : Nat → Int),
      (∀ i, i < 10 → IsPM1 (r0 i)) ∧
      (∀ i, i < 10 → IsPM1 (r1 i)) ∧
      (∀ i, i < 10 → IsPM1 (r2 i)) ∧
      sumInt 10 (fun i => r0 i * r1 i) = 0 ∧
      sumInt 10 (fun i => r0 i * r2 i) = 0 ∧
      sumInt 10 (fun i => r1 i * r2 i) = 0 := by
  rintro ⟨r0, r1, r2, h0, h1, h2, h01, h02, h12⟩
  have hdiv : (4 : Int) ∣ (10 : Int) := hadamard_order_div4 10 r0 r1 r2 h0 h1 h2 h01 h02 h12
  omega

/-- Theorem 20 (Negative Control 3): Flipping bit 0 of A in the n = 7 Williamson witness
    (3 -> 2) destroys the PAF cancellation law. -/
theorem neg_ctrl_corrupted_n7_fails :
    isWilliamsonWitness 7 3 2 5 6 7 = false := by
  decide

/-- Broken Williamson matrix with one sign error in block (1,0): +b instead of -b. -/
def brokenWillMat (a b c d : Int) (i j : Fin 4) : Int :=
  if i.val = 1 ∧ j.val = 0 then b else willMat a b c d i j

def brokenWillGram (a b c d : Int) (i j : Fin 4) : Int :=
  brokenWillMat a b c d i ⟨0, by decide⟩ * brokenWillMat a b c d j ⟨0, by decide⟩ +
  brokenWillMat a b c d i ⟨1, by decide⟩ * brokenWillMat a b c d j ⟨1, by decide⟩ +
  brokenWillMat a b c d i ⟨2, by decide⟩ * brokenWillMat a b c d j ⟨2, by decide⟩ +
  brokenWillMat a b c d i ⟨3, by decide⟩ * brokenWillMat a b c d j ⟨3, by decide⟩

/-- Theorem 21 (Negative Control 4): Flipping one block sign in the 4x4 Williamson array
    breaks off-diagonal orthogonality whenever a*b != 0. -/
theorem neg_ctrl_wrong_sign_block_fails (a b c d : Int) (hab : a * b ≠ 0) :
    brokenWillGram a b c d ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0 := by
  simp [brokenWillGram, brokenWillMat, willMat, Int.mul_neg]
  have hba : b * a = a * b := Int.mul_comm b a
  have hcd : c * d = d * c := Int.mul_comm c d
  omega

/-- Theorem 25 (Negative Control 5): At n = 15 = 5*3, the valid Williamson quadruple
    (15, 17, 44, 77) satisfies the d = 5 compressed PAF sum law at all lags (p0 = 60, p1 = p2 = 0),
    whereas flipping bit 0 of A (15 -> 14) breaks the d = 5 compressed PAF law. -/
theorem neg_ctrl_dcomp_rejects_broken :
    (paf 5 (compSeq 5 3 (symSeq 15 7 15)) 0 + paf 5 (compSeq 5 3 (symSeq 15 7 17)) 0 +
     paf 5 (compSeq 5 3 (symSeq 15 7 44)) 0 + paf 5 (compSeq 5 3 (symSeq 15 7 77)) 0 = 60 ∧
     paf 5 (compSeq 5 3 (symSeq 15 7 15)) 1 + paf 5 (compSeq 5 3 (symSeq 15 7 17)) 1 +
     paf 5 (compSeq 5 3 (symSeq 15 7 44)) 1 + paf 5 (compSeq 5 3 (symSeq 15 7 77)) 1 = 0 ∧
     paf 5 (compSeq 5 3 (symSeq 15 7 15)) 2 + paf 5 (compSeq 5 3 (symSeq 15 7 17)) 2 +
     paf 5 (compSeq 5 3 (symSeq 15 7 44)) 2 + paf 5 (compSeq 5 3 (symSeq 15 7 77)) 2 = 0) ∧
    ¬ (paf 5 (compSeq 5 3 (symSeq 15 7 14)) 0 + paf 5 (compSeq 5 3 (symSeq 15 7 17)) 0 +
       paf 5 (compSeq 5 3 (symSeq 15 7 44)) 0 + paf 5 (compSeq 5 3 (symSeq 15 7 77)) 0 = 60 ∧
       paf 5 (compSeq 5 3 (symSeq 15 7 14)) 1 + paf 5 (compSeq 5 3 (symSeq 15 7 17)) 1 +
       paf 5 (compSeq 5 3 (symSeq 15 7 44)) 1 + paf 5 (compSeq 5 3 (symSeq 15 7 77)) 1 = 0 ∧
       paf 5 (compSeq 5 3 (symSeq 15 7 14)) 2 + paf 5 (compSeq 5 3 (symSeq 15 7 17)) 2 +
       paf 5 (compSeq 5 3 (symSeq 15 7 44)) 2 + paf 5 (compSeq 5 3 (symSeq 15 7 77)) 2 = 0) := by
  decide

end HadamardWilliamsonLaw

#print axioms HadamardWilliamsonLaw.pm1_sq
#print axioms HadamardWilliamsonLaw.pm1_prod_pm1
#print axioms HadamardWilliamsonLaw.hadamard_triple_div4
#print axioms HadamardWilliamsonLaw.hadamard_order_div4
#print axioms HadamardWilliamsonLaw.williamson_block_diag
#print axioms HadamardWilliamsonLaw.williamson_block_orthogonality
#print axioms HadamardWilliamsonLaw.williamson_full_block_identity
#print axioms HadamardWilliamsonLaw.paf_lag0_eq_n
#print axioms HadamardWilliamsonLaw.paf_sum_eq_rowsum_sq
#print axioms HadamardWilliamsonLaw.williamson_rowsum_four_squares
#print axioms HadamardWilliamsonLaw.pm1_bit_paf_mod4
#print axioms HadamardWilliamsonLaw.sym_rowsum_mod4
#print axioms HadamardWilliamsonLaw.unique_sign_mod4
#print axioms HadamardWilliamsonLaw.williamson_n3_witness
#print axioms HadamardWilliamsonLaw.williamson_n5_witness
#print axioms HadamardWilliamsonLaw.williamson_n7_witness
#print axioms HadamardWilliamsonLaw.n35_four_squares_partitions
#print axioms HadamardWilliamsonLaw.neg_ctrl_no_hadamard_6
#print axioms HadamardWilliamsonLaw.neg_ctrl_no_hadamard_10
#print axioms HadamardWilliamsonLaw.neg_ctrl_corrupted_n7_fails
#print axioms HadamardWilliamsonLaw.neg_ctrl_wrong_sign_block_fails
#print axioms HadamardWilliamsonLaw.paf_sym_lag
#print axioms HadamardWilliamsonLaw.comp_paf_identity
#print axioms HadamardWilliamsonLaw.williamson_comp_paf_law
#print axioms HadamardWilliamsonLaw.neg_ctrl_dcomp_rejects_broken
