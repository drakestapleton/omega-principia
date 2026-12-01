-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- proofs/HadamardWilliamsonLaw.lean
-- Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide) formal proofs for:
--   1. Universal Hadamard Order Divisibility Theorem (4 | m for any 3 mutually orthogonal ±1 vectors)
--   2. Universal Williamson 4x4 Quaternion-Block Orthogonality Theorem (W W^T = (a^2+b^2+c^2+d^2) I_4)
--   3. Universal PAF lag-0, PAF sum = rowsum^2, Row-Sum 4-Squares, and PAF(s) = n (mod 4) Congruence
--   4. Universal Symmetric Row-Sum mod 4 & Unique Sign Normalization Theorems
--   5. Concrete Verified Williamson Witnesses (n = 3, 5, 7) & Exact n = 35 Four-Squares Partition Census
--   6. Four Structural Broken-Model Refutations (neg_ctrl_*)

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

/-- Theorem 12 (Universal Symmetric Row-Sum mod 4):
    For any odd n = 2*m + 1 and k in {0..m}, r = n - 4*k satisfies 4 | (r - n). -/
theorem sym_rowsum_mod4 (m k : Nat) :
    (4 : Int) ∣ (((2 * m + 1 : Nat) : Int) - 4 * (k : Int) - ((2 * m + 1 : Nat) : Int)) := by
  exact ⟨-(k : Int), by omega⟩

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
