/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  proofs/IntegerWelchSuperpositionLaw.lean
  Formal Lean 4.36.0 Proof for M3 Breakthrough B:
  Integer Welch Superposition Walls, Conditional Polysemantic Triggers,
  Composite-CRT Fourier Collisions vs. Prime-p Survival, & Bareiss PSD Refutation.
  Zero imports (pure core Lean 4), 0 sorry, 0 native_decide,
  axioms strictly ⊆ [propext, Classical.choice, Quot.sound],
  with all 5 required structural broken-model negative controls (neg_ctrl_*).
-/

namespace IntegerWelchSuperpositionLaw

/-! ### 1. Universal Integer Trace-Square Welch Bound -/

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih]
    omega

theorem sumNat_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat]
    rw [ih, Int.mul_add]

theorem sumNat_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat]
    rw [ih, Int.add_mul]

theorem sumNat_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
      sumNat m (fun j => sumNat n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumNat]
    induction m with
    | zero => rfl
    | succ k ihk =>
      simp only [sumNat, Int.add_zero]
      exact ihk
  | succ k ih =>
    simp only [sumNat]
    rw [ih, ← sumNat_add]

theorem sumNat_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat]
    have h1 : 0 ≤ sumNat k f := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    omega

theorem sumNat_le (n : Nat) (f g : Nat → Int) (hle : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat]
    have h1 : sumNat k f ≤ sumNat k g := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have h2 : f k ≤ g k := hle k (Nat.lt_succ_self k)
    omega

theorem sumNat_congr (n : Nat) (f g : Nat → Int) (heq : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => heq i (Nat.lt_succ_of_lt hi)), heq k (Nat.lt_succ_self k)]

theorem sumNat_eq_const (n : Nat) (c : Int) :
    sumNat n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih]
    have hof : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hof, Int.add_mul, Int.one_mul]

def gram (d : Nat) (W : Nat → Nat → Int) (i j : Nat) : Int :=
  sumNat d (fun a => W a i * W a j)

def cov (m : Nat) (W : Nat → Nat → Int) (a b : Nat) : Int :=
  sumNat m (fun i => W a i * W b i)

def trG (d m : Nat) (W : Nat → Nat → Int) : Int :=
  sumNat m (fun i => gram d W i i)

def trG2 (d m : Nat) (W : Nat → Nat → Int) : Int :=
  sumNat m (fun i => sumNat m (fun j => gram d W i j * gram d W i j))

def offDiagSqSum (d m : Nat) (W : Nat → Nat → Int) : Int :=
  sumNat m (fun i => sumNat m (fun j => if i = j then 0 else gram d W i j * gram d W i j))

theorem trG_eq_trCov (d m : Nat) (W : Nat → Nat → Int) :
    trG d m W = sumNat d (fun a => cov m W a a) := by
  unfold trG gram cov
  exact sumNat_swap m d (fun i a => W a i * W a i)

theorem trG2_eq_trCov2 (d m : Nat) (W : Nat → Nat → Int) :
    trG2 d m W = sumNat d (fun a => sumNat d (fun b => cov m W a b * cov m W a b)) := by
  unfold trG2 gram cov
  have step1 (i j : Nat) :
      sumNat d (fun a => W a i * W a j) * sumNat d (fun b => W b i * W b j) =
        sumNat d (fun a => sumNat d (fun b => (W a i * W b i) * (W a j * W b j))) := by
    rw [← sumNat_mul_right d (fun a => W a i * W a j) (sumNat d fun b => W b i * W b j)]
    refine sumNat_congr d _ _ (fun a _ => ?_)
    rw [← sumNat_mul_left (W a i * W a j) d (fun b => W b i * W b j)]
    refine sumNat_congr d _ _ (fun b _ => ?_)
    calc (W a i * W a j) * (W b i * W b j)
        = W a i * (W a j * (W b i * W b j)) := Int.mul_assoc _ _ _
      _ = W a i * ((W a j * W b i) * W b j) := by rw [← Int.mul_assoc (W a j) (W b i) (W b j)]
      _ = W a i * ((W b i * W a j) * W b j) := by rw [Int.mul_comm (W a j) (W b i)]
      _ = W a i * (W b i * (W a j * W b j)) := by rw [Int.mul_assoc (W b i) (W a j) (W b j)]
      _ = (W a i * W b i) * (W a j * W b j) := by rw [← Int.mul_assoc]
  have lhs_rw :
      sumNat m (fun i => sumNat m (fun j => sumNat d (fun a => W a i * W a j) * sumNat d (fun b => W b i * W b j))) =
        sumNat m (fun i => sumNat m (fun j => sumNat d (fun a => sumNat d (fun b => (W a i * W b i) * (W a j * W b j))))) := by
    refine sumNat_congr m _ _ (fun i _ => sumNat_congr m _ _ (fun j _ => step1 i j))
  rw [lhs_rw]
  have rw_ja :
      sumNat m (fun i => sumNat m (fun j => sumNat d (fun a => sumNat d (fun b => (W a i * W b i) * (W a j * W b j))))) =
        sumNat m (fun i => sumNat d (fun a => sumNat m (fun j => sumNat d (fun b => (W a i * W b i) * (W a j * W b j))))) := by
    refine sumNat_congr m _ _ (fun i _ => sumNat_swap m d _)
  rw [rw_ja, sumNat_swap m d]
  refine sumNat_congr d _ _ (fun a _ => ?_)
  have rw_jb :
      sumNat m (fun i => sumNat m (fun j => sumNat d (fun b => (W a i * W b i) * (W a j * W b j)))) =
        sumNat m (fun i => sumNat d (fun b => sumNat m (fun j => (W a i * W b i) * (W a j * W b j)))) := by
    refine sumNat_congr m _ _ (fun i _ => sumNat_swap m d _)
  rw [rw_jb, sumNat_swap m d]
  refine sumNat_congr d _ _ (fun b _ => ?_)
  have factor_i :
      sumNat m (fun i => sumNat m (fun j => (W a i * W b i) * (W a j * W b j))) =
        sumNat m (fun i => (W a i * W b i) * sumNat m (fun j => W a j * W b j)) := by
    refine sumNat_congr m _ _ (fun i _ => sumNat_mul_left _ m _)
  rw [factor_i, sumNat_mul_right]

theorem cauchy_schwarz_sumNat (n : Nat) (f : Nat → Int) :
    sumNat n f * sumNat n f ≤ Int.ofNat n * sumNat n (fun a => f a * f a) := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sumNat_sq_diff (k : Nat) (f : Nat → Int) (y : Int) :
      sumNat k (fun a => (f a - y) * (f a - y)) =
        sumNat k (fun a => f a * f a) - (2 * y) * sumNat k f + Int.ofNat k * (y * y) := by
    induction k with
    | zero => simp [sumNat]
    | succ n ih =>
      simp only [sumNat, ih]
      have hof : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      have hdiff : (f n - y) * (f n - y) = f n * f n - (2 * y) * f n + y * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : f n * y = y * f n := Int.mul_comm (f n) y
        have ha : 2 * y * f n = 2 * (y * f n) := Int.mul_assoc 2 y (f n)
        omega
      have hmul1 : (2 * y) * (sumNat n f + f n) = (2 * y) * sumNat n f + (2 * y) * f n := Int.mul_add _ _ _
      have hmul2 : (Int.ofNat n + 1) * (y * y) = Int.ofNat n * (y * y) + y * y := by
        rw [Int.add_mul, Int.one_mul]
      rw [hof, hdiff, hmul1, hmul2]
      omega
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat]
    have hdiff_nn : 0 ≤ sumNat k (fun a => (f a - f k) * (f a - f k)) :=
      sumNat_nonneg k (fun a => (f a - f k) * (f a - f k)) (fun a _ => int_sq_nonneg _)
    have hdiff_eq := sumNat_sq_diff k f (f k)
    have hdiff_nn' : 0 ≤ sumNat k (fun a => f a * f a) - (2 * f k) * sumNat k f + Int.ofNat k * (f k * f k) := by
      rw [← hdiff_eq]; exact hdiff_nn
    have hof : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    have hlhs : (sumNat k f + f k) * (sumNat k f + f k) =
        sumNat k f * sumNat k f + (2 * f k) * sumNat k f + f k * f k := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sumNat k f) (f k), Int.mul_assoc 2 (f k) (sumNat k f)]
      omega
    have hrhs : (Int.ofNat k + 1) * (sumNat k (fun a => f a * f a) + f k * f k) =
        Int.ofNat k * sumNat k (fun a => f a * f a) + Int.ofNat k * (f k * f k) +
          sumNat k (fun a => f a * f a) + f k * f k := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hof, hlhs, hrhs]
    omega

theorem welch_trace_square_bound (d m : Nat) (W : Nat → Nat → Int) :
    trG d m W * trG d m W ≤ Int.ofNat d * trG2 d m W := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  rw [trG_eq_trCov, trG2_eq_trCov2]
  have hcs := cauchy_schwarz_sumNat d (fun a => cov m W a a)
  have hdiag_le :
      sumNat d (fun a => cov m W a a * cov m W a a) ≤
        sumNat d (fun a => sumNat d (fun b => cov m W a b * cov m W a b)) := by
    refine sumNat_le d _ _ (fun a ha => ?_)
    have hsplit (b : Nat) :
        (if a = b then cov m W a a * cov m W a a else 0) +
          (if a = b then 0 else cov m W a b * cov m W a b) =
        cov m W a b * cov m W a b := by
      by_cases hab : a = b <;> simp [hab]
    have hdiag_sum :
        cov m W a a * cov m W a a =
          sumNat d (fun b => if a = b then cov m W a a * cov m W a a else 0) := by
      clear hsplit hcs
      induction d with
      | zero => exact absurd ha (Nat.not_lt_zero a)
      | succ k ih =>
        simp only [sumNat]
        by_cases hak : a = k
        · subst hak
          have hz : sumNat a (fun b => if a = b then cov m W a a * cov m W a a else 0) = 0 := by
            have heq0 : ∀ i, i < a → (if a = i then cov m W a a * cov m W a a else 0) = 0 := by
              intro i hi
              have hne : a ≠ i := by omega
              simp [hne]
            rw [sumNat_congr a _ _ heq0, sumNat_eq_const]
            omega
          simp [hz]
        · have hak_lt : a < k := by omega
          have ih' := ih hak_lt
          simp [hak, ← ih']
    have hoff_nn : 0 ≤ sumNat d (fun b => if a = b then 0 else cov m W a b * cov m W a b) := by
      refine sumNat_nonneg d _ (fun b _ => ?_)
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, int_sq_nonneg]
    have hsum_eq :
        sumNat d (fun b => cov m W a b * cov m W a b) =
          sumNat d (fun b => if a = b then cov m W a a * cov m W a a else 0) +
          sumNat d (fun b => if a = b then 0 else cov m W a b * cov m W a b) := by
      rw [← sumNat_add]
      refine sumNat_congr d _ _ (fun b _ => (hsplit b).symm)
    rw [hsum_eq, ← hdiag_sum]
    omega
  have hmul :
      Int.ofNat d * sumNat d (fun a => cov m W a a * cov m W a a) ≤
        Int.ofNat d * sumNat d (fun a => sumNat d (fun b => cov m W a b * cov m W a b)) :=
    Int.mul_le_mul_of_nonneg_left hdiag_le (Int.natCast_nonneg d)
  exact Int.le_trans hcs hmul

theorem trG2_decomp (d m : Nat) (W : Nat → Nat → Int) :
    trG2 d m W = sumNat m (fun i => gram d W i i * gram d W i i) + offDiagSqSum d m W := by
  have sumNat_single_diag (m : Nat) (g : Nat → Int) (i : Nat) (hi : i < m) :
      sumNat m (fun j => if i = j then g i else 0) = g i := by
    induction m with
    | zero => exact absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      simp only [sumNat]
      by_cases hik : i = k
      · subst hik
        have hz : sumNat i (fun j => if i = j then g i else 0) = 0 := by
          have heq0 : ∀ j, j < i → (if i = j then g i else 0) = 0 := by
            intro j hj
            have hne : i ≠ j := by omega
            simp [hne]
          rw [sumNat_congr i _ _ heq0, sumNat_eq_const]
          omega
        simp [hz]
      · have hi_k : i < k := by omega
        simp [hik, ih hi_k]
  unfold trG2 offDiagSqSum
  rw [← sumNat_add]
  refine sumNat_congr m _ _ (fun i hi => ?_)
  have h1 :
      sumNat m (fun j => gram d W i j * gram d W i j) =
        sumNat m (fun j => (if i = j then gram d W i i * gram d W i i else 0) +
          (if i = j then 0 else gram d W i j * gram d W i j)) := by
    refine sumNat_congr m _ _ (fun j _ => ?_)
    by_cases hij : i = j <;> simp [hij]
  rw [h1, sumNat_add, sumNat_single_diag m (fun x => gram d W x x * gram d W x x) i hi]

theorem welch_off_diag_sum_bound (d m : Nat) (L : Int) (W : Nat → Nat → Int)
    (hdiag : ∀ i, i < m → gram d W i i = L) :
    Int.ofNat m * (Int.ofNat m - Int.ofNat d) * (L * L) ≤ Int.ofNat d * offDiagSqSum d m W := by
  have htr : trG d m W = Int.ofNat m * L := by
    unfold trG
    rw [sumNat_congr m _ (fun _ => L) hdiag, sumNat_eq_const]
  have hdsq : sumNat m (fun i => gram d W i i * gram d W i i) = Int.ofNat m * (L * L) := by
    rw [sumNat_congr m _ (fun _ => L * L) (fun i hi => by rw [hdiag i hi]), sumNat_eq_const]
  have hts := welch_trace_square_bound d m W
  rw [htr, trG2_decomp, hdsq] at hts
  have h1 : (Int.ofNat m * L) * (Int.ofNat m * L) = (Int.ofNat m * Int.ofNat m) * (L * L) := by
    calc (Int.ofNat m * L) * (Int.ofNat m * L)
        = Int.ofNat m * (L * (Int.ofNat m * L)) := Int.mul_assoc _ _ _
      _ = Int.ofNat m * ((Int.ofNat m * L) * L) := by rw [← Int.mul_assoc L (Int.ofNat m) L, Int.mul_comm L (Int.ofNat m), Int.mul_assoc]
      _ = Int.ofNat m * (Int.ofNat m * (L * L)) := by rw [Int.mul_assoc]
      _ = (Int.ofNat m * Int.ofNat m) * (L * L) := by rw [← Int.mul_assoc]
  have h2 : Int.ofNat d * (Int.ofNat m * (L * L) + offDiagSqSum d m W) =
      (Int.ofNat m * Int.ofNat d) * (L * L) + Int.ofNat d * offDiagSqSum d m W := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (Int.ofNat d) (Int.ofNat m)]
  have h3 : Int.ofNat m * (Int.ofNat m - Int.ofNat d) * (L * L) =
      (Int.ofNat m * Int.ofNat m) * (L * L) - (Int.ofNat m * Int.ofNat d) * (L * L) := by
    rw [Int.mul_sub, Int.sub_mul]
  rw [h1, h2] at hts
  rw [h3]
  omega

theorem welch_mu_sq_bound (d m : Nat) (L mu : Int) (W : Nat → Nat → Int)
    (hm : 0 < m)
    (hdiag : ∀ i, i < m → gram d W i i = L)
    (hoff : ∀ i j, i < m → j < m → i ≠ j → gram d W i j * gram d W i j ≤ mu * mu) :
    (Int.ofNat m - Int.ofNat d) * (L * L) ≤ Int.ofNat d * Int.ofNat (m - 1) * (mu * mu) := by
  have sumNat_single_diag (m : Nat) (g : Nat → Int) (i : Nat) (hi : i < m) :
      sumNat m (fun j => if i = j then g i else 0) = g i := by
    induction m with
    | zero => exact absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      simp only [sumNat]
      by_cases hik : i = k
      · subst hik
        have hz : sumNat i (fun j => if i = j then g i else 0) = 0 := by
          have heq0 : ∀ j, j < i → (if i = j then g i else 0) = 0 := by
            intro j hj
            have hne : i ≠ j := by omega
            simp [hne]
          rw [sumNat_congr i _ _ heq0, sumNat_eq_const]
          omega
        simp [hz]
      · have hi_k : i < k := by omega
        simp [hik, ih hi_k]
  have hoff_ub : offDiagSqSum d m W ≤ Int.ofNat m * Int.ofNat (m - 1) * (mu * mu) := by
    unfold offDiagSqSum
    have hrow (i : Nat) (hi : i < m) :
        sumNat m (fun j => if i = j then 0 else gram d W i j * gram d W i j) ≤
          Int.ofNat (m - 1) * (mu * mu) := by
      have h1 :
          sumNat m (fun j => if i = j then 0 else gram d W i j * gram d W i j) ≤
            sumNat m (fun j => if i = j then 0 else mu * mu) := by
        refine sumNat_le m _ _ (fun j hj => ?_)
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, hoff i j hi hj hij]
      have h2 :
          sumNat m (fun j => if i = j then 0 else mu * mu) + mu * mu =
            sumNat m (fun _ => mu * mu) := by
        have hadd :
            sumNat m (fun j => if i = j then 0 else mu * mu) +
              sumNat m (fun j => if i = j then mu * mu else 0) =
            sumNat m (fun _ => mu * mu) := by
          rw [← sumNat_add]
          refine sumNat_congr m _ _ (fun j _ => ?_)
          by_cases hij : i = j <;> simp [hij]
        rw [sumNat_single_diag m (fun _ => mu * mu) i hi] at hadd
        exact hadd
      rw [sumNat_eq_const] at h2
      have hm1 : Int.ofNat m = Int.ofNat (m - 1) + 1 := by
        cases m with
        | zero => exact absurd hm (Nat.lt_irrefl 0)
        | succ k => rfl
      rw [hm1, Int.add_mul, Int.one_mul] at h2
      omega
    have htot := sumNat_le m _ (fun _ => Int.ofNat (m - 1) * (mu * mu)) hrow
    rw [sumNat_eq_const, ← Int.mul_assoc] at htot
    exact htot
  have hwelch := welch_off_diag_sum_bound d m L W hdiag
  have hmul_ub :
      Int.ofNat d * offDiagSqSum d m W ≤
        Int.ofNat d * (Int.ofNat m * Int.ofNat (m - 1) * (mu * mu)) :=
    Int.mul_le_mul_of_nonneg_left hoff_ub (Int.natCast_nonneg d)
  have hl : Int.ofNat m * ((Int.ofNat m - Int.ofNat d) * (L * L)) =
      Int.ofNat m * (Int.ofNat m - Int.ofNat d) * (L * L) := (Int.mul_assoc _ _ _).symm
  have hr : Int.ofNat m * (Int.ofNat d * Int.ofNat (m - 1) * (mu * mu)) =
      Int.ofNat d * (Int.ofNat m * Int.ofNat (m - 1) * (mu * mu)) := by
    calc Int.ofNat m * (Int.ofNat d * Int.ofNat (m - 1) * (mu * mu))
        = (Int.ofNat m * (Int.ofNat d * Int.ofNat (m - 1))) * (mu * mu) := (Int.mul_assoc _ _ _).symm
      _ = ((Int.ofNat m * Int.ofNat d) * Int.ofNat (m - 1)) * (mu * mu) := by
          rw [← Int.mul_assoc (Int.ofNat m) (Int.ofNat d) (Int.ofNat (m - 1))]
      _ = ((Int.ofNat d * Int.ofNat m) * Int.ofNat (m - 1)) * (mu * mu) := by
          rw [Int.mul_comm (Int.ofNat m) (Int.ofNat d)]
      _ = (Int.ofNat d * (Int.ofNat m * Int.ofNat (m - 1))) * (mu * mu) := by
          rw [Int.mul_assoc (Int.ofNat d) (Int.ofNat m) (Int.ofNat (m - 1))]
      _ = Int.ofNat d * ((Int.ofNat m * Int.ofNat (m - 1)) * (mu * mu)) := by
          rw [Int.mul_assoc]
  have hcomb :
      Int.ofNat m * ((Int.ofNat m - Int.ofNat d) * (L * L)) ≤
        Int.ofNat m * (Int.ofNat d * Int.ofNat (m - 1) * (mu * mu)) := by
    rw [hl, hr]
    exact Int.le_trans hwelch hmul_ub
  have hm_pos : (0 : Int) < Int.ofNat m := by
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ k =>
      have hk : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
      have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      omega
  exact Int.le_of_mul_le_mul_left hcomb hm_pos

/-! ### 2. Chromatic Pigeonhole, Shell Completeness, & Exact Welch Jump Proofs -/

theorem fin_pigeonhole :
    ∀ {k : Nat} (g : Fin (k + 1) → Fin k), ∃ i j : Fin (k + 1), i ≠ j ∧ g i = g j
  | 0, g => Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | k + 1, g => by
    let lastVal : Fin (k + 1) := g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    by_cases hex : ∃ i : Fin (k + 1), g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = lastVal
    · rcases hex with ⟨i, hi⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨k + 1, Nat.lt_succ_self (k + 1)⟩, ?_, hi⟩
      intro h
      have hval : i.val = k + 1 := congrArg Fin.val h
      omega
    · have hne : ∀ i : Fin (k + 1), g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ lastVal := by
        intro i heq
        exact hex ⟨i, heq⟩
      let g' : Fin (k + 1) → Fin k := fun i =>
        let y := g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hy : y.val = k then
          ⟨lastVal.val, by
            have hne_i := hne i
            by_cases hl : lastVal.val = k
            · exfalso
              apply hne_i
              exact Fin.ext (by omega)
            · have hlt := lastVal.isLt
              omega⟩
        else ⟨y.val, by have hlt := y.isLt; omega⟩
      rcases fin_pigeonhole g' with ⟨a, b, hab, hgab⟩
      refine ⟨⟨a.val, Nat.lt_succ_of_lt a.isLt⟩, ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩, ?_, ?_⟩
      · intro h
        have hv : a.val = b.val := congrArg (fun x : Fin (k + 2) => x.val) h
        exact hab (Fin.ext hv)
      · dsimp only [g'] at hgab
        have ha_ne := hne a
        have hb_ne := hne b
        by_cases hya : (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val = k <;>
          by_cases hyb : (g ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val = k
        · exact Fin.ext (by omega)
        · simp only [hya, ↓reduceDIte, hyb] at hgab
          have hval : lastVal.val = (g ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val :=
            congrArg (fun x : Fin k => x.val) hgab
          exact absurd (Fin.ext hval.symm) hb_ne
        · simp only [hya, ↓reduceDIte, hyb] at hgab
          have hval : (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val = lastVal.val :=
            congrArg (fun x : Fin k => x.val) hgab
          exact absurd (Fin.ext hval) ha_ne
        · simp only [hya, ↓reduceDIte, hyb] at hgab
          have hval : (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val =
              (g ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val :=
            congrArg (fun x : Fin k => x.val) hgab
          exact Fin.ext hval

theorem no_clique_of_coloring {n k : Nat}
    (adj : Fin n → Fin n → Bool) (col : Fin n → Fin k)
    (hcol : ∀ u v : Fin n, adj u v = true → col u ≠ col v) :
    ¬ ∃ f : Fin (k + 1) → Fin n,
      ∀ i j : Fin (k + 1), i ≠ j → f i ≠ f j ∧ adj (f i) (f j) = true := by
  rintro ⟨f, hf⟩
  rcases fin_pigeonhole (fun i => col (f i)) with ⟨i, j, hij, hceq⟩
  exact hcol (f i) (f j) (hf i j hij).2 hceq

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem allFin_true {n : Nat} {p : Fin n → Bool} (h : allFin n p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    intro i
    simp only [allFin, Bool.and_eq_true] at h
    by_cases hik : i.val = k
    · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      rw [this]; exact h.1
    · have hlt : i.val < k := by omega
      exact ih h.2 ⟨i.val, hlt⟩

def anyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem anyFin_true {n : Nat} {p : Fin n → Bool} (h : anyFin n p = true) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => simp [anyFin] at h
  | succ k ih =>
    simp only [anyFin, Bool.or_eq_true] at h
    cases h with
    | inl h1 => exact ⟨⟨k, Nat.lt_succ_self k⟩, h1⟩
    | inr h2 =>
      rcases ih h2 with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def norm3 (u : Vec3) : Int := dot3 u u
def absDot3 (u v : Vec3) : Int := if 0 ≤ dot3 u v then dot3 u v else -dot3 u v

structure Vec4 where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq

def dot4 (u v : Vec4) : Int := u.x * v.x + u.y * v.y + u.z * v.z + u.w * v.w
def norm4 (u : Vec4) : Int := dot4 u u
def absDot4 (u v : Vec4) : Int := if 0 ≤ dot4 u v then dot4 u v else -dot4 u v

private def coord5 (i : Fin 5) : Int := Int.ofNat i.val - 2

-- Exact Wolfram-verified integer norm shells
def sh31Arr : Array Vec3 := #[
  ⟨-1,0,0⟩, ⟨0,-1,0⟩, ⟨0,0,-1⟩, ⟨0,0,1⟩, ⟨0,1,0⟩, ⟨1,0,0⟩
]
def sh31 (i : Fin 6) : Vec3 := sh31Arr[i.val]'(i.isLt)

def sh32Arr : Array Vec3 := #[
  ⟨-1,-1,0⟩, ⟨-1,0,-1⟩, ⟨-1,0,1⟩, ⟨-1,1,0⟩, ⟨0,-1,-1⟩, ⟨0,-1,1⟩,
  ⟨0,1,-1⟩, ⟨0,1,1⟩, ⟨1,-1,0⟩, ⟨1,0,-1⟩, ⟨1,0,1⟩, ⟨1,1,0⟩
]
def sh32 (i : Fin 12) : Vec3 := sh32Arr[i.val]'(i.isLt)

def sh33Arr : Array Vec3 := #[
  ⟨-1,-1,-1⟩, ⟨-1,-1,1⟩, ⟨-1,1,-1⟩, ⟨-1,1,1⟩,
  ⟨1,-1,-1⟩, ⟨1,-1,1⟩, ⟨1,1,-1⟩, ⟨1,1,1⟩
]
def sh33 (i : Fin 8) : Vec3 := sh33Arr[i.val]'(i.isLt)

def sh34Arr : Array Vec3 := #[
  ⟨-2,0,0⟩, ⟨0,-2,0⟩, ⟨0,0,-2⟩, ⟨0,0,2⟩, ⟨0,2,0⟩, ⟨2,0,0⟩
]
def sh34 (i : Fin 6) : Vec3 := sh34Arr[i.val]'(i.isLt)

def sh35Arr : Array Vec3 := #[
  ⟨-2,-1,0⟩, ⟨-2,0,-1⟩, ⟨-2,0,1⟩, ⟨-2,1,0⟩, ⟨-1,-2,0⟩, ⟨-1,0,-2⟩,
  ⟨-1,0,2⟩, ⟨-1,2,0⟩, ⟨0,-2,-1⟩, ⟨0,-2,1⟩, ⟨0,-1,-2⟩, ⟨0,-1,2⟩,
  ⟨0,1,-2⟩, ⟨0,1,2⟩, ⟨0,2,-1⟩, ⟨0,2,1⟩, ⟨1,-2,0⟩, ⟨1,0,-2⟩,
  ⟨1,0,2⟩, ⟨1,2,0⟩, ⟨2,-1,0⟩, ⟨2,0,-1⟩, ⟨2,0,1⟩, ⟨2,1,0⟩
]
def sh35 (i : Fin 24) : Vec3 := sh35Arr[i.val]'(i.isLt)

def sh36Arr : Array Vec3 := #[
  ⟨-2,-1,-1⟩, ⟨-2,-1,1⟩, ⟨-2,1,-1⟩, ⟨-2,1,1⟩, ⟨-1,-2,-1⟩, ⟨-1,-2,1⟩,
  ⟨-1,-1,-2⟩, ⟨-1,-1,2⟩, ⟨-1,1,-2⟩, ⟨-1,1,2⟩, ⟨-1,2,-1⟩, ⟨-1,2,1⟩,
  ⟨1,-2,-1⟩, ⟨1,-2,1⟩, ⟨1,-1,-2⟩, ⟨1,-1,2⟩, ⟨1,1,-2⟩, ⟨1,1,2⟩,
  ⟨1,2,-1⟩, ⟨1,2,1⟩, ⟨2,-1,-1⟩, ⟨2,-1,1⟩, ⟨2,1,-1⟩, ⟨2,1,1⟩
]
def sh36 (i : Fin 24) : Vec3 := sh36Arr[i.val]'(i.isLt)

def sh47Arr : Array Vec4 := #[
  ⟨-2,-1,-1,-1⟩, ⟨-2,-1,-1,1⟩, ⟨-2,-1,1,-1⟩, ⟨-2,-1,1,1⟩, ⟨-2,1,-1,-1⟩, ⟨-2,1,-1,1⟩, ⟨-2,1,1,-1⟩, ⟨-2,1,1,1⟩,
  ⟨-1,-2,-1,-1⟩, ⟨-1,-2,-1,1⟩, ⟨-1,-2,1,-1⟩, ⟨-1,-2,1,1⟩, ⟨-1,-1,-2,-1⟩, ⟨-1,-1,-2,1⟩, ⟨-1,-1,-1,-2⟩, ⟨-1,-1,-1,2⟩,
  ⟨-1,-1,1,-2⟩, ⟨-1,-1,1,2⟩, ⟨-1,-1,2,-1⟩, ⟨-1,-1,2,1⟩, ⟨-1,1,-2,-1⟩, ⟨-1,1,-2,1⟩, ⟨-1,1,-1,-2⟩, ⟨-1,1,-1,2⟩,
  ⟨-1,1,1,-2⟩, ⟨-1,1,1,2⟩, ⟨-1,1,2,-1⟩, ⟨-1,1,2,1⟩, ⟨-1,2,-1,-1⟩, ⟨-1,2,-1,1⟩, ⟨-1,2,1,-1⟩, ⟨-1,2,1,1⟩,
  ⟨1,-2,-1,-1⟩, ⟨1,-2,-1,1⟩, ⟨1,-2,1,-1⟩, ⟨1,-2,1,1⟩, ⟨1,-1,-2,-1⟩, ⟨1,-1,-2,1⟩, ⟨1,-1,-1,-2⟩, ⟨1,-1,-1,2⟩,
  ⟨1,-1,1,-2⟩, ⟨1,-1,1,2⟩, ⟨1,-1,2,-1⟩, ⟨1,-1,2,1⟩, ⟨1,1,-2,-1⟩, ⟨1,1,-2,1⟩, ⟨1,1,-1,-2⟩, ⟨1,1,-1,2⟩,
  ⟨1,1,1,-2⟩, ⟨1,1,1,2⟩, ⟨1,1,2,-1⟩, ⟨1,1,2,1⟩, ⟨1,2,-1,-1⟩, ⟨1,2,-1,1⟩, ⟨1,2,1,-1⟩, ⟨1,2,1,1⟩,
  ⟨2,-1,-1,-1⟩, ⟨2,-1,-1,1⟩, ⟨2,-1,1,-1⟩, ⟨2,-1,1,1⟩, ⟨2,1,-1,-1⟩, ⟨2,1,-1,1⟩, ⟨2,1,1,-1⟩, ⟨2,1,1,1⟩
]
def sh47 (i : Fin 64) : Vec4 := sh47Arr[i.val]'(i.isLt)

private def checkShell3Complete {n : Nat} (L : Int) (sh : Fin n → Vec3) : Bool :=
  allFin 5 fun a =>
  allFin 5 fun b =>
  allFin 5 fun c =>
    let v : Vec3 := ⟨coord5 a, coord5 b, coord5 c⟩
    if norm3 v == L then anyFin n fun idx => sh idx == v else true

private def checkShell4Complete {n : Nat} (L : Int) (sh : Fin n → Vec4) : Bool :=
  allFin 5 fun a =>
  allFin 5 fun b =>
  allFin 5 fun c =>
  allFin 5 fun d =>
    let v : Vec4 := ⟨coord5 a, coord5 b, coord5 c, coord5 d⟩
    if norm4 v == L then anyFin n fun idx => sh idx == v else true

theorem shell3_5_complete (v : Vec3) (hv : norm3 v = 5) : ∃ i : Fin 24, sh35 i = v := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sq_le_seven_coord (x : Int) (hx : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
    have h1 : x ≤ 2 := by
      by_cases hgt : 3 ≤ x
      · have hp : 0 ≤ (x - 3) * x := Int.mul_nonneg (by omega) (by omega)
        have heq : (x - 3) * x + 3 * x = x * x := by rw [Int.sub_mul]; omega
        omega
      · omega
    have h2 : -2 ≤ x := by
      by_cases hlt : x ≤ -3
      · have hp : 0 ≤ (-x - 3) * (-x) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-x - 3) * (-x) + 3 * (-x) = x * x := by
          rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        omega
      · omega
    exact ⟨h2, h1⟩
  have exists_coord5 (x : Int) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ∃ i : Fin 5, coord5 i = x := by
    have hnn : 0 ≤ x + 2 := by omega
    have hlt : Int.toNat (x + 2) < 5 := by omega
    refine ⟨⟨Int.toNat (x + 2), hlt⟩, ?_⟩
    simp only [coord5]
    have hto : Int.ofNat (Int.toNat (x + 2)) = x + 2 := Int.toNat_of_nonneg hnn
    rw [hto]
    omega
  have shell3_complete_of_check {n : Nat} (L : Int) (hL : L ≤ 7) (sh : Fin n → Vec3)
      (hchk : checkShell3Complete L sh = true) (v : Vec3) (hv : norm3 v = L) :
      ∃ idx : Fin n, sh idx = v := by
    have hx_nn : 0 ≤ v.x * v.x := int_sq_nonneg v.x
    have hy_nn : 0 ≤ v.y * v.y := int_sq_nonneg v.y
    have hz_nn : 0 ≤ v.z * v.z := int_sq_nonneg v.z
    have hnorm : v.x * v.x + v.y * v.y + v.z * v.z = L := hv
    have bx := sq_le_seven_coord v.x (by omega)
    have by_ := sq_le_seven_coord v.y (by omega)
    have bz := sq_le_seven_coord v.z (by omega)
    rcases exists_coord5 v.x bx.1 bx.2 with ⟨a, ha⟩
    rcases exists_coord5 v.y by_.1 by_.2 with ⟨b, hb⟩
    rcases exists_coord5 v.z bz.1 bz.2 with ⟨c, hc⟩
    have h1 := allFin_true (allFin_true (allFin_true hchk a) b) c
    have hv_eq : (⟨coord5 a, coord5 b, coord5 c⟩ : Vec3) = v := by
      cases v; simp only [ha, hb, hc]
    rw [hv_eq] at h1
    have hnormb : (norm3 v == L) = true := beq_iff_eq.mpr hv
    simp only [hnormb, ↓reduceIte] at h1
    rcases anyFin_true h1 with ⟨idx, hidx⟩
    exact ⟨idx, beq_iff_eq.mp hidx⟩
  exact shell3_complete_of_check 5 (by omega) sh35 (by decide) v hv

theorem shell3_6_complete (v : Vec3) (hv : norm3 v = 6) : ∃ i : Fin 24, sh36 i = v := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sq_le_seven_coord (x : Int) (hx : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
    have h1 : x ≤ 2 := by
      by_cases hgt : 3 ≤ x
      · have hp : 0 ≤ (x - 3) * x := Int.mul_nonneg (by omega) (by omega)
        have heq : (x - 3) * x + 3 * x = x * x := by rw [Int.sub_mul]; omega
        omega
      · omega
    have h2 : -2 ≤ x := by
      by_cases hlt : x ≤ -3
      · have hp : 0 ≤ (-x - 3) * (-x) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-x - 3) * (-x) + 3 * (-x) = x * x := by
          rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        omega
      · omega
    exact ⟨h2, h1⟩
  have exists_coord5 (x : Int) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ∃ i : Fin 5, coord5 i = x := by
    have hnn : 0 ≤ x + 2 := by omega
    have hlt : Int.toNat (x + 2) < 5 := by omega
    refine ⟨⟨Int.toNat (x + 2), hlt⟩, ?_⟩
    simp only [coord5]
    have hto : Int.ofNat (Int.toNat (x + 2)) = x + 2 := Int.toNat_of_nonneg hnn
    rw [hto]
    omega
  have shell3_complete_of_check {n : Nat} (L : Int) (hL : L ≤ 7) (sh : Fin n → Vec3)
      (hchk : checkShell3Complete L sh = true) (v : Vec3) (hv : norm3 v = L) :
      ∃ idx : Fin n, sh idx = v := by
    have hx_nn : 0 ≤ v.x * v.x := int_sq_nonneg v.x
    have hy_nn : 0 ≤ v.y * v.y := int_sq_nonneg v.y
    have hz_nn : 0 ≤ v.z * v.z := int_sq_nonneg v.z
    have hnorm : v.x * v.x + v.y * v.y + v.z * v.z = L := hv
    have bx := sq_le_seven_coord v.x (by omega)
    have by_ := sq_le_seven_coord v.y (by omega)
    have bz := sq_le_seven_coord v.z (by omega)
    rcases exists_coord5 v.x bx.1 bx.2 with ⟨a, ha⟩
    rcases exists_coord5 v.y by_.1 by_.2 with ⟨b, hb⟩
    rcases exists_coord5 v.z bz.1 bz.2 with ⟨c, hc⟩
    have h1 := allFin_true (allFin_true (allFin_true hchk a) b) c
    have hv_eq : (⟨coord5 a, coord5 b, coord5 c⟩ : Vec3) = v := by
      cases v; simp only [ha, hb, hc]
    rw [hv_eq] at h1
    have hnormb : (norm3 v == L) = true := beq_iff_eq.mpr hv
    simp only [hnormb, ↓reduceIte] at h1
    rcases anyFin_true h1 with ⟨idx, hidx⟩
    exact ⟨idx, beq_iff_eq.mp hidx⟩
  exact shell3_complete_of_check 6 (by omega) sh36 (by decide) v hv

theorem shell4_7_complete (v : Vec4) (hv : norm4 v = 7) : ∃ i : Fin 64, sh47 i = v := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sq_le_seven_coord (x : Int) (hx : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
    have h1 : x ≤ 2 := by
      by_cases hgt : 3 ≤ x
      · have hp : 0 ≤ (x - 3) * x := Int.mul_nonneg (by omega) (by omega)
        have heq : (x - 3) * x + 3 * x = x * x := by rw [Int.sub_mul]; omega
        omega
      · omega
    have h2 : -2 ≤ x := by
      by_cases hlt : x ≤ -3
      · have hp : 0 ≤ (-x - 3) * (-x) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-x - 3) * (-x) + 3 * (-x) = x * x := by
          rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        omega
      · omega
    exact ⟨h2, h1⟩
  have exists_coord5 (x : Int) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ∃ i : Fin 5, coord5 i = x := by
    have hnn : 0 ≤ x + 2 := by omega
    have hlt : Int.toNat (x + 2) < 5 := by omega
    refine ⟨⟨Int.toNat (x + 2), hlt⟩, ?_⟩
    simp only [coord5]
    have hto : Int.ofNat (Int.toNat (x + 2)) = x + 2 := Int.toNat_of_nonneg hnn
    rw [hto]
    omega
  have hx_nn : 0 ≤ v.x * v.x := int_sq_nonneg v.x
  have hy_nn : 0 ≤ v.y * v.y := int_sq_nonneg v.y
  have hz_nn : 0 ≤ v.z * v.z := int_sq_nonneg v.z
  have hw_nn : 0 ≤ v.w * v.w := int_sq_nonneg v.w
  have hnorm : v.x * v.x + v.y * v.y + v.z * v.z + v.w * v.w = 7 := hv
  have bx := sq_le_seven_coord v.x (by omega)
  have by_ := sq_le_seven_coord v.y (by omega)
  have bz := sq_le_seven_coord v.z (by omega)
  have bw := sq_le_seven_coord v.w (by omega)
  rcases exists_coord5 v.x bx.1 bx.2 with ⟨a, ha⟩
  rcases exists_coord5 v.y by_.1 by_.2 with ⟨b, hb⟩
  rcases exists_coord5 v.z bz.1 bz.2 with ⟨c, hc⟩
  rcases exists_coord5 v.w bw.1 bw.2 with ⟨d, hd⟩
  have hchk : checkShell4Complete 7 sh47 = true := by decide
  have h1 := allFin_true (allFin_true (allFin_true (allFin_true hchk a) b) c) d
  have hv_eq : (⟨coord5 a, coord5 b, coord5 c, coord5 d⟩ : Vec4) = v := by
    cases v; simp only [ha, hb, hc, hd]
  rw [hv_eq] at h1
  have hnormb : (norm4 v == 7) = true := beq_iff_eq.mpr hv
  simp only [hnormb, ↓reduceIte] at h1
  rcases anyFin_true h1 with ⟨idx, hidx⟩
  exact ⟨idx, beq_iff_eq.mp hidx⟩

def HasIntPacking3 (m : Nat) (L thr : Int) : Prop :=
  ∃ W : Fin m → Vec3,
    (∀ i : Fin m, norm3 (W i) = L) ∧
    (∀ i j : Fin m, i ≠ j → W i ≠ W j ∧ absDot3 (W i) (W j) ≤ thr)

def HasIntPacking4 (m : Nat) (L thr : Int) : Prop :=
  ∃ W : Fin m → Vec4,
    (∀ i : Fin m, norm4 (W i) = L) ∧
    (∀ i j : Fin m, i ≠ j → W i ≠ W j ∧ absDot4 (W i) (W j) ≤ thr)

-- Explicit Wolfram-verified graph colorings
def col_3_5_2_Arr : Array Nat := #[2,2,2,2,1,0,0,1,1,1,0,0,0,0,1,1,1,0,0,1,2,2,2,2]
def col_3_5_2 (i : Fin 24) : Fin 3 := ⟨col_3_5_2_Arr[i.val]'(i.isLt), by
  have h : (allFin 24 fun j => decide (col_3_5_2_Arr[j.val]'(j.isLt) < 3)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

def col_3_5_3_Arr : Array Nat := #[2,5,2,5,1,0,4,3,3,1,0,4,4,0,1,3,3,4,0,1,5,2,5,2]
def col_3_5_3 (i : Fin 24) : Fin 6 := ⟨col_3_5_3_Arr[i.val]'(i.isLt), by
  have h : (allFin 24 fun j => decide (col_3_5_3_Arr[j.val]'(j.isLt) < 6)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

def col_3_6_4_Arr : Array Nat := #[3,0,2,1,3,0,3,0,2,1,2,1,1,2,1,2,0,3,0,3,1,2,0,3]
def col_3_6_4 (i : Fin 24) : Fin 4 := ⟨col_3_6_4_Arr[i.val]'(i.isLt), by
  have h : (allFin 24 fun j => decide (col_3_6_4_Arr[j.val]'(j.isLt) < 4)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

def col_4_7_5_Arr : Array Nat := #[
  7,6,3,4,1,5,0,2,7,6,3,4,7,6,7,6,3,4,3,4,1,5,1,5,0,2,0,2,1,5,0,2,
  2,0,5,1,2,0,2,0,5,1,5,1,4,3,4,3,6,7,6,7,4,3,6,7,2,0,5,1,4,3,6,7
]
def col_4_7_5 (i : Fin 64) : Fin 8 := ⟨col_4_7_5_Arr[i.val]'(i.isLt), by
  have h : (allFin 64 fun j => decide (col_4_7_5_Arr[j.val]'(j.isLt) < 8)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

-- Explicit witnesses for upper bounds
def W_3_4_5_Arr : Array Vec3 := #[⟨-2,-1,0⟩, ⟨-2,1,0⟩, ⟨-1,0,-2⟩, ⟨-1,0,2⟩]
def W_3_4_5 (i : Fin 4) : Vec3 := W_3_4_5_Arr[i.val]'(i.isLt)

def W7_Arr : Array Vec3 := #[
  ⟨-2,0,-1⟩, ⟨-2,1,0⟩, ⟨-2,-1,0⟩, ⟨-1,-2,0⟩, ⟨-2,0,1⟩, ⟨-1,0,-2⟩, ⟨-1,0,2⟩
]
def W7 (i : Fin 7) : Vec3 := W7_Arr[i.val]'(i.isLt)

def W_3_5_6_Arr : Array Vec3 := #[
  ⟨-2,-1,-1⟩, ⟨-2,-1,1⟩, ⟨-2,1,-1⟩, ⟨-2,1,1⟩, ⟨-1,-2,-1⟩
]
def W_3_5_6 (i : Fin 5) : Vec3 := W_3_5_6_Arr[i.val]'(i.isLt)

def W_4_9_7_Arr : Array Vec4 := #[
  ⟨-2,-1,-1,-1⟩, ⟨-2,-1,-1,1⟩, ⟨-2,-1,1,-1⟩, ⟨-2,-1,1,1⟩, ⟨-2,1,-1,-1⟩,
  ⟨-2,1,-1,1⟩, ⟨-2,1,1,-1⟩, ⟨-2,1,1,1⟩, ⟨-1,-2,-1,-1⟩
]
def W_4_9_7 (i : Fin 9) : Vec4 := W_4_9_7_Arr[i.val]'(i.isLt)

theorem jump_3_4_5 : ¬ HasIntPacking3 4 5 2 ∧ HasIntPacking3 4 5 3 := by
  have no_int_packing3_of_coloring {n k : Nat} (L thr : Int)
      (sh : Fin n → Vec3)
      (hcomp : ∀ v : Vec3, norm3 v = L → ∃ idx : Fin n, sh idx = v)
      (col : Fin n → Fin k)
      (hchk : (allFin n fun u => allFin n fun v =>
        if decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr) then col u != col v else true) = true) :
      ¬ HasIntPacking3 (k + 1) L thr := by
    rintro ⟨W, hnorm, hpack⟩
    have hcol : ∀ u v : Fin n, decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr) = true → col u ≠ col v := by
      intro u v huv
      have h1 := allFin_true (allFin_true hchk u) v
      simp only [huv, ↓reduceIte, bne_iff_ne] at h1
      exact h1
    apply no_clique_of_coloring (fun u v => decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr)) col hcol
    let f : Fin (k + 1) → Fin n := fun i => Classical.choose (hcomp (W i) (hnorm i))
    refine ⟨f, fun i j hij => ?_⟩
    have hfi : sh (f i) = W i := Classical.choose_spec (hcomp (W i) (hnorm i))
    have hfj : sh (f j) = W j := Classical.choose_spec (hcomp (W j) (hnorm j))
    have hp := hpack i j hij
    have hne : f i ≠ f j := by
      intro heq
      apply hp.1
      rw [← hfi, ← hfj, heq]
    have hdot : absDot3 (sh (f i)) (sh (f j)) ≤ thr := by
      rw [hfi, hfj]; exact hp.2
    exact ⟨hne, decide_eq_true ⟨hne, hdot⟩⟩
  have witness3_valid {m : Nat} (L thr : Int) (W : Fin m → Vec3)
      (hn : (allFin m fun i => norm3 (W i) == L) = true)
      (hp : (allFin m fun i => allFin m fun j =>
        if decide (i ≠ j) then decide (W i ≠ W j ∧ absDot3 (W i) (W j) ≤ thr) else true) = true) :
      HasIntPacking3 m L thr := by
    refine ⟨W, fun i => beq_iff_eq.mp (allFin_true hn i), fun i j hij => ?_⟩
    have h1 := allFin_true (allFin_true hp i) j
    have hd : decide (i ≠ j) = true := decide_eq_true hij
    simp only [hd, ↓reduceIte] at h1
    exact of_decide_eq_true h1
  exact ⟨no_int_packing3_of_coloring 5 2 sh35 shell3_5_complete col_3_5_2 (by decide),
   witness3_valid 5 3 W_3_4_5 (by decide) (by decide)⟩

theorem jump_3_7_5 : ¬ HasIntPacking3 7 5 3 ∧ HasIntPacking3 7 5 4 := by
  have no_int_packing3_of_coloring {n k : Nat} (L thr : Int)
      (sh : Fin n → Vec3)
      (hcomp : ∀ v : Vec3, norm3 v = L → ∃ idx : Fin n, sh idx = v)
      (col : Fin n → Fin k)
      (hchk : (allFin n fun u => allFin n fun v =>
        if decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr) then col u != col v else true) = true) :
      ¬ HasIntPacking3 (k + 1) L thr := by
    rintro ⟨W, hnorm, hpack⟩
    have hcol : ∀ u v : Fin n, decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr) = true → col u ≠ col v := by
      intro u v huv
      have h1 := allFin_true (allFin_true hchk u) v
      simp only [huv, ↓reduceIte, bne_iff_ne] at h1
      exact h1
    apply no_clique_of_coloring (fun u v => decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr)) col hcol
    let f : Fin (k + 1) → Fin n := fun i => Classical.choose (hcomp (W i) (hnorm i))
    refine ⟨f, fun i j hij => ?_⟩
    have hfi : sh (f i) = W i := Classical.choose_spec (hcomp (W i) (hnorm i))
    have hfj : sh (f j) = W j := Classical.choose_spec (hcomp (W j) (hnorm j))
    have hp := hpack i j hij
    have hne : f i ≠ f j := by
      intro heq
      apply hp.1
      rw [← hfi, ← hfj, heq]
    have hdot : absDot3 (sh (f i)) (sh (f j)) ≤ thr := by
      rw [hfi, hfj]; exact hp.2
    exact ⟨hne, decide_eq_true ⟨hne, hdot⟩⟩
  have witness3_valid {m : Nat} (L thr : Int) (W : Fin m → Vec3)
      (hn : (allFin m fun i => norm3 (W i) == L) = true)
      (hp : (allFin m fun i => allFin m fun j =>
        if decide (i ≠ j) then decide (W i ≠ W j ∧ absDot3 (W i) (W j) ≤ thr) else true) = true) :
      HasIntPacking3 m L thr := by
    refine ⟨W, fun i => beq_iff_eq.mp (allFin_true hn i), fun i j hij => ?_⟩
    have h1 := allFin_true (allFin_true hp i) j
    have hd : decide (i ≠ j) = true := decide_eq_true hij
    simp only [hd, ↓reduceIte] at h1
    exact of_decide_eq_true h1
  exact ⟨no_int_packing3_of_coloring 5 3 sh35 shell3_5_complete col_3_5_3 (by decide),
   witness3_valid 5 4 W7 (by decide) (by decide)⟩

theorem jump_3_5_6 : ¬ HasIntPacking3 5 6 4 ∧ HasIntPacking3 5 6 5 := by
  have no_int_packing3_of_coloring {n k : Nat} (L thr : Int)
      (sh : Fin n → Vec3)
      (hcomp : ∀ v : Vec3, norm3 v = L → ∃ idx : Fin n, sh idx = v)
      (col : Fin n → Fin k)
      (hchk : (allFin n fun u => allFin n fun v =>
        if decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr) then col u != col v else true) = true) :
      ¬ HasIntPacking3 (k + 1) L thr := by
    rintro ⟨W, hnorm, hpack⟩
    have hcol : ∀ u v : Fin n, decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr) = true → col u ≠ col v := by
      intro u v huv
      have h1 := allFin_true (allFin_true hchk u) v
      simp only [huv, ↓reduceIte, bne_iff_ne] at h1
      exact h1
    apply no_clique_of_coloring (fun u v => decide (u ≠ v ∧ absDot3 (sh u) (sh v) ≤ thr)) col hcol
    let f : Fin (k + 1) → Fin n := fun i => Classical.choose (hcomp (W i) (hnorm i))
    refine ⟨f, fun i j hij => ?_⟩
    have hfi : sh (f i) = W i := Classical.choose_spec (hcomp (W i) (hnorm i))
    have hfj : sh (f j) = W j := Classical.choose_spec (hcomp (W j) (hnorm j))
    have hp := hpack i j hij
    have hne : f i ≠ f j := by
      intro heq
      apply hp.1
      rw [← hfi, ← hfj, heq]
    have hdot : absDot3 (sh (f i)) (sh (f j)) ≤ thr := by
      rw [hfi, hfj]; exact hp.2
    exact ⟨hne, decide_eq_true ⟨hne, hdot⟩⟩
  have witness3_valid {m : Nat} (L thr : Int) (W : Fin m → Vec3)
      (hn : (allFin m fun i => norm3 (W i) == L) = true)
      (hp : (allFin m fun i => allFin m fun j =>
        if decide (i ≠ j) then decide (W i ≠ W j ∧ absDot3 (W i) (W j) ≤ thr) else true) = true) :
      HasIntPacking3 m L thr := by
    refine ⟨W, fun i => beq_iff_eq.mp (allFin_true hn i), fun i j hij => ?_⟩
    have h1 := allFin_true (allFin_true hp i) j
    have hd : decide (i ≠ j) = true := decide_eq_true hij
    simp only [hd, ↓reduceIte] at h1
    exact of_decide_eq_true h1
  exact ⟨no_int_packing3_of_coloring 6 4 sh36 shell3_6_complete col_3_6_4 (by decide),
   witness3_valid 6 5 W_3_5_6 (by decide) (by decide)⟩

theorem jump_4_9_7 : ¬ HasIntPacking4 9 7 5 ∧ HasIntPacking4 9 7 6 := by
  have no_int_packing4_of_coloring {n k : Nat} (L thr : Int)
      (sh : Fin n → Vec4)
      (hcomp : ∀ v : Vec4, norm4 v = L → ∃ idx : Fin n, sh idx = v)
      (col : Fin n → Fin k)
      (hchk : (allFin n fun u => allFin n fun v =>
        if decide (u ≠ v ∧ absDot4 (sh u) (sh v) ≤ thr) then col u != col v else true) = true) :
      ¬ HasIntPacking4 (k + 1) L thr := by
    rintro ⟨W, hnorm, hpack⟩
    have hcol : ∀ u v : Fin n, decide (u ≠ v ∧ absDot4 (sh u) (sh v) ≤ thr) = true → col u ≠ col v := by
      intro u v huv
      have h1 := allFin_true (allFin_true hchk u) v
      simp only [huv, ↓reduceIte, bne_iff_ne] at h1
      exact h1
    apply no_clique_of_coloring (fun u v => decide (u ≠ v ∧ absDot4 (sh u) (sh v) ≤ thr)) col hcol
    let f : Fin (k + 1) → Fin n := fun i => Classical.choose (hcomp (W i) (hnorm i))
    refine ⟨f, fun i j hij => ?_⟩
    have hfi : sh (f i) = W i := Classical.choose_spec (hcomp (W i) (hnorm i))
    have hfj : sh (f j) = W j := Classical.choose_spec (hcomp (W j) (hnorm j))
    have hp := hpack i j hij
    have hne : f i ≠ f j := by
      intro heq
      apply hp.1
      rw [← hfi, ← hfj, heq]
    have hdot : absDot4 (sh (f i)) (sh (f j)) ≤ thr := by
      rw [hfi, hfj]; exact hp.2
    exact ⟨hne, decide_eq_true ⟨hne, hdot⟩⟩
  have witness4_valid {m : Nat} (L thr : Int) (W : Fin m → Vec4)
      (hn : (allFin m fun i => norm4 (W i) == L) = true)
      (hp : (allFin m fun i => allFin m fun j =>
        if decide (i ≠ j) then decide (W i ≠ W j ∧ absDot4 (W i) (W j) ≤ thr) else true) = true) :
      HasIntPacking4 m L thr := by
    refine ⟨W, fun i => beq_iff_eq.mp (allFin_true hn i), fun i j hij => ?_⟩
    have h1 := allFin_true (allFin_true hp i) j
    have hd : decide (i ≠ j) = true := decide_eq_true hij
    simp only [hd, ↓reduceIte] at h1
    exact of_decide_eq_true h1
  exact ⟨no_int_packing4_of_coloring 7 5 sh47 shell4_7_complete col_4_7_5 (by decide),
   witness4_valid 7 6 W_4_9_7 (by decide) (by decide)⟩

/-! ### 3. Non-Antipodal Z^3 (L <= 6) Cap m <= 4, Simplex W4, & Orthoplex -/

def HasNonAntipodalNonPos3 (m : Nat) (L : Int) : Prop :=
  ∃ W : Fin m → Vec3,
    (∀ i : Fin m, norm3 (W i) = L) ∧
    (∀ i j : Fin m, i ≠ j → W i ≠ W j ∧ -L < dot3 (W i) (W j) ∧ dot3 (W i) (W j) ≤ 0)

theorem shell3_1_complete (v : Vec3) (hv : norm3 v = 1) : ∃ i : Fin 6, sh31 i = v := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sq_le_seven_coord (x : Int) (hx : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
    have h1 : x ≤ 2 := by
      by_cases hgt : 3 ≤ x
      · have hp : 0 ≤ (x - 3) * x := Int.mul_nonneg (by omega) (by omega)
        have heq : (x - 3) * x + 3 * x = x * x := by rw [Int.sub_mul]; omega
        omega
      · omega
    have h2 : -2 ≤ x := by
      by_cases hlt : x ≤ -3
      · have hp : 0 ≤ (-x - 3) * (-x) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-x - 3) * (-x) + 3 * (-x) = x * x := by
          rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        omega
      · omega
    exact ⟨h2, h1⟩
  have exists_coord5 (x : Int) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ∃ i : Fin 5, coord5 i = x := by
    have hnn : 0 ≤ x + 2 := by omega
    have hlt : Int.toNat (x + 2) < 5 := by omega
    refine ⟨⟨Int.toNat (x + 2), hlt⟩, ?_⟩
    simp only [coord5]
    have hto : Int.ofNat (Int.toNat (x + 2)) = x + 2 := Int.toNat_of_nonneg hnn
    rw [hto]
    omega
  have shell3_complete_of_check {n : Nat} (L : Int) (hL : L ≤ 7) (sh : Fin n → Vec3)
      (hchk : checkShell3Complete L sh = true) (v : Vec3) (hv : norm3 v = L) :
      ∃ idx : Fin n, sh idx = v := by
    have hx_nn : 0 ≤ v.x * v.x := int_sq_nonneg v.x
    have hy_nn : 0 ≤ v.y * v.y := int_sq_nonneg v.y
    have hz_nn : 0 ≤ v.z * v.z := int_sq_nonneg v.z
    have hnorm : v.x * v.x + v.y * v.y + v.z * v.z = L := hv
    have bx := sq_le_seven_coord v.x (by omega)
    have by_ := sq_le_seven_coord v.y (by omega)
    have bz := sq_le_seven_coord v.z (by omega)
    rcases exists_coord5 v.x bx.1 bx.2 with ⟨a, ha⟩
    rcases exists_coord5 v.y by_.1 by_.2 with ⟨b, hb⟩
    rcases exists_coord5 v.z bz.1 bz.2 with ⟨c, hc⟩
    have h1 := allFin_true (allFin_true (allFin_true hchk a) b) c
    have hv_eq : (⟨coord5 a, coord5 b, coord5 c⟩ : Vec3) = v := by
      cases v; simp only [ha, hb, hc]
    rw [hv_eq] at h1
    have hnormb : (norm3 v == L) = true := beq_iff_eq.mpr hv
    simp only [hnormb, ↓reduceIte] at h1
    rcases anyFin_true h1 with ⟨idx, hidx⟩
    exact ⟨idx, beq_iff_eq.mp hidx⟩
  exact shell3_complete_of_check 1 (by omega) sh31 (by decide) v hv
theorem shell3_2_complete (v : Vec3) (hv : norm3 v = 2) : ∃ i : Fin 12, sh32 i = v := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sq_le_seven_coord (x : Int) (hx : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
    have h1 : x ≤ 2 := by
      by_cases hgt : 3 ≤ x
      · have hp : 0 ≤ (x - 3) * x := Int.mul_nonneg (by omega) (by omega)
        have heq : (x - 3) * x + 3 * x = x * x := by rw [Int.sub_mul]; omega
        omega
      · omega
    have h2 : -2 ≤ x := by
      by_cases hlt : x ≤ -3
      · have hp : 0 ≤ (-x - 3) * (-x) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-x - 3) * (-x) + 3 * (-x) = x * x := by
          rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        omega
      · omega
    exact ⟨h2, h1⟩
  have exists_coord5 (x : Int) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ∃ i : Fin 5, coord5 i = x := by
    have hnn : 0 ≤ x + 2 := by omega
    have hlt : Int.toNat (x + 2) < 5 := by omega
    refine ⟨⟨Int.toNat (x + 2), hlt⟩, ?_⟩
    simp only [coord5]
    have hto : Int.ofNat (Int.toNat (x + 2)) = x + 2 := Int.toNat_of_nonneg hnn
    rw [hto]
    omega
  have shell3_complete_of_check {n : Nat} (L : Int) (hL : L ≤ 7) (sh : Fin n → Vec3)
      (hchk : checkShell3Complete L sh = true) (v : Vec3) (hv : norm3 v = L) :
      ∃ idx : Fin n, sh idx = v := by
    have hx_nn : 0 ≤ v.x * v.x := int_sq_nonneg v.x
    have hy_nn : 0 ≤ v.y * v.y := int_sq_nonneg v.y
    have hz_nn : 0 ≤ v.z * v.z := int_sq_nonneg v.z
    have hnorm : v.x * v.x + v.y * v.y + v.z * v.z = L := hv
    have bx := sq_le_seven_coord v.x (by omega)
    have by_ := sq_le_seven_coord v.y (by omega)
    have bz := sq_le_seven_coord v.z (by omega)
    rcases exists_coord5 v.x bx.1 bx.2 with ⟨a, ha⟩
    rcases exists_coord5 v.y by_.1 by_.2 with ⟨b, hb⟩
    rcases exists_coord5 v.z bz.1 bz.2 with ⟨c, hc⟩
    have h1 := allFin_true (allFin_true (allFin_true hchk a) b) c
    have hv_eq : (⟨coord5 a, coord5 b, coord5 c⟩ : Vec3) = v := by
      cases v; simp only [ha, hb, hc]
    rw [hv_eq] at h1
    have hnormb : (norm3 v == L) = true := beq_iff_eq.mpr hv
    simp only [hnormb, ↓reduceIte] at h1
    rcases anyFin_true h1 with ⟨idx, hidx⟩
    exact ⟨idx, beq_iff_eq.mp hidx⟩
  exact shell3_complete_of_check 2 (by omega) sh32 (by decide) v hv
theorem shell3_3_complete (v : Vec3) (hv : norm3 v = 3) : ∃ i : Fin 8, sh33 i = v := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sq_le_seven_coord (x : Int) (hx : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
    have h1 : x ≤ 2 := by
      by_cases hgt : 3 ≤ x
      · have hp : 0 ≤ (x - 3) * x := Int.mul_nonneg (by omega) (by omega)
        have heq : (x - 3) * x + 3 * x = x * x := by rw [Int.sub_mul]; omega
        omega
      · omega
    have h2 : -2 ≤ x := by
      by_cases hlt : x ≤ -3
      · have hp : 0 ≤ (-x - 3) * (-x) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-x - 3) * (-x) + 3 * (-x) = x * x := by
          rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        omega
      · omega
    exact ⟨h2, h1⟩
  have exists_coord5 (x : Int) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ∃ i : Fin 5, coord5 i = x := by
    have hnn : 0 ≤ x + 2 := by omega
    have hlt : Int.toNat (x + 2) < 5 := by omega
    refine ⟨⟨Int.toNat (x + 2), hlt⟩, ?_⟩
    simp only [coord5]
    have hto : Int.ofNat (Int.toNat (x + 2)) = x + 2 := Int.toNat_of_nonneg hnn
    rw [hto]
    omega
  have shell3_complete_of_check {n : Nat} (L : Int) (hL : L ≤ 7) (sh : Fin n → Vec3)
      (hchk : checkShell3Complete L sh = true) (v : Vec3) (hv : norm3 v = L) :
      ∃ idx : Fin n, sh idx = v := by
    have hx_nn : 0 ≤ v.x * v.x := int_sq_nonneg v.x
    have hy_nn : 0 ≤ v.y * v.y := int_sq_nonneg v.y
    have hz_nn : 0 ≤ v.z * v.z := int_sq_nonneg v.z
    have hnorm : v.x * v.x + v.y * v.y + v.z * v.z = L := hv
    have bx := sq_le_seven_coord v.x (by omega)
    have by_ := sq_le_seven_coord v.y (by omega)
    have bz := sq_le_seven_coord v.z (by omega)
    rcases exists_coord5 v.x bx.1 bx.2 with ⟨a, ha⟩
    rcases exists_coord5 v.y by_.1 by_.2 with ⟨b, hb⟩
    rcases exists_coord5 v.z bz.1 bz.2 with ⟨c, hc⟩
    have h1 := allFin_true (allFin_true (allFin_true hchk a) b) c
    have hv_eq : (⟨coord5 a, coord5 b, coord5 c⟩ : Vec3) = v := by
      cases v; simp only [ha, hb, hc]
    rw [hv_eq] at h1
    have hnormb : (norm3 v == L) = true := beq_iff_eq.mpr hv
    simp only [hnormb, ↓reduceIte] at h1
    rcases anyFin_true h1 with ⟨idx, hidx⟩
    exact ⟨idx, beq_iff_eq.mp hidx⟩
  exact shell3_complete_of_check 3 (by omega) sh33 (by decide) v hv
theorem shell3_4_complete (v : Vec3) (hv : norm3 v = 4) : ∃ i : Fin 6, sh34 i = v := by
  have int_sq_nonneg (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have h2 : 0 ≤ -x := by omega
      have h3 := Int.mul_nonneg h2 h2
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
      exact h3
  have sq_le_seven_coord (x : Int) (hx : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
    have h1 : x ≤ 2 := by
      by_cases hgt : 3 ≤ x
      · have hp : 0 ≤ (x - 3) * x := Int.mul_nonneg (by omega) (by omega)
        have heq : (x - 3) * x + 3 * x = x * x := by rw [Int.sub_mul]; omega
        omega
      · omega
    have h2 : -2 ≤ x := by
      by_cases hlt : x ≤ -3
      · have hp : 0 ≤ (-x - 3) * (-x) := Int.mul_nonneg (by omega) (by omega)
        have heq : (-x - 3) * (-x) + 3 * (-x) = x * x := by
          rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; omega
        omega
      · omega
    exact ⟨h2, h1⟩
  have exists_coord5 (x : Int) (hx1 : -2 ≤ x) (hx2 : x ≤ 2) : ∃ i : Fin 5, coord5 i = x := by
    have hnn : 0 ≤ x + 2 := by omega
    have hlt : Int.toNat (x + 2) < 5 := by omega
    refine ⟨⟨Int.toNat (x + 2), hlt⟩, ?_⟩
    simp only [coord5]
    have hto : Int.ofNat (Int.toNat (x + 2)) = x + 2 := Int.toNat_of_nonneg hnn
    rw [hto]
    omega
  have shell3_complete_of_check {n : Nat} (L : Int) (hL : L ≤ 7) (sh : Fin n → Vec3)
      (hchk : checkShell3Complete L sh = true) (v : Vec3) (hv : norm3 v = L) :
      ∃ idx : Fin n, sh idx = v := by
    have hx_nn : 0 ≤ v.x * v.x := int_sq_nonneg v.x
    have hy_nn : 0 ≤ v.y * v.y := int_sq_nonneg v.y
    have hz_nn : 0 ≤ v.z * v.z := int_sq_nonneg v.z
    have hnorm : v.x * v.x + v.y * v.y + v.z * v.z = L := hv
    have bx := sq_le_seven_coord v.x (by omega)
    have by_ := sq_le_seven_coord v.y (by omega)
    have bz := sq_le_seven_coord v.z (by omega)
    rcases exists_coord5 v.x bx.1 bx.2 with ⟨a, ha⟩
    rcases exists_coord5 v.y by_.1 by_.2 with ⟨b, hb⟩
    rcases exists_coord5 v.z bz.1 bz.2 with ⟨c, hc⟩
    have h1 := allFin_true (allFin_true (allFin_true hchk a) b) c
    have hv_eq : (⟨coord5 a, coord5 b, coord5 c⟩ : Vec3) = v := by
      cases v; simp only [ha, hb, hc]
    rw [hv_eq] at h1
    have hnormb : (norm3 v == L) = true := beq_iff_eq.mpr hv
    simp only [hnormb, ↓reduceIte] at h1
    rcases anyFin_true h1 with ⟨idx, hidx⟩
    exact ⟨idx, beq_iff_eq.mp hidx⟩
  exact shell3_complete_of_check 4 (by omega) sh34 (by decide) v hv

def col31_Arr : Array Nat := #[2,1,0,0,1,2]
def col31 (i : Fin 6) : Fin 4 := ⟨col31_Arr[i.val]'(i.isLt), by
  have h : (allFin 6 fun j => decide (col31_Arr[j.val]'(j.isLt) < 4)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

def col32_Arr : Array Nat := #[0,2,0,2,1,0,2,3,1,1,3,3]
def col32 (i : Fin 12) : Fin 4 := ⟨col32_Arr[i.val]'(i.isLt), by
  have h : (allFin 12 fun j => decide (col32_Arr[j.val]'(j.isLt) < 4)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

def col33_Arr : Array Nat := #[1,3,1,0,0,2,3,2]
def col33 (i : Fin 8) : Fin 4 := ⟨col33_Arr[i.val]'(i.isLt), by
  have h : (allFin 8 fun j => decide (col33_Arr[j.val]'(j.isLt) < 4)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

def col34_Arr : Array Nat := #[2,1,0,0,1,2]
def col34 (i : Fin 6) : Fin 4 := ⟨col34_Arr[i.val]'(i.isLt), by
  have h : (allFin 6 fun j => decide (col34_Arr[j.val]'(j.isLt) < 4)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

def col35_nonpos_Arr : Array Nat := #[1,3,1,3,1,3,1,3,2,1,2,1,3,0,3,0,2,2,0,0,2,2,0,0]
def col35_nonpos (i : Fin 24) : Fin 4 := ⟨col35_nonpos_Arr[i.val]'(i.isLt), by
  have h : (allFin 24 fun j => decide (col35_nonpos_Arr[j.val]'(j.isLt) < 4)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

-- B_3 signed-permutation group action for L = 6 orbit reduction
structure B3Elem where
  perm : Fin 6
  sx : Bool
  sy : Bool
  sz : Bool

private def sgnApply (b : Bool) (x : Int) : Int := if b then -x else x

private def permApply (p : Fin 6) (v : Vec3) : Vec3 :=
  match p.val with
  | 0 => ⟨v.x, v.y, v.z⟩
  | 1 => ⟨v.x, v.z, v.y⟩
  | 2 => ⟨v.y, v.x, v.z⟩
  | 3 => ⟨v.y, v.z, v.x⟩
  | 4 => ⟨v.z, v.x, v.y⟩
  | _ => ⟨v.z, v.y, v.x⟩

def b3Act (g : B3Elem) (v : Vec3) : Vec3 :=
  permApply g.perm ⟨sgnApply g.sx v.x, sgnApply g.sy v.y, sgnApply g.sz v.z⟩

theorem b3Act_preserves_dot (g : B3Elem) (u v : Vec3) :
    dot3 (b3Act g u) (b3Act g v) = dot3 u v := by
  have sgnApply_mul (b : Bool) (x y : Int) : sgnApply b x * sgnApply b y = x * y := by
    cases b <;> simp [sgnApply, Int.neg_mul, Int.mul_neg]
  unfold b3Act dot3 permApply
  rcases g with ⟨⟨p, hp⟩, sx, sy, sz⟩
  have hpx : sgnApply sx u.x * sgnApply sx v.x = u.x * v.x := sgnApply_mul sx u.x v.x
  have hpy : sgnApply sy u.y * sgnApply sy v.y = u.y * v.y := sgnApply_mul sy u.y v.y
  have hpz : sgnApply sz u.z * sgnApply sz v.z = u.z * v.z := sgnApply_mul sz u.z v.z
  match p with
  | 0 => simp [hpx, hpy, hpz]
  | 1 => simp [hpx, hpy, hpz]; omega
  | 2 => simp [hpx, hpy, hpz]; omega
  | 3 => simp [hpx, hpy, hpz]; omega
  | 4 => simp [hpx, hpy, hpz]; omega
  | 5 => simp [hpx, hpy, hpz]; omega
  | n + 6 => omega

theorem b3Act_inj (g : B3Elem) (u v : Vec3) (h : b3Act g u = b3Act g v) : u = v := by
  have hsgn (b : Bool) (a c : Int) (he : sgnApply b a = sgnApply b c) : a = c := by
    cases b <;> simp [sgnApply] at he <;> omega
  unfold b3Act permApply at h
  rcases g with ⟨⟨p, hp⟩, sx, sy, sz⟩
  cases u with | mk ux uy uz =>
  cases v with | mk vx vy vz =>
  match p with
  | 0 =>
    simp only [Vec3.mk.injEq] at h
    have hx := hsgn sx ux vx h.1; have hy := hsgn sy uy vy h.2.1; have hz := hsgn sz uz vz h.2.2
    simp [hx, hy, hz]
  | 1 =>
    simp only [Vec3.mk.injEq] at h
    have hx := hsgn sx ux vx h.1; have hy := hsgn sy uy vy h.2.2; have hz := hsgn sz uz vz h.2.1
    simp [hx, hy, hz]
  | 2 =>
    simp only [Vec3.mk.injEq] at h
    have hx := hsgn sx ux vx h.2.1; have hy := hsgn sy uy vy h.1; have hz := hsgn sz uz vz h.2.2
    simp [hx, hy, hz]
  | 3 =>
    simp only [Vec3.mk.injEq] at h
    have hx := hsgn sx ux vx h.2.2; have hy := hsgn sy uy vy h.1; have hz := hsgn sz uz vz h.2.1
    simp [hx, hy, hz]
  | 4 =>
    simp only [Vec3.mk.injEq] at h
    have hx := hsgn sx ux vx h.2.1; have hy := hsgn sy uy vy h.2.2; have hz := hsgn sz uz vz h.1
    simp [hx, hy, hz]
  | 5 =>
    simp only [Vec3.mk.injEq] at h
    have hx := hsgn sx ux vx h.2.2; have hy := hsgn sy uy vy h.2.1; have hz := hsgn sz uz vz h.1
    simp [hx, hy, hz]
  | n + 6 => omega

private def b3OfNat (idx : Fin 48) : B3Elem :=
  let p := idx.val % 6
  let s := idx.val / 6
  ⟨⟨p, Nat.mod_lt _ (by omega)⟩, (s % 2 == 1), ((s / 2) % 2 == 1), ((s / 4) % 2 == 1)⟩

theorem shell3_6_orbit_transitive (v : Vec3) (hv : norm3 v = 6) :
    ∃ g : B3Elem, b3Act g v = ⟨1, 1, 2⟩ := by
  rcases shell3_6_complete v hv with ⟨idx, hidx⟩
  have hchk : (allFin 24 fun i => anyFin 48 fun j => b3Act (b3OfNat j) (sh36 i) == ⟨1, 1, 2⟩) = true := by
    decide
  rcases anyFin_true (allFin_true hchk idx) with ⟨j, hj⟩
  refine ⟨b3OfNat j, ?_⟩
  rw [← hidx]
  exact beq_iff_eq.mp hj

def nbr6Arr : Array Vec3 := #[
  ⟨-2,-1,-1⟩, ⟨-2,-1,1⟩, ⟨-2,1,-1⟩, ⟨-1,-2,-1⟩, ⟨-1,-2,1⟩, ⟨-1,1,-2⟩,
  ⟨-1,2,-1⟩, ⟨1,-2,-1⟩, ⟨1,-1,-2⟩, ⟨1,1,-2⟩, ⟨2,-1,-1⟩
]
def nbr6 (i : Fin 11) : Vec3 := nbr6Arr[i.val]'(i.isLt)

def col_nbr6_Arr : Array Nat := #[0,0,2,0,0,2,2,1,1,1,1]
def col_nbr6 (i : Fin 11) : Fin 3 := ⟨col_nbr6_Arr[i.val]'(i.isLt), by
  have h : (allFin 11 fun j => decide (col_nbr6_Arr[j.val]'(j.isLt) < 3)) = true := by decide
  exact of_decide_eq_true (allFin_true h i)⟩

theorem nbr6_complete (u : Vec3) (hu : norm3 u = 6)
    (h1 : -6 < dot3 ⟨1, 1, 2⟩ u) (h2 : dot3 ⟨1, 1, 2⟩ u ≤ 0) :
    ∃ idx : Fin 11, nbr6 idx = u := by
  rcases shell3_6_complete u hu with ⟨i, hi⟩
  have hchk : (allFin 24 fun k =>
      if decide (-6 < dot3 ⟨1, 1, 2⟩ (sh36 k) ∧ dot3 ⟨1, 1, 2⟩ (sh36 k) ≤ 0)
      then anyFin 11 fun j => nbr6 j == sh36 k else true) = true := by decide
  have hk := allFin_true hchk i
  have hd : decide (-6 < dot3 ⟨1, 1, 2⟩ (sh36 i) ∧ dot3 ⟨1, 1, 2⟩ (sh36 i) ≤ 0) = true := by
    rw [hi]; exact decide_eq_true ⟨h1, h2⟩
  simp only [hd, ↓reduceIte] at hk
  rcases anyFin_true hk with ⟨j, hj⟩
  exact ⟨j, by rw [← hi]; exact beq_iff_eq.mp hj⟩

theorem z3_non_antipodal_L6_cap : ¬ HasNonAntipodalNonPos3 5 6 := by
  rintro ⟨W, hnorm, hpack⟩
  rcases shell3_6_orbit_transitive (W 0) (hnorm 0) with ⟨g, hg⟩
  let W' : Fin 5 → Vec3 := fun i => b3Act g (W i)
  have hnorm' : ∀ i : Fin 5, norm3 (W' i) = 6 := fun i => by
    unfold norm3; rw [b3Act_preserves_dot]; exact hnorm i
  have hpack' : ∀ i j : Fin 5, i ≠ j → W' i ≠ W' j ∧ -6 < dot3 (W' i) (W' j) ∧ dot3 (W' i) (W' j) ≤ 0 := by
    intro i j hij
    have hp := hpack i j hij
    refine ⟨fun heq => hp.1 (b3Act_inj g _ _ heq), ?_, ?_⟩
    · rw [b3Act_preserves_dot]; exact hp.2.1
    · rw [b3Act_preserves_dot]; exact hp.2.2
  have hcol : ∀ u v : Fin 11, decide (u ≠ v ∧ -6 < dot3 (nbr6 u) (nbr6 v) ∧ dot3 (nbr6 u) (nbr6 v) ≤ 0) = true →
      col_nbr6 u ≠ col_nbr6 v := by
    intro u v huv
    have hchk : (allFin 11 fun a => allFin 11 fun b =>
      if decide (a ≠ b ∧ -6 < dot3 (nbr6 a) (nbr6 b) ∧ dot3 (nbr6 a) (nbr6 b) ≤ 0)
      then col_nbr6 a != col_nbr6 b else true) = true := by decide
    have h1 := allFin_true (allFin_true hchk u) v
    simp only [huv, ↓reduceIte, bne_iff_ne] at h1
    exact h1
  apply no_clique_of_coloring (fun u v => decide (u ≠ v ∧ -6 < dot3 (nbr6 u) (nbr6 v) ∧ dot3 (nbr6 u) (nbr6 v) ≤ 0)) col_nbr6 hcol
  have hex4 (k : Fin 4) : ∃ idx : Fin 11, nbr6 idx = W' ⟨k.val + 1, by omega⟩ := by
    have hk_ne : (0 : Fin 5) ≠ ⟨k.val + 1, by omega⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      change 0 = k.val + 1 at hval
      omega
    have h0 := hpack' 0 ⟨k.val + 1, by omega⟩ hk_ne
    have hdot1 : -6 < dot3 ⟨1, 1, 2⟩ (W' ⟨k.val + 1, by omega⟩) := by
      have hw0 : W' 0 = ⟨1, 1, 2⟩ := hg
      rw [← hw0]; exact h0.2.1
    have hdot2 : dot3 ⟨1, 1, 2⟩ (W' ⟨k.val + 1, by omega⟩) ≤ 0 := by
      have hw0 : W' 0 = ⟨1, 1, 2⟩ := hg
      rw [← hw0]; exact h0.2.2
    exact nbr6_complete (W' ⟨k.val + 1, by omega⟩) (hnorm' _) hdot1 hdot2
  let f : Fin 4 → Fin 11 := fun k => Classical.choose (hex4 k)
  refine ⟨f, fun i j hij => ?_⟩
  have hfi : nbr6 (f i) = W' ⟨i.val + 1, by omega⟩ := Classical.choose_spec (hex4 i)
  have hfj : nbr6 (f j) = W' ⟨j.val + 1, by omega⟩ := Classical.choose_spec (hex4 j)
  have hij5 : (⟨i.val + 1, by omega⟩ : Fin 5) ≠ ⟨j.val + 1, by omega⟩ := by
    intro heq
    have hval : i.val + 1 = j.val + 1 := congrArg Fin.val heq
    exact hij (Fin.ext (by omega))
  have hp := hpack' _ _ hij5
  have hne : f i ≠ f j := fun heq => hp.1 (by rw [← hfi, ← hfj, heq])
  have h1 : -6 < dot3 (nbr6 (f i)) (nbr6 (f j)) := by rw [hfi, hfj]; exact hp.2.1
  have h2 : dot3 (nbr6 (f i)) (nbr6 (f j)) ≤ 0 := by rw [hfi, hfj]; exact hp.2.2
  exact ⟨hne, decide_eq_true ⟨hne, h1, h2⟩⟩

theorem z3_non_antipodal_nonpos_cap_le_4 :
    ¬ HasNonAntipodalNonPos3 5 1 ∧
    ¬ HasNonAntipodalNonPos3 5 2 ∧
    ¬ HasNonAntipodalNonPos3 5 3 ∧
    ¬ HasNonAntipodalNonPos3 5 4 ∧
    ¬ HasNonAntipodalNonPos3 5 5 ∧
    ¬ HasNonAntipodalNonPos3 5 6 := by
  have no_nonpos3_of_coloring {n k : Nat} (L : Int)
      (sh : Fin n → Vec3)
      (hcomp : ∀ v : Vec3, norm3 v = L → ∃ idx : Fin n, sh idx = v)
      (col : Fin n → Fin k)
      (hchk : (allFin n fun u => allFin n fun v =>
        if decide (u ≠ v ∧ -L < dot3 (sh u) (sh v) ∧ dot3 (sh u) (sh v) ≤ 0) then col u != col v else true) = true) :
      ¬ HasNonAntipodalNonPos3 (k + 1) L := by
    rintro ⟨W, hnorm, hpack⟩
    have hcol : ∀ u v : Fin n, decide (u ≠ v ∧ -L < dot3 (sh u) (sh v) ∧ dot3 (sh u) (sh v) ≤ 0) = true → col u ≠ col v := by
      intro u v huv
      have h1 := allFin_true (allFin_true hchk u) v
      simp only [huv, ↓reduceIte, bne_iff_ne] at h1
      exact h1
    apply no_clique_of_coloring (fun u v => decide (u ≠ v ∧ -L < dot3 (sh u) (sh v) ∧ dot3 (sh u) (sh v) ≤ 0)) col hcol
    let f : Fin (k + 1) → Fin n := fun i => Classical.choose (hcomp (W i) (hnorm i))
    refine ⟨f, fun i j hij => ?_⟩
    have hfi : sh (f i) = W i := Classical.choose_spec (hcomp (W i) (hnorm i))
    have hfj : sh (f j) = W j := Classical.choose_spec (hcomp (W j) (hnorm j))
    have hp := hpack i j hij
    have hne : f i ≠ f j := by
      intro heq
      apply hp.1
      rw [← hfi, ← hfj, heq]
    have h1 : -L < dot3 (sh (f i)) (sh (f j)) := by rw [hfi, hfj]; exact hp.2.1
    have h2 : dot3 (sh (f i)) (sh (f j)) ≤ 0 := by rw [hfi, hfj]; exact hp.2.2
    exact ⟨hne, decide_eq_true ⟨hne, h1, h2⟩⟩
  exact ⟨no_nonpos3_of_coloring 1 sh31 shell3_1_complete col31 (by decide),
   no_nonpos3_of_coloring 2 sh32 shell3_2_complete col32 (by decide),
   no_nonpos3_of_coloring 3 sh33 shell3_3_complete col33 (by decide),
   no_nonpos3_of_coloring 4 sh34 shell3_4_complete col34 (by decide),
   no_nonpos3_of_coloring 5 sh35 shell3_5_complete col35_nonpos (by decide),
   z3_non_antipodal_L6_cap⟩

def W4_Arr : Array Vec3 := #[⟨1,1,1⟩, ⟨1,-1,-1⟩, ⟨-1,1,-1⟩, ⟨-1,-1,1⟩]
def W4 (i : Fin 4) : Vec3 := W4_Arr[i.val]'(i.isLt)

theorem simplex_w4_all_neg :
    (∀ i : Fin 4, norm3 (W4 i) = 3) ∧
    (∀ i j : Fin 4, i ≠ j → dot3 (W4 i) (W4 j) = -1) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h : (allFin 4 fun k => norm3 (W4 k) == 3) = true := by decide
    exact beq_iff_eq.mp (allFin_true h i)
  · have h : (allFin 4 fun a => allFin 4 fun b =>
        if decide (a ≠ b) then dot3 (W4 a) (W4 b) == -1 else true) = true := by decide
    have h1 := allFin_true (allFin_true h i) j
    have hd : decide (i ≠ j) = true := decide_eq_true hij
    simp only [hd, ↓reduceIte] at h1
    exact beq_iff_eq.mp h1

def E3_pm_Arr : Array Vec3 := #[
  ⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,1⟩, ⟨-1,0,0⟩, ⟨0,-1,0⟩, ⟨0,0,-1⟩
]
def E3_pm (i : Fin 6) : Vec3 := E3_pm_Arr[i.val]'(i.isLt)

theorem orthoplex_e3_nonpos :
    (∀ i : Fin 6, norm3 (E3_pm i) = 1) ∧
    (∀ i j : Fin 6, i ≠ j → dot3 (E3_pm i) (E3_pm j) ≤ 0) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h : (allFin 6 fun k => norm3 (E3_pm k) == 1) = true := by decide
    exact beq_iff_eq.mp (allFin_true h i)
  · have h : (allFin 6 fun a => allFin 6 fun b =>
        if decide (a ≠ b) then decide (dot3 (E3_pm a) (E3_pm b) ≤ 0) else true) = true := by decide
    have h1 := allFin_true (allFin_true h i) j
    have hd : decide (i ≠ j) = true := decide_eq_true hij
    simp only [hd, ↓reduceIte] at h1
    exact of_decide_eq_true h1

/-! ### 4. Conditional ReLU Trigger Impossibility & W7 vs. W_safe2 / W_safe4 -/

theorem relu_trigger_impossibility (L S_sum tau : Int) (h : L ≤ S_sum) :
    ¬ (0 < L - tau ∧ S_sum - tau ≤ 0) := by
  omega

def W_safe2_Arr : Array Vec3 := #[
  ⟨-2,-1,0⟩, ⟨-2,0,-1⟩, ⟨0,1,2⟩, ⟨1,-2,0⟩, ⟨1,0,-2⟩, ⟨1,2,0⟩, ⟨2,0,1⟩
]
def W_safe2 (i : Fin 7) : Vec3 := W_safe2_Arr[i.val]'(i.isLt)

def W_safe4_Arr : Array Vec3 := #[
  ⟨-2,-1,0⟩, ⟨-2,1,0⟩, ⟨0,-1,-2⟩, ⟨0,-1,2⟩, ⟨1,-2,0⟩, ⟨1,2,0⟩, ⟨2,0,-1⟩
]
def W_safe4 (i : Fin 7) : Vec3 := W_safe4_Arr[i.val]'(i.isLt)

theorem w7_trigger_s2 :
    (∀ i : Fin 7, norm3 (W7 i) = 5) ∧
    (∀ i j : Fin 7, i ≠ j → absDot3 (W7 i) (W7 j) ≤ 4) ∧
    dot3 (W7 2) (W7 0) + dot3 (W7 2) (W7 4) = 8 ∧
    (5 : Int) ≤ dot3 (W7 2) (W7 0) + dot3 (W7 2) (W7 4) := by
  refine ⟨fun i => beq_iff_eq.mp (allFin_true (by decide : (allFin 7 fun k => norm3 (W7 k) == 5) = true) i),
          fun i j hij => ?_, by decide, by decide⟩
  have h : (allFin 7 fun a => allFin 7 fun b =>
      if decide (a ≠ b) then decide (absDot3 (W7 a) (W7 b) ≤ 4) else true) = true := by decide
  have h1 := allFin_true (allFin_true h i) j
  have hd : decide (i ≠ j) = true := decide_eq_true hij
  simp only [hd, ↓reduceIte] at h1
  exact of_decide_eq_true h1

theorem w_safe4_safe_at_s2 :
    (∀ i : Fin 7, norm3 (W_safe4 i) = 5) ∧
    (∀ i j : Fin 7, i ≠ j → absDot3 (W_safe4 i) (W_safe4 j) ≤ 4 ∧ -5 < dot3 (W_safe4 i) (W_safe4 j)) ∧
    (∀ b i j : Fin 7, b ≠ i → b ≠ j → i ≠ j →
      dot3 (W_safe4 b) (W_safe4 i) + dot3 (W_safe4 b) (W_safe4 j) ≤ 4) ∧
    dot3 (W_safe4 4) (W_safe4 2) + dot3 (W_safe4 4) (W_safe4 3) + dot3 (W_safe4 4) (W_safe4 6) = 6 := by
  refine ⟨fun i => beq_iff_eq.mp (allFin_true (by decide : (allFin 7 fun k => norm3 (W_safe4 k) == 5) = true) i),
          fun i j hij => ?_, fun b i j hbi hbj hij => ?_, by decide⟩
  · have h : (allFin 7 fun a => allFin 7 fun b =>
        if decide (a ≠ b) then decide (absDot3 (W_safe4 a) (W_safe4 b) ≤ 4 ∧ -5 < dot3 (W_safe4 a) (W_safe4 b))
        else true) = true := by decide
    have h1 := allFin_true (allFin_true h i) j
    have hd : decide (i ≠ j) = true := decide_eq_true hij
    simp only [hd, ↓reduceIte] at h1
    exact of_decide_eq_true h1
  · have h : (allFin 7 fun b' => allFin 7 fun i' => allFin 7 fun j' =>
        if decide (b' ≠ i' ∧ b' ≠ j' ∧ i' ≠ j')
        then decide (dot3 (W_safe4 b') (W_safe4 i') + dot3 (W_safe4 b') (W_safe4 j') ≤ 4)
        else true) = true := by decide
    have h1 := allFin_true (allFin_true (allFin_true h b) i) j
    have hd : decide (b ≠ i ∧ b ≠ j ∧ i ≠ j) = true := decide_eq_true ⟨hbi, hbj, hij⟩
    simp only [hd, ↓reduceIte] at h1
    exact of_decide_eq_true h1

theorem w_safe2_safe_at_s2 :
    (∀ i : Fin 7, norm3 (W_safe2 i) = 5) ∧
    (∀ b i j : Fin 7, b ≠ i → b ≠ j → i ≠ j →
      dot3 (W_safe2 b) (W_safe2 i) + dot3 (W_safe2 b) (W_safe2 j) ≤ 4) ∧
    dot3 (W_safe2 6) (W_safe2 2) + dot3 (W_safe2 6) (W_safe2 3) + dot3 (W_safe2 6) (W_safe2 5) = 6 := by
  refine ⟨fun i => beq_iff_eq.mp (allFin_true (by decide : (allFin 7 fun k => norm3 (W_safe2 k) == 5) = true) i),
          fun b i j hbi hbj hij => ?_, by decide⟩
  have h : (allFin 7 fun b' => allFin 7 fun i' => allFin 7 fun j' =>
      if decide (b' ≠ i' ∧ b' ≠ j' ∧ i' ≠ j')
      then decide (dot3 (W_safe2 b') (W_safe2 i') + dot3 (W_safe2 b') (W_safe2 j') ≤ 4)
      else true) = true := by decide
  have h1 := allFin_true (allFin_true (allFin_true h b) i) j
  have hd : decide (b ≠ i ∧ b ≠ j ∧ i ≠ j) = true := decide_eq_true ⟨hbi, hbj, hij⟩
  simp only [hd, ↓reduceIte] at h1
  exact of_decide_eq_true h1

/-! ### 5. n=6 CRT Collision & p=7 Cyclotomic/Cubic Survival -/

def twoCos6 : Nat → Int
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | _ => 1

def twoS6 (x : Nat) : Int :=
  twoCos6 ((0 * x) % 6) + twoCos6 ((2 * x) % 6) + twoCos6 ((4 * x) % 6)

theorem n6_crt_exact_collision :
    twoS6 0 = 6 ∧ twoS6 3 = 6 ∧ twoS6 1 = 0 ∧ twoS6 2 = 0 ∧ twoS6 4 = 0 ∧ twoS6 5 = 0 := by
  decide

-- Cyclotomic Z[omega]/(Phi_7) representation: coeff array of omega^0..omega^6
def p7SumK (x : Nat) (j : Nat) : Int :=
  (if (0 * x) % 7 == j then 1 else 0) +
  (if (2 * x) % 7 == j then 1 else 0) +
  (if (3 * x) % 7 == j then 1 else 0) +
  (if (4 * x) % 7 == j then 1 else 0) +
  (if (5 * x) % 7 == j then 1 else 0)

theorem p7_cyclotomic_drop_1_6 :
    ∀ x : Fin 7, x.val ≠ 0 →
      ∀ j : Fin 7, p7SumK x.val j.val =
        1 - ((if j.val == x.val then 1 else 0) + (if j.val == (7 - x.val) then 1 else 0)) := by
  intro x hx j
  have h : (allFin 7 fun x' =>
      if decide (x'.val ≠ 0) then
        allFin 7 fun j' =>
          p7SumK x'.val j'.val == 1 - ((if j'.val == x'.val then 1 else 0) + (if j'.val == (7 - x'.val) then 1 else 0))
      else true) = true := by decide
  have h1 := allFin_true h x
  have hd : decide (x.val ≠ 0) = true := decide_eq_true hx
  simp only [hd, ↓reduceIte] at h1
  exact beq_iff_eq.mp (allFin_true h1 j)

theorem p7_cubic_root_lt_two (n d : Int) (hd : 0 < d) (hge : 2 * d ≤ n) :
    0 < n * n * n - n * n * d - 2 * n * (d * d) + d * d * d := by
  have hfac : (n - 2 * d) * n * (n + d) + d * d * d =
      n * n * n - n * n * d - 2 * n * (d * d) + d * d * d := by
    calc (n - 2 * d) * n * (n + d) + d * d * d
        = (n * n - 2 * d * n) * (n + d) + d * d * d := by rw [Int.sub_mul]
      _ = (n * n - 2 * d * n) * n + (n * n - 2 * d * n) * d + d * d * d := by rw [Int.mul_add]
      _ = (n * n * n - 2 * d * n * n) + (n * n * d - 2 * d * n * d) + d * d * d := by
          rw [Int.sub_mul, Int.sub_mul]
      _ = n * n * n - 2 * (n * n * d) + n * n * d - 2 * n * (d * d) + d * d * d := by
          have ha1 : 2 * d * n * n = 2 * (n * n * d) := by
            calc 2 * d * n * n = 2 * (d * n) * n := by rw [Int.mul_assoc 2 d n]
              _ = 2 * (n * d) * n := by rw [Int.mul_comm d n]
              _ = 2 * ((n * d) * n) := by rw [Int.mul_assoc 2 (n * d) n]
              _ = 2 * (n * (d * n)) := by rw [Int.mul_assoc n d n]
              _ = 2 * (n * (n * d)) := by rw [Int.mul_comm d n]
              _ = 2 * (n * n * d) := by rw [← Int.mul_assoc n n d]
          have ha2 : 2 * d * n * d = 2 * n * (d * d) := by
            calc 2 * d * n * d = 2 * (d * n) * d := by rw [Int.mul_assoc 2 d n]
              _ = 2 * (n * d) * d := by rw [Int.mul_comm d n]
              _ = 2 * n * d * d := by rw [← Int.mul_assoc 2 n d]
              _ = 2 * n * (d * d) := by rw [Int.mul_assoc (2 * n) d d]
          omega
      _ = n * n * n - n * n * d - 2 * n * (d * d) + d * d * d := by omega
  have hp1 : 0 ≤ (n - 2 * d) * n := Int.mul_nonneg (by omega) (by omega)
  have hp2 : 0 ≤ (n - 2 * d) * n * (n + d) := Int.mul_nonneg hp1 (by omega)
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have hd3 : 0 < d * d * d := Int.mul_pos hd2 hd
  omega

def evalQ (n d : Int) : Int :=
  n * n * n - n * n * d - 2 * n * (d * d) + d * d * d

theorem p7_cubic_root_brackets :
    evalQ (-1247) 1000 < 0 ∧ 0 < evalQ (-1246) 1000 ∧
    0 < evalQ 445 1000 ∧ evalQ 446 1000 < 0 ∧
    evalQ 1801 1000 < 0 ∧ 0 < evalQ 1802 1000 := by
  decide

/-! ### 6. Bareiss PSD Refutation & All 5 Required neg_ctrl_* Theorems -/

def Mat4 := Fin 4 → Fin 4 → Int

def bareiss1 (M : Mat4) : Int := M 0 0
def bareiss2 (M : Mat4) : Int := M 0 0 * M 1 1 - M 0 1 * M 1 0
def bareiss3 (M : Mat4) : Int :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)
def det3Sub (M : Mat4) (r0 r1 r2 c0 c1 c2 : Fin 4) : Int :=
  M r0 c0 * (M r1 c1 * M r2 c2 - M r1 c2 * M r2 c1) -
  M r0 c1 * (M r1 c0 * M r2 c2 - M r1 c2 * M r2 c0) +
  M r0 c2 * (M r1 c0 * M r2 c1 - M r1 c1 * M r2 c0)
def bareiss4 (M : Mat4) : Int :=
  M 0 0 * det3Sub M 1 2 3 1 2 3 -
  M 0 1 * det3Sub M 1 2 3 0 2 3 +
  M 0 2 * det3Sub M 1 2 3 0 1 3 -
  M 0 3 * det3Sub M 1 2 3 0 1 2

def quadForm4 (M : Mat4) (v : Fin 4 → Int) : Int :=
  sumNat 4 fun i => sumNat 4 fun j =>
    if hi : i < 4 then if hj : j < 4 then v ⟨i, hi⟩ * M ⟨i, hi⟩ ⟨j, hj⟩ * v ⟨j, hj⟩ else 0 else 0

def IsPSD4 (M : Mat4) : Prop := ∀ v : Fin 4 → Int, 0 ≤ quadForm4 M v

def G_fake : Mat4 := fun i j => if i = j then 5 else -2

-- Negative Control 1: Non-PSD Gram impostor appears to beat mu_Z(3,4,5)=3
theorem neg_ctrl_non_psd_gram_beats_welch :
    (∀ i : Fin 4, G_fake i i = 5) ∧
    (∀ i j : Fin 4, i ≠ j → (if 0 ≤ G_fake i j then G_fake i j else -G_fake i j) ≤ 2) ∧
    bareiss1 G_fake = 5 ∧ bareiss2 G_fake = 21 ∧ bareiss3 G_fake = 49 ∧ bareiss4 G_fake = -343 ∧
    ¬ IsPSD4 G_fake := by
  refine ⟨fun i => by simp [G_fake], fun i j hij => by simp [G_fake, hij],
          by decide, by decide, by decide, by decide, ?_⟩
  intro hpsd
  have hbad := hpsd (fun _ => 1)
  have hval : quadForm4 G_fake (fun _ => 1) = -4 := by decide
  omega

-- Negative Control 2: Refutes universal integer achievability of ceiling(Welch)
theorem neg_ctrl_integer_welch_achievability_false :
    ¬ (∀ d m : Nat, ∀ L thr : Int,
        0 < d → d < m → 0 < L →
        (Int.ofNat m - Int.ofNat d) * (L * L) ≤ Int.ofNat d * Int.ofNat (m - 1) * (thr * thr) →
        HasIntPacking3 m L thr) := by
  intro h
  have hw : (Int.ofNat 4 - Int.ofNat 3) * ((5 : Int) * 5) ≤ Int.ofNat 3 * Int.ofNat (4 - 1) * (2 * 2) := by
    decide
  have hbad1 := h 3 4 5 2 (by omega) (by omega) (by omega) hw
  exact jump_3_4_5.1 hbad1

-- Negative Control 3: Refutes unsafe ReLU threshold tau=4 on W7, tau>=8 self-activation, & universal s*=2
theorem neg_ctrl_unsafe_relu_threshold_trigger :
    (dot3 (W7 2) (W7 0) + dot3 (W7 2) (W7 4) - 4 = 4 ∧ 0 < 8 - (4 : Int)) ∧
    (∀ tau : Int, 8 ≤ tau → norm3 (W7 2) - tau ≤ 0) ∧
    ¬ (∀ W : Fin 7 → Vec3,
        (∀ i : Fin 7, norm3 (W i) = 5) →
        (∀ i j : Fin 7, i ≠ j → absDot3 (W i) (W j) ≤ 4) →
        ∃ b i j : Fin 7, b ≠ i ∧ b ≠ j ∧ i ≠ j ∧ 5 ≤ dot3 (W b) (W i) + dot3 (W b) (W j)) := by
  refine ⟨by decide, fun tau htau => ?_, ?_⟩
  · have hn : norm3 (W7 2) = 5 := by decide
    omega
  · intro h
    rcases h W_safe4 w_safe4_safe_at_s2.1 (fun i j hij => (w_safe4_safe_at_s2.2.1 i j hij).1) with
      ⟨b, i, j, hbi, hbj, hij, hge⟩
    have hle := w_safe4_safe_at_s2.2.2.1 b i j hbi hbj hij
    omega

-- Negative Control 4: Composite CRT n=6 subring collision on even modes {0,2,4}
theorem neg_ctrl_composite_crt_subring_collision :
    ¬ (∀ x y : Fin 6, twoS6 x.val = twoS6 y.val → x = y) := by
  intro h
  have h03 : (0 : Fin 6) = 3 := h 0 3 (by decide)
  have hne : (0 : Fin 6) ≠ 3 := by decide
  exact hne h03

-- Negative Control 5: Refutes prime-p single-pair drop argmax collapse claim at p=7 dropping {1,6}
theorem neg_ctrl_prime_argmax_drop_false_claim :
    (p7SumK 0 0 = 5) ∧
    (∀ n d : Int, 0 < d → evalQ n d = 0 → n < 2 * d) ∧
    ¬ (∃ s : Int, evalQ s 1 = 0 ∧ 5 ≤ s) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro n d hd hq
    by_cases hge : 2 * d ≤ n
    · have hpos := p7_cubic_root_lt_two n d hd hge
      unfold evalQ at hq
      omega
    · omega
  · rintro ⟨s, hq, h5⟩
    have hpos := p7_cubic_root_lt_two s 1 (by omega) (by omega)
    unfold evalQ at hq
    omega

end IntegerWelchSuperpositionLaw

#print axioms IntegerWelchSuperpositionLaw.sumNat_add
#print axioms IntegerWelchSuperpositionLaw.sumNat_mul_left
#print axioms IntegerWelchSuperpositionLaw.sumNat_mul_right
#print axioms IntegerWelchSuperpositionLaw.sumNat_swap
#print axioms IntegerWelchSuperpositionLaw.sumNat_nonneg
#print axioms IntegerWelchSuperpositionLaw.sumNat_le
#print axioms IntegerWelchSuperpositionLaw.sumNat_congr
#print axioms IntegerWelchSuperpositionLaw.sumNat_eq_const
#print axioms IntegerWelchSuperpositionLaw.trG_eq_trCov
#print axioms IntegerWelchSuperpositionLaw.trG2_eq_trCov2
#print axioms IntegerWelchSuperpositionLaw.cauchy_schwarz_sumNat
#print axioms IntegerWelchSuperpositionLaw.welch_trace_square_bound
#print axioms IntegerWelchSuperpositionLaw.trG2_decomp
#print axioms IntegerWelchSuperpositionLaw.welch_off_diag_sum_bound
#print axioms IntegerWelchSuperpositionLaw.welch_mu_sq_bound
#print axioms IntegerWelchSuperpositionLaw.fin_pigeonhole
#print axioms IntegerWelchSuperpositionLaw.no_clique_of_coloring
#print axioms IntegerWelchSuperpositionLaw.allFin_true
#print axioms IntegerWelchSuperpositionLaw.anyFin_true
#print axioms IntegerWelchSuperpositionLaw.shell3_5_complete
#print axioms IntegerWelchSuperpositionLaw.shell3_6_complete
#print axioms IntegerWelchSuperpositionLaw.shell4_7_complete
#print axioms IntegerWelchSuperpositionLaw.jump_3_4_5
#print axioms IntegerWelchSuperpositionLaw.jump_3_7_5
#print axioms IntegerWelchSuperpositionLaw.jump_3_5_6
#print axioms IntegerWelchSuperpositionLaw.jump_4_9_7
#print axioms IntegerWelchSuperpositionLaw.shell3_1_complete
#print axioms IntegerWelchSuperpositionLaw.shell3_2_complete
#print axioms IntegerWelchSuperpositionLaw.shell3_3_complete
#print axioms IntegerWelchSuperpositionLaw.shell3_4_complete
#print axioms IntegerWelchSuperpositionLaw.b3Act_preserves_dot
#print axioms IntegerWelchSuperpositionLaw.b3Act_inj
#print axioms IntegerWelchSuperpositionLaw.shell3_6_orbit_transitive
#print axioms IntegerWelchSuperpositionLaw.nbr6_complete
#print axioms IntegerWelchSuperpositionLaw.z3_non_antipodal_L6_cap
#print axioms IntegerWelchSuperpositionLaw.z3_non_antipodal_nonpos_cap_le_4
#print axioms IntegerWelchSuperpositionLaw.simplex_w4_all_neg
#print axioms IntegerWelchSuperpositionLaw.orthoplex_e3_nonpos
#print axioms IntegerWelchSuperpositionLaw.relu_trigger_impossibility
#print axioms IntegerWelchSuperpositionLaw.w7_trigger_s2
#print axioms IntegerWelchSuperpositionLaw.w_safe4_safe_at_s2
#print axioms IntegerWelchSuperpositionLaw.w_safe2_safe_at_s2
#print axioms IntegerWelchSuperpositionLaw.n6_crt_exact_collision
#print axioms IntegerWelchSuperpositionLaw.p7_cyclotomic_drop_1_6
#print axioms IntegerWelchSuperpositionLaw.p7_cubic_root_lt_two
#print axioms IntegerWelchSuperpositionLaw.p7_cubic_root_brackets
#print axioms IntegerWelchSuperpositionLaw.neg_ctrl_non_psd_gram_beats_welch
#print axioms IntegerWelchSuperpositionLaw.neg_ctrl_integer_welch_achievability_false
#print axioms IntegerWelchSuperpositionLaw.neg_ctrl_unsafe_relu_threshold_trigger
#print axioms IntegerWelchSuperpositionLaw.neg_ctrl_composite_crt_subring_collision
#print axioms IntegerWelchSuperpositionLaw.neg_ctrl_prime_argmax_drop_false_claim
