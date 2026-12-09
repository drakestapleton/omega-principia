/-
Copyright (c) 2026 M. Drake Stapleton.
Released under the Apache-2.0 WITH LLVM-exception license.

Standalone Init-only Lean 4 formalization of the external reviewer's critique
and degree-40 Chebyshev majorant P(D) for Paper #573 (10.5281/zenodo.25010186)
at beta = 6.0, delta = 5/4:

  1. Exact degree-40 Chebyshev majorant P(D) = 10^{-8} sum_{j=0}^{40} c_j T_j(4D/3 - 1)
     verified over ANY OrderedField F (instantiated by ℝ and ℚ) via exact
     integer root-factor positivity certificates + L1 monomial remainder bounds
     (0 sorry, 0 native_decide, 0 Classical.choice, kernel-checked in < 2s):
       - Left half 1 (x in [-1, -1/6], D in [0, 5/8]):   20 complex-pair quadratics >= 0
       - Left half 2 (x in [-1/6, 2/3], D in [5/8, 5/4]): 20 complex-pair quadratics >= 0
       - Right       (x in [2/3, 1],    D in [5/4, 3/2]): 19 quadratics + 2 linear factors (v - r_i) > 0
     Proving:
       - thm_01_majorant_nonneg_left:    ∀ D ∈ [0, 5/4],   0 ≤ P(D)
       - thm_02_majorant_ge_one_right:   ∀ D ∈ [5/4, 3/2], 1 ≤ P(D)
       - thm_03_majorant_dominates_ind:  pointwise 1_{D ≥ 5/4} ≤ P(D) on [0, 3/2].
  2. Exact Paper #573 3-channel unit-disk threshold & Boltzmann floor at beta = 6, delta = 5/4:
       - thm_04_paper573_exact_3ch_threshold:
           (1 - ((1 + 11/18)(1 + 1/12)(1 + 1/90) - 1)) / 7 = 4573 / 136080 > 0.0336052,
           and (4573 / 136080) / 96 > 0.00035005.
       - thm_05_paper573_boltzmann_floor_exceeds_target:
           0.0336052 < 4573/136080 < 0.053 < 96 * exp(-7.5).
  3. Exact Chebyshev point evaluations (Q(-1) = 5290775, Q(0) = 630, Q(1) = 400000029,
     3^40 * (Q(2/3) - 10^8) = 385453479307260206160 > 0).
  4. Six broken-model negative controls (neg_ctrl_01 .. neg_ctrl_06), all strictly refuted.

Zero Mathlib dependencies; verified with `-DwarningAsError=true` on both
macOS ARM64 (`lean`) and DGX Spark AArch64 (`lean`), with exhaustive `#print axioms`.
-/

namespace Su3Beta6ChebyshevMajorantLaw

-- =========================================================================
-- SECTION 1: Abstract OrderedField & Exponential Interface
-- =========================================================================

structure OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  sub : F → F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_lt_mul_of_pos_left : ∀ a b c, lt zero c → lt a b → lt (mul c a) (mul c b)
  zero_lt_one : lt zero one

namespace OrderedField

variable {F : Type} (K : OrderedField F)

def ofNat : Nat → F
  | 0 => K.zero
  | n + 1 => K.add (ofNat n) K.one

def ofInt : Int → F
  | Int.ofNat n => ofNat K n
  | Int.negSucc n => K.neg (ofNat K (n + 1))

def pow (x : F) : Nat → F
  | 0 => K.one
  | n + 1 => K.mul x (pow x n)

def div (a b : F) : F := K.mul a (K.inv b)

theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem add_right_comm (a b c : F) : K.add (K.add a b) c = K.add (K.add a c) b := by
  rw [K.add_assoc, K.add_comm b c, ← K.add_assoc]

theorem add_left_comm (a b c : F) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem mul_right_comm (a b c : F) : K.mul (K.mul a b) c = K.mul (K.mul a c) b := by
  rw [K.mul_assoc, K.mul_comm b c, ← K.mul_assoc]

theorem mul_left_comm (a b c : F) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

theorem add_mul (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]

theorem neg_add_cancel (a : F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg_cancel]

theorem add_left_cancel {a b c : F} (h : K.add c a = K.add c b) : a = b := by
  have h1 := congrArg (K.add (K.neg c)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.mul_add, K.zero_add, K.add_zero]
  exact K.add_left_cancel h

theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : F} (h : K.add a b = K.zero) : K.neg a = b := by
  apply K.add_left_cancel (c := a)
  rw [K.add_neg_cancel, h]

theorem neg_zero : K.neg K.zero = K.zero :=
  K.neg_eq_of_add_eq_zero (K.zero_add K.zero)

theorem neg_neg (a : F) : K.neg (K.neg a) = a :=
  K.neg_eq_of_add_eq_zero (K.neg_add_cancel a)

theorem neg_add (a b : F) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply K.neg_eq_of_add_eq_zero
  rw [K.add_assoc, K.add_left_comm b (K.neg a), ← K.add_assoc,
      K.add_neg_cancel, K.zero_add, K.add_neg_cancel]

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  symm
  apply K.neg_eq_of_add_eq_zero
  rw [← K.mul_add, K.add_neg_cancel, K.mul_zero]

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.mul_neg, K.mul_comm]

theorem sub_self (a : F) : K.sub a a = K.zero := by
  rw [K.sub_eq_add_neg, K.add_neg_cancel]

theorem mul_sub (a b c : F) : K.mul a (K.sub b c) = K.sub (K.mul a b) (K.mul a c) := by
  rw [K.sub_eq_add_neg, K.mul_add, K.mul_neg, ← K.sub_eq_add_neg]

theorem sub_mul (a b c : F) : K.mul (K.sub a b) c = K.sub (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_sub, K.mul_comm c a, K.mul_comm c b]

theorem sub_add_cancel (a b : F) : K.add (K.sub a b) b = a := by
  rw [K.sub_eq_add_neg, K.add_assoc, K.neg_add_cancel, K.add_zero]

theorem add_sub_cancel (a b : F) : K.sub (K.add a b) b = a := by
  rw [K.sub_eq_add_neg, K.add_assoc, K.add_neg_cancel, K.add_zero]

theorem sub_zero (a : F) : K.sub a K.zero = a := by
  rw [K.sub_eq_add_neg, K.neg_zero, K.add_zero]

theorem add_le_add_right {a b : F} (c : F) (h : K.le a b) : K.le (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.add_le_add_left a b c h

theorem add_le_add {a b c d : F} (h1 : K.le a b) (h2 : K.le c d) :
    K.le (K.add a c) (K.add b d) :=
  K.le_trans _ _ _ (K.add_le_add_right c h1) (K.add_le_add_left c d b h2)

theorem add_nonneg {a b : F} (ha : K.le K.zero a) (hb : K.le K.zero b) :
    K.le K.zero (K.add a b) := by
  have h := K.add_le_add ha hb
  rw [K.zero_add] at h
  exact h

theorem sub_nonneg_of_le {a b : F} (h : K.le a b) : K.le K.zero (K.sub b a) := by
  have h1 := K.add_le_add_right (K.neg a) h
  rw [K.add_neg_cancel, ← K.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : F} (h : K.le K.zero (K.sub b a)) : K.le a b := by
  have h1 := K.add_le_add_right a h
  rw [K.zero_add, K.sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : F} (h : K.le a b) : K.le (K.neg b) (K.neg a) := by
  have h1 := K.add_le_add_left a b (K.neg b) h
  rw [K.neg_add_cancel] at h1
  have h2 := K.add_le_add_right (K.neg a) h1
  rw [K.add_assoc, K.add_neg_cancel, K.add_zero, K.zero_add] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : F} (h : K.le a K.zero) : K.le K.zero (K.neg a) := by
  have h1 := K.neg_le_neg h
  rw [K.neg_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : F} (hc : K.le K.zero c) (h : K.le a b) :
    K.le (K.mul c a) (K.mul c b) := by
  apply K.le_of_sub_nonneg
  rw [← K.mul_sub]
  exact K.mul_nonneg c (K.sub b a) hc (K.sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (hc : K.le K.zero c) (h : K.le a b) :
    K.le (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm a c, K.mul_comm b c]
  exact K.mul_le_mul_of_nonneg_left hc h

theorem mul_lt_mul_of_pos_right {a b c : F} (hc : K.lt K.zero c) (h : K.lt a b) :
    K.lt (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm a c, K.mul_comm b c]
  exact K.mul_lt_mul_of_pos_left a b c hc h

theorem mul_pos {a b : F} (ha : K.lt K.zero a) (hb : K.lt K.zero b) :
    K.lt K.zero (K.mul a b) := by
  have h := K.mul_lt_mul_of_pos_left K.zero b a ha hb
  rw [K.mul_zero] at h
  exact h

theorem sq_nonneg (a : F) : K.le K.zero (K.mul a a) := by
  rcases K.lt_trichotomy K.zero a with hpos | heq | hneg
  · exact K.mul_nonneg a a (K.le_of_lt _ _ hpos) (K.le_of_lt _ _ hpos)
  · rw [← heq, K.mul_zero]; exact K.le_refl K.zero
  · have hnn : K.le K.zero (K.neg a) := K.neg_nonneg_of_nonpos (K.le_of_lt _ _ hneg)
    have hmul := K.mul_nonneg _ _ hnn hnn
    rw [K.neg_mul, K.mul_neg, K.neg_neg] at hmul
    exact hmul

theorem ne_zero_of_pos {a : F} (h : K.lt K.zero a) : a ≠ K.zero := by
  intro heq
  rw [heq] at h
  exact K.lt_irrefl K.zero h

theorem inv_pos {a : F} (ha : K.lt K.zero a) : K.lt K.zero (K.inv a) := by
  rcases K.lt_trichotomy K.zero (K.inv a) with hpos | heq | hneg
  · exact hpos
  · have hmul := K.mul_inv_cancel a (K.ne_zero_of_pos ha)
    rw [← heq, K.mul_zero] at hmul
    have h1 := K.zero_lt_one
    rw [← hmul] at h1
    exact absurd h1 (K.lt_irrefl K.zero)
  · have hmul := K.mul_lt_mul_of_pos_left (K.inv a) K.zero a ha hneg
    rw [K.mul_inv_cancel a (K.ne_zero_of_pos ha), K.mul_zero] at hmul
    exact absurd (K.lt_trans _ _ _ K.zero_lt_one hmul) (K.lt_irrefl K.zero)

theorem div_mul_cancel {a b : F} (hb : b ≠ K.zero) : K.mul (K.div a b) b = a := by
  unfold div
  rw [K.mul_assoc, K.mul_comm (K.inv b) b, K.mul_inv_cancel b hb, K.mul_one]

theorem mul_div_cancel {a b : F} (hb : b ≠ K.zero) : K.mul b (K.div a b) = a := by
  rw [K.mul_comm, K.div_mul_cancel hb]

theorem div_nonneg {a b : F} (ha : K.le K.zero a) (hb : K.lt K.zero b) :
    K.le K.zero (K.div a b) :=
  K.mul_nonneg a (K.inv b) ha (K.le_of_lt _ _ (K.inv_pos hb))

theorem div_le_div_of_pos {a b c : F} (hc : K.lt K.zero c) (h : K.le a b) :
    K.le (K.div a c) (K.div b c) :=
  K.mul_le_mul_of_nonneg_right (K.le_of_lt _ _ (K.inv_pos hc)) h

theorem div_lt_div_of_pos {a b c : F} (hc : K.lt K.zero c) (h : K.lt a b) :
    K.lt (K.div a c) (K.div b c) :=
  K.mul_lt_mul_of_pos_right (K.inv_pos hc) h

theorem le_of_mul_le_mul_pos {a b c : F} (hc : K.lt K.zero c) (h : K.le (K.mul a c) (K.mul b c)) :
    K.le a b := by
  have h1 := K.mul_le_mul_of_nonneg_right (K.le_of_lt _ _ (K.inv_pos hc)) h
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel c (K.ne_zero_of_pos hc), K.mul_one, K.mul_one] at h1
  exact h1

theorem lt_of_mul_lt_mul_pos {a b c : F} (hc : K.lt K.zero c) (h : K.lt (K.mul a c) (K.mul b c)) :
    K.lt a b := by
  have h1 := K.mul_lt_mul_of_pos_right (K.inv_pos hc) h
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel c (K.ne_zero_of_pos hc), K.mul_one, K.mul_one] at h1
  exact h1

theorem not_le_of_lt {a b : F} (h : K.lt a b) : ¬ K.le b a := by
  intro hle
  exact K.lt_irrefl a (K.lt_of_lt_of_le a b a h hle)

theorem pow_pos {x : F} (hx : K.lt K.zero x) : ∀ n, K.lt K.zero (pow K x n)
  | 0 => K.zero_lt_one
  | n + 1 => K.mul_pos hx (pow_pos hx n)

theorem pow_add (x : F) (m n : Nat) : pow K x (m + n) = K.mul (pow K x m) (pow K x n) := by
  induction m with
  | zero => rw [Nat.zero_add]; simp only [pow, K.one_mul]
  | succ k ih => rw [Nat.succ_add]; simp only [pow, ih, K.mul_assoc]

theorem pow_mul_distrib (a b : F) : ∀ n, pow K (K.mul a b) n = K.mul (pow K a n) (pow K b n)
  | 0 => by simp only [pow, K.one_mul]
  | n + 1 => by
    simp only [pow, pow_mul_distrib a b n]
    rw [K.mul_assoc a b, K.mul_left_comm b (pow K a n), ← K.mul_assoc a]

theorem pow_lt_pow_of_pos {a b : F} (ha : K.lt K.zero a) (hab : K.lt a b) :
    ∀ {n : Nat}, 0 < n → K.lt (pow K a n) (pow K b n)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp only [pow, K.mul_one]; exact hab
  | n + 2, _ => by
    have ih := pow_lt_pow_of_pos ha hab (n := n + 1) (Nat.succ_pos n)
    have hb : K.lt K.zero b := K.lt_trans _ _ _ ha hab
    have h1 := K.mul_lt_mul_of_pos_right (pow_pos K ha (n + 1)) hab
    have h2 := K.mul_lt_mul_of_pos_left _ _ b hb ih
    simp only [pow]
    exact K.lt_trans _ _ _ h1 h2

theorem pow_abs_le_one {v : F} (hv1 : K.le (K.neg K.one) v) (hv2 : K.le v K.one) :
    ∀ n, K.le (K.neg K.one) (pow K v n) ∧ K.le (pow K v n) K.one
  | 0 => ⟨K.le_trans _ _ _ (K.neg_le_neg (K.le_of_lt _ _ K.zero_lt_one))
            (by rw [K.neg_zero]; exact K.le_of_lt _ _ K.zero_lt_one), K.le_refl K.one⟩
  | n + 1 => by
    have ih := pow_abs_le_one hv1 hv2 n
    simp only [pow]
    rcases K.lt_trichotomy K.zero v with hpos | heq | hneg
    · have hv0 := K.le_of_lt _ _ hpos
      have hhi : K.le (K.mul v (pow K v n)) K.one := by
        have h1 := K.mul_le_mul_of_nonneg_left hv0 ih.2
        rw [K.mul_one] at h1
        exact K.le_trans _ _ _ h1 hv2
      have hlo : K.le (K.neg K.one) (K.mul v (pow K v n)) := by
        have h1 := K.mul_le_mul_of_nonneg_left hv0 ih.1
        rw [K.mul_neg, K.mul_one] at h1
        exact K.le_trans _ _ _ (K.neg_le_neg hv2) h1
      exact ⟨hlo, hhi⟩
    · rw [← heq, K.zero_mul]
      exact ⟨by
        have h0 := K.neg_le_neg (K.le_of_lt _ _ K.zero_lt_one)
        rw [K.neg_zero] at h0; exact h0, K.le_of_lt _ _ K.zero_lt_one⟩
    · have hnv0 : K.le K.zero (K.neg v) := K.neg_nonneg_of_nonpos (K.le_of_lt _ _ hneg)
      have hnv1 : K.le (K.neg v) K.one := by
        have := K.neg_le_neg hv1; rw [K.neg_neg] at this; exact this
      have hhi : K.le (K.mul v (pow K v n)) K.one := by
        have hnp : K.le (K.neg (pow K v n)) K.one := by
          have := K.neg_le_neg ih.1; rw [K.neg_neg] at this; exact this
        have hm := K.mul_le_mul_of_nonneg_left hnv0 hnp
        rw [K.neg_mul, K.mul_neg, K.neg_neg, K.mul_one] at hm
        exact K.le_trans _ _ _ hm hnv1
      have hlo : K.le (K.neg K.one) (K.mul v (pow K v n)) := by
        have hm := K.mul_le_mul_of_nonneg_left hnv0 ih.2
        rw [K.neg_mul, K.mul_one] at hm
        have hm2 := K.le_trans _ _ _ hm hnv1
        have hm3 := K.neg_le_neg hm2
        rw [K.neg_neg] at hm3
        exact hm3
      exact ⟨hlo, hhi⟩

theorem ofNat_add (m n : Nat) : ofNat K (m + n) = K.add (ofNat K m) (ofNat K n) := by
  induction n with
  | zero => rw [Nat.add_zero]; simp only [ofNat, K.add_zero]
  | succ k ih => rw [Nat.add_succ]; simp only [ofNat, ih, K.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat K (m * n) = K.mul (ofNat K m) (ofNat K n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; simp only [ofNat, K.mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add K, ih]; simp only [ofNat, K.mul_add, K.mul_one]

theorem ofNat_pow (m : Nat) : ∀ n : Nat, ofNat K (m ^ n) = pow K (ofNat K m) n
  | 0 => by rw [Nat.pow_zero]; simp only [pow, ofNat, K.zero_add]
  | n + 1 => by rw [Nat.pow_succ, ofNat_mul K, ofNat_pow m n]; simp only [pow, K.mul_comm]

theorem ofNat_nonneg : ∀ n : Nat, K.le K.zero (ofNat K n)
  | 0 => K.le_refl K.zero
  | n + 1 => K.add_nonneg (ofNat_nonneg n) (K.le_of_lt _ _ K.zero_lt_one)

theorem ofNat_pos : ∀ {n : Nat}, 0 < n → K.lt K.zero (ofNat K n)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp only [ofNat, K.zero_add]; exact K.zero_lt_one
  | n + 2, _ => by
    have h1 := ofNat_pos (n := n + 1) (Nat.succ_pos n)
    have h2 : K.le (ofNat K (n + 1)) (K.add (ofNat K (n + 1)) K.one) := by
      have h0 := K.add_le_add_left K.zero K.one (ofNat K (n + 1)) (K.le_of_lt _ _ K.zero_lt_one)
      rw [K.add_zero] at h0
      exact h0
    exact K.lt_of_lt_of_le _ _ _ h1 h2

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : K.lt (ofNat K m) (ofNat K n) := by
  have hk : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rcases hk with ⟨k, rfl⟩
  rw [ofNat_add K]
  have hp := ofNat_pos K (n := k + 1) (Nat.succ_pos k)
  rcases K.lt_trichotomy (ofNat K m) (K.add (ofNat K m) (ofNat K (k + 1))) with hlt | heq | hgt
  · exact hlt
  · have h0 : ofNat K (k + 1) = K.zero := by
      apply K.add_left_cancel (c := ofNat K m)
      rw [← heq, K.add_zero]
    rw [h0] at hp
    exact absurd hp (K.lt_irrefl K.zero)
  · have hle : K.le (ofNat K m) (K.add (ofNat K m) (ofNat K (k + 1))) := by
      have := K.add_le_add_left K.zero (ofNat K (k + 1)) (ofNat K m) (K.le_of_lt _ _ hp)
      rw [K.add_zero] at this
      exact this
    exact absurd hle (K.not_le_of_lt hgt)

theorem ofInt_ofNat (n : Nat) : ofInt K (Int.ofNat n) = ofNat K n := rfl

theorem ofInt_neg (a : Int) : ofInt K (-a) = K.neg (ofInt K a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [ofInt, ofNat, K.neg_zero]
    | succ k => rfl
  | negSucc k =>
    have h : -Int.negSucc k = Int.ofNat (k + 1) := rfl
    rw [h, ofInt_ofNat]
    show ofNat K (k + 1) = K.neg (K.neg (ofNat K (k + 1)))
    rw [K.neg_neg]

private theorem ofInt_sub_nat (m n : Nat) :
    ofInt K (Int.ofNat m - Int.ofNat n) = K.sub (ofNat K m) (ofNat K n) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := by omega
    have h1 : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) := by
      exact (Int.ofNat_sub h).symm
    rw [h1, ofInt_ofNat]
    have h2 : ofNat K m = K.add (ofNat K (m - n)) (ofNat K n) := by
      rw [← ofNat_add K, ← hm]
    rw [h2, K.add_sub_cancel]
  · have hn : n = (n - m) + m := by omega
    have h1 : Int.ofNat m - Int.ofNat n = -Int.ofNat (n - m) := by
      have hs : Int.ofNat (n - m) = Int.ofNat n - Int.ofNat m := Int.ofNat_sub (by omega)
      rw [hs]; omega
    rw [h1, ofInt_neg K, ofInt_ofNat]
    apply K.neg_eq_of_add_eq_zero
    rw [K.sub_eq_add_neg, ← K.add_assoc, K.add_comm (ofNat K (n - m)), ← ofNat_add K]
    rw [Nat.add_comm m (n - m), ← hn, K.add_neg_cancel]

theorem ofInt_add (a b : Int) : ofInt K (a + b) = K.add (ofInt K a) (ofInt K b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofInt K (Int.ofNat (m + n)) = K.add (ofNat K m) (ofNat K n)
      exact ofNat_add K m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
        have : Int.negSucc n = -Int.ofNat (n + 1) := rfl
        rw [this]; omega
      rw [h, ofInt_sub_nat K, K.sub_eq_add_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        have : Int.negSucc m = -Int.ofNat (m + 1) := rfl
        rw [this]; omega
      rw [h, ofInt_sub_nat K, K.sub_eq_add_neg, K.add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = -Int.ofNat ((m + 1) + (n + 1)) := by
        have hm : Int.negSucc m = -Int.ofNat (m + 1) := rfl
        have hn : Int.negSucc n = -Int.ofNat (n + 1) := rfl
        have hadd : Int.ofNat ((m + 1) + (n + 1)) = Int.ofNat (m + 1) + Int.ofNat (n + 1) := rfl
        rw [hm, hn, hadd]; omega
      rw [h, ofInt_neg K, ofInt_ofNat, ofNat_add K, K.neg_add]; rfl

theorem ofInt_sub (a b : Int) : ofInt K (a - b) = K.sub (ofInt K a) (ofInt K b) := by
  have h : a - b = a + (-b) := by omega
  rw [h, ofInt_add K, ofInt_neg K, K.sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt K (a * b) = K.mul (ofInt K a) (ofInt K b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofInt K (Int.ofNat (m * n)) = K.mul (ofNat K m) (ofNat K n)
      exact ofNat_mul K m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat m * Int.ofNat (n + 1)) := by
        have : Int.negSucc n = -Int.ofNat (n + 1) := rfl
        rw [this, Int.mul_neg]
      have h2 : Int.ofNat m * Int.ofNat (n + 1) = Int.ofNat (m * (n + 1)) := rfl
      rw [h, h2, ofInt_neg K, ofInt_ofNat, ofNat_mul K, ← K.mul_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat (m + 1) * Int.ofNat n) := by
        have : Int.negSucc m = -Int.ofNat (m + 1) := rfl
        rw [this, Int.neg_mul]
      have h2 : Int.ofNat (m + 1) * Int.ofNat n = Int.ofNat ((m + 1) * n) := rfl
      rw [h, h2, ofInt_neg K, ofInt_ofNat, ofNat_mul K, ← K.neg_mul]; rfl
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat (m + 1) * Int.ofNat (n + 1) := by
        have hm : Int.negSucc m = -Int.ofNat (m + 1) := rfl
        have hn : Int.negSucc n = -Int.ofNat (n + 1) := rfl
        rw [hm, hn, Int.neg_mul_neg]
      have h2 : Int.ofNat (m + 1) * Int.ofNat (n + 1) = Int.ofNat ((m + 1) * (n + 1)) := rfl
      rw [h, h2, ofInt_ofNat, ofNat_mul K]
      show K.mul (ofNat K (m + 1)) (ofNat K (n + 1)) =
        K.mul (K.neg (ofNat K (m + 1))) (K.neg (ofNat K (n + 1)))
      rw [K.neg_mul, K.mul_neg, K.neg_neg]

theorem ofInt_nonneg {a : Int} (h : 0 ≤ a) : K.le K.zero (ofInt K a) := by
  cases a with
  | ofNat n => exact ofNat_nonneg K n
  | negSucc n => omega

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : K.le (ofInt K a) (ofInt K b) := by
  apply K.le_of_sub_nonneg
  rw [← ofInt_sub K]
  exact ofInt_nonneg K (by omega)

theorem ofInt_lt_ofInt {a b : Int} (h : a < b) : K.lt (ofInt K a) (ofInt K b) := by
  have htn : Int.ofNat (b - a).toNat = b - a := Int.toNat_of_nonneg (by omega)
  have heq : b = a + Int.ofNat (b - a).toNat := by rw [htn]; omega
  have hpos : 0 < (b - a).toNat := by omega
  rw [heq, ofInt_add K, ofInt_ofNat]
  have hp := ofNat_pos K hpos
  rcases K.lt_trichotomy (ofInt K a) (K.add (ofInt K a) (ofNat K (b - a).toNat)) with hlt | hEq | hgt
  · exact hlt
  · have h0 : ofNat K (b - a).toNat = K.zero := by
      apply K.add_left_cancel (c := ofInt K a)
      rw [← hEq, K.add_zero]
    rw [h0] at hp
    exact absurd hp (K.lt_irrefl K.zero)
  · have hle : K.le (ofInt K a) (K.add (ofInt K a) (ofNat K (b - a).toNat)) := by
      have := K.add_le_add_left K.zero (ofNat K (b - a).toNat) (ofInt K a) (K.le_of_lt _ _ hp)
      rw [K.add_zero] at this
      exact this
    exact absurd hle (K.not_le_of_lt hgt)

def sumRange : Nat → (Nat → F) → F
  | 0, _ => K.zero
  | m + 1, f => K.add (sumRange m f) (f m)

theorem sumRange_congr {n : Nat} {f g : Nat → F} (h : ∀ i, i < n → f i = g i) :
    sumRange K n f = sumRange K n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem mul_sumRange (c : F) (n : Nat) (f : Nat → F) :
    K.mul c (sumRange K n f) = sumRange K n (fun i => K.mul c (f i)) := by
  induction n with
  | zero => simp only [sumRange, K.mul_zero]
  | succ m ih => simp only [sumRange, K.mul_add, ih]

theorem sumRange_succ_zero (n : Nat) (f : Nat → F) :
    sumRange K (n + 1) f = K.add (f 0) (sumRange K n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp only [sumRange, K.zero_add, K.add_zero]
  | succ m ih =>
    show K.add (sumRange K (m + 1) f) (f (m + 1)) =
      K.add (f 0) (K.add (sumRange K m (fun i => f (i + 1))) (f (m + 1)))
    rw [ih, K.add_assoc]

theorem sumRange_zero (n : Nat) : sumRange K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih, K.zero_add]

end OrderedField

structure ExpLaw {F : Type} (K : OrderedField F) (exp : F → F) where
  exp_zero : exp K.zero = K.one
  exp_add : ∀ a b, exp (K.add a b) = K.mul (exp a) (exp b)
  exp_pos : ∀ x, K.lt K.zero (exp x)
  exp_one_upper : K.lt (exp K.one) (K.div (OrderedField.ofNat K 27183) (OrderedField.ofNat K 10000))

-- =========================================================================
-- SECTION 2: Exact Integer Polynomials & Shifted Chebyshev Expansion
-- =========================================================================

def polyAdd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polySub : List Int → List Int → List Int
  | [], b => b.map (-·)
  | a, [] => a
  | x :: xs, y :: ys => (x - y) :: polySub xs ys

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)

def intAbs (x : Int) : Int := if x < 0 then -x else x

def l1Norm : List Int → Int
  | [] => 0
  | x :: xs => intAbs x + l1Norm xs

def shiftChebAux (p q m : Int) : Nat → List Int → List Int → List Int → List Int → List Int
  | 0, _, _, _, acc => acc
  | k + 1, c :: cs, s0, s1, acc =>
    let mk := Int.ofNat (m.toNat ^ k)
    let acc' := polyAdd acc (polyScale (c * mk) s0)
    let s2 := polySub (polyMul [2 * p, 2 * q] s1) (polyScale (m * m) s0)
    shiftChebAux p q m k cs s1 s2 acc'
  | _ + 1, [], _, _, acc => acc

section PolyEval

variable {F : Type} (K : OrderedField F)

def chebT : Nat → F → F
  | 0, _ => K.one
  | 1, x => x
  | n + 2, x => K.sub (K.mul (K.mul (OrderedField.ofNat K 2) x) (chebT (n + 1) x)) (chebT n x)

def evalPoly : List Int → F → F
  | [], _ => K.zero
  | c :: cs, v => K.add (OrderedField.ofInt K c) (K.mul v (evalPoly cs v))

theorem evalPoly_add (a b : List Int) (v : F) :
    evalPoly K (polyAdd a b) v = K.add (evalPoly K a v) (evalPoly K b v) := by
  induction a generalizing b with
  | nil => simp only [polyAdd, evalPoly, K.zero_add]
  | cons x xs ih =>
    cases b with
    | nil => simp only [polyAdd, evalPoly, K.add_zero]
    | cons y ys =>
      simp only [polyAdd, evalPoly, ih, OrderedField.ofInt_add K, K.mul_add]
      rw [K.add_assoc, K.add_left_comm (OrderedField.ofInt K y), ← K.add_assoc]

theorem evalPoly_neg_map (b : List Int) (v : F) :
    evalPoly K (b.map (-·)) v = K.neg (evalPoly K b v) := by
  induction b with
  | nil => simp only [List.map, evalPoly, K.neg_zero]
  | cons y ys ih =>
    simp only [List.map, evalPoly, ih, OrderedField.ofInt_neg K, K.mul_neg, K.neg_add]

theorem evalPoly_sub (a b : List Int) (v : F) :
    evalPoly K (polySub a b) v = K.sub (evalPoly K a v) (evalPoly K b v) := by
  induction a generalizing b with
  | nil =>
    simp only [polySub, evalPoly, evalPoly_neg_map K, K.sub_eq_add_neg, K.zero_add]
  | cons x xs ih =>
    cases b with
    | nil => simp only [polySub, evalPoly, K.sub_zero]
    | cons y ys =>
      simp only [polySub, evalPoly, ih, OrderedField.ofInt_sub K, K.mul_sub]
      rw [K.sub_eq_add_neg, K.sub_eq_add_neg, K.sub_eq_add_neg, K.neg_add]
      rw [K.add_assoc, K.add_left_comm (K.neg (OrderedField.ofInt K y)), ← K.add_assoc]

theorem evalPoly_scale (c : Int) (p : List Int) (v : F) :
    evalPoly K (polyScale c p) v = K.mul (OrderedField.ofInt K c) (evalPoly K p v) := by
  induction p with
  | nil => simp only [polyScale, evalPoly, K.mul_zero]
  | cons x xs ih =>
    simp only [polyScale, evalPoly, ih, OrderedField.ofInt_mul K, K.mul_add]
    rw [K.mul_left_comm v]

theorem evalPoly_mul (a b : List Int) (v : F) :
    evalPoly K (polyMul a b) v = K.mul (evalPoly K a v) (evalPoly K b v) := by
  induction a with
  | nil => simp only [polyMul, evalPoly, K.zero_mul]
  | cons x xs ih =>
    simp only [polyMul, evalPoly_add K, evalPoly_scale K, evalPoly, ih, K.add_mul, K.mul_assoc]
    have h0 : OrderedField.ofInt K 0 = K.zero := rfl
    rw [h0, K.zero_add]

theorem evalPoly_quad_nonneg (d a b : Int) (v : F) :
    K.le K.zero (evalPoly K [a * a + b * b, -2 * d * a, d * d] v) := by
  -- Evaluate: (a^2 + b^2) + v * (-2*d*a + v * (d^2)) = (d*v - a)^2 + b^2
  have heq : evalPoly K [a * a + b * b, -2 * d * a, d * d] v =
      K.add (K.mul (K.sub (K.mul (OrderedField.ofInt K d) v) (OrderedField.ofInt K a))
                   (K.sub (K.mul (OrderedField.ofInt K d) v) (OrderedField.ofInt K a)))
            (K.mul (OrderedField.ofInt K b) (OrderedField.ofInt K b)) := by
    simp only [evalPoly, K.mul_zero, K.add_zero]
    rw [OrderedField.ofInt_add K, OrderedField.ofInt_mul K, OrderedField.ofInt_mul K,
        OrderedField.ofInt_mul K, OrderedField.ofInt_mul K, OrderedField.ofInt_mul K]
    have h2 : OrderedField.ofInt K (-2) = K.neg (K.add K.one K.one) := by
      change K.neg (OrderedField.ofNat K 2) = _
      simp [OrderedField.ofNat, K.zero_add]
    rw [h2, K.mul_sub, K.sub_mul, K.sub_mul]
    let dv := K.mul (OrderedField.ofInt K d) v
    let A := OrderedField.ofInt K a
    let B := OrderedField.ofInt K b
    have hdv2 : K.mul v (K.mul v (K.mul (OrderedField.ofInt K d) (OrderedField.ofInt K d))) =
        K.mul dv dv := by
      show K.mul v (K.mul v (K.mul (OrderedField.ofInt K d) (OrderedField.ofInt K d))) =
        K.mul (K.mul (OrderedField.ofInt K d) v) (K.mul (OrderedField.ofInt K d) v)
      rw [K.mul_comm (OrderedField.ofInt K d) v, K.mul_assoc v (OrderedField.ofInt K d),
          K.mul_left_comm (OrderedField.ofInt K d) v (OrderedField.ofInt K d)]
    have h2dva : K.mul v (K.mul (K.mul (K.neg (K.add K.one K.one)) (OrderedField.ofInt K d)) A) =
        K.add (K.neg (K.mul dv A)) (K.neg (K.mul dv A)) := by
      rw [K.neg_mul, K.add_mul, K.one_mul, K.neg_mul, K.add_mul, K.mul_neg, K.mul_add, K.neg_add]
      have hterm : K.mul v (K.mul (OrderedField.ofInt K d) A) = K.mul dv A := by
        show K.mul v (K.mul (OrderedField.ofInt K d) A) = K.mul (K.mul (OrderedField.ofInt K d) v) A
        rw [← K.mul_assoc, K.mul_comm v (OrderedField.ofInt K d)]
      rw [hterm]
    rw [K.mul_add, hdv2, h2dva]
    show K.add (K.add (K.mul A A) (K.mul B B))
               (K.add (K.add (K.neg (K.mul dv A)) (K.neg (K.mul dv A))) (K.mul dv dv)) =
         K.add (K.sub (K.sub (K.mul dv dv) (K.mul A dv)) (K.sub (K.mul dv A) (K.mul A A)))
               (K.mul B B)
    rw [K.mul_comm A dv, K.sub_eq_add_neg, K.sub_eq_add_neg, K.sub_eq_add_neg,
        K.neg_add, K.neg_neg]
    -- Both sides sum {A*A, B*B, -dv*A, -dv*A, dv*dv}
    let aa := K.mul A A
    let bb := K.mul B B
    let nd := K.neg (K.mul dv A)
    let dd := K.mul dv dv
    show K.add (K.add aa bb) (K.add (K.add nd nd) dd) =
         K.add (K.add (K.add dd nd) (K.add nd aa)) bb
    rw [K.add_assoc aa bb, K.add_comm bb, ← K.add_assoc aa,
        K.add_comm aa (K.add (K.add nd nd) dd),
        K.add_assoc (K.add nd nd) dd aa, K.add_comm (K.add nd nd) (K.add dd aa)]
    congr 1
    rw [K.add_assoc dd aa (K.add nd nd), ← K.add_assoc aa nd nd, K.add_comm aa nd,
        K.add_comm (K.add nd aa) nd, ← K.add_assoc dd nd (K.add nd aa)]
  rw [heq]
  exact K.add_nonneg (K.sq_nonneg _) (K.sq_nonneg _)

theorem evalPoly_lin_nonneg (d r : Int) (hd : 0 < d) (hr : r ≤ -d)
    {v : F} (hv1 : K.le (K.neg K.one) v) :
    K.le K.zero (evalPoly K [-r, d] v) := by
  simp only [evalPoly, K.mul_zero, K.add_zero, OrderedField.ofInt_neg K]
  have hdnn : K.le K.zero (OrderedField.ofInt K d) := OrderedField.ofInt_nonneg K (by omega)
  have h1 := K.mul_le_mul_of_nonneg_left hdnn hv1
  rw [K.mul_neg, K.mul_one, K.mul_comm (OrderedField.ofInt K d) v] at h1
  have h2 : K.le (OrderedField.ofInt K r) (K.neg (OrderedField.ofInt K d)) := by
    rw [← OrderedField.ofInt_neg K]
    exact OrderedField.ofInt_le_ofInt K hr
  have h3 := K.le_trans _ _ _ h2 h1
  have h4 := K.sub_nonneg_of_le h3
  rw [K.sub_eq_add_neg, K.add_comm] at h4
  exact h4

theorem evalPoly_l1_bound (p : List Int) {v : F}
    (hv1 : K.le (K.neg K.one) v) (hv2 : K.le v K.one) :
    K.le (K.neg (OrderedField.ofInt K (l1Norm p))) (evalPoly K p v) ∧
    K.le (evalPoly K p v) (OrderedField.ofInt K (l1Norm p)) := by
  induction p with
  | nil =>
    simp only [l1Norm, evalPoly, OrderedField.ofInt, OrderedField.ofNat, K.neg_zero]
    exact ⟨K.le_refl K.zero, K.le_refl K.zero⟩
  | cons c cs ih =>
    simp only [l1Norm, evalPoly, OrderedField.ofInt_add K, K.neg_add]
    have hc_lo : K.le (K.neg (OrderedField.ofInt K (intAbs c))) (OrderedField.ofInt K c) := by
      rw [← OrderedField.ofInt_neg K]
      apply OrderedField.ofInt_le_ofInt K
      unfold intAbs; split <;> omega
    have hc_hi : K.le (OrderedField.ofInt K c) (OrderedField.ofInt K (intAbs c)) := by
      apply OrderedField.ofInt_le_ofInt K
      unfold intAbs; split <;> omega
    have hnorm_nn : K.le K.zero (OrderedField.ofInt K (l1Norm cs)) := by
      apply OrderedField.ofInt_nonneg K
      clear ih
      induction cs with
      | nil => decide
      | cons y ys ihy =>
        simp only [l1Norm]
        have hy : 0 ≤ intAbs y := by unfold intAbs; split <;> omega
        omega
    -- Show -L <= v * evalPoly cs v <= L where L = ofInt (l1Norm cs)
    have htail : K.le (K.neg (OrderedField.ofInt K (l1Norm cs))) (K.mul v (evalPoly K cs v)) ∧
                 K.le (K.mul v (evalPoly K cs v)) (OrderedField.ofInt K (l1Norm cs)) := by
      let L := OrderedField.ofInt K (l1Norm cs)
      let y := evalPoly K cs v
      rcases K.lt_trichotomy K.zero v with hpos | heq | hneg
      · have hv0 := K.le_of_lt _ _ hpos
        have hhi : K.le (K.mul v y) L := by
          have h1 := K.mul_le_mul_of_nonneg_left hv0 ih.2
          have h2 := K.mul_le_mul_of_nonneg_right hnorm_nn hv2
          rw [K.one_mul] at h2
          exact K.le_trans _ _ _ h1 h2
        have hlo : K.le (K.neg L) (K.mul v y) := by
          have h1 := K.mul_le_mul_of_nonneg_left hv0 ih.1
          rw [K.mul_neg] at h1
          have h2 := K.mul_le_mul_of_nonneg_right hnorm_nn hv2
          rw [K.one_mul] at h2
          exact K.le_trans _ _ _ (K.neg_le_neg h2) h1
        exact ⟨hlo, hhi⟩
      · rw [← heq, K.zero_mul]
        have hnegL : K.le (K.neg L) K.zero := by
          have := K.neg_le_neg hnorm_nn; rw [K.neg_zero] at this; exact this
        exact ⟨hnegL, hnorm_nn⟩
      · have hnv0 : K.le K.zero (K.neg v) := K.neg_nonneg_of_nonpos (K.le_of_lt _ _ hneg)
        have hnv1 : K.le (K.neg v) K.one := by
          have := K.neg_le_neg hv1; rw [K.neg_neg] at this; exact this
        have hhi : K.le (K.mul v y) L := by
          have hny : K.le (K.neg y) L := by
            have := K.neg_le_neg ih.1; rw [K.neg_neg] at this; exact this
          have h1 := K.mul_le_mul_of_nonneg_left hnv0 hny
          rw [K.neg_mul, K.mul_neg, K.neg_neg] at h1
          have h2 := K.mul_le_mul_of_nonneg_right hnorm_nn hnv1
          rw [K.one_mul] at h2
          exact K.le_trans _ _ _ h1 h2
        have hlo : K.le (K.neg L) (K.mul v y) := by
          have h1 := K.mul_le_mul_of_nonneg_left hnv0 ih.2
          rw [K.neg_mul] at h1
          have h2 := K.mul_le_mul_of_nonneg_right hnorm_nn hnv1
          rw [K.one_mul] at h2
          have h3 := K.neg_le_neg (K.le_trans _ _ _ h1 h2)
          rw [K.neg_neg] at h3
          exact h3
        exact ⟨hlo, hhi⟩
    exact ⟨K.add_le_add hc_lo htail.1, K.add_le_add hc_hi htail.2⟩

/-- Exact link between `shiftChebAux` polynomial evaluation and `chebT` sum:
    `evalPoly (shiftChebAux p q m k cs s0 s1 acc) v` accumulates
    `sum c_j * m^{k-1-j} * (m^{j0+j} * T_{j0+j}((p + q*v)/m))`. -/
theorem evalPoly_shiftChebAux (p q m : Int) (hm : 0 < m) (v : F) :
    ∀ (k j0 : Nat) (cs s0 s1 acc : List Int),
      evalPoly K s0 v = K.mul (OrderedField.pow K (OrderedField.ofInt K m) j0)
        (chebT K j0 (K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v))
                           (OrderedField.ofInt K m))) →
      evalPoly K s1 v = K.mul (OrderedField.pow K (OrderedField.ofInt K m) (j0 + 1))
        (chebT K (j0 + 1) (K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v))
                                 (OrderedField.ofInt K m))) →
      evalPoly K (shiftChebAux p q m k cs s0 s1 acc) v =
        K.add (evalPoly K acc v)
          (OrderedField.sumRange K k (fun i =>
            match cs.getD i 0 with
            | c => K.mul (OrderedField.ofInt K c)
                     (K.mul (OrderedField.pow K (OrderedField.ofInt K m) (j0 + k - 1))
                       (chebT K (j0 + i) (K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v))
                                                (OrderedField.ofInt K m)))))) := by
  intro k
  induction k with
  | zero =>
    intro j0 cs s0 s1 acc _ _
    simp only [shiftChebAux, OrderedField.sumRange, K.add_zero]
  | succ k ih =>
    intro j0 cs s0 s1 acc hs0 hs1
    let x := K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v)) (OrderedField.ofInt K m)
    let M := OrderedField.ofInt K m
    have hMpos : K.lt K.zero M := OrderedField.ofInt_lt_ofInt K hm
    have hMne : M ≠ K.zero := K.ne_zero_of_pos hMpos
    cases cs with
    | nil =>
      simp only [shiftChebAux]
      have hzero : OrderedField.sumRange K (k + 1) (fun i =>
          K.mul (OrderedField.ofInt K (([]: List Int).getD i 0))
            (K.mul (OrderedField.pow K M (j0 + (k + 1) - 1)) (chebT K (j0 + i) x))) = K.zero := by
        rw [OrderedField.sumRange_congr K (g := fun _ => K.zero) (fun _ _ => by
          simp only [List.getD_nil, OrderedField.ofInt, OrderedField.ofNat, K.zero_mul])]
        exact OrderedField.sumRange_zero K (k + 1)
      rw [hzero, K.add_zero]
    | cons c cs' =>
      simp only [shiftChebAux]
      -- Verify s2 = [2p, 2q] * s1 - m^2 * s0 evaluates to M^(j0+2) * T_{j0+2}(x)
      have hs2 : evalPoly K (polySub (polyMul [2 * p, 2 * q] s1) (polyScale (m * m) s0)) v =
          K.mul (OrderedField.pow K M (j0 + 2)) (chebT K (j0 + 2) x) := by
        rw [evalPoly_sub K, evalPoly_mul K, evalPoly_scale K, hs1, hs0]
        have hlin : evalPoly K [2 * p, 2 * q] v = K.mul (K.mul (OrderedField.ofNat K 2) x) M := by
          simp only [evalPoly, K.mul_zero, K.add_zero, OrderedField.ofInt_mul K]
          have h2 : OrderedField.ofInt K 2 = OrderedField.ofNat K 2 := rfl
          rw [h2, K.mul_left_comm v (OrderedField.ofNat K 2), ← K.mul_add, K.mul_comm v (OrderedField.ofInt K q)]
          rw [K.mul_assoc (OrderedField.ofNat K 2) x M, K.div_mul_cancel hMne]
        rw [hlin, OrderedField.ofInt_mul K]
        have hcheb : chebT K (j0 + 2) x =
            K.sub (K.mul (K.mul (OrderedField.ofNat K 2) x) (chebT K (j0 + 1) x)) (chebT K j0 x) := rfl
        rw [hcheb, K.mul_sub]
        have hpow1 : K.mul (K.mul (K.mul (OrderedField.ofNat K 2) x) M)
            (K.mul (OrderedField.pow K M (j0 + 1)) (chebT K (j0 + 1) x)) =
            K.mul (OrderedField.pow K M (j0 + 2))
              (K.mul (K.mul (OrderedField.ofNat K 2) x) (chebT K (j0 + 1) x)) := by
          have hp : OrderedField.pow K M (j0 + 2) = K.mul M (OrderedField.pow K M (j0 + 1)) := rfl
          rw [hp, K.mul_assoc (K.mul (OrderedField.ofNat K 2) x) M,
              ← K.mul_assoc M (OrderedField.pow K M (j0 + 1)),
              K.mul_left_comm (K.mul (OrderedField.ofNat K 2) x) (K.mul M (OrderedField.pow K M (j0 + 1)))]
        have hpow0 : K.mul (K.mul M M) (K.mul (OrderedField.pow K M j0) (chebT K j0 x)) =
            K.mul (OrderedField.pow K M (j0 + 2)) (chebT K j0 x) := by
          have hp : OrderedField.pow K M (j0 + 2) = K.mul M (K.mul M (OrderedField.pow K M j0)) := rfl
          rw [hp, K.mul_assoc M M, K.mul_assoc M (K.mul M (OrderedField.pow K M j0)),
              K.mul_assoc M (OrderedField.pow K M j0)]
        rw [hpow1, hpow0]
      have hrec := ih (j0 + 1) cs' s1 (polySub (polyMul [2 * p, 2 * q] s1) (polyScale (m * m) s0))
        (polyAdd acc (polyScale (c * Int.ofNat (m.toNat ^ k)) s0)) hs1 hs2
      rw [hrec, evalPoly_add K, evalPoly_scale K, hs0, K.add_assoc]
      congr 1
      have hsucc : OrderedField.sumRange K (k + 1) (fun i =>
          K.mul (OrderedField.ofInt K ((c :: cs').getD i 0))
            (K.mul (OrderedField.pow K M (j0 + (k + 1) - 1)) (chebT K (j0 + i) x))) =
          K.add
            (K.mul (OrderedField.ofInt K c)
              (K.mul (OrderedField.pow K M (j0 + (k + 1) - 1)) (chebT K j0 x)))
            (OrderedField.sumRange K k (fun i =>
              K.mul (OrderedField.ofInt K (cs'.getD i 0))
                (K.mul (OrderedField.pow K M ((j0 + 1) + k - 1)) (chebT K ((j0 + 1) + i) x)))) := by
        rw [OrderedField.sumRange_succ_zero K]
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
        congr 1
        apply OrderedField.sumRange_congr K
        intro i _
        have h1 : j0 + (k + 1) - 1 = (j0 + 1) + k - 1 := by omega
        have h2 : j0 + (i + 1) = (j0 + 1) + i := by omega
        rw [h1, h2]
      rw [hsucc]
      congr 1
      have hm_nat : OrderedField.ofInt K (Int.ofNat (m.toNat ^ k)) = OrderedField.pow K M k := by
        rw [OrderedField.ofInt_ofNat K, OrderedField.ofNat_pow K]
        have hm_eq : OrderedField.ofNat K m.toNat = M := by
          have : Int.ofNat m.toNat = m := Int.toNat_of_nonneg (by omega)
          rw [← OrderedField.ofInt_ofNat K, this]
        rw [hm_eq]
      rw [OrderedField.ofInt_mul K, hm_nat, K.mul_assoc (OrderedField.ofInt K c),
          ← K.mul_assoc (OrderedField.pow K M k), ← OrderedField.pow_add K]
      have hpow_eq : k + j0 = j0 + (k + 1) - 1 := by omega
      rw [hpow_eq]

end PolyEval

-- =========================================================================
-- SECTION 3: Exact Degree-40 Majorant Data & Kernel Certificates (0 axioms!)
-- =========================================================================

def chebCoeffs : List Int :=
  [ 56716039, 102014623, 74444472, 38817533, 9332935,
   -8728866, -12170782, -8236180, -1701284, 335929,
   -844482, -4524426, -5295839, -3197566, 2339405,
    6803997, 8929074, 6579500, 2394558, -2308996,
   -4659993, -5334346, -4618370, -4575934, -4909501,
   -5195044, -3255793, 1634811, 9516531, 18211214,
    25386224, 28739241, 27746683, 23115826, 16762586,
    10487145, 5613121, 2490334, 884568, 225832, 35250]

def DEN : Int := 1000000000000

def leftRootsQuadU : List (Int × Int) :=
  [(1395106923580, 3906619425), (1349873514167, 12071139025), (1251842929465, 25534538297),
   (1123614419554, 47365438875), (865106009719, 163659260), (717818453494, 678369701),
   (563270832205, 1744410655), (404561412250, 3861528018), (245209350049, 7294824281),
   (89493737703, 11838353686), (-64532384562, 17156250502), (-209986790609, 23016611750),
   (-348465828570, 26303829035), (-477085658030, 25815136934), (-593627383980, 23955587429),
   (-697663578526, 18770158233), (-787767936215, 12078519721), (-861528081756, 6532146998),
   (-921375139828, 2323030575), (-965839268194, 392598488)]

def rightRootsQuad : List (Int × Int) :=
  [(972099740323, 10489946), (745531116736, 31741154), (242501734941, 73791650),
   (-413717595360, 146465558), (-1688367293247, 700908799347), (-2430123781144, 1036882313031),
   (-3222742059136, 1307176180847), (-4052432374190, 1522457929425), (-4902920575626, 1680956781091),
   (-5757644579891, 1779511630349), (-6599734054983, 1816300370767), (-7412370697068, 1790996216338),
   (-8179503800723, 1705344620557), (-8885855718107, 1563346820490), (-9517193212438, 1371097374542),
   (-10060519235744, 1136790760394), (-10503967191678, 870551412993), (-10836566771771, 584248450927),
   (-11046630417197, 291033044454)]

def rightRootsLin : List Int := [-1000000085630, -11119431062616]

def buildQuadProd (d : Int) : List (Int × Int) → List Int
  | [] => [1]
  | (a, b) :: rest => polyMul [a * a + b * b, -2 * d * a, d * d] (buildQuadProd d rest)

def buildLinProd (d : Int) : List Int → List Int
  | [] => [1]
  | r :: rest => polyMul [-r, d] (buildLinProd d rest)

def left1Quads : List (Int × Int) := leftRootsQuadU.map (fun (a, b) => (2 * a + DEN, 2 * b))
def left2Quads : List (Int × Int) := leftRootsQuadU.map (fun (a, b) => (2 * a - DEN, 2 * b))

def prodLeft1 : List Int :=
  polyScale (35250 * Int.ofNat (2 ^ 39) * Int.ofNat (5 ^ 40)) (buildQuadProd DEN left1Quads)

def prodLeft2 : List Int :=
  polyScale (35250 * Int.ofNat (2 ^ 39) * Int.ofNat (5 ^ 40)) (buildQuadProd DEN left2Quads)

def prodRight : List Int :=
  polyScale (35250 * Int.ofNat (2 ^ 39))
    (polyMul (buildQuadProd DEN rightRootsQuad) (buildLinProd DEN rightRootsLin))

def subConst (p : List Int) (c : Int) : List Int :=
  match p with
  | [] => [-c]
  | c0 :: cs => (c0 - c) :: cs

def pLeft1 : Int := -7

def targetLeft1 : List Int :=
  polyScale (Int.ofNat (10 ^ 480))
    (subConst (shiftChebAux pLeft1 5 (Int.ofNat 12) 41 chebCoeffs [1] [pLeft1, 5] []) (3 * Int.ofNat (12 ^ 40)))

private theorem targetLeft1_def :
    targetLeft1 = polyScale (Int.ofNat (10 ^ 480))
      (subConst (shiftChebAux pLeft1 5 (Int.ofNat 12) 41 chebCoeffs [1] [pLeft1, 5] []) (3 * Int.ofNat (12 ^ 40))) :=
  rfl

def targetLeft2 : List Int :=
  polyScale (Int.ofNat (10 ^ 480))
    (subConst (shiftChebAux 3 5 (Int.ofNat 12) 41 chebCoeffs [1] [3, 5] []) (3 * Int.ofNat (12 ^ 40)))

def targetRight : List Int :=
  polyScale (Int.ofNat (10 ^ 480))
    (subConst (shiftChebAux 5 1 (Int.ofNat 6) 41 chebCoeffs [1] [5, 1] []) (100000006 * Int.ofNat (6 ^ 40)))

/-- Kernel-checked L1 residual certificate on Left half 1 (x in [-1, -1/6]). -/
theorem cert_left1_exact :
    decide (l1Norm (polySub targetLeft1 prodLeft1) ≤ 3 * Int.ofNat (12 ^ 40) * Int.ofNat (10 ^ 480)) = true := by
  decide +kernel

/-- Kernel-checked L1 residual certificate on Left half 2 (x in [-1/6, 2/3]). -/
theorem cert_left2_exact :
    decide (l1Norm (polySub targetLeft2 prodLeft2) ≤ 3 * Int.ofNat (12 ^ 40) * Int.ofNat (10 ^ 480)) = true := by
  decide +kernel

/-- Kernel-checked L1 residual certificate on Right (x in [2/3, 1]). -/
theorem cert_right_exact :
    decide (l1Norm (polySub targetRight prodRight) ≤ 6 * Int.ofNat (6 ^ 40) * Int.ofNat (10 ^ 480)) = true := by
  decide +kernel

theorem rightRootsLin_le_neg_DEN : rightRootsLin.all (fun r => decide (r ≤ -DEN)) = true := by
  decide +kernel

-- =========================================================================
-- SECTION 4: Main Majorant Theorems Over ANY OrderedField F
-- =========================================================================

section MainTheorems

variable {F : Type} (K : OrderedField F)

/-- Exact degree-40 Chebyshev polynomial Q(x) = sum_{j=0}^{40} c_j T_j(x). -/
def evalQ (x : F) : F :=
  OrderedField.sumRange K 41 (fun j =>
    K.mul (OrderedField.ofInt K (chebCoeffs.getD j 0)) (chebT K j x))

/-- Exact degree-40 Chebyshev majorant P(D) = 10^{-8} Q(4D/3 - 1). -/
def evalP (D : F) : F :=
  K.div (evalQ K (K.sub (K.div (K.mul (OrderedField.ofNat K 4) D) (OrderedField.ofNat K 3)) K.one))
    (OrderedField.ofNat K 100000000)

private theorem evalPoly_buildQuadProd_nonneg (d : Int) (qs : List (Int × Int)) (v : F) :
    K.le K.zero (evalPoly K (buildQuadProd d qs) v) := by
  induction qs with
  | nil =>
    simp only [buildQuadProd, evalPoly, K.mul_zero, K.add_zero]
    exact OrderedField.ofInt_nonneg K (by omega)
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [buildQuadProd, evalPoly_mul K]
    exact K.mul_nonneg _ _ (evalPoly_quad_nonneg K d a b v) ih

private theorem evalPoly_buildLinProd_nonneg (d : Int) (hd : 0 < d) (ls : List Int)
    (hls : ls.all (fun r => decide (r ≤ -d)) = true)
    {v : F} (hv1 : K.le (K.neg K.one) v) :
    K.le K.zero (evalPoly K (buildLinProd d ls) v) := by
  induction ls with
  | nil =>
    simp only [buildLinProd, evalPoly, K.mul_zero, K.add_zero]
    exact OrderedField.ofInt_nonneg K (by omega)
  | cons r rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hls
    simp only [buildLinProd, evalPoly_mul K]
    exact K.mul_nonneg _ _ (evalPoly_lin_nonneg K d r hd hls.1 hv1) (ih hls.2)

private theorem evalPoly_subConst (p : List Int) (c : Int) (v : F) :
    evalPoly K (subConst p c) v = K.sub (evalPoly K p v) (OrderedField.ofInt K c) := by
  cases p with
  | nil =>
    simp only [subConst, evalPoly, K.mul_zero, K.add_zero, OrderedField.ofInt_neg K,
               K.sub_eq_add_neg, K.zero_add]
  | cons c0 cs =>
    simp only [subConst, evalPoly, OrderedField.ofInt_sub K, K.sub_eq_add_neg]
    rw [K.add_right_comm]

private theorem evalPoly_shiftCheb_41 (p q m : Int) (hm : 0 < m) (v : F) :
    evalPoly K (shiftChebAux p q m 41 chebCoeffs [1] [p, q] []) v =
    K.mul (OrderedField.pow K (OrderedField.ofInt K m) 40)
      (evalQ K (K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v))
                      (OrderedField.ofInt K m))) := by
  let M := OrderedField.ofInt K m
  have hMpos : K.lt K.zero M := OrderedField.ofInt_lt_ofInt K hm
  have hMne : M ≠ K.zero := K.ne_zero_of_pos hMpos
  have hs0 : evalPoly K [1] v = K.mul (OrderedField.pow K M 0)
      (chebT K 0 (K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v)) M)) := by
    simp only [evalPoly, OrderedField.pow, chebT, K.mul_zero, K.add_zero, K.one_mul]
    simp [OrderedField.ofInt, OrderedField.ofNat, K.zero_add]
  have hs1 : evalPoly K [p, q] v = K.mul (OrderedField.pow K M 1)
      (chebT K 1 (K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v)) M)) := by
    simp only [evalPoly, OrderedField.pow, chebT, K.mul_zero, K.add_zero, K.mul_one]
    rw [K.mul_div_cancel hMne, K.mul_comm v]
  rw [evalPoly_shiftChebAux K p q m hm v 41 0 chebCoeffs [1] [p, q] [] hs0 hs1]
  simp only [evalPoly, K.zero_add, Nat.zero_add]
  unfold evalQ
  rw [OrderedField.mul_sumRange K]
  apply OrderedField.sumRange_congr K
  intro j _
  rw [K.mul_left_comm (OrderedField.pow K M 40)]

private theorem interval_pos_of_factor_cert (p q : Int) (mNat : Nat) (hm : 0 < mNat)
    (shift margin totalShift : Int) (htot : totalShift = shift + margin)
    (prod tgt : List Int)
    (htgt_def : tgt = polyScale (Int.ofNat (10 ^ 480))
      (subConst (shiftChebAux p q (Int.ofNat mNat) 41 chebCoeffs [1] [p, q] [])
        (totalShift * Int.ofNat (mNat ^ 40))))
    (hprod_nn : ∀ {v : F}, K.le (K.neg K.one) v → K.le v K.one → K.le K.zero (evalPoly K prod v))
    (hcert : l1Norm (polySub tgt prod) ≤ margin * Int.ofNat (mNat ^ 40) * Int.ofNat (10 ^ 480))
    {v : F} (hv1 : K.le (K.neg K.one) v) (hv2 : K.le v K.one) :
    K.le (OrderedField.ofInt K shift)
      (evalQ K (K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v))
                      (OrderedField.ofInt K (Int.ofNat mNat)))) := by
  let m : Int := Int.ofNat mNat
  let x := K.div (K.add (OrderedField.ofInt K p) (K.mul (OrderedField.ofInt K q) v)) (OrderedField.ofInt K m)
  let M := OrderedField.ofInt K m
  let S := OrderedField.ofInt K (Int.ofNat (10 ^ 480))
  let m40 := Int.ofNat (mNat ^ 40)
  let diff := polySub tgt prod
  have hm_int : 0 < m := Int.ofNat_lt.mpr hm
  have hMpos : K.lt K.zero M := OrderedField.ofInt_lt_ofInt K hm_int
  have hM40pos : K.lt K.zero (OrderedField.pow K M 40) := OrderedField.pow_pos K hMpos 40
  have hSpos : K.lt K.zero S := by
    have hp : ∀ n : Nat, 0 < 10 ^ n := fun n => by
      induction n with
      | zero => omega
      | succ k ihk => rw [Nat.pow_succ]; omega
    exact OrderedField.ofNat_pos K (hp 480)
  have hSMpos : K.lt K.zero (K.mul S (OrderedField.pow K M 40)) := K.mul_pos hSpos hM40pos
  have hm40_eq : OrderedField.ofInt K m40 = OrderedField.pow K M 40 := by
    show OrderedField.ofInt K (Int.ofNat (mNat ^ 40)) = OrderedField.pow K (OrderedField.ofInt K (Int.ofNat mNat)) 40
    rw [OrderedField.ofInt_ofNat K, OrderedField.ofInt_ofNat K, OrderedField.ofNat_pow K]
  have hdiff_lo : K.le (K.neg (OrderedField.ofInt K (margin * m40 * Int.ofNat (10 ^ 480))))
      (evalPoly K diff v) :=
    K.le_trans _ _ _ (K.neg_le_neg (OrderedField.ofInt_le_ofInt K hcert))
      (evalPoly_l1_bound K diff hv1 hv2).1
  have hprod0 := hprod_nn hv1 hv2
  have htgt_eq : evalPoly K tgt v = K.add (evalPoly K prod v) (evalPoly K diff v) := by
    rw [evalPoly_sub K, K.add_comm, K.sub_add_cancel]
  have htgt_lo : K.le (K.neg (OrderedField.ofInt K (margin * m40 * Int.ofNat (10 ^ 480))))
      (evalPoly K tgt v) := by
    rw [htgt_eq]
    have h := K.add_le_add hprod0 hdiff_lo
    rw [K.zero_add] at h
    exact h
  have htgt_val : evalPoly K tgt v =
      K.sub (K.mul (K.mul S (OrderedField.pow K M 40)) (K.sub (evalQ K x) (OrderedField.ofInt K shift)))
            (OrderedField.ofInt K (margin * m40 * Int.ofNat (10 ^ 480))) := by
    rw [htgt_def, htot, evalPoly_scale K, evalPoly_subConst K, evalPoly_shiftCheb_41 K p q m hm_int v]
    rw [OrderedField.ofInt_mul K, OrderedField.ofInt_mul K, OrderedField.ofInt_mul K,
        OrderedField.ofInt_add K, hm40_eq]
    rw [K.mul_sub, K.mul_sub, K.add_mul, K.mul_add]
    rw [K.mul_assoc S (OrderedField.pow K M 40),
        K.mul_assoc S (OrderedField.pow K M 40),
        K.mul_comm (OrderedField.ofInt K shift) (OrderedField.pow K M 40),
        K.mul_comm (K.mul (OrderedField.ofInt K margin) (OrderedField.pow K M 40)) S]
    rw [K.sub_eq_add_neg, K.sub_eq_add_neg, K.sub_eq_add_neg, K.neg_add, ← K.add_assoc]
  rw [htgt_val] at htgt_lo
  have hnonneg : K.le K.zero
      (K.mul (K.mul S (OrderedField.pow K M 40)) (K.sub (evalQ K x) (OrderedField.ofInt K shift))) := by
    have h := K.add_le_add_right (OrderedField.ofInt K (margin * m40 * Int.ofNat (10 ^ 480))) htgt_lo
    rw [K.neg_add_cancel, K.sub_add_cancel] at h
    exact h
  apply K.le_of_sub_nonneg
  apply K.le_of_mul_le_mul_pos hSMpos
  rw [K.zero_mul, K.mul_comm]
  exact hnonneg

theorem evalQ_nonneg_left1 {x : F}
    (hx1 : K.le (K.neg K.one) x)
    (hx2 : K.le x (K.neg (K.div K.one (OrderedField.ofNat K 6)))) :
    K.le K.zero (evalQ K x) := by
  -- Set v = (12*x + 7) / 5 in [-1, 1], then (-7 + 5*v) / 12 = x
  have h5pos : K.lt K.zero (OrderedField.ofNat K 5) := OrderedField.ofNat_pos K (Nat.succ_pos 4)
  have h5ne : OrderedField.ofNat K 5 ≠ K.zero := K.ne_zero_of_pos h5pos
  have h6pos : K.lt K.zero (OrderedField.ofNat K 6) := OrderedField.ofNat_pos K (Nat.succ_pos 5)
  have h6ne : OrderedField.ofNat K 6 ≠ K.zero := K.ne_zero_of_pos h6pos
  have h12pos : K.lt K.zero (OrderedField.ofNat K 12) := OrderedField.ofNat_pos K (Nat.succ_pos 11)
  have h12ne : OrderedField.ofNat K 12 ≠ K.zero := K.ne_zero_of_pos h12pos
  let v := K.div (K.add (K.mul (OrderedField.ofNat K 12) x) (OrderedField.ofNat K 7)) (OrderedField.ofNat K 5)
  have hv1 : K.le (K.neg K.one) v := by
    apply K.le_of_mul_le_mul_pos h5pos
    rw [K.div_mul_cancel h5ne, K.neg_mul, K.one_mul]
    have h12x := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h12pos) hx1
    rw [K.mul_neg, K.mul_one] at h12x
    have hadd := K.add_le_add_right (OrderedField.ofNat K 7) h12x
    have hnum : K.add (K.neg (OrderedField.ofNat K 12)) (OrderedField.ofNat K 7) =
        K.neg (OrderedField.ofNat K 5) := by
      have h12 : OrderedField.ofNat K 12 = K.add (OrderedField.ofNat K 5) (OrderedField.ofNat K 7) := by
        rw [← OrderedField.ofNat_add K]
      rw [h12, K.neg_add, K.add_assoc, K.neg_add_cancel, K.add_zero]
    rw [hnum] at hadd
    exact hadd
  have hv2 : K.le v K.one := by
    apply K.le_of_mul_le_mul_pos h5pos
    rw [K.div_mul_cancel h5ne, K.one_mul]
    have h12x := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h12pos) hx2
    have h126 : K.mul (OrderedField.ofNat K 12) (K.neg (K.div K.one (OrderedField.ofNat K 6))) =
        K.neg (OrderedField.ofNat K 2) := by
      have h12 : OrderedField.ofNat K 12 = K.mul (OrderedField.ofNat K 2) (OrderedField.ofNat K 6) := by
        rw [← OrderedField.ofNat_mul K]
      rw [K.mul_neg, h12, K.mul_assoc, K.mul_div_cancel h6ne, K.mul_one]
    rw [h126] at h12x
    have hadd := K.add_le_add_right (OrderedField.ofNat K 7) h12x
    have hnum : K.add (K.neg (OrderedField.ofNat K 2)) (OrderedField.ofNat K 7) =
        OrderedField.ofNat K 5 := by
      have h7 : OrderedField.ofNat K 7 = K.add (OrderedField.ofNat K 2) (OrderedField.ofNat K 5) := by
        rw [← OrderedField.ofNat_add K]
      rw [h7, ← K.add_assoc, K.neg_add_cancel, K.zero_add]
    rw [hnum] at hadd
    exact hadd
  have hx_eq : K.div (K.add (OrderedField.ofInt K pLeft1) (K.mul (OrderedField.ofInt K 5) v))
      (OrderedField.ofInt K (Int.ofNat 12)) = x := by
    have h5v : K.mul (OrderedField.ofInt K 5) v =
        K.add (K.mul (OrderedField.ofNat K 12) x) (OrderedField.ofNat K 7) := K.mul_div_cancel h5ne
    have hm7 : OrderedField.ofInt K pLeft1 = K.neg (OrderedField.ofNat K 7) := rfl
    have h12i : OrderedField.ofInt K (Int.ofNat 12) = OrderedField.ofNat K 12 := rfl
    rw [h5v, hm7, h12i]
    rw [K.add_comm (K.neg (OrderedField.ofNat K 7)), K.add_assoc, K.add_neg_cancel, K.add_zero]
    unfold OrderedField.div
    rw [K.mul_comm (OrderedField.ofNat K 12) x, K.mul_assoc, K.mul_inv_cancel _ h12ne, K.mul_one]
  have hcert : l1Norm (polySub targetLeft1 prodLeft1) ≤
      3 * Int.ofNat (12 ^ 40) * Int.ofNat (10 ^ 480) := of_decide_eq_true cert_left1_exact
  have hprod_nn : ∀ {w : F}, K.le (K.neg K.one) w → K.le w K.one → K.le K.zero (evalPoly K prodLeft1 w) := by
    intro w _ _
    unfold prodLeft1
    rw [evalPoly_scale K]
    have hlead : 0 ≤ (35250 : Int) * Int.ofNat (2 ^ 39) * Int.ofNat (5 ^ 40) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    exact K.mul_nonneg _ _ (OrderedField.ofInt_nonneg K hlead)
      (evalPoly_buildQuadProd_nonneg K DEN left1Quads w)
  have hres := interval_pos_of_factor_cert K pLeft1 5 12 (Nat.succ_pos 11) 0 3 3 rfl prodLeft1 targetLeft1 targetLeft1_def hprod_nn hcert hv1 hv2
  rw [hx_eq] at hres
  exact hres

theorem evalQ_nonneg_left2 {x : F}
    (hx1 : K.le (K.neg (K.div K.one (OrderedField.ofNat K 6))) x)
    (hx2 : K.le x (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3))) :
    K.le K.zero (evalQ K x) := by
  have h5pos : K.lt K.zero (OrderedField.ofNat K 5) := OrderedField.ofNat_pos K (by omega)
  have h5ne : OrderedField.ofNat K 5 ≠ K.zero := K.ne_zero_of_pos h5pos
  have h6pos : K.lt K.zero (OrderedField.ofNat K 6) := OrderedField.ofNat_pos K (by omega)
  have h6ne : OrderedField.ofNat K 6 ≠ K.zero := K.ne_zero_of_pos h6pos
  have h3pos : K.lt K.zero (OrderedField.ofNat K 3) := OrderedField.ofNat_pos K (by omega)
  have h3ne : OrderedField.ofNat K 3 ≠ K.zero := K.ne_zero_of_pos h3pos
  have h12pos : K.lt K.zero (OrderedField.ofNat K 12) := OrderedField.ofNat_pos K (by omega)
  have h12ne : OrderedField.ofNat K 12 ≠ K.zero := K.ne_zero_of_pos h12pos
  let v := K.div (K.sub (K.mul (OrderedField.ofNat K 12) x) (OrderedField.ofNat K 3)) (OrderedField.ofNat K 5)
  have hv1 : K.le (K.neg K.one) v := by
    apply K.le_of_mul_le_mul_pos h5pos
    rw [K.div_mul_cancel h5ne, K.neg_mul, K.one_mul]
    have h12x := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h12pos) hx1
    have h126 : K.mul (OrderedField.ofNat K 12) (K.neg (K.div K.one (OrderedField.ofNat K 6))) =
        K.neg (OrderedField.ofNat K 2) := by
      have h12 : OrderedField.ofNat K 12 = K.mul (OrderedField.ofNat K 2) (OrderedField.ofNat K 6) := by
        rw [← OrderedField.ofNat_mul K]
      rw [K.mul_neg, h12, K.mul_assoc, K.mul_div_cancel h6ne, K.mul_one]
    rw [h126] at h12x
    have hsub := K.add_le_add_right (K.neg (OrderedField.ofNat K 3)) h12x
    rw [← K.neg_add, ← OrderedField.ofNat_add K, ← K.sub_eq_add_neg] at hsub
    exact hsub
  have hv2 : K.le v K.one := by
    apply K.le_of_mul_le_mul_pos h5pos
    rw [K.div_mul_cancel h5ne, K.one_mul]
    have h12x := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h12pos) hx2
    have h123 : K.mul (OrderedField.ofNat K 12) (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3)) =
        OrderedField.ofNat K 8 := by
      have h12 : OrderedField.ofNat K 12 = K.mul (OrderedField.ofNat K 4) (OrderedField.ofNat K 3) := by
        rw [← OrderedField.ofNat_mul K]
      rw [h12, K.mul_assoc, K.mul_div_cancel h3ne, ← OrderedField.ofNat_mul K]
    rw [h123] at h12x
    have hsub := K.add_le_add_right (K.neg (OrderedField.ofNat K 3)) h12x
    rw [← K.sub_eq_add_neg] at hsub
    have h83 : K.add (OrderedField.ofNat K 8) (K.neg (OrderedField.ofNat K 3)) = OrderedField.ofNat K 5 := by
      have h8 : OrderedField.ofNat K 8 = K.add (OrderedField.ofNat K 5) (OrderedField.ofNat K 3) := by
        rw [← OrderedField.ofNat_add K]
      rw [h8, K.add_assoc, K.add_neg_cancel, K.add_zero]
    rw [h83] at hsub
    exact hsub
  have hx_eq : K.div (K.add (OrderedField.ofInt K 3) (K.mul (OrderedField.ofInt K 5) v))
      (OrderedField.ofInt K (Int.ofNat 12)) = x := by
    have h5v : K.mul (OrderedField.ofInt K 5) v =
        K.sub (K.mul (OrderedField.ofNat K 12) x) (OrderedField.ofNat K 3) := K.mul_div_cancel h5ne
    have h3i : OrderedField.ofInt K 3 = OrderedField.ofNat K 3 := rfl
    have h12i : OrderedField.ofInt K (Int.ofNat 12) = OrderedField.ofNat K 12 := rfl
    rw [h5v, h3i, h12i, K.add_comm (OrderedField.ofNat K 3), K.sub_add_cancel]
    unfold OrderedField.div
    rw [K.mul_comm (OrderedField.ofNat K 12) x, K.mul_assoc, K.mul_inv_cancel _ h12ne, K.mul_one]
  have hcert : l1Norm (polySub targetLeft2 prodLeft2) ≤
      3 * Int.ofNat (12 ^ 40) * Int.ofNat (10 ^ 480) := of_decide_eq_true cert_left2_exact
  have hprod_nn : ∀ {w : F}, K.le (K.neg K.one) w → K.le w K.one → K.le K.zero (evalPoly K prodLeft2 w) := by
    intro w _ _
    unfold prodLeft2
    rw [evalPoly_scale K]
    have hlead : 0 ≤ (35250 : Int) * Int.ofNat (2 ^ 39) * Int.ofNat (5 ^ 40) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    exact K.mul_nonneg _ _ (OrderedField.ofInt_nonneg K hlead)
      (evalPoly_buildQuadProd_nonneg K DEN left2Quads w)
  have hres := interval_pos_of_factor_cert K 3 5 12 (by omega) 0 3 3 rfl prodLeft2 targetLeft2 rfl hprod_nn hcert hv1 hv2
  rw [hx_eq] at hres
  exact hres

theorem evalQ_ge_1e8_right {x : F}
    (hx1 : K.le (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3)) x)
    (hx2 : K.le x K.one) :
    K.le (OrderedField.ofNat K 100000000) (evalQ K x) := by
  have h3pos : K.lt K.zero (OrderedField.ofNat K 3) := OrderedField.ofNat_pos K (by omega)
  have h3ne : OrderedField.ofNat K 3 ≠ K.zero := K.ne_zero_of_pos h3pos
  have h6pos : K.lt K.zero (OrderedField.ofNat K 6) := OrderedField.ofNat_pos K (by omega)
  have h6ne : OrderedField.ofNat K 6 ≠ K.zero := K.ne_zero_of_pos h6pos
  let v := K.sub (K.mul (OrderedField.ofNat K 6) x) (OrderedField.ofNat K 5)
  have hv1 : K.le (K.neg K.one) v := by
    have h6x := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h6pos) hx1
    have h63 : K.mul (OrderedField.ofNat K 6) (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3)) =
        OrderedField.ofNat K 4 := by
      have h6 : OrderedField.ofNat K 6 = K.mul (OrderedField.ofNat K 2) (OrderedField.ofNat K 3) := by
        rw [← OrderedField.ofNat_mul K]
      rw [h6, K.mul_assoc, K.mul_div_cancel h3ne, ← OrderedField.ofNat_mul K]
    rw [h63] at h6x
    have hsub := K.add_le_add_right (K.neg (OrderedField.ofNat K 5)) h6x
    have h45 : K.add (OrderedField.ofNat K 4) (K.neg (OrderedField.ofNat K 5)) = K.neg K.one := by
      have h5 : OrderedField.ofNat K 5 = K.add (OrderedField.ofNat K 4) K.one := rfl
      rw [h5, K.neg_add, ← K.add_assoc, K.add_neg_cancel, K.zero_add]
    rw [h45, ← K.sub_eq_add_neg] at hsub
    exact hsub
  have hv2 : K.le v K.one := by
    have h6x := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h6pos) hx2
    rw [K.mul_one] at h6x
    have hsub := K.add_le_add_right (K.neg (OrderedField.ofNat K 5)) h6x
    rw [← K.sub_eq_add_neg] at hsub
    have h65 : K.add (OrderedField.ofNat K 6) (K.neg (OrderedField.ofNat K 5)) = K.one := by
      have h6 : OrderedField.ofNat K 6 = K.add (OrderedField.ofNat K 5) K.one := rfl
      rw [h6, K.add_comm (OrderedField.ofNat K 5) K.one, K.add_assoc, K.add_neg_cancel, K.add_zero]
    rw [h65] at hsub
    exact hsub
  have hx_eq : K.div (K.add (OrderedField.ofInt K 5) (K.mul (OrderedField.ofInt K 1) v))
      (OrderedField.ofInt K (Int.ofNat 6)) = x := by
    have h1 : OrderedField.ofInt K 1 = K.one := by simp [OrderedField.ofInt, OrderedField.ofNat, K.zero_add]
    have h5i : OrderedField.ofInt K 5 = OrderedField.ofNat K 5 := rfl
    have h6i : OrderedField.ofInt K (Int.ofNat 6) = OrderedField.ofNat K 6 := rfl
    rw [h1, K.one_mul, h5i, h6i, K.add_comm (OrderedField.ofNat K 5), K.sub_add_cancel]
    unfold OrderedField.div
    rw [K.mul_comm (OrderedField.ofNat K 6) x, K.mul_assoc, K.mul_inv_cancel _ h6ne, K.mul_one]
  have hcert : l1Norm (polySub targetRight prodRight) ≤
      6 * Int.ofNat (6 ^ 40) * Int.ofNat (10 ^ 480) := of_decide_eq_true cert_right_exact
  have hprod_nn : ∀ {w : F}, K.le (K.neg K.one) w → K.le w K.one → K.le K.zero (evalPoly K prodRight w) := by
    intro w hw1 _
    unfold prodRight
    rw [evalPoly_scale K, evalPoly_mul K]
    have hlead : 0 ≤ (35250 : Int) * Int.ofNat (2 ^ 39) :=
      Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    exact K.mul_nonneg _ _ (OrderedField.ofInt_nonneg K hlead)
      (K.mul_nonneg _ _ (evalPoly_buildQuadProd_nonneg K DEN rightRootsQuad w)
        (evalPoly_buildLinProd_nonneg K DEN (by decide) rightRootsLin rightRootsLin_le_neg_DEN hw1))
  have hres := interval_pos_of_factor_cert K 5 1 6 (by omega) 100000000 6 100000006 rfl prodRight targetRight rfl hprod_nn hcert hv1 hv2
  rw [hx_eq] at hres
  exact hres

/-- Theorem 1: P(D) >= 0 for ALL D in [0, 5/4] (x = 4D/3 - 1 in [-1, 2/3]). -/
theorem thm_01_majorant_nonneg_left {D : F}
    (hD0 : K.le K.zero D)
    (hD1 : K.le D (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 4))) :
    K.le K.zero (evalP K D) := by
  have h3pos : K.lt K.zero (OrderedField.ofNat K 3) := OrderedField.ofNat_pos K (by omega)
  have h4pos : K.lt K.zero (OrderedField.ofNat K 4) := OrderedField.ofNat_pos K (by omega)
  have h4ne : OrderedField.ofNat K 4 ≠ K.zero := K.ne_zero_of_pos h4pos
  have h3ne : OrderedField.ofNat K 3 ≠ K.zero := K.ne_zero_of_pos h3pos
  have h1e8pos : K.lt K.zero (OrderedField.ofNat K 100000000) := OrderedField.ofNat_pos K (by omega)
  let x := K.sub (K.div (K.mul (OrderedField.ofNat K 4) D) (OrderedField.ofNat K 3)) K.one
  have hx1 : K.le (K.neg K.one) x := by
    have hnn : K.le K.zero (K.div (K.mul (OrderedField.ofNat K 4) D) (OrderedField.ofNat K 3)) :=
      K.div_nonneg (K.mul_nonneg _ _ (K.le_of_lt _ _ h4pos) hD0) h3pos
    have h := K.add_le_add_right (K.neg K.one) hnn
    rw [K.zero_add, ← K.sub_eq_add_neg] at h
    exact h
  have hx2 : K.le x (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3)) := by
    have h4D : K.le (K.mul (OrderedField.ofNat K 4) D) (OrderedField.ofNat K 5) := by
      have h := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h4pos) hD1
      rw [K.mul_div_cancel h4ne] at h; exact h
    have hd := K.div_le_div_of_pos h3pos h4D
    have hsub := K.add_le_add_right (K.neg K.one) hd
    have h53 : K.add (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 3)) (K.neg K.one) =
        K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3) := by
      apply K.add_left_cancel (c := K.one)
      rw [K.add_comm K.one (K.add _ _), K.add_assoc, K.neg_add_cancel, K.add_zero]
      have h13 : K.one = K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 3) := by
        unfold OrderedField.div; exact (K.mul_inv_cancel _ h3ne).symm
      rw [h13]
      unfold OrderedField.div
      rw [← K.add_mul, ← OrderedField.ofNat_add K]
    rw [h53, ← K.sub_eq_add_neg] at hsub
    exact hsub
  have hQnn : K.le K.zero (evalQ K x) := by
    rcases K.lt_trichotomy x (K.neg (K.div K.one (OrderedField.ofNat K 6))) with hlt | heq | hgt
    · exact evalQ_nonneg_left1 K hx1 (K.le_of_lt _ _ hlt)
    · exact evalQ_nonneg_left1 K hx1 (heq ▸ K.le_refl _)
    · exact evalQ_nonneg_left2 K (K.le_of_lt _ _ hgt) hx2
  exact K.div_nonneg hQnn h1e8pos

/-- Theorem 2: P(D) >= 1 for ALL D in [5/4, 3/2] (x = 4D/3 - 1 in [2/3, 1]). -/
theorem thm_02_majorant_ge_one_right {D : F}
    (hD1 : K.le (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 4)) D)
    (hD2 : K.le D (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 2))) :
    K.le K.one (evalP K D) := by
  have h2pos : K.lt K.zero (OrderedField.ofNat K 2) := OrderedField.ofNat_pos K (by omega)
  have h2ne : OrderedField.ofNat K 2 ≠ K.zero := K.ne_zero_of_pos h2pos
  have h3pos : K.lt K.zero (OrderedField.ofNat K 3) := OrderedField.ofNat_pos K (by omega)
  have h3ne : OrderedField.ofNat K 3 ≠ K.zero := K.ne_zero_of_pos h3pos
  have h4pos : K.lt K.zero (OrderedField.ofNat K 4) := OrderedField.ofNat_pos K (by omega)
  have h4ne : OrderedField.ofNat K 4 ≠ K.zero := K.ne_zero_of_pos h4pos
  have h1e8pos : K.lt K.zero (OrderedField.ofNat K 100000000) := OrderedField.ofNat_pos K (by omega)
  have h1e8ne : OrderedField.ofNat K 100000000 ≠ K.zero := K.ne_zero_of_pos h1e8pos
  let x := K.sub (K.div (K.mul (OrderedField.ofNat K 4) D) (OrderedField.ofNat K 3)) K.one
  have hx1 : K.le (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3)) x := by
    have h4D : K.le (OrderedField.ofNat K 5) (K.mul (OrderedField.ofNat K 4) D) := by
      have h := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h4pos) hD1
      rw [K.mul_div_cancel h4ne] at h; exact h
    have hd := K.div_le_div_of_pos h3pos h4D
    have hsub := K.add_le_add_right (K.neg K.one) hd
    have h53 : K.add (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 3)) (K.neg K.one) =
        K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3) := by
      apply K.add_left_cancel (c := K.one)
      rw [K.add_comm K.one (K.add _ _), K.add_assoc, K.neg_add_cancel, K.add_zero]
      have h13 : K.one = K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 3) := by
        unfold OrderedField.div; exact (K.mul_inv_cancel _ h3ne).symm
      rw [h13]
      unfold OrderedField.div
      rw [← K.add_mul, ← OrderedField.ofNat_add K]
    rw [h53, ← K.sub_eq_add_neg] at hsub
    exact hsub
  have hx2 : K.le x K.one := by
    have h4D : K.le (K.mul (OrderedField.ofNat K 4) D) (OrderedField.ofNat K 6) := by
      have h := K.mul_le_mul_of_nonneg_left (K.le_of_lt _ _ h4pos) hD2
      have h43 : K.mul (OrderedField.ofNat K 4) (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 2)) =
          OrderedField.ofNat K 6 := by
        have h4 : OrderedField.ofNat K 4 = K.mul (OrderedField.ofNat K 2) (OrderedField.ofNat K 2) := by
          rw [← OrderedField.ofNat_mul K]
        rw [h4, K.mul_assoc, K.mul_div_cancel h2ne, ← OrderedField.ofNat_mul K]
      rw [h43] at h; exact h
    have hd := K.div_le_div_of_pos h3pos h4D
    have h63 : K.div (OrderedField.ofNat K 6) (OrderedField.ofNat K 3) = OrderedField.ofNat K 2 := by
      have h6 : OrderedField.ofNat K 6 = K.mul (OrderedField.ofNat K 2) (OrderedField.ofNat K 3) := by
        rw [← OrderedField.ofNat_mul K]
      unfold OrderedField.div
      rw [h6, K.mul_assoc, K.mul_inv_cancel _ h3ne, K.mul_one]
    rw [h63] at hd
    have hsub := K.add_le_add_right (K.neg K.one) hd
    rw [← K.sub_eq_add_neg] at hsub
    have h21 : K.add (OrderedField.ofNat K 2) (K.neg K.one) = K.one := by
      have h2 : OrderedField.ofNat K 2 = K.add K.one K.one := by simp [OrderedField.ofNat, K.zero_add]
      rw [h2, K.add_assoc, K.add_neg_cancel, K.add_zero]
    rw [h21] at hsub
    exact hsub
  have hQge := evalQ_ge_1e8_right K hx1 hx2
  have hdiv := K.div_le_div_of_pos h1e8pos hQge
  have h1eq : K.div (OrderedField.ofNat K 100000000) (OrderedField.ofNat K 100000000) = K.one := by
    unfold OrderedField.div; exact K.mul_inv_cancel _ h1e8ne
  rw [h1eq] at hdiv
  exact hdiv

/-- Theorem 3: Pointwise indicator domination on the entire SU(3) defect domain [0, 3/2]. -/
theorem thm_03_majorant_dominates_indicator {D : F}
    (hD0 : K.le K.zero D)
    (hD2 : K.le D (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 2))) :
    K.le K.zero (evalP K D) ∧
    (K.le (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 4)) D → K.le K.one (evalP K D)) := by
  constructor
  · rcases K.lt_trichotomy D (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 4)) with hlt | heq | hgt
    · exact thm_01_majorant_nonneg_left K hD0 (K.le_of_lt _ _ hlt)
    · exact thm_01_majorant_nonneg_left K hD0 (heq ▸ K.le_refl _)
    · exact K.le_trans _ _ _ (K.le_of_lt _ _ K.zero_lt_one)
        (thm_02_majorant_ge_one_right K (K.le_of_lt _ _ hgt) hD2)
  · intro hge
    exact thm_02_majorant_ge_one_right K hge hD2

-- =========================================================================
-- SECTION 5: Paper #573 Exact Threshold & Boltzmann Floor (96 * e^{-7.5} > 0.053)
-- =========================================================================

/-- Theorem 4: Exact Wave 9 / Paper #573 3-channel unit-disk threshold at beta = 6:
    e_3(6) = (1 + 11/18)(1 + 1/12)(1 + 1/90) - 1 = 14867/19440,
    p_block_max = (1 - e_3(6)) / 7 = 4573/136080 > 0.0336052,
    q_plaq_max  = p_block_max / 96 = 4573/13063680 > 0.00035005. -/
theorem thm_04_paper573_exact_3ch_threshold :
    (29 * 13 * 91 - 18 * 12 * 90 = 14867) ∧
    (18 * 12 * 90 = 19440) ∧
    (19440 - 14867 = 4573) ∧
    (19440 * 7 = 136080) ∧
    (136080 * 96 = 13063680) ∧
    (336052 * 136080 < 4573 * 10000000) ∧
    (35005 * 13063680 < 4573 * 100000000) := by
  decide

private theorem exp_nat_mul {exp : F → F} (E : ExpLaw K exp) (x : F) :
    ∀ n : Nat, exp (K.mul (OrderedField.ofNat K n) x) = OrderedField.pow K (exp x) n
  | 0 => by simp only [OrderedField.ofNat, OrderedField.pow, K.zero_mul, E.exp_zero]
  | n + 1 => by
    simp only [OrderedField.ofNat, OrderedField.pow, K.add_mul, K.one_mul, E.exp_add]
    rw [exp_nat_mul E x n, K.mul_comm]

/-- Theorem 5: Paper #573 Boltzmann floor at beta = 6, delta = 5/4:
    336052/10^7 < 4573/136080 < 53/1000 < 96 * exp(-15/2). -/
theorem thm_05_paper573_boltzmann_floor_exceeds_target {exp : F → F} (E : ExpLaw K exp) :
    K.lt (K.div (OrderedField.ofNat K 336052) (OrderedField.ofNat K 10000000))
         (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)) ∧
    K.lt (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080))
         (K.div (OrderedField.ofNat K 53) (OrderedField.ofNat K 1000)) ∧
    K.lt (K.div (OrderedField.ofNat K 53) (OrderedField.ofNat K 1000))
         (K.mul (OrderedField.ofNat K 96)
           (exp (K.neg (K.div (OrderedField.ofNat K 15) (OrderedField.ofNat K 2))))) := by
  have h1000 : K.lt K.zero (OrderedField.ofNat K 1000) := OrderedField.ofNat_pos K (by omega)
  have h10000 : K.lt K.zero (OrderedField.ofNat K 10000) := OrderedField.ofNat_pos K (by omega)
  have h10000ne : OrderedField.ofNat K 10000 ≠ K.zero := K.ne_zero_of_pos h10000
  have h1e7 : K.lt K.zero (OrderedField.ofNat K 10000000) := OrderedField.ofNat_pos K (by omega)
  have h136 : K.lt K.zero (OrderedField.ofNat K 136080) := OrderedField.ofNat_pos K (by omega)
  have h2pos : K.lt K.zero (OrderedField.ofNat K 2) := OrderedField.ofNat_pos K (by omega)
  have h2ne : OrderedField.ofNat K 2 ≠ K.zero := K.ne_zero_of_pos h2pos
  constructor
  · apply K.lt_of_mul_lt_mul_pos (K.mul_pos h1e7 h136)
    rw [← K.mul_assoc, K.div_mul_cancel (K.ne_zero_of_pos h1e7)]
    rw [K.mul_comm (OrderedField.ofNat K 10000000), ← K.mul_assoc,
        K.div_mul_cancel (K.ne_zero_of_pos h136), ← OrderedField.ofNat_mul K, ← OrderedField.ofNat_mul K]
    exact OrderedField.ofNat_lt_ofNat K (by decide)
  constructor
  · apply K.lt_of_mul_lt_mul_pos (K.mul_pos h136 h1000)
    rw [← K.mul_assoc, K.div_mul_cancel (K.ne_zero_of_pos h136)]
    rw [K.mul_comm (OrderedField.ofNat K 136080), ← K.mul_assoc,
        K.div_mul_cancel (K.ne_zero_of_pos h1000), ← OrderedField.ofNat_mul K, ← OrderedField.ofNat_mul K]
    exact OrderedField.ofNat_lt_ofNat K (by decide)
  · -- Prove 53/1000 < 96 * exp(-15/2) <=> 53 * exp(15/2) < 96000 <=> (53 * exp(15/2))^2 < 96000^2
    let half15 := K.div (OrderedField.ofNat K 15) (OrderedField.ofNat K 2)
    have hexp_pos : K.lt K.zero (exp half15) := E.exp_pos half15
    have hexp_inv : K.mul (exp (K.neg half15)) (exp half15) = K.one := by
      rw [← E.exp_add, K.neg_add_cancel, E.exp_zero]
    -- Show exp(15/2)^2 = exp(15) = exp(1)^15
    have hsq : K.mul (exp half15) (exp half15) = OrderedField.pow K (exp K.one) 15 := by
      rw [← E.exp_add]
      have h15 : K.add half15 half15 = K.mul (OrderedField.ofNat K 15) K.one := by
        have h2 : OrderedField.ofNat K 2 = K.add K.one K.one := by simp [OrderedField.ofNat, K.zero_add]
        have h2h : K.mul (OrderedField.ofNat K 2) half15 = OrderedField.ofNat K 15 :=
          K.mul_div_cancel h2ne
        rw [h2, K.add_mul, K.one_mul] at h2h
        rw [h2h, K.mul_one]
      rw [h15, exp_nat_mul K E K.one 15]
    -- From exp(1) < 27183/10000, deduce exp(1)^15 < (27183/10000)^15
    have hpow15 : K.lt (OrderedField.pow K (exp K.one) 15)
        (K.div (OrderedField.pow K (OrderedField.ofNat K 27183) 15)
               (OrderedField.pow K (OrderedField.ofNat K 10000) 15)) := by
      have h := OrderedField.pow_lt_pow_of_pos K (E.exp_pos K.one) E.exp_one_upper (n := 15) (by omega)
      have hdivpow : OrderedField.pow K (K.div (OrderedField.ofNat K 27183) (OrderedField.ofNat K 10000)) 15 =
          K.div (OrderedField.pow K (OrderedField.ofNat K 27183) 15)
                (OrderedField.pow K (OrderedField.ofNat K 10000) 15) := by
        unfold OrderedField.div
        rw [OrderedField.pow_mul_distrib K]
        congr 1
        have hinv : ∀ n, OrderedField.pow K (K.inv (OrderedField.ofNat K 10000)) n =
            K.inv (OrderedField.pow K (OrderedField.ofNat K 10000) n) := by
          intro n
          have hpn : OrderedField.pow K (OrderedField.ofNat K 10000) n ≠ K.zero :=
            K.ne_zero_of_pos (OrderedField.pow_pos K h10000 n)
          have hm : K.mul (OrderedField.pow K (OrderedField.ofNat K 10000) n)
              (OrderedField.pow K (K.inv (OrderedField.ofNat K 10000)) n) = K.one := by
            rw [← OrderedField.pow_mul_distrib K, K.mul_inv_cancel _ h10000ne]
            clear hpn; induction n with
            | zero => rfl
            | succ k ihk => simp only [OrderedField.pow, K.one_mul, ihk]
          have h2 := congrArg (fun z => K.mul (K.inv (OrderedField.pow K (OrderedField.ofNat K 10000) n)) z) hm
          rw [← K.mul_assoc, K.mul_comm (K.inv _) _, K.mul_inv_cancel _ hpn, K.one_mul, K.mul_one] at h2
          exact h2
        exact hinv 15
      rw [← hdivpow]
      exact h
    -- Integer inequality: 53^2 * 27183^15 < 96000^2 * 10000^15
    have hint : 53 * 53 * (27183 ^ 15) < 96000 * 96000 * (10000 ^ 15) := by decide +kernel
    have h10p15 : K.lt K.zero (OrderedField.pow K (OrderedField.ofNat K 10000) 15) :=
      OrderedField.pow_pos K h10000 15
    have h53sq : K.lt K.zero (OrderedField.ofNat K (53 * 53)) := OrderedField.ofNat_pos K (by omega)
    have hlt_sq : K.lt (K.mul (K.mul (OrderedField.ofNat K 53) (exp half15))
                              (K.mul (OrderedField.ofNat K 53) (exp half15)))
                       (K.mul (OrderedField.ofNat K 96000) (OrderedField.ofNat K 96000)) := by
      have hlhs : K.mul (K.mul (OrderedField.ofNat K 53) (exp half15))
                        (K.mul (OrderedField.ofNat K 53) (exp half15)) =
          K.mul (OrderedField.ofNat K (53 * 53)) (OrderedField.pow K (exp K.one) 15) := by
        rw [OrderedField.ofNat_mul K, ← hsq, K.mul_assoc (OrderedField.ofNat K 53),
            K.mul_left_comm (exp half15) (OrderedField.ofNat K 53), ← K.mul_assoc]
      rw [hlhs]
      have hstep1 := K.mul_lt_mul_of_pos_left _ _ _ h53sq hpow15
      have hstep2 : K.lt (K.mul (OrderedField.ofNat K (53 * 53))
            (K.div (OrderedField.pow K (OrderedField.ofNat K 27183) 15)
                   (OrderedField.pow K (OrderedField.ofNat K 10000) 15)))
          (K.mul (OrderedField.ofNat K 96000) (OrderedField.ofNat K 96000)) := by
        apply K.lt_of_mul_lt_mul_pos h10p15
        rw [K.mul_assoc, K.div_mul_cancel (K.ne_zero_of_pos h10p15),
            ← OrderedField.ofNat_pow K, ← OrderedField.ofNat_mul K,
            ← OrderedField.ofNat_mul K, ← OrderedField.ofNat_pow K, ← OrderedField.ofNat_mul K]
        exact OrderedField.ofNat_lt_ofNat K hint
      exact K.lt_trans _ _ _ hstep1 hstep2
    -- From a^2 < b^2 with a, b > 0, conclude a < b
    have ha_pos : K.lt K.zero (K.mul (OrderedField.ofNat K 53) (exp half15)) :=
      K.mul_pos (OrderedField.ofNat_pos K (by omega)) hexp_pos
    have hb_pos : K.lt K.zero (OrderedField.ofNat K 96000) := OrderedField.ofNat_pos K (by omega)
    have h53lt : K.lt (K.mul (OrderedField.ofNat K 53) (exp half15)) (OrderedField.ofNat K 96000) := by
      rcases K.lt_trichotomy (K.mul (OrderedField.ofNat K 53) (exp half15)) (OrderedField.ofNat K 96000) with
        hlt | heq | hgt
      · exact hlt
      · rw [heq] at hlt_sq; exact absurd hlt_sq (K.lt_irrefl _)
      · have hge := K.mul_lt_mul_of_pos_left _ _ _ hb_pos hgt
        have hge2 := K.mul_lt_mul_of_pos_right ha_pos hgt
        exact absurd (K.lt_trans _ _ _ hlt_sq (K.lt_trans _ _ _ hge hge2)) (K.lt_irrefl _)
    -- Multiply both sides by inv 1000 * exp(-15/2)
    apply K.lt_of_mul_lt_mul_pos (K.mul_pos h1000 hexp_pos)
    rw [← K.mul_assoc, K.div_mul_cancel (K.ne_zero_of_pos h1000)]
    have hrhs : K.mul (K.mul (OrderedField.ofNat K 96) (exp (K.neg half15)))
        (K.mul (OrderedField.ofNat K 1000) (exp half15)) = OrderedField.ofNat K 96000 := by
      rw [K.mul_assoc (OrderedField.ofNat K 96),
          K.mul_left_comm (exp (K.neg half15)) (OrderedField.ofNat K 1000),
          ← K.mul_assoc (OrderedField.ofNat K 96), ← OrderedField.ofNat_mul K,
          hexp_inv, K.mul_one]
    rw [hrhs]
    exact h53lt

-- =========================================================================
-- SECTION 6: Exact Point Evaluations & Six Broken-Model Negative Controls
-- =========================================================================

def evalQInt (num den : Int) : Int :=
  match shiftChebAux num 0 den 41 chebCoeffs [1] [num, 0] [] with
  | [] => 0
  | c0 :: _ => c0

/-- Theorem 6: Exact Chebyshev evaluations at x = -1, 0, 2/3, 1. -/
theorem thm_06_exact_point_evaluations :
    evalQInt (-1) 1 = 5290775 ∧
    evalQInt 0 1 = 630 ∧
    evalQInt 1 1 = 400000029 ∧
    evalQInt 2 3 - 100000000 * Int.ofNat (3 ^ 40) = 385453479307260206160 := by
  decide +kernel

private theorem evalQ_at_rat (num den : Int) (hd : 0 < den) :
    K.mul (OrderedField.pow K (OrderedField.ofInt K den) 40)
      (evalQ K (K.div (OrderedField.ofInt K num) (OrderedField.ofInt K den))) =
    OrderedField.ofInt K (evalQInt num den) := by
  have h := evalPoly_shiftCheb_41 K num 0 den hd K.zero
  rw [K.mul_zero, K.add_zero] at h
  rw [← h]
  unfold evalQInt
  cases shiftChebAux num 0 den 41 chebCoeffs [1] [num, 0] [] with
  | nil => rfl
  | cons c0 cs => simp only [evalPoly, K.zero_mul, K.add_zero]

/-- Negative Control 1: Paper #573's bare Boltzmann floor CANNOT close beta = 6. -/
theorem neg_ctrl_01_paper573_boltzmann_cannot_close_beta6 {exp : F → F} (E : ExpLaw K exp) :
    ¬ K.le (K.mul (OrderedField.ofNat K 96)
             (exp (K.neg (K.div (OrderedField.ofNat K 15) (OrderedField.ofNat K 2)))))
           (K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)) := by
  have h := thm_05_paper573_boltzmann_floor_exceeds_target K E
  exact K.not_le_of_lt (K.lt_trans _ _ _ h.2.1 h.2.2)

/-- Negative Control 2: Subtracting 1000 * 10^{-8} from P(D) breaks nonnegativity at D = 3/4 (x = 0). -/
theorem neg_ctrl_02_shifted_majorant_fails_left_at_3_4 :
    ¬ K.le K.zero
        (K.sub (evalP K (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 4)))
               (K.div (OrderedField.ofNat K 1000) (OrderedField.ofNat K 100000000))) := by
  have h3pos : K.lt K.zero (OrderedField.ofNat K 3) := OrderedField.ofNat_pos K (by omega)
  have h3ne : OrderedField.ofNat K 3 ≠ K.zero := K.ne_zero_of_pos h3pos
  have h4pos : K.lt K.zero (OrderedField.ofNat K 4) := OrderedField.ofNat_pos K (by omega)
  have h4ne : OrderedField.ofNat K 4 ≠ K.zero := K.ne_zero_of_pos h4pos
  have h1e8pos : K.lt K.zero (OrderedField.ofNat K 100000000) := OrderedField.ofNat_pos K (by omega)
  have hx0 : K.sub (K.div (K.mul (OrderedField.ofNat K 4)
        (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 4))) (OrderedField.ofNat K 3)) K.one = K.zero := by
    rw [K.mul_div_cancel h4ne]
    unfold OrderedField.div
    rw [K.mul_inv_cancel _ h3ne, K.sub_self]
  have hQ0 : evalQ K K.zero = OrderedField.ofNat K 630 := by
    have h := evalQ_at_rat K 0 1 (by omega)
    have h1 : OrderedField.ofInt K 1 = K.one := by simp [OrderedField.ofInt, OrderedField.ofNat, K.zero_add]
    have h0 : OrderedField.ofInt K 0 = K.zero := rfl
    have hdiv0 : K.div K.zero K.one = K.zero := by unfold OrderedField.div; rw [K.zero_mul]
    have hp1 : OrderedField.pow K K.one 40 = K.one := by
      have : ∀ n, OrderedField.pow K K.one n = K.one := fun n => by
        induction n with | zero => rfl | succ t iht => simp only [OrderedField.pow, K.one_mul, iht]
      exact this 40
    rw [h1, h0, hdiv0, hp1, K.one_mul, thm_06_exact_point_evaluations.2.1] at h
    exact h
  have hlt : K.lt (evalP K (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 4)))
      (K.div (OrderedField.ofNat K 1000) (OrderedField.ofNat K 100000000)) := by
    unfold evalP
    rw [hx0, hQ0]
    exact K.div_lt_div_of_pos h1e8pos (OrderedField.ofNat_lt_ofNat K (by omega))
  intro hle
  have hge := K.le_of_sub_nonneg hle
  exact K.not_le_of_lt hlt hge

/-- Negative Control 3: Subtracting 100 * 10^{-8} from P(D) breaks P(D) >= 1 at D = 5/4 (x = 2/3). -/
theorem neg_ctrl_03_shifted_majorant_fails_right_at_5_4 :
    ¬ K.le K.one
        (K.sub (evalP K (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 4)))
               (K.div (OrderedField.ofNat K 100) (OrderedField.ofNat K 100000000))) := by
  have h3pos : K.lt K.zero (OrderedField.ofNat K 3) := OrderedField.ofNat_pos K (by omega)
  have h3ne : OrderedField.ofNat K 3 ≠ K.zero := K.ne_zero_of_pos h3pos
  have h4pos : K.lt K.zero (OrderedField.ofNat K 4) := OrderedField.ofNat_pos K (by omega)
  have h4ne : OrderedField.ofNat K 4 ≠ K.zero := K.ne_zero_of_pos h4pos
  have h1e8pos : K.lt K.zero (OrderedField.ofNat K 100000000) := OrderedField.ofNat_pos K (by omega)
  have h1e8ne : OrderedField.ofNat K 100000000 ≠ K.zero := K.ne_zero_of_pos h1e8pos
  have hx23 : K.sub (K.div (K.mul (OrderedField.ofNat K 4)
        (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 4))) (OrderedField.ofNat K 3)) K.one =
      K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3) := by
    rw [K.mul_div_cancel h4ne]
    apply K.add_left_cancel (c := K.one)
    rw [K.add_comm K.one (K.sub _ _), K.sub_add_cancel]
    have h13 : K.one = K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 3) := by
      unfold OrderedField.div; exact (K.mul_inv_cancel _ h3ne).symm
    rw [h13]
    unfold OrderedField.div
    rw [← K.add_mul, ← OrderedField.ofNat_add K]
  have hQ23 : K.lt (evalQ K (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3)))
      (OrderedField.ofNat K 100000100) := by
    have h340pos : K.lt K.zero (OrderedField.pow K (OrderedField.ofNat K 3) 40) :=
      OrderedField.pow_pos K h3pos 40
    apply K.lt_of_mul_lt_mul_pos h340pos
    rw [K.mul_comm (evalQ K _), K.mul_comm (OrderedField.ofNat K 100000100)]
    have hrat := evalQ_at_rat K 2 3 (by omega)
    have h2i : OrderedField.ofInt K 2 = OrderedField.ofNat K 2 := rfl
    have h3i : OrderedField.ofInt K 3 = OrderedField.ofNat K 3 := rfl
    rw [h2i, h3i] at hrat
    rw [hrat, ← OrderedField.ofNat_pow K, ← OrderedField.ofNat_mul K]
    have hint : evalQInt 2 3 < Int.ofNat (3 ^ 40 * 100000100) := by decide +kernel
    exact OrderedField.ofInt_lt_ofInt K hint
  have hlt : K.lt (K.sub (evalP K (K.div (OrderedField.ofNat K 5) (OrderedField.ofNat K 4)))
                         (K.div (OrderedField.ofNat K 100) (OrderedField.ofNat K 100000000))) K.one := by
    apply K.lt_of_mul_lt_mul_pos h1e8pos
    unfold evalP
    rw [hx23, K.sub_mul, K.div_mul_cancel h1e8ne, K.div_mul_cancel h1e8ne, K.one_mul]
    have h100 : K.add (OrderedField.ofNat K 100000000) (OrderedField.ofNat K 100) =
        OrderedField.ofNat K 100000100 := (OrderedField.ofNat_add K 100000000 100).symm
    rcases K.lt_trichotomy (K.sub (evalQ K (K.div (OrderedField.ofNat K 2) (OrderedField.ofNat K 3)))
        (OrderedField.ofNat K 100)) (OrderedField.ofNat K 100000000) with h | heq | hgt
    · exact h
    · have := congrArg (fun z => K.add z (OrderedField.ofNat K 100)) heq
      rw [K.sub_add_cancel, h100] at this
      rw [this] at hQ23
      exact absurd hQ23 (K.lt_irrefl _)
    · have hadd := K.add_le_add_right (OrderedField.ofNat K 100) (K.le_of_lt _ _ hgt)
      rw [K.sub_add_cancel, h100] at hadd
      exact absurd hadd (K.not_le_of_lt hQ23)
  exact K.not_le_of_lt hlt

/-- Negative Control 4: Non-vacuity — P(3/4) = 630 * 10^{-8} < 1 (majorant is NOT trivially >= 1). -/
theorem neg_ctrl_04_majorant_nontrivial_below_threshold :
    K.lt (evalP K (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 4))) K.one := by
  have h3pos : K.lt K.zero (OrderedField.ofNat K 3) := OrderedField.ofNat_pos K (by omega)
  have h3ne : OrderedField.ofNat K 3 ≠ K.zero := K.ne_zero_of_pos h3pos
  have h4pos : K.lt K.zero (OrderedField.ofNat K 4) := OrderedField.ofNat_pos K (by omega)
  have h4ne : OrderedField.ofNat K 4 ≠ K.zero := K.ne_zero_of_pos h4pos
  have h1e8pos : K.lt K.zero (OrderedField.ofNat K 100000000) := OrderedField.ofNat_pos K (by omega)
  have h1e8ne : OrderedField.ofNat K 100000000 ≠ K.zero := K.ne_zero_of_pos h1e8pos
  have hx0 : K.sub (K.div (K.mul (OrderedField.ofNat K 4)
        (K.div (OrderedField.ofNat K 3) (OrderedField.ofNat K 4))) (OrderedField.ofNat K 3)) K.one = K.zero := by
    rw [K.mul_div_cancel h4ne]
    unfold OrderedField.div
    rw [K.mul_inv_cancel _ h3ne, K.sub_self]
  have hQ0 : evalQ K K.zero = OrderedField.ofNat K 630 := by
    have h := evalQ_at_rat K 0 1 (by omega)
    have h1 : OrderedField.ofInt K 1 = K.one := by simp [OrderedField.ofInt, OrderedField.ofNat, K.zero_add]
    have h0 : OrderedField.ofInt K 0 = K.zero := rfl
    have hdiv0 : K.div K.zero K.one = K.zero := by unfold OrderedField.div; rw [K.zero_mul]
    have hp1 : OrderedField.pow K K.one 40 = K.one := by
      have : ∀ n, OrderedField.pow K K.one n = K.one := fun n => by
        induction n with | zero => rfl | succ t iht => simp only [OrderedField.pow, K.one_mul, iht]
      exact this 40
    rw [h1, h0, hdiv0, hp1, K.one_mul, thm_06_exact_point_evaluations.2.1] at h
    exact h
  unfold evalP
  rw [hx0, hQ0]
  have h1eq : K.one = K.div (OrderedField.ofNat K 100000000) (OrderedField.ofNat K 100000000) := by
    unfold OrderedField.div; exact (K.mul_inv_cancel _ h1e8ne).symm
  rw [h1eq]
  exact K.div_lt_div_of_pos h1e8pos (OrderedField.ofNat_lt_ofNat K (by omega))

/-- Negative Control 5: Perturbing the degree-40 leading coefficient c_40 by -1000 breaks Q(0) >= 0. -/
def chebCoeffsBrokenC40 : List Int :=
  chebCoeffs.take 40 ++ [34250]

def evalQBrokenC40At0 : Int :=
  match shiftChebAux 0 0 1 41 chebCoeffsBrokenC40 [1] [0, 0] [] with
  | [] => 0
  | c0 :: _ => c0

theorem neg_ctrl_05_perturbed_c40_fails_nonneg :
    evalQBrokenC40At0 = -370 ∧ ¬ (0 ≤ evalQBrokenC40At0) := by
  decide +kernel

/-- Negative Control 6: Certifier itself rejects an over-shifted Left1 (-1000) or Right (-100) target. -/
theorem neg_ctrl_06_certifier_rejects_overshifted_targets :
    decide (l1Norm (polySub
      (polyScale (Int.ofNat (10 ^ 480))
        (subConst (shiftChebAux (-7) 5 12 41 chebCoeffs [1] [-7, 5] []) (1000 * Int.ofNat (12 ^ 40))))
      prodLeft1) ≤ 3 * Int.ofNat (12 ^ 40) * Int.ofNat (10 ^ 480)) = false ∧
    decide (l1Norm (polySub
      (polyScale (Int.ofNat (10 ^ 480))
        (subConst (shiftChebAux 5 1 6 41 chebCoeffs [1] [5, 1] []) (100000100 * Int.ofNat (6 ^ 40))))
      prodRight) ≤ 6 * Int.ofNat (6 ^ 40) * Int.ofNat (10 ^ 480)) = false := by
  decide +kernel

end MainTheorems

end Su3Beta6ChebyshevMajorantLaw

#print axioms Su3Beta6ChebyshevMajorantLaw.cert_left1_exact
#print axioms Su3Beta6ChebyshevMajorantLaw.cert_left2_exact
#print axioms Su3Beta6ChebyshevMajorantLaw.cert_right_exact
#print axioms Su3Beta6ChebyshevMajorantLaw.thm_01_majorant_nonneg_left
#print axioms Su3Beta6ChebyshevMajorantLaw.thm_02_majorant_ge_one_right
#print axioms Su3Beta6ChebyshevMajorantLaw.thm_03_majorant_dominates_indicator
#print axioms Su3Beta6ChebyshevMajorantLaw.thm_04_paper573_exact_3ch_threshold
#print axioms Su3Beta6ChebyshevMajorantLaw.thm_05_paper573_boltzmann_floor_exceeds_target
#print axioms Su3Beta6ChebyshevMajorantLaw.thm_06_exact_point_evaluations
#print axioms Su3Beta6ChebyshevMajorantLaw.neg_ctrl_01_paper573_boltzmann_cannot_close_beta6
#print axioms Su3Beta6ChebyshevMajorantLaw.neg_ctrl_02_shifted_majorant_fails_left_at_3_4
#print axioms Su3Beta6ChebyshevMajorantLaw.neg_ctrl_03_shifted_majorant_fails_right_at_5_4
#print axioms Su3Beta6ChebyshevMajorantLaw.neg_ctrl_04_majorant_nontrivial_below_threshold
#print axioms Su3Beta6ChebyshevMajorantLaw.neg_ctrl_05_perturbed_c40_fails_nonneg
#print axioms Su3Beta6ChebyshevMajorantLaw.neg_ctrl_06_certifier_rejects_overshifted_targets
