/-
Copyright (c) 2026 M. Drake Stapleton.
Released under the Apache-2.0 WITH LLVM-exception license.

Standalone Init-only Lean 4 formalization of the SU(3) Beta=6.0
Universal 2-Phase Bipartite Checkerboard Peeling Law, Zero-Seam Even-Parity
Periodic Torus Geometry, and Subset-Uniformity Hypothesis Gap:

  1. Section 1 (Universal 2-Phase Bipartite Checkerboard Peeling — thm_01..thm_04):
       - Parity bipartition T = T_even u T_odd on Z^4 and every even periodic
         torus T_{2k}^4 (k >= 1); choosing T_1 = larger class gives |T_1| >= |T_2|
         and |T_1| + |T_2| = |T|; full torus T_{2k}^4 has |EVEN| = |ODD| = 8k^4.
       - Over any OrderedField K: if 0 < c_1 <= c_2, Pr(T_1) <= c_1^|T_1|, and
         Pr(T_2 | T_1) <= c_2^|T_2|, then Pr(T)^2 <= (c_1 * c_2)^|T| for EVERY
         finite cluster T (balanced or unbalanced, including the full torus).
       - Exact rational #573 sufficiency: c_1 * c_2 < (4573/136080)^2 implies
         Pr(T) < c^|T| for every nonempty finite cluster T.
       - Exact threshold instantiations:
           c_2 = 43/1000   -> c_1 < 2626/100000 (and c_1 <= 2626/100000) suffices,
           c_2 = 463/10000 -> c_1 < 2439/100000 (and c_1 <= 2439/100000) suffices,
           observed (222/10000) * (429/10000) < (4573/136080)^2.
  2. Section 2 (Exact 3-Way Thermodynamic Closure Identity — thm_05):
       - For M = 2*K and Pr(E_all) = Pr(E_even) * Pr(E_odd | E_even),
         p_all^M = p_even^K * p_odd_given_even^K and (for K >= 1)
         p_all^2 = p_even * p_odd_given_even.
  3. Section 3 (Zero-Seam Even-Parity Periodic Torus Geometry & 64-Step Extension — thm_06..thm_10):
       - For EVERY even block-torus B = 2*k >= 4 (L = 4*k >= 8):
         - Same-parity blocks have 0 face-adjacent pairs on T_B^4.
         - Exact 12 even-parity link-sharing neighbors (e_mu + (B-1)*e_nu, mu != nu),
           sharing exact 72 links of L(B_0^96) (88 free out of 160).
         - L_own(0) cap L(EVEN \ {0}) = empty ON THE PERIODIC TORUS (ZERO SEAM!).
         - Exact owned-plaquette split {0: 42, 1: 36, 2: 18, 3: 0, 4: 0}.
         - 64-step decreasing-coordinate-sum simultaneous extension theorem
           ({0:16, 1:16, 2:16, 3:16}, max 3/step, with #579's exact Weyl Haar
           bound q < 224030/10^6 => 3q < 673/1000 < 1) holds for Phase 1 (EVEN)
           on the ENTIRE periodic torus T_{2k}^4 with ZERO periodic seam.
  4. Section 4 (Exact Literal Lexicographic Half-Space Count — thm_11):
       - For B = 2*k (k >= 1) at b_c = (k,k,k,k) in {0..2k-1}^4:
         |{b : b >_lex b_c}| = (k - 1) * (B^3 + B^2 + B + 1), yielding exact
         85 (L=8) and 518 (L=12), distinct from EVEN_ALL's M/2 - 1 = 8k^4 - 1
         (127 and 647).
  5. Section 5 (Explicit Subset-Uniformity Hypothesis Gap — thm_12):
       - Formalizes the exact distinction between endpoint bounds (EVEN_ALL,
         ALL_M1) and uniform subset bounds over arbitrary S_1 subset T_1 \ {b}
         and T_1 subset S_2 subset T_1 u (T_2 \ {b}): uniform subset bounds
         suffice for chain-rule peeling, whereas endpoint-only bounds do NOT
         logically entail intermediate-subset bounds.
  6. Section 6 (8 Non-Vacuous Broken-Model Negative Controls — neg_ctrl_01..neg_ctrl_08).

Zero Mathlib dependencies; verified with `-DwarningAsError=true` (`0 sorry`,
`0 native_decide`, standard core axioms only) on macOS ARM64 and DGX Spark AArch64.
-/

namespace Su3Beta6BipartitePeelingLaw

private theorem ite_pos {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_neg {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

-- =========================================================================
-- PRELIMINARIES: Abstract OrderedField Interface (Zero Mathlib)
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

def div (a b : F) : F := K.mul a (K.inv b)

def pow (a : F) : Nat → F
  | 0 => K.one
  | n + 1 => K.mul (pow a n) a

def prodList : List F → F
  | [] => K.one
  | x :: xs => K.mul x (prodList xs)

theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.mul_add, K.zero_add, K.add_zero]
  have h1 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg _), K.add_neg_cancel,
      K.zero_add, K.zero_add] at h1
  exact h1

theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem add_sub_cancel (a b : F) : K.sub (K.add a b) b = a := by
  rw [K.sub_eq_add_neg, K.add_assoc, K.add_neg_cancel, K.add_zero]

theorem sub_add_cancel (a b : F) : K.add (K.sub a b) b = a := by
  rw [K.sub_eq_add_neg, K.add_assoc, K.add_comm (K.neg b) b, K.add_neg_cancel, K.add_zero]

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul (K.neg a) b) = K.zero := by
    rw [K.mul_comm a b, K.mul_comm (K.neg a) b, ← K.mul_add, K.add_neg_cancel, K.mul_zero]
  have h1 := congrArg (K.add (K.neg (K.mul a b))) h
  rw [← K.add_assoc, K.add_comm (K.neg _), K.add_neg_cancel, K.zero_add, K.add_zero] at h1
  exact h1

theorem mul_sub (a b c : F) : K.mul a (K.sub b c) = K.sub (K.mul a b) (K.mul a c) := by
  rw [K.sub_eq_add_neg, K.mul_add, K.sub_eq_add_neg, K.mul_comm a (K.neg c),
      K.neg_mul, K.mul_comm c a]

theorem add_le_add_right {a b : F} (c : F) (h : K.le a b) : K.le (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.add_le_add_left a b c h

theorem add_lt_add_left {a b : F} (c : F) (h : K.lt a b) : K.lt (K.add c a) (K.add c b) := by
  have hle := K.add_le_add_left a b c (K.le_of_lt _ _ h)
  rcases K.lt_trichotomy (K.add c a) (K.add c b) with hlt | heq | hgt
  · exact hlt
  · have h1 := congrArg (K.add (K.neg c)) heq
    rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg c) c, K.add_neg_cancel,
        K.zero_add, K.zero_add] at h1
    rw [h1] at h
    exact absurd h (K.lt_irrefl b)
  · exact absurd (K.lt_of_le_of_lt _ _ _ hle hgt) (K.lt_irrefl _)

theorem add_lt_add_right {a b : F} (c : F) (h : K.lt a b) : K.lt (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.add_lt_add_left c h

theorem neg_le_neg {a b : F} (h : K.le a b) : K.le (K.neg b) (K.neg a) := by
  have h1 := K.add_le_add_left a b (K.neg a) h
  rw [K.add_comm (K.neg a) a, K.add_neg_cancel] at h1
  have h2 := K.add_le_add_right (K.neg b) h1
  rw [K.zero_add, K.add_assoc, K.add_neg_cancel, K.add_zero] at h2
  exact h2

theorem sub_le_sub_left {a b : F} (c : F) (h : K.le a b) : K.le (K.sub c b) (K.sub c a) := by
  rw [K.sub_eq_add_neg, K.sub_eq_add_neg]
  exact K.add_le_add_left _ _ c (K.neg_le_neg h)

theorem sub_pos_of_lt {a b : F} (h : K.lt a b) : K.lt K.zero (K.sub b a) := by
  have h1 := K.add_lt_add_right (K.neg a) h
  rw [K.add_neg_cancel, ← K.sub_eq_add_neg] at h1
  exact h1

theorem sub_nonneg_of_le {a b : F} (h : K.le a b) : K.le K.zero (K.sub b a) := by
  have h1 := K.add_le_add_right (K.neg a) h
  rw [K.add_neg_cancel, ← K.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : F} (h : K.le K.zero (K.sub b a)) : K.le a b := by
  have h1 := K.add_le_add_right a h
  rw [K.zero_add, K.sub_add_cancel] at h1
  exact h1

theorem ne_zero_of_pos {a : F} (h : K.lt K.zero a) : a ≠ K.zero := by
  intro heq
  rw [heq] at h
  exact K.lt_irrefl K.zero h

theorem mul_lt_mul_of_pos_right {a b c : F} (hc : K.lt K.zero c) (h : K.lt a b) :
    K.lt (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm a c, K.mul_comm b c]
  exact K.mul_lt_mul_of_pos_left a b c hc h

theorem mul_le_mul_of_nonneg_left {a b c : F} (hc : K.le K.zero c) (h : K.le a b) :
    K.le (K.mul c a) (K.mul c b) := by
  have hsub : K.le K.zero (K.sub b a) := K.sub_nonneg_of_le h
  have hmul : K.le K.zero (K.mul c (K.sub b a)) := K.mul_nonneg c (K.sub b a) hc hsub
  rw [K.mul_sub] at hmul
  exact K.le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right {a b c : F} (hc : K.le K.zero c) (h : K.le a b) :
    K.le (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm a c, K.mul_comm b c]
  exact K.mul_le_mul_of_nonneg_left hc h

theorem mul_le_mul_nonneg {a b c d : F}
    (ha : K.le K.zero a) (hab : K.le a b) (hcd : K.le c d) (hc : K.le K.zero c) :
    K.le (K.mul a c) (K.mul b d) :=
  K.le_trans _ _ _ (K.mul_le_mul_of_nonneg_right hc hab)
    (K.mul_le_mul_of_nonneg_left (K.le_trans _ _ _ ha hab) hcd)

theorem mul_pos {a b : F} (ha : K.lt K.zero a) (hb : K.lt K.zero b) :
    K.lt K.zero (K.mul a b) := by
  have h := K.mul_lt_mul_of_pos_left K.zero b a ha hb
  rw [K.mul_zero] at h
  exact h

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

theorem div_self {a : F} (ha : a ≠ K.zero) : K.div a a = K.one := by
  unfold div
  exact K.mul_inv_cancel a ha

theorem lt_of_mul_lt_mul_pos {a b c : F} (hc : K.lt K.zero c)
    (h : K.lt (K.mul a c) (K.mul b c)) : K.lt a b := by
  have h1 := K.mul_lt_mul_of_pos_right (K.inv_pos hc) h
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel c (K.ne_zero_of_pos hc),
      K.mul_one, K.mul_one] at h1
  exact h1

theorem not_le_of_lt {a b : F} (h : K.lt a b) : ¬ K.le b a := by
  intro hle
  exact K.lt_irrefl a (K.lt_of_lt_of_le a b a h hle)

theorem inv_mul_eq {a b : F} (ha : a ≠ K.zero) (hb : b ≠ K.zero) (hab : K.mul a b ≠ K.zero) :
    K.inv (K.mul a b) = K.mul (K.inv a) (K.inv b) := by
  have h1 : K.mul (K.mul a b) (K.mul (K.inv a) (K.inv b)) = K.one := by
    rw [K.mul_assoc, ← K.mul_assoc b (K.inv a) (K.inv b), K.mul_comm b (K.inv a),
        K.mul_assoc (K.inv a) b (K.inv b), K.mul_inv_cancel b hb, K.mul_one,
        K.mul_inv_cancel a ha]
  have h2 := congrArg (K.mul (K.inv (K.mul a b))) h1
  rw [← K.mul_assoc, K.mul_comm (K.inv (K.mul a b)) (K.mul a b),
      K.mul_inv_cancel _ hab, K.one_mul, K.mul_one] at h2
  exact h2.symm

theorem div_mul_div {a b c d : F} (hb : K.lt K.zero b) (hd : K.lt K.zero d) :
    K.mul (K.div a b) (K.div c d) = K.div (K.mul a c) (K.mul b d) := by
  unfold div
  have hbd := K.mul_pos hb hd
  rw [inv_mul_eq K (K.ne_zero_of_pos hb) (K.ne_zero_of_pos hd) (K.ne_zero_of_pos hbd)]
  rw [K.mul_assoc, ← K.mul_assoc (K.inv b) c (K.inv d), K.mul_comm (K.inv b) c,
      K.mul_assoc c (K.inv b) (K.inv d), ← K.mul_assoc a c _]

theorem pow_two (a : F) : K.pow a 2 = K.mul a a := by
  simp only [pow, K.one_mul]

theorem pow_add (a : F) (m : Nat) : ∀ n, K.pow a (m + n) = K.mul (K.pow a m) (K.pow a n)
  | 0 => by simp only [Nat.add_zero, pow, K.mul_one]
  | n + 1 => by
    rw [Nat.add_succ]
    simp only [pow, pow_add a m n, K.mul_assoc]

theorem pow_mul (a : F) (m : Nat) : ∀ n, K.pow a (m * n) = K.pow (K.pow a m) n
  | 0 => by simp only [Nat.mul_zero, pow]
  | n + 1 => by
    rw [Nat.mul_succ, pow_add, pow_mul a m n]
    rfl

theorem mul_pow (a b : F) : ∀ n, K.pow (K.mul a b) n = K.mul (K.pow a n) (K.pow b n)
  | 0 => by simp only [pow, K.one_mul]
  | n + 1 => by
    simp only [pow, mul_pow a b n]
    rw [K.mul_assoc, ← K.mul_assoc (K.pow b n) a b, K.mul_comm (K.pow b n) a,
        K.mul_assoc a (K.pow b n) b, ← K.mul_assoc (K.pow a n) a _]

theorem pow_pos {a : F} (ha : K.lt K.zero a) : ∀ n, K.lt K.zero (K.pow a n)
  | 0 => K.zero_lt_one
  | n + 1 => K.mul_pos (pow_pos ha n) ha

theorem pow_nonneg {a : F} (ha : K.le K.zero a) : ∀ n, K.le K.zero (K.pow a n)
  | 0 => K.le_of_lt _ _ K.zero_lt_one
  | n + 1 => K.mul_nonneg _ _ (pow_nonneg ha n) ha

theorem pow_le_pow {a b : F} (ha : K.le K.zero a) (hab : K.le a b) :
    ∀ n, K.le (K.pow a n) (K.pow b n)
  | 0 => K.le_refl K.one
  | n + 1 =>
    K.mul_le_mul_nonneg (pow_nonneg K ha n) (pow_le_pow ha hab n) hab ha

theorem pow_lt_pow {a b : F} (ha : K.le K.zero a) (hab : K.lt a b) :
    ∀ n, 1 ≤ n → K.lt (K.pow a n) (K.pow b n)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    simp only [pow, K.one_mul]
    exact hab
  | n + 2, _ => by
    have ih := pow_lt_pow ha hab (n + 1) (by omega)
    have hb_pos : K.lt K.zero b := K.lt_of_le_of_lt _ _ _ ha hab
    have hpow_a_nn : K.le K.zero (K.pow a (n + 1)) := pow_nonneg K ha (n + 1)
    have h1 : K.le (K.mul (K.pow a (n + 1)) a) (K.mul (K.pow a (n + 1)) b) :=
      K.mul_le_mul_of_nonneg_left hpow_a_nn (K.le_of_lt _ _ hab)
    have h2 : K.lt (K.mul (K.pow a (n + 1)) b) (K.mul (K.pow b (n + 1)) b) :=
      K.mul_lt_mul_of_pos_right hb_pos ih
    exact K.lt_of_le_of_lt _ _ _ h1 h2

theorem le_of_pow_two_le {a b : F} (_ha : K.le K.zero a) (hb : K.le K.zero b)
    (h : K.le (K.pow a 2) (K.pow b 2)) : K.le a b := by
  rcases K.lt_trichotomy a b with hlt | rfl | hgt
  · exact K.le_of_lt _ _ hlt
  · exact K.le_refl a
  · have hlt2 : K.lt (K.pow b 2) (K.pow a 2) := K.pow_lt_pow hb hgt 2 (by omega)
    exact absurd h (K.not_le_of_lt hlt2)

theorem lt_of_pow_two_lt {a b : F} (_ha : K.le K.zero a) (hb : K.le K.zero b)
    (h : K.lt (K.pow a 2) (K.pow b 2)) : K.lt a b := by
  rcases K.lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (K.lt_irrefl _)
  · have hle2 : K.le (K.pow b 2) (K.pow a 2) := K.pow_le_pow hb (K.le_of_lt _ _ hgt) 2
    exact absurd hle2 (K.not_le_of_lt h)

theorem eq_of_pow_eq {a b : F} {n : Nat} (hn : 1 ≤ n)
    (ha : K.le K.zero a) (hb : K.le K.zero b) (h : K.pow a n = K.pow b n) : a = b := by
  rcases K.lt_trichotomy a b with hlt | heq | hgt
  · have hlt' := K.pow_lt_pow ha hlt n hn
    rw [h] at hlt'
    exact absurd hlt' (K.lt_irrefl _)
  · exact heq
  · have hgt' := K.pow_lt_pow hb hgt n hn
    rw [h] at hgt'
    exact absurd hgt' (K.lt_irrefl _)

theorem ofNat_add (m n : Nat) : ofNat K (m + n) = K.add (ofNat K m) (ofNat K n) := by
  induction n with
  | zero => rw [Nat.add_zero]; unfold ofNat; rw [K.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat, ih, K.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat K (m * n) = K.mul (ofNat K m) (ofNat K n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; unfold ofNat; exact (K.mul_zero _).symm
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat, K.mul_add, K.mul_one]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : K.lt K.zero (ofNat K n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [ofNat, K.zero_add]
      exact K.zero_lt_one
    | succ m =>
      have hk := ih (by omega)
      simp only [ofNat]
      have hle : K.le (ofNat K (m + 1)) (K.add (ofNat K (m + 1)) K.one) := by
        have h1 := K.add_le_add_left K.zero K.one (ofNat K (m + 1)) (K.le_of_lt _ _ K.zero_lt_one)
        rw [K.add_zero] at h1
        exact h1
      exact K.lt_of_lt_of_le _ _ _ hk hle

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : K.lt (ofNat K m) (ofNat K n) := by
  obtain ⟨d, hd⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  rw [hd, ofNat_add]
  have hpos : K.lt K.zero (ofNat K (d + 1)) := ofNat_pos K (by omega)
  have h1 := K.add_lt_add_left (ofNat K m) hpos
  rw [K.add_zero] at h1
  exact h1

theorem ofNat_div_pos {a b : Nat} (_ha : 0 < a) (hb : 0 < b) :
    K.lt K.zero (K.div (ofNat K a) (ofNat K b)) := by
  unfold div
  exact K.mul_pos (ofNat_pos K _ha) (K.inv_pos (ofNat_pos K hb))

theorem ofNat_div_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (hlt : a * d < c * b) :
    K.lt (K.div (ofNat K a) (ofNat K b)) (K.div (ofNat K c) (ofNat K d)) := by
  have hbpos := ofNat_pos K hb
  have hdpos := ofNat_pos K hd
  have hbdpos := K.mul_pos hbpos hdpos
  apply K.lt_of_mul_lt_mul_pos hbdpos
  rw [← K.mul_assoc, K.div_mul_cancel (K.ne_zero_of_pos hbpos),
      K.mul_comm (ofNat K b) (ofNat K d), ← K.mul_assoc,
      K.div_mul_cancel (K.ne_zero_of_pos hdpos),
      ← ofNat_mul, ← ofNat_mul]
  exact ofNat_lt_ofNat K hlt

theorem ofNat_div_mul_div {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    K.mul (K.div (ofNat K a) (ofNat K b)) (K.div (ofNat K c) (ofNat K d)) =
    K.div (ofNat K (a * c)) (ofNat K (b * d)) := by
  rw [div_mul_div K (ofNat_pos K hb) (ofNat_pos K hd), ← ofNat_mul, ← ofNat_mul]

theorem ofNat_div_pow_two {a b : Nat} (hb : 0 < b) :
    K.pow (K.div (ofNat K a) (ofNat K b)) 2 =
    K.div (ofNat K (a * a)) (ofNat K (b * b)) := by
  rw [pow_two, ofNat_div_mul_div K hb hb]

theorem mul_ofNat_div (k a b : Nat) :
    K.mul (ofNat K k) (K.div (ofNat K a) (ofNat K b)) =
    K.div (ofNat K (k * a)) (ofNat K b) := by
  unfold div
  rw [← K.mul_assoc, ← ofNat_mul]

theorem one_sub_ofNat_div {a b : Nat} (hab : a ≤ b) (hb : 0 < b) :
    K.sub K.one (K.div (ofNat K a) (ofNat K b)) =
    K.div (ofNat K (b - a)) (ofNat K b) := by
  have hbne : ofNat K b ≠ K.zero := K.ne_zero_of_pos (ofNat_pos K hb)
  have hsum : K.add (K.div (ofNat K (b - a)) (ofNat K b)) (K.div (ofNat K a) (ofNat K b)) = K.one := by
    unfold div
    rw [K.mul_comm (ofNat K (b - a)), K.mul_comm (ofNat K a), ← K.mul_add,
        ← ofNat_add, Nat.sub_add_cancel hab, K.mul_comm, K.mul_inv_cancel _ hbne]
  rw [← hsum, K.add_sub_cancel]

theorem prodList_nonneg :
    ∀ (xs : List F), (∀ x ∈ xs, K.le K.zero x) → K.le K.zero (prodList K xs)
  | [], _ => K.le_of_lt _ _ K.zero_lt_one
  | x :: xs, h =>
    K.mul_nonneg _ _ (h x (by simp)) (prodList_nonneg xs (fun y hy => h y (by simp [hy])))

theorem chain_rule_prod_le_pow (cStar : F) (hc0 : K.le K.zero cStar) :
    ∀ (condProbs : List F),
      (∀ p ∈ condProbs, K.le K.zero p ∧ K.le p cStar) →
      K.le (prodList K condProbs) (K.pow cStar condProbs.length)
  | [], _ => K.le_refl K.one
  | p :: rest, h => by
    have hh := h p (by simp)
    have hr := chain_rule_prod_le_pow cStar hc0 rest (fun x hx => h x (by simp [hx]))
    have hrest_nn : K.le K.zero (prodList K rest) :=
      prodList_nonneg K rest (fun x hx => (h x (by simp [hx])).1)
    simp only [prodList, List.length_cons, pow]
    rw [K.mul_comm (K.pow cStar rest.length) cStar]
    exact K.mul_le_mul_nonneg hh.1 hh.2 hr hrest_nn

end OrderedField

-- =========================================================================
-- GEOMETRY PRIMITIVES: Z^4 and Periodic Torus T_B^4 Sites, Links, Plaquettes
-- =========================================================================

structure SiteZ where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

structure LinkZ where
  base : SiteZ
  dir : Nat
  deriving DecidableEq, Repr

structure PlaqZ where
  base : SiteZ
  mu : Nat
  nu : Nat
  deriving DecidableEq, Repr

structure TorusBlock where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  deriving DecidableEq, Repr

def SiteZ.isEven (b : SiteZ) : Bool :=
  ((b.x0 + b.x1 + b.x2 + b.x3) % 2) == 0

def TorusBlock.isEven (b : TorusBlock) : Bool :=
  ((b.b0 + b.b1 + b.b2 + b.b3) % 2) == 0

def TorusBlock.inBounds (B : Nat) (b : TorusBlock) : Prop :=
  b.b0 < B ∧ b.b1 < B ∧ b.b2 < B ∧ b.b3 < B

def TorusBlock.faceAdj (B : Nat) (a b : TorusBlock) : Prop :=
  ((b.b0 = (a.b0 + 1) % B ∨ a.b0 = (b.b0 + 1) % B) ∧ b.b1 = a.b1 ∧ b.b2 = a.b2 ∧ b.b3 = a.b3) ∨
  (b.b0 = a.b0 ∧ (b.b1 = (a.b1 + 1) % B ∨ a.b1 = (b.b1 + 1) % B) ∧ b.b2 = a.b2 ∧ b.b3 = a.b3) ∨
  (b.b0 = a.b0 ∧ b.b1 = a.b1 ∧ (b.b2 = (a.b2 + 1) % B ∨ a.b2 = (b.b2 + 1) % B) ∧ b.b3 = a.b3) ∨
  (b.b0 = a.b0 ∧ b.b1 = a.b1 ∧ b.b2 = a.b2 ∧ (b.b3 = (a.b3 + 1) % B ∨ a.b3 = (b.b3 + 1) % B))

def SiteZ.addUnit (s : SiteZ) (dir : Nat) : SiteZ :=
  match dir with
  | 0 => ⟨s.x0 + 1, s.x1, s.x2, s.x3⟩
  | 1 => ⟨s.x0, s.x1 + 1, s.x2, s.x3⟩
  | 2 => ⟨s.x0, s.x1, s.x2 + 1, s.x3⟩
  | _ => ⟨s.x0, s.x1, s.x2, s.x3 + 1⟩

def SiteZ.isUnitBox (s : SiteZ) : Bool :=
  (s.x0 == 0 || s.x0 == 1) &&
  (s.x1 == 0 || s.x1 == 1) &&
  (s.x2 == 0 || s.x2 == 1) &&
  (s.x3 == 0 || s.x3 == 1)

def allPlanesZ : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def allDirs : List Nat := [0, 1, 2, 3]

def unitSites : List SiteZ :=
  [0, 1].flatMap fun x0 =>
    [0, 1].flatMap fun x1 =>
      [0, 1].flatMap fun x2 =>
        [0, 1].map fun x3 => ⟨x0, x1, x2, x3⟩

def b0Plaqs : List PlaqZ :=
  unitSites.flatMap fun u =>
    allPlanesZ.map fun (mu, nu) => ⟨u, mu, nu⟩

def lOwn0 : List LinkZ :=
  unitSites.flatMap fun s => allDirs.map fun d => ⟨s, d⟩

def isLOwn0 (l : LinkZ) : Bool :=
  l.base.isUnitBox && (l.dir < 4)

def plaqLinks (p : PlaqZ) : List LinkZ :=
  [⟨p.base, p.mu⟩, ⟨p.base.addUnit p.mu, p.nu⟩, ⟨p.base.addUnit p.nu, p.mu⟩, ⟨p.base, p.nu⟩]

def inLinkSupport0 (l : LinkZ) : Bool :=
  if l.dir >= 4 then false
  else
    let inRange (d : Nat) (c : Int) : Bool :=
      if d == l.dir then (c == 0 || c == 1) else (c == 0 || c == 1 || c == 2)
    let twos :=
      (if l.dir != 0 && l.base.x0 == 2 then 1 else 0) +
      (if l.dir != 1 && l.base.x1 == 2 then 1 else 0) +
      (if l.dir != 2 && l.base.x2 == 2 then 1 else 0) +
      (if l.dir != 3 && l.base.x3 == 2 then 1 else 0)
    inRange 0 l.base.x0 && inRange 1 l.base.x1 && inRange 2 l.base.x2 && inRange 3 l.base.x3 && (twos <= 1)

def allB0Links : List LinkZ :=
  (b0Plaqs.flatMap plaqLinks).eraseDups

/-- Periodic torus (L = 2*B) link-support membership for block b in {0..B-1}^4. -/
def inTorusLinkSupport (B : Nat) (b : TorusBlock) (v0 v1 v2 v3 dir : Nat) : Prop :=
  let L := 2 * B
  dir < 4 ∧
  (if dir = 0 then (v0 = 2 * b.b0 ∨ v0 = 2 * b.b0 + 1)
   else (v0 = 2 * b.b0 ∨ v0 = 2 * b.b0 + 1 ∨ v0 = (2 * b.b0 + 2) % L)) ∧
  (if dir = 1 then (v1 = 2 * b.b1 ∨ v1 = 2 * b.b1 + 1)
   else (v1 = 2 * b.b1 ∨ v1 = 2 * b.b1 + 1 ∨ v1 = (2 * b.b1 + 2) % L)) ∧
  (if dir = 2 then (v2 = 2 * b.b2 ∨ v2 = 2 * b.b2 + 1)
   else (v2 = 2 * b.b2 ∨ v2 = 2 * b.b2 + 1 ∨ v2 = (2 * b.b2 + 2) % L)) ∧
  (if dir = 3 then (v3 = 2 * b.b3 ∨ v3 = 2 * b.b3 + 1)
   else (v3 = 2 * b.b3 ∨ v3 = 2 * b.b3 + 1 ∨ v3 = (2 * b.b3 + 2) % L)) ∧
  ((if dir ≠ 0 ∧ v0 = (2 * b.b0 + 2) % L then 1 else 0) +
   (if dir ≠ 1 ∧ v1 = (2 * b.b1 + 2) % L then 1 else 0) +
   (if dir ≠ 2 ∧ v2 = (2 * b.b2 + 2) % L then 1 else 0) +
   (if dir ≠ 3 ∧ v3 = (2 * b.b3 + 2) % L then 1 else 0) ≤ 1)

def allTorusBlocks (B : Nat) : List TorusBlock :=
  (List.range B).flatMap fun b0 =>
    (List.range B).flatMap fun b1 =>
      (List.range B).flatMap fun b2 =>
        (List.range B).map fun b3 => ⟨b0, b1, b2, b3⟩

-- =========================================================================
-- LIST COUNTING HELPERS (Pure Init, Zero Mathlib)
-- =========================================================================

theorem filter_add_not_filter {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_add_not_filter p xs
    cases hp : p x <;> simp [List.filter, hp] <;> omega

theorem length_flatMap_const {α β : Type} (c : Nat) :
    ∀ (xs : List α) (f : α → List β), (∀ x ∈ xs, (f x).length = c) →
      (xs.flatMap f).length = xs.length * c
  | [], _, _ => by simp
  | x :: xs, f, h => by
    have hx := h x (by simp)
    have hxs := length_flatMap_const c xs f (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hx, hxs]
    rw [Nat.succ_mul, Nat.add_comm]

theorem filter_flatMap_len {α β : Type} (p : β → Bool) :
    ∀ (xs : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ xs, ((f x).filter p).length = c) →
      ((xs.flatMap f).filter p).length = xs.length * c
  | [], _, _, _ => by simp
  | x :: xs, f, c, h => by
    have hx := h x (by simp)
    have hxs := filter_flatMap_len p xs f c (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons, hx, hxs]
    rw [Nat.succ_mul, Nat.add_comm]

theorem range_even_odd_count :
    ∀ (k : Nat) (r : Nat),
      ((List.range (2 * k)).filter (fun x => ((r + x) % 2) == 0)).length = k
  | 0, _ => rfl
  | k + 1, r => by
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
    have ih := range_even_odd_count k r
    rw [ih]
    have hpair :
        (([2 * k].filter (fun x => ((r + x) % 2) == 0)).length +
         ([2 * k + 1].filter (fun x => ((r + x) % 2) == 0)).length) = 1 := by
      by_cases hr : r % 2 = 0
      · have h1 : (r + 2 * k) % 2 = 0 := by omega
        have h2 : (r + (2 * k + 1)) % 2 = 1 := by omega
        simp [List.filter, h1, h2]
      · have h1 : (r + 2 * k) % 2 = 1 := by omega
        have h2 : (r + (2 * k + 1)) % 2 = 0 := by omega
        simp [List.filter, h1, h2]
    omega

-- =========================================================================
-- SECTION 1: Universal 2-Phase Bipartite Checkerboard Peeling (thm_01..thm_04)
-- =========================================================================

/-- Paper #573 cluster target c = 4573 / 136080 over any OrderedField K. -/
def cTarget573 {F : Type} (K : OrderedField F) : F :=
  K.div (OrderedField.ofNat K 4573) (OrderedField.ofNat K 136080)

/-- Choose the larger parity class first (Phase 1 = T_1, Phase 2 = T_2). -/
def chooseLargerFirst {α : Type} (isEven : α → Bool) (T : List α) : List α × List α :=
  let te := T.filter isEven
  let to_ := T.filter (fun x => !isEven x)
  if te.length ≥ to_.length then (te, to_) else (to_, te)

/-- Theorem 1 (Universal Bipartite Parity Partition on Z^4 and Every Even Torus T_{2k}^4):
    1. For ANY finite cluster T on Z^4 (or any finite subset T of blocks on T_{2k}^4),
       choosing T_1 = larger parity class and T_2 = smaller parity class gives
       |T_1| >= |T_2| and |T_1| + |T_2| = |T|.
    2. On every even periodic torus T_{2k}^4 (k >= 1, B = 2*k), parity is invariant
       under coordinate wrap-around (+ 2*k), and the full periodic torus has
       EXACTLY |EVEN| = |ODD| = 8*k^4 blocks (total M = 16*k^4 = (2*k)^4). -/
theorem thm_01_bipartite_parity_partition :
    (∀ (T : List SiteZ),
      let (T1, T2) := chooseLargerFirst SiteZ.isEven T
      T1.length ≥ T2.length ∧ T1.length + T2.length = T.length) ∧
    (∀ (T : List TorusBlock),
      let (T1, T2) := chooseLargerFirst TorusBlock.isEven T
      T1.length ≥ T2.length ∧ T1.length + T2.length = T.length) ∧
    (∀ (k b0 b1 b2 b3 : Nat),
      ((b0 + 2 * k + b1 + b2 + b3) % 2) = ((b0 + b1 + b2 + b3) % 2)) ∧
    (∀ (k : Nat), 1 ≤ k →
      let B := 2 * k
      let allB := allTorusBlocks B
      allB.length = 16 * k ^ 4 ∧
      (allB.filter TorusBlock.isEven).length = 8 * k ^ 4 ∧
      (allB.filter (fun b => !b.isEven)).length = 8 * k ^ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    have hsum := filter_add_not_filter SiteZ.isEven T
    dsimp only [chooseLargerFirst]
    split <;> dsimp only <;> omega
  · intro T
    have hsum := filter_add_not_filter TorusBlock.isEven T
    dsimp only [chooseLargerFirst]
    split <;> dsimp only <;> omega
  · intro k b0 b1 b2 b3; omega
  · intro k _
    dsimp only
    have hlen : (allTorusBlocks (2 * k)).length = 16 * k ^ 4 := by
      unfold allTorusBlocks
      rw [length_flatMap_const (2 * k * (2 * k * (2 * k))) (List.range (2 * k)) _ (fun _ _ => by
        rw [length_flatMap_const (2 * k * (2 * k)) (List.range (2 * k)) _ (fun _ _ => by
          rw [length_flatMap_const (2 * k) (List.range (2 * k)) _ (fun _ _ => by
            simp [List.length_map, List.length_range])]
          simp [List.length_range])]
        simp [List.length_range])]
      simp only [List.length_range]
      have hpow : k ^ 4 = k * k * k * k := by simp [Nat.pow_succ]
      rw [hpow]
      have hmul : 2 * k * (2 * k * (2 * k * (2 * k))) = 16 * (k * k * k * k) := by
        calc 2 * k * (2 * k * (2 * k * (2 * k)))
            = 2 * 2 * 2 * 2 * (k * k * k * k) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 16 * (k * k * k * k) := by rfl
      exact hmul
    have heven : ((allTorusBlocks (2 * k)).filter TorusBlock.isEven).length = 8 * k ^ 4 := by
      unfold allTorusBlocks
      rw [filter_flatMap_len TorusBlock.isEven (List.range (2 * k)) _ (2 * k * (2 * k * k)) (fun b0 _ => by
        rw [filter_flatMap_len TorusBlock.isEven (List.range (2 * k)) _ (2 * k * k) (fun b1 _ => by
          rw [filter_flatMap_len TorusBlock.isEven (List.range (2 * k)) _ k (fun b2 _ => by
            rw [List.filter_map]
            simp only [List.length_map]
            have hpred : (TorusBlock.isEven ∘ fun b3 => TorusBlock.mk b0 b1 b2 b3) =
                (fun x => ((b0 + b1 + b2 + x) % 2) == 0) := by
              funext x; rfl
            rw [hpred]
            exact range_even_odd_count k (b0 + b1 + b2))]
          simp [List.length_range])]
        simp [List.length_range])]
      simp only [List.length_range]
      have hpow : k ^ 4 = k * k * k * k := by simp [Nat.pow_succ]
      rw [hpow]
      calc 2 * k * (2 * k * (2 * k * k))
          = 2 * 2 * 2 * (k * k * k * k) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 8 * (k * k * k * k) := by rfl
    have hsum := filter_add_not_filter TorusBlock.isEven (allTorusBlocks (2 * k))
    refine ⟨hlen, heven, by omega⟩

/-- Theorem 2 (Universal 2-Phase Bipartite Checkerboard Peeling Inequality):
    Over any OrderedField K, for ANY finite cluster T partitioned with |T_1| >= |T_2|
    and |T_1| + |T_2| = |T| (balanced or unbalanced, including the full periodic torus):
    if 0 < c_1 <= c_2, 0 <= p1 <= c_1^|T_1|, 0 <= p2 <= c_2^|T_2|, and 0 <= pT <= p1 * p2,
    then:
      1. (c_1^|T_1| * c_2^|T_2|)^2 <= (c_1 * c_2)^|T|,
      2. pT^2 <= (c_1 * c_2)^|T|,
      3. In the balanced case (|T_1| = |T_2| = K, |T| = 2*K): pT <= (c_1 * c_2)^K. -/
theorem thm_02_universal_bipartite_peeling_ineq {F : Type} (K : OrderedField F)
    (c1 c2 p1 p2 pT : F) (n1 n2 N : Nat)
    (hc1_pos : K.lt K.zero c1)
    (hc12 : K.le c1 c2)
    (hp1_nn : K.le K.zero p1) (hp1 : K.le p1 (K.pow c1 n1))
    (hp2_nn : K.le K.zero p2) (hp2 : K.le p2 (K.pow c2 n2))
    (hpT_nn : K.le K.zero pT) (hpT : K.le pT (K.mul p1 p2))
    (hge : n2 ≤ n1) (hsum : n1 + n2 = N) :
    K.le (K.pow (K.mul (K.pow c1 n1) (K.pow c2 n2)) 2) (K.pow (K.mul c1 c2) N) ∧
    K.le (K.pow pT 2) (K.pow (K.mul c1 c2) N) ∧
    (n1 = n2 → K.le pT (K.pow (K.mul c1 c2) n1)) := by
  have hc1_nn : K.le K.zero c1 := K.le_of_lt _ _ hc1_pos
  have hc2_nn : K.le K.zero c2 := K.le_trans _ _ _ hc1_nn hc12
  have hprod_le : K.le pT (K.mul (K.pow c1 n1) (K.pow c2 n2)) :=
    K.le_trans _ _ _ hpT (K.mul_le_mul_nonneg hp1_nn hp1 hp2 hp2_nn)
  obtain ⟨d, hd⟩ : ∃ d, n1 = n2 + d := ⟨n1 - n2, by omega⟩
  have hN : N = 2 * n2 + d := by omega
  have hbound : K.le (K.pow (K.mul (K.pow c1 n1) (K.pow c2 n2)) 2) (K.pow (K.mul c1 c2) N) := by
    rw [K.mul_pow, ← K.pow_mul, ← K.pow_mul, hd, hN]
    have hmul2 : (n2 + d) * 2 = n2 * 2 + 2 * d := by omega
    rw [hmul2, K.pow_add, K.mul_assoc, K.mul_comm (K.pow c1 (2 * d)) (K.pow c2 (n2 * 2)),
        ← K.mul_assoc, ← K.mul_pow, K.pow_add]
    have h2n2 : n2 * 2 = 2 * n2 := by omega
    rw [h2n2]
    have hc1sq_le : K.le (K.pow c1 2) (K.mul c1 c2) := by
      rw [K.pow_two]
      exact K.mul_le_mul_of_nonneg_left hc1_nn hc12
    have hcd : K.le (K.pow c1 (2 * d)) (K.pow (K.mul c1 c2) d) := by
      rw [K.pow_mul]
      exact K.pow_le_pow (K.pow_nonneg hc1_nn 2) hc1sq_le d
    have hbase_nn : K.le K.zero (K.pow (K.mul c1 c2) (2 * n2)) :=
      K.pow_nonneg (K.mul_nonneg _ _ hc1_nn hc2_nn) (2 * n2)
    exact K.mul_le_mul_of_nonneg_left hbase_nn hcd
  have hpT_sq : K.le (K.pow pT 2) (K.pow (K.mul c1 c2) N) :=
    K.le_trans _ _ _ (K.pow_le_pow hpT_nn hprod_le 2) hbound
  refine ⟨hbound, hpT_sq, ?_⟩
  intro heq
  rw [← heq, ← K.mul_pow] at hprod_le
  exact hprod_le

/-- Theorem 3 (Exact Rational #573 Sufficiency from c_1 * c_2 < (4573/136080)^2):
    Over any OrderedField K, let c = 4573/136080:
      1. If 0 < c_1 <= c_2 and c_1 * c_2 < c^2, then for EVERY nonempty finite
         cluster T (|T_1| >= |T_2|, |T_1| + |T_2| = N >= 1) with
         0 <= pT <= c_1^|T_1| * c_2^|T_2|:
           pT^2 < (c^N)^2  and  pT < c^N.
      2. If c_1 * c_2 <= c^2 (for any N >= 0): pT <= c^N. -/
theorem thm_03_bipartite_573_sufficiency {F : Type} (K : OrderedField F)
    (c1 c2 pT : F) (n1 n2 N : Nat)
    (hc1_pos : K.lt K.zero c1)
    (hc12 : K.le c1 c2)
    (hpT_nn : K.le K.zero pT)
    (hpT : K.le pT (K.mul (K.pow c1 n1) (K.pow c2 n2)))
    (hge : n2 ≤ n1) (hsum : n1 + n2 = N) :
    (K.lt (K.mul c1 c2) (K.pow (cTarget573 K) 2) → 1 ≤ N →
      K.lt (K.pow pT 2) (K.pow (K.pow (cTarget573 K) N) 2) ∧
      K.lt pT (K.pow (cTarget573 K) N)) ∧
    (K.le (K.mul c1 c2) (K.pow (cTarget573 K) 2) →
      K.le pT (K.pow (cTarget573 K) N)) := by
  have hc1_nn : K.le K.zero c1 := K.le_of_lt _ _ hc1_pos
  have hc2_nn : K.le K.zero c2 := K.le_trans _ _ _ hc1_nn hc12
  have hc12_nn : K.le K.zero (K.mul c1 c2) := K.mul_nonneg _ _ hc1_nn hc2_nn
  have hc_pos : K.lt K.zero (cTarget573 K) :=
    OrderedField.ofNat_div_pos K (by omega) (by omega)
  have hc_nn : K.le K.zero (cTarget573 K) := K.le_of_lt _ _ hc_pos
  have hpeel := (thm_02_universal_bipartite_peeling_ineq K c1 c2
    (K.pow c1 n1) (K.pow c2 n2) pT n1 n2 N hc1_pos hc12
    (K.pow_nonneg hc1_nn n1) (K.le_refl _)
    (K.pow_nonneg hc2_nn n2) (K.le_refl _)
    hpT_nn hpT hge hsum).2.1
  have hpow2N : K.pow (K.pow (cTarget573 K) 2) N = K.pow (K.pow (cTarget573 K) N) 2 := by
    rw [← K.pow_mul, ← K.pow_mul, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · intro hlt hN1
    have hpow_lt : K.lt (K.pow (K.mul c1 c2) N) (K.pow (K.pow (cTarget573 K) 2) N) :=
      K.pow_lt_pow hc12_nn hlt N hN1
    rw [hpow2N] at hpow_lt
    have hsq_lt : K.lt (K.pow pT 2) (K.pow (K.pow (cTarget573 K) N) 2) :=
      K.lt_of_le_of_lt _ _ _ hpeel hpow_lt
    exact ⟨hsq_lt, K.lt_of_pow_two_lt hpT_nn (K.pow_nonneg hc_nn N) hsq_lt⟩
  · intro hle
    have hpow_le : K.le (K.pow (K.mul c1 c2) N) (K.pow (K.pow (cTarget573 K) 2) N) :=
      K.pow_le_pow hc12_nn hle N
    rw [hpow2N] at hpow_le
    exact K.le_of_pow_two_le hpT_nn (K.pow_nonneg hc_nn N) (K.le_trans _ _ _ hpeel hpow_le)

/-- Theorem 4 (Exact Rational Threshold Instantiations for #573):
    Over any OrderedField K, with c = 4573/136080:
      1. For c_2 = 43/1000: (2626/100000) * (43/1000) < c^2, so every
         0 < c_1 <= 2626/100000 (in particular c_1 < 2626/100000) satisfies c_1*c_2 < c^2.
      2. For c_2 = 463/10000: (2439/100000) * (463/10000) < c^2, so every
         0 < c_1 <= 2439/100000 (in particular c_1 < 2439/100000) satisfies c_1*c_2 < c^2.
      3. Observed rates (c_1 = 222/10000, c_2 = 429/10000):
         0 < 222/10000 <= 429/10000 and (222/10000) * (429/10000) < c^2. -/
theorem thm_04_exact_threshold_instantiations {F : Type} (K : OrderedField F) :
    let c := cTarget573 K
    let c2_a := K.div (OrderedField.ofNat K 43) (OrderedField.ofNat K 1000)
    let t1_a := K.div (OrderedField.ofNat K 2626) (OrderedField.ofNat K 100000)
    let c2_b := K.div (OrderedField.ofNat K 463) (OrderedField.ofNat K 10000)
    let t1_b := K.div (OrderedField.ofNat K 2439) (OrderedField.ofNat K 100000)
    let obs1 := K.div (OrderedField.ofNat K 222) (OrderedField.ofNat K 10000)
    let obs2 := K.div (OrderedField.ofNat K 429) (OrderedField.ofNat K 10000)
    K.lt (K.mul t1_a c2_a) (K.pow c 2) ∧
    (∀ c1, K.le c1 t1_a → K.lt (K.mul c1 c2_a) (K.pow c 2)) ∧
    K.lt (K.mul t1_b c2_b) (K.pow c 2) ∧
    (∀ c1, K.le c1 t1_b → K.lt (K.mul c1 c2_b) (K.pow c 2)) ∧
    K.lt K.zero obs1 ∧
    K.le obs1 obs2 ∧
    K.lt (K.mul obs1 obs2) (K.pow c 2) := by
  dsimp only
  have hc2 : K.pow (cTarget573 K) 2 =
      K.div (OrderedField.ofNat K (4573 * 4573)) (OrderedField.ofNat K (136080 * 136080)) :=
    OrderedField.ofNat_div_pow_two K (by omega)
  have ha : K.lt
      (K.mul (K.div (OrderedField.ofNat K 2626) (OrderedField.ofNat K 100000))
             (K.div (OrderedField.ofNat K 43) (OrderedField.ofNat K 1000)))
      (K.pow (cTarget573 K) 2) := by
    rw [OrderedField.ofNat_div_mul_div K (by omega) (by omega), hc2]
    exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  have hb : K.lt
      (K.mul (K.div (OrderedField.ofNat K 2439) (OrderedField.ofNat K 100000))
             (K.div (OrderedField.ofNat K 463) (OrderedField.ofNat K 10000)))
      (K.pow (cTarget573 K) 2) := by
    rw [OrderedField.ofNat_div_mul_div K (by omega) (by omega), hc2]
    exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  have hobs : K.lt
      (K.mul (K.div (OrderedField.ofNat K 222) (OrderedField.ofNat K 10000))
             (K.div (OrderedField.ofNat K 429) (OrderedField.ofNat K 10000)))
      (K.pow (cTarget573 K) 2) := by
    rw [OrderedField.ofNat_div_mul_div K (by omega) (by omega), hc2]
    exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  have hc2a_nn : K.le K.zero (K.div (OrderedField.ofNat K 43) (OrderedField.ofNat K 1000)) :=
    K.le_of_lt _ _ (OrderedField.ofNat_div_pos K (by omega) (by omega))
  have hc2b_nn : K.le K.zero (K.div (OrderedField.ofNat K 463) (OrderedField.ofNat K 10000)) :=
    K.le_of_lt _ _ (OrderedField.ofNat_div_pos K (by omega) (by omega))
  refine ⟨ha, ?_, hb, ?_, OrderedField.ofNat_div_pos K (by omega) (by omega), ?_, hobs⟩
  · intro c1 hle
    exact K.lt_of_le_of_lt _ _ _ (K.mul_le_mul_of_nonneg_right hc2a_nn hle) ha
  · intro c1 hle
    exact K.lt_of_le_of_lt _ _ _ (K.mul_le_mul_of_nonneg_right hc2b_nn hle) hb
  · exact K.le_of_lt _ _ (OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide))

-- =========================================================================
-- SECTION 2: Exact 3-Way Thermodynamic Closure Identity (thm_05)
-- =========================================================================

/-- Theorem 5 (Exact 3-Way Thermodynamic Closure Identity):
    Over any OrderedField K, for M = 2*K_blocks and nonnegative per-block effective
    rates p_all, p_even, p_odd_given_even satisfying:
      Pr(E_all) = Pr(E_even) * Pr(E_odd | E_even),
      Pr(E_all) = p_all^M,
      Pr(E_even) = p_even^K_blocks,
      Pr(E_odd | E_even) = p_odd_given_even^K_blocks:
    1. p_all^M = p_even^K_blocks * p_odd_given_even^K_blocks,
    2. (p_all^2)^K_blocks = (p_even * p_odd_given_even)^K_blocks,
    3. For every K_blocks >= 1: p_all^2 = p_even * p_odd_given_even. -/
theorem thm_05_exact_3way_thermodynamic_closure {F : Type} (K : OrderedField F)
    (M K_blocks : Nat) (hM : M = 2 * K_blocks)
    (prAll prEven prOddGivenEven pAll pEven pOddGivenEven : F)
    (hFactor : prAll = K.mul prEven prOddGivenEven)
    (hAll : prAll = K.pow pAll M)
    (hEven : prEven = K.pow pEven K_blocks)
    (hOdd : prOddGivenEven = K.pow pOddGivenEven K_blocks)
    (hpAll_nn : K.le K.zero pAll)
    (hpEven_nn : K.le K.zero pEven)
    (hpOdd_nn : K.le K.zero pOddGivenEven) :
    K.pow pAll M = K.mul (K.pow pEven K_blocks) (K.pow pOddGivenEven K_blocks) ∧
    K.pow (K.pow pAll 2) K_blocks = K.pow (K.mul pEven pOddGivenEven) K_blocks ∧
    (1 ≤ K_blocks → K.pow pAll 2 = K.mul pEven pOddGivenEven) := by
  have h1 : K.pow pAll M = K.mul (K.pow pEven K_blocks) (K.pow pOddGivenEven K_blocks) := by
    rw [← hAll, hFactor, hEven, hOdd]
  have h2 : K.pow (K.pow pAll 2) K_blocks = K.pow (K.mul pEven pOddGivenEven) K_blocks := by
    rw [← K.pow_mul, ← hM, h1, K.mul_pow]
  refine ⟨h1, h2, ?_⟩
  intro hK1
  exact K.eq_of_pow_eq hK1 (K.pow_nonneg hpAll_nn 2)
    (K.mul_nonneg _ _ hpEven_nn hpOdd_nn) h2

-- =========================================================================
-- SECTION 3: Zero-Seam Even-Parity Periodic Torus Geometry & 64-Step Extension
--            (thm_06..thm_10)
-- =========================================================================

/-- Theorem 6 (Zero Face-Adjacent Pairs Among Same-Parity Blocks on T_{2k}^4):
    For EVERY even block-torus B = 2*k (k >= 1, in particular B = 2*k >= 4),
    any two face-adjacent blocks on T_B^4 have OPPOSITE parity; hence
    same-parity blocks have 0 face-adjacent pairs. -/
theorem thm_06_same_parity_zero_face_neighbors (k : Nat) (_hk : 1 ≤ k)
    (a b : TorusBlock) (hadj : TorusBlock.faceAdj (2 * k) a b) :
    a.isEven ≠ b.isEven := by
  have hstep : ∀ x : Nat, ((x + 1) % (2 * k)) % 2 = (x + 1) % 2 := by
    intro x
    exact Nat.mod_mod_of_dvd (x + 1) ⟨k, rfl⟩
  have hflip : ∀ x y : Nat, (y = (x + 1) % (2 * k) ∨ x = (y + 1) % (2 * k)) →
      y % 2 ≠ x % 2 := by
    intro x y h
    rcases h with rfl | rfl
    · rw [hstep]; omega
    · rw [hstep]; omega
  unfold TorusBlock.isEven
  intro heq
  have hpar : (a.b0 + a.b1 + a.b2 + a.b3) % 2 = (b.b0 + b.b1 + b.b2 + b.b3) % 2 := by
    by_cases ha : (a.b0 + a.b1 + a.b2 + a.b3) % 2 = 0
    · simp only [ha, beq_self_eq_true] at heq
      have hb : ((b.b0 + b.b1 + b.b2 + b.b3) % 2 == 0) = true := heq.symm
      simp only [beq_iff_eq] at hb
      omega
    · have ha1 : (a.b0 + a.b1 + a.b2 + a.b3) % 2 = 1 := by omega
      have haf : ((a.b0 + a.b1 + a.b2 + a.b3) % 2 == 0) = false := by
        simp [beq_eq_false_iff_ne]; omega
      rw [haf] at heq
      have hbf : ((b.b0 + b.b1 + b.b2 + b.b3) % 2 == 0) = false := heq.symm
      simp only [beq_eq_false_iff_ne] at hbf
      omega
  rcases hadj with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
                   ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · rw [h1, h2, h3] at hpar; have := hflip a.b0 b.b0 h0; omega
  · rw [h0, h2, h3] at hpar; have := hflip a.b1 b.b1 h1; omega
  · rw [h0, h1, h3] at hpar; have := hflip a.b2 b.b2 h2; omega
  · rw [h0, h1, h2] at hpar; have := hflip a.b3 b.b3 h3; omega

/-- The exact 12 even-parity link-sharing neighbors of block 0 on T_B^4:
    e_mu + (B - 1) * e_nu for mu != nu in {0, 1, 2, 3}. -/
def evenNeighbors12 (B : Nat) : List TorusBlock :=
  let m := B - 1
  [ ⟨1, m, 0, 0⟩, ⟨1, 0, m, 0⟩, ⟨1, 0, 0, m⟩,
    ⟨m, 1, 0, 0⟩, ⟨0, 1, m, 0⟩, ⟨0, 1, 0, m⟩,
    ⟨m, 0, 1, 0⟩, ⟨0, m, 1, 0⟩, ⟨0, 0, 1, m⟩,
    ⟨m, 0, 0, 1⟩, ⟨0, m, 0, 1⟩, ⟨0, 0, m, 1⟩ ]

/-- Exact predicate for a link l in L(B_0^96) to be shared with EVEN \ {0} on T_{2k}^4 (k >= 2):
    there exist distinct transverse axes mu != nu (both != l.dir) with l.base[mu] = 2
    and l.base[nu] = 0. -/
def inEvenSharedLink (l : LinkZ) : Bool :=
  let has2 (i : Nat) : Bool :=
    match i with
    | 0 => l.dir != 0 && l.base.x0 == 2
    | 1 => l.dir != 1 && l.base.x1 == 2
    | 2 => l.dir != 2 && l.base.x2 == 2
    | _ => l.dir != 3 && l.base.x3 == 2
  let has0 (i : Nat) : Bool :=
    match i with
    | 0 => l.dir != 0 && l.base.x0 == 0
    | 1 => l.dir != 1 && l.base.x1 == 0
    | 2 => l.dir != 2 && l.base.x2 == 0
    | _ => l.dir != 3 && l.base.x3 == 0
  inLinkSupport0 l &&
  allDirs.any (fun mu => has2 mu && allDirs.any (fun nu => (mu != nu) && has0 nu))

/-- Single-axis overlap helper on the periodic torus T_B^4 for B >= 4 (L = 2*B >= 8). -/
theorem torus_axis_overlap_B_ge_4 (B d dir v b : Nat) (hB : 4 ≤ B) (hb : b < B)
    (h0 : if d = dir then (v = 0 ∨ v = 1) else (v = 0 ∨ v = 1 ∨ v = 2))
    (hsup : if dir = d then (v = 2 * b ∨ v = 2 * b + 1)
            else (v = 2 * b ∨ v = 2 * b + 1 ∨ v = (2 * b + 2) % (2 * B))) :
    (b = 0 ∨ b = 1 ∨ b = B - 1) ∧
    (b = 1 → dir ≠ d ∧ v = 2) ∧
    (b = B - 1 → dir ≠ d ∧ v = 0 ∧ v = (2 * b + 2) % (2 * B)) := by
  have hwrap : (2 * (B - 1) + 2) % (2 * B) = 0 := by
    have h1 : 2 * (B - 1) + 2 = 2 * B := by omega
    rw [h1, Nat.mod_self]
  by_cases hd : dir = d
  · have hd' : d = dir := hd.symm
    rw [ite_pos hd'] at h0
    rw [ite_pos hd] at hsup
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have hd' : d ≠ dir := fun h => hd h.symm
    rw [ite_neg hd'] at h0
    rw [ite_neg hd] at hsup
    have hb_cases : b = 0 ∨ b = 1 ∨ b = B - 1 := by
      rcases hsup with hv | hv | hv
      · omega
      · omega
      · by_cases hlt : b < B - 1
        · have hmod : (2 * b + 2) % (2 * B) = 2 * b + 2 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hv
          omega
        · right; right; omega
    refine ⟨hb_cases, ?_, ?_⟩
    · intro hb1
      subst hb1
      have hmod : (2 * 1 + 2) % (2 * B) = 4 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hsup
      exact ⟨hd, by omega⟩
    · intro hbm
      subst hbm
      rw [hwrap] at hsup
      refine ⟨hd, by omega, by rw [hwrap]; omega⟩

/-- Helper: extract coordinate ranges and twos<=1 from inLinkSupport0 l = true. -/
theorem inLinkSupport0_props (l : LinkZ) (hl : inLinkSupport0 l = true) :
    l.dir < 4 ∧
    (if 0 = l.dir then (l.base.x0.toNat = 0 ∨ l.base.x0.toNat = 1)
     else (l.base.x0.toNat = 0 ∨ l.base.x0.toNat = 1 ∨ l.base.x0.toNat = 2)) ∧
    (if 1 = l.dir then (l.base.x1.toNat = 0 ∨ l.base.x1.toNat = 1)
     else (l.base.x1.toNat = 0 ∨ l.base.x1.toNat = 1 ∨ l.base.x1.toNat = 2)) ∧
    (if 2 = l.dir then (l.base.x2.toNat = 0 ∨ l.base.x2.toNat = 1)
     else (l.base.x2.toNat = 0 ∨ l.base.x2.toNat = 1 ∨ l.base.x2.toNat = 2)) ∧
    (if 3 = l.dir then (l.base.x3.toNat = 0 ∨ l.base.x3.toNat = 1)
     else (l.base.x3.toNat = 0 ∨ l.base.x3.toNat = 1 ∨ l.base.x3.toNat = 2)) ∧
    ((if l.dir ≠ 0 ∧ l.base.x0.toNat = 2 then 1 else 0) +
     (if l.dir ≠ 1 ∧ l.base.x1.toNat = 2 then 1 else 0) +
     (if l.dir ≠ 2 ∧ l.base.x2.toNat = 2 then 1 else 0) +
     (if l.dir ≠ 3 ∧ l.base.x3.toNat = 2 then 1 else 0) ≤ 1) ∧
    (l.base.x0 ≥ 0 ∧ l.base.x1 ≥ 0 ∧ l.base.x2 ≥ 0 ∧ l.base.x3 ≥ 0) := by
  have hdir : l.dir < 4 := by
    unfold inLinkSupport0 at hl; split at hl <;> simp_all
  have hnd : ¬ (l.dir ≥ 4) := by omega
  unfold inLinkSupport0 at hl
  simp only [hnd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, htw⟩
  have c0 : (if 0 = l.dir then (l.base.x0 = 0 ∨ l.base.x0 = 1)
             else (l.base.x0 = 0 ∨ l.base.x0 = 1 ∨ l.base.x0 = 2)) := by
    by_cases hd : 0 = l.dir
    · simp only [hd, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h0 ⊢; exact h0
    · have hf : (0 == l.dir) = false := beq_false_of_ne hd
      simp only [hd, hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h0 ⊢
      rcases h0 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have c1 : (if 1 = l.dir then (l.base.x1 = 0 ∨ l.base.x1 = 1)
             else (l.base.x1 = 0 ∨ l.base.x1 = 1 ∨ l.base.x1 = 2)) := by
    by_cases hd : 1 = l.dir
    · simp only [hd, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h1 ⊢; exact h1
    · have hf : (1 == l.dir) = false := beq_false_of_ne hd
      simp only [hd, hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h1 ⊢
      rcases h1 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have c2 : (if 2 = l.dir then (l.base.x2 = 0 ∨ l.base.x2 = 1)
             else (l.base.x2 = 0 ∨ l.base.x2 = 1 ∨ l.base.x2 = 2)) := by
    by_cases hd : 2 = l.dir
    · simp only [hd, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h2 ⊢; exact h2
    · have hf : (2 == l.dir) = false := beq_false_of_ne hd
      simp only [hd, hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h2 ⊢
      rcases h2 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have c3 : (if 3 = l.dir then (l.base.x3 = 0 ∨ l.base.x3 = 1)
             else (l.base.x3 = 0 ∨ l.base.x3 = 1 ∨ l.base.x3 = 2)) := by
    by_cases hd : 3 = l.dir
    · simp only [hd, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h3 ⊢; exact h3
    · have hf : (3 == l.dir) = false := beq_false_of_ne hd
      simp only [hd, hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h3 ⊢
      rcases h3 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hnn : l.base.x0 ≥ 0 ∧ l.base.x1 ≥ 0 ∧ l.base.x2 ≥ 0 ∧ l.base.x3 ≥ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hd : 0 = l.dir
      · rw [ite_pos hd] at c0; omega
      · rw [ite_neg hd] at c0; omega
    · by_cases hd : 1 = l.dir
      · rw [ite_pos hd] at c1; omega
      · rw [ite_neg hd] at c1; omega
    · by_cases hd : 2 = l.dir
      · rw [ite_pos hd] at c2; omega
      · rw [ite_neg hd] at c2; omega
    · by_cases hd : 3 = l.dir
      · rw [ite_pos hd] at c3; omega
      · rw [ite_neg hd] at c3; omega
  refine ⟨hdir, ?_, ?_, ?_, ?_, ?_, hnn⟩
  · by_cases hd : 0 = l.dir
    · rw [ite_pos hd] at c0 ⊢; omega
    · rw [ite_neg hd] at c0 ⊢; omega
  · by_cases hd : 1 = l.dir
    · rw [ite_pos hd] at c1 ⊢; omega
    · rw [ite_neg hd] at c1 ⊢; omega
  · by_cases hd : 2 = l.dir
    · rw [ite_pos hd] at c2 ⊢; omega
    · rw [ite_neg hd] at c2 ⊢; omega
  · by_cases hd : 3 = l.dir
    · rw [ite_pos hd] at c3 ⊢; omega
    · rw [ite_neg hd] at c3 ⊢; omega
  · have e0 : (if l.dir ≠ 0 ∧ l.base.x0.toNat = 2 then 1 else 0) =
              (if (l.dir != 0) = true ∧ (l.base.x0 == 2) = true then 1 else 0) := by
      by_cases h : l.dir ≠ 0 ∧ l.base.x0.toNat = 2
      · have hx : l.base.x0 = 2 := by omega
        have h' : (l.dir != 0) = true ∧ (l.base.x0 == 2) = true := by
          simp [h.1, hx]
        rw [ite_pos h, ite_pos h']
      · have h' : ¬ ((l.dir != 0) = true ∧ (l.base.x0 == 2) = true) := by
          simp only [bne_iff_ne, beq_iff_eq]; intro ⟨ha, hb⟩; exact h ⟨ha, by omega⟩
        rw [ite_neg h, ite_neg h']
    have e1 : (if l.dir ≠ 1 ∧ l.base.x1.toNat = 2 then 1 else 0) =
              (if (l.dir != 1) = true ∧ (l.base.x1 == 2) = true then 1 else 0) := by
      by_cases h : l.dir ≠ 1 ∧ l.base.x1.toNat = 2
      · have hx : l.base.x1 = 2 := by omega
        have h' : (l.dir != 1) = true ∧ (l.base.x1 == 2) = true := by
          simp [h.1, hx]
        rw [ite_pos h, ite_pos h']
      · have h' : ¬ ((l.dir != 1) = true ∧ (l.base.x1 == 2) = true) := by
          simp only [bne_iff_ne, beq_iff_eq]; intro ⟨ha, hb⟩; exact h ⟨ha, by omega⟩
        rw [ite_neg h, ite_neg h']
    have e2 : (if l.dir ≠ 2 ∧ l.base.x2.toNat = 2 then 1 else 0) =
              (if (l.dir != 2) = true ∧ (l.base.x2 == 2) = true then 1 else 0) := by
      by_cases h : l.dir ≠ 2 ∧ l.base.x2.toNat = 2
      · have hx : l.base.x2 = 2 := by omega
        have h' : (l.dir != 2) = true ∧ (l.base.x2 == 2) = true := by
          simp [h.1, hx]
        rw [ite_pos h, ite_pos h']
      · have h' : ¬ ((l.dir != 2) = true ∧ (l.base.x2 == 2) = true) := by
          simp only [bne_iff_ne, beq_iff_eq]; intro ⟨ha, hb⟩; exact h ⟨ha, by omega⟩
        rw [ite_neg h, ite_neg h']
    have e3 : (if l.dir ≠ 3 ∧ l.base.x3.toNat = 2 then 1 else 0) =
              (if (l.dir != 3) = true ∧ (l.base.x3 == 2) = true then 1 else 0) := by
      by_cases h : l.dir ≠ 3 ∧ l.base.x3.toNat = 2
      · have hx : l.base.x3 = 2 := by omega
        have h' : (l.dir != 3) = true ∧ (l.base.x3 == 2) = true := by
          simp [h.1, hx]
        rw [ite_pos h, ite_pos h']
      · have h' : ¬ ((l.dir != 3) = true ∧ (l.base.x3 == 2) = true) := by
          simp only [bne_iff_ne, beq_iff_eq]; intro ⟨ha, hb⟩; exact h ⟨ha, by omega⟩
        rw [ite_neg h, ite_neg h']
    omega

/-- Small arithmetic helper: an even non-zero 4-tuple in {0, 1, 2k-1}^4 (k >= 2)
    with at most one 1 and at most one 2k-1 must have EXACTLY one 1 and one 2k-1,
    and hence belongs to `evenNeighbors12 (2*k)`. -/
theorem even_tuple_classification (k b0 b1 b2 b3 : Nat) (hk : 2 ≤ k)
    (h0 : b0 = 0 ∨ b0 = 1 ∨ b0 = 2 * k - 1)
    (h1 : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 * k - 1)
    (h2 : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 * k - 1)
    (h3 : b3 = 0 ∨ b3 = 1 ∨ b3 = 2 * k - 1)
    (hne : ¬ (b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0))
    (heven : (b0 + b1 + b2 + b3) % 2 = 0)
    (hones : (if b0 = 1 then 1 else 0) + (if b1 = 1 then 1 else 0) +
             (if b2 = 1 then 1 else 0) + (if b3 = 1 then 1 else 0) ≤ 1)
    (hms : (if b0 = 2 * k - 1 then 1 else 0) + (if b1 = 2 * k - 1 then 1 else 0) +
           (if b2 = 2 * k - 1 then 1 else 0) + (if b3 = 2 * k - 1 then 1 else 0) ≤ 1) :
    (b0 = 1 ∨ b1 = 1 ∨ b2 = 1 ∨ b3 = 1) ∧
    (b0 = 2 * k - 1 ∨ b1 = 2 * k - 1 ∨ b2 = 2 * k - 1 ∨ b3 = 2 * k - 1) ∧
    (TorusBlock.mk b0 b1 b2 b3) ∈ evenNeighbors12 (2 * k) := by
  have hm1 : 2 * k - 1 ≠ 1 := by omega
  have hm0 : 2 * k - 1 ≠ 0 := by omega
  rcases h0 with rfl | rfl | rfl <;>
  rcases h1 with rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl <;>
  first
  | (exfalso; simp only [hm1, hm1.symm, hm0.symm, ↓reduceIte] at hones hms; omega)
  | exact ⟨by omega, by omega, by unfold evenNeighbors12; simp⟩

/-- Helper: on T_{2k}^4 (k >= 2, B = 2*k >= 4), an even-parity block b != 0 shares
    link l in L(B_0^96) iff b is in evenNeighbors12 B and l matches its (mu, nu). -/
theorem even_torus_link_shared_iff (k : Nat) (hk : 2 ≤ k) (l : LinkZ)
    (hl : inLinkSupport0 l = true) :
    (∃ b : TorusBlock,
      b.inBounds (2 * k) ∧
      b ≠ ⟨0, 0, 0, 0⟩ ∧
      b.isEven = true ∧
      inTorusLinkSupport (2 * k) b
        l.base.x0.toNat l.base.x1.toNat l.base.x2.toNat l.base.x3.toNat l.dir) ↔
    inEvenSharedLink l = true := by
  have hB : 4 ≤ 2 * k := by omega
  have hwrap : (2 * (2 * k - 1) + 2) % (2 * (2 * k)) = 0 := by
    have h1 : 2 * (2 * k - 1) + 2 = 2 * (2 * k) := by omega
    rw [h1, Nat.mod_self]
  have h2mod : 2 % (2 * (2 * k)) = 2 := Nat.mod_eq_of_lt (by omega)
  have h4mod : 4 % (2 * (2 * k)) = 4 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨hdir, r0, r1, r2, r3, htw0, hnn⟩ := inLinkSupport0_props l hl
  constructor
  · rintro ⟨b, ⟨hb0, hb1, hb2, hb3⟩, hne, heven, ⟨_, s0, s1, s2, s3, htwb⟩⟩
    have o0 := torus_axis_overlap_B_ge_4 (2 * k) 0 l.dir l.base.x0.toNat b.b0 hB hb0 r0 s0
    have o1 := torus_axis_overlap_B_ge_4 (2 * k) 1 l.dir l.base.x1.toNat b.b1 hB hb1 r1 s1
    have o2 := torus_axis_overlap_B_ge_4 (2 * k) 2 l.dir l.base.x2.toNat b.b2 hB hb2 r2 s2
    have o3 := torus_axis_overlap_B_ge_4 (2 * k) 3 l.dir l.base.x3.toNat b.b3 hB hb3 r3 s3
    have hones :
        (if b.b0 = 1 then 1 else 0) + (if b.b1 = 1 then 1 else 0) +
        (if b.b2 = 1 then 1 else 0) + (if b.b3 = 1 then 1 else 0) ≤ 1 := by
      have q0 : (if b.b0 = 1 then 1 else 0) ≤ (if l.dir ≠ 0 ∧ l.base.x0.toNat = 2 then 1 else 0) := by
        by_cases h : b.b0 = 1
        · have ⟨hd, hv⟩ := o0.2.1 h; simp [h, hd, hv]
        · simp [h]
      have q1 : (if b.b1 = 1 then 1 else 0) ≤ (if l.dir ≠ 1 ∧ l.base.x1.toNat = 2 then 1 else 0) := by
        by_cases h : b.b1 = 1
        · have ⟨hd, hv⟩ := o1.2.1 h; simp [h, hd, hv]
        · simp [h]
      have q2 : (if b.b2 = 1 then 1 else 0) ≤ (if l.dir ≠ 2 ∧ l.base.x2.toNat = 2 then 1 else 0) := by
        by_cases h : b.b2 = 1
        · have ⟨hd, hv⟩ := o2.2.1 h; simp [h, hd, hv]
        · simp [h]
      have q3 : (if b.b3 = 1 then 1 else 0) ≤ (if l.dir ≠ 3 ∧ l.base.x3.toNat = 2 then 1 else 0) := by
        by_cases h : b.b3 = 1
        · have ⟨hd, hv⟩ := o3.2.1 h; simp [h, hd, hv]
        · simp [h]
      omega
    have hms :
        (if b.b0 = 2 * k - 1 then 1 else 0) + (if b.b1 = 2 * k - 1 then 1 else 0) +
        (if b.b2 = 2 * k - 1 then 1 else 0) + (if b.b3 = 2 * k - 1 then 1 else 0) ≤ 1 := by
      have q0 : (if b.b0 = 2 * k - 1 then 1 else 0) ≤
                (if l.dir ≠ 0 ∧ l.base.x0.toNat = (2 * b.b0 + 2) % (2 * (2 * k)) then 1 else 0) := by
        by_cases h : b.b0 = 2 * k - 1
        · have ⟨hd, _, hv⟩ := o0.2.2 h; simp [h, hd, hv]
        · simp [h]
      have q1 : (if b.b1 = 2 * k - 1 then 1 else 0) ≤
                (if l.dir ≠ 1 ∧ l.base.x1.toNat = (2 * b.b1 + 2) % (2 * (2 * k)) then 1 else 0) := by
        by_cases h : b.b1 = 2 * k - 1
        · have ⟨hd, _, hv⟩ := o1.2.2 h; simp [h, hd, hv]
        · simp [h]
      have q2 : (if b.b2 = 2 * k - 1 then 1 else 0) ≤
                (if l.dir ≠ 2 ∧ l.base.x2.toNat = (2 * b.b2 + 2) % (2 * (2 * k)) then 1 else 0) := by
        by_cases h : b.b2 = 2 * k - 1
        · have ⟨hd, _, hv⟩ := o2.2.2 h; simp [h, hd, hv]
        · simp [h]
      have q3 : (if b.b3 = 2 * k - 1 then 1 else 0) ≤
                (if l.dir ≠ 3 ∧ l.base.x3.toNat = (2 * b.b3 + 2) % (2 * (2 * k)) then 1 else 0) := by
        by_cases h : b.b3 = 2 * k - 1
        · have ⟨hd, _, hv⟩ := o3.2.2 h; simp [h, hd, hv]
        · simp [h]
      omega
    have heven' : (b.b0 + b.b1 + b.b2 + b.b3) % 2 = 0 := by
      unfold TorusBlock.isEven at heven
      simpa [beq_iff_eq] using heven
    have hne' : ¬ (b.b0 = 0 ∧ b.b1 = 0 ∧ b.b2 = 0 ∧ b.b3 = 0) := by
      intro ⟨z0, z1, z2, z3⟩; cases b; simp_all
    have hcls := even_tuple_classification k b.b0 b.b1 b.b2 b.b3 hk
      o0.1 o1.1 o2.1 o3.1 hne' heven' hones hms
    have hex1 := hcls.1
    have hexm := hcls.2.1
    unfold inEvenSharedLink
    simp only [hl, Bool.true_and, List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
    have htoNat : ∀ (x : Int) (n : Nat), x ≥ 0 → x.toNat = n → x = (n : Int) := by
      intro x n hx h; omega
    have hmu : ∃ mu : Nat, mu ∈ allDirs ∧ l.dir ≠ mu ∧
        (match mu with | 0 => l.base.x0 | 1 => l.base.x1 | 2 => l.base.x2 | _ => l.base.x3) = 2 := by
      rcases hex1 with h | h | h | h
      · have ⟨hd, hv⟩ := o0.2.1 h; exact ⟨0, by decide, hd, htoNat l.base.x0 2 hnn.1 hv⟩
      · have ⟨hd, hv⟩ := o1.2.1 h; exact ⟨1, by decide, hd, htoNat l.base.x1 2 hnn.2.1 hv⟩
      · have ⟨hd, hv⟩ := o2.2.1 h; exact ⟨2, by decide, hd, htoNat l.base.x2 2 hnn.2.2.1 hv⟩
      · have ⟨hd, hv⟩ := o3.2.1 h; exact ⟨3, by decide, hd, htoNat l.base.x3 2 hnn.2.2.2 hv⟩
    have hnu : ∃ nu : Nat, nu ∈ allDirs ∧ l.dir ≠ nu ∧
        (match nu with | 0 => l.base.x0 | 1 => l.base.x1 | 2 => l.base.x2 | _ => l.base.x3) = 0 := by
      rcases hexm with h | h | h | h
      · have ⟨hd, hv, _⟩ := o0.2.2 h; exact ⟨0, by decide, hd, htoNat l.base.x0 0 hnn.1 hv⟩
      · have ⟨hd, hv, _⟩ := o1.2.2 h; exact ⟨1, by decide, hd, htoNat l.base.x1 0 hnn.2.1 hv⟩
      · have ⟨hd, hv, _⟩ := o2.2.2 h; exact ⟨2, by decide, hd, htoNat l.base.x2 0 hnn.2.2.1 hv⟩
      · have ⟨hd, hv, _⟩ := o3.2.2 h; exact ⟨3, by decide, hd, htoNat l.base.x3 0 hnn.2.2.2 hv⟩
    rcases hmu with ⟨mu, hmu_in, hmu_d, hmu_v⟩
    rcases hnu with ⟨nu, hnu_in, hnu_d, hnu_v⟩
    have hne_mn : mu ≠ nu := by
      intro h; subst h; omega
    have hmu_c : mu = 0 ∨ mu = 1 ∨ mu = 2 ∨ mu = 3 := by simpa [allDirs] using hmu_in
    have hnu_c : nu = 0 ∨ nu = 1 ∨ nu = 2 ∨ nu = 3 := by simpa [allDirs] using hnu_in
    refine ⟨mu, hmu_in, ?_, nu, hnu_in, hne_mn, ?_⟩
    · rcases hmu_c with rfl | rfl | rfl | rfl <;>
      exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hmu_d, beq_iff_eq.mpr hmu_v⟩
    · rcases hnu_c with rfl | rfl | rfl | rfl <;>
      exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hnu_d, beq_iff_eq.mpr hnu_v⟩
  · -- Converse: given inEvenSharedLink l = true, exhibit the concrete neighbor e_mu + (2k-1)*e_nu!
    intro hsh
    unfold inEvenSharedLink at hsh
    simp only [hl, Bool.true_and, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hsh
    rcases hsh with ⟨mu, hmu_in, hmu_2, nu, hnu_in, hne_mn, hnu_0⟩
    have hmu_c : mu = 0 ∨ mu = 1 ∨ mu = 2 ∨ mu = 3 := by simpa [allDirs] using hmu_in
    have hnu_c : nu = 0 ∨ nu = 1 ∨ nu = 2 ∨ nu = 3 := by simpa [allDirs] using hnu_in
    -- Build b = e_mu + (2k-1)*e_nu
    let m := 2 * k - 1
    let b : TorusBlock :=
      ⟨if mu = 0 then 1 else if nu = 0 then m else 0,
       if mu = 1 then 1 else if nu = 1 then m else 0,
       if mu = 2 then 1 else if nu = 2 then m else 0,
       if mu = 3 then 1 else if nu = 3 then m else 0⟩
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · unfold TorusBlock.inBounds; dsimp only [b, m]
      have hite : ∀ (p q : Prop) [Decidable p] [Decidable q],
          (if p then 1 else if q then 2 * k - 1 else 0) < 2 * k := by
        intro p q _ _
        split
        · omega
        · split <;> omega
      exact ⟨hite _ _, hite _ _, hite _ _, hite _ _⟩
    · intro h0
      have hb0 : b.b0 = 0 := congrArg TorusBlock.b0 h0
      have hb1 : b.b1 = 0 := congrArg TorusBlock.b1 h0
      have hb2 : b.b2 = 0 := congrArg TorusBlock.b2 h0
      have hb3 : b.b3 = 0 := congrArg TorusBlock.b3 h0
      dsimp only [b] at hb0 hb1 hb2 hb3
      rcases hmu_c with rfl | rfl | rfl | rfl <;> simp at hb0 hb1 hb2 hb3
    · unfold TorusBlock.isEven; dsimp only [b, m]
      rcases hmu_c with rfl | rfl | rfl | rfl <;>
      rcases hnu_c with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne_mn | (simp; omega)
    · -- Verify inTorusLinkSupport (2*k) b l
      have hnot2 : ∀ i : Nat, i < 4 → i ≠ mu → ¬ (l.dir ≠ i ∧
          (match i with | 0 => l.base.x0.toNat | 1 => l.base.x1.toNat
                        | 2 => l.base.x2.toNat | _ => l.base.x3.toNat) = 2) := by
        intro i hi4 hi ⟨hdi, hvi⟩
        have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        have hit0 : l.dir ≠ 0 ∧ l.base.x0.toNat = 2 →
            (if l.dir ≠ 0 ∧ l.base.x0.toNat = 2 then 1 else 0) = 1 := fun h => ite_pos h
        have hit1 : l.dir ≠ 1 ∧ l.base.x1.toNat = 2 →
            (if l.dir ≠ 1 ∧ l.base.x1.toNat = 2 then 1 else 0) = 1 := fun h => ite_pos h
        have hit2 : l.dir ≠ 2 ∧ l.base.x2.toNat = 2 →
            (if l.dir ≠ 2 ∧ l.base.x2.toNat = 2 then 1 else 0) = 1 := fun h => ite_pos h
        have hit3 : l.dir ≠ 3 ∧ l.base.x3.toNat = 2 →
            (if l.dir ≠ 3 ∧ l.base.x3.toNat = 2 then 1 else 0) = 1 := fun h => ite_pos h
        rcases hmu_c with rfl | rfl | rfl | rfl
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2
          have hx0 := hit0 ⟨hmu_2.1, by omega⟩
          rcases hi_c with rfl | rfl | rfl | rfl
          · exact hi rfl
          · have h2 := hit1 ⟨hdi, hvi⟩; omega
          · have h2 := hit2 ⟨hdi, hvi⟩; omega
          · have h2 := hit3 ⟨hdi, hvi⟩; omega
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2
          have hx1 := hit1 ⟨hmu_2.1, by omega⟩
          rcases hi_c with rfl | rfl | rfl | rfl
          · have h2 := hit0 ⟨hdi, hvi⟩; omega
          · exact hi rfl
          · have h2 := hit2 ⟨hdi, hvi⟩; omega
          · have h2 := hit3 ⟨hdi, hvi⟩; omega
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2
          have hx2 := hit2 ⟨hmu_2.1, by omega⟩
          rcases hi_c with rfl | rfl | rfl | rfl
          · have h2 := hit0 ⟨hdi, hvi⟩; omega
          · have h2 := hit1 ⟨hdi, hvi⟩; omega
          · exact hi rfl
          · have h2 := hit3 ⟨hdi, hvi⟩; omega
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2
          have hx3 := hit3 ⟨hmu_2.1, by omega⟩
          rcases hi_c with rfl | rfl | rfl | rfl
          · have h2 := hit0 ⟨hdi, hvi⟩; omega
          · have h2 := hit1 ⟨hdi, hvi⟩; omega
          · have h2 := hit2 ⟨hdi, hvi⟩; omega
          · exact hi rfl
      -- Helper for each coordinate i in {0, 1, 2, 3}
      have hcoord_ok : ∀ (i : Nat) (v : Nat) (bi : Nat),
          i < 4 →
          (if i = l.dir then (v = 0 ∨ v = 1) else (v = 0 ∨ v = 1 ∨ v = 2)) →
          (i ≠ mu → ¬ (l.dir ≠ i ∧ v = 2)) →
          (i = mu → l.dir ≠ i ∧ v = 2) →
          (i = nu → l.dir ≠ i ∧ v = 0) →
          bi = (if mu = i then 1 else if nu = i then m else 0) →
          (if l.dir = i then (v = 2 * bi ∨ v = 2 * bi + 1)
           else (v = 2 * bi ∨ v = 2 * bi + 1 ∨ v = (2 * bi + 2) % (2 * (2 * k)))) ∧
          ((if l.dir ≠ i ∧ v = (2 * bi + 2) % (2 * (2 * k)) then 1 else 0) ≤
           (if nu = i then 1 else 0)) := by
        intro i v bi _ hri hn2 hmu_c' hnu_c' hbi
        by_cases hmi : mu = i
        · subst hmi
          have ⟨hdi, hvi⟩ := hmu_c' rfl
          have hne' : nu ≠ mu := fun h => hne_mn h.symm
          rw [ite_pos rfl] at hbi; subst hbi
          simp [hdi, hne', hvi, h4mod]
        · have hmi' : i ≠ mu := fun h => hmi h.symm
          by_cases hni : nu = i
          · subst hni
            have ⟨hdi, hvi⟩ := hnu_c' rfl
            rw [ite_neg hmi, ite_pos rfl] at hbi; subst hbi
            simp [hdi, hvi, m, hwrap]
          · rw [ite_neg hmi, ite_neg hni] at hbi; subst hbi
            simp only [hni, ↓reduceIte, Nat.mul_zero, Nat.zero_add, h2mod]
            by_cases hdi : l.dir = i
            · have hdi' : i = l.dir := hdi.symm
              rw [ite_pos hdi'] at hri
              rw [ite_pos hdi]
              exact ⟨hri, by simp [hdi]⟩
            · have hdi' : i ≠ l.dir := fun h => hdi h.symm
              rw [ite_neg hdi'] at hri
              rw [ite_neg hdi]
              have hv2 : v ≠ 2 := fun hv => hn2 hmi' ⟨hdi, hv⟩
              refine ⟨?_, ?_⟩
              · rcases hri with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact absurd h hv2
              · simp [hv2]
      have c0 := hcoord_ok 0 l.base.x0.toNat b.b0 (by omega) r0 (hnot2 0 (by omega))
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2; exact ⟨hmu_2.1, by omega⟩)
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hnu_0; exact ⟨hnu_0.1, by omega⟩) rfl
      have c1 := hcoord_ok 1 l.base.x1.toNat b.b1 (by omega) r1 (hnot2 1 (by omega))
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2; exact ⟨hmu_2.1, by omega⟩)
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hnu_0; exact ⟨hnu_0.1, by omega⟩) rfl
      have c2 := hcoord_ok 2 l.base.x2.toNat b.b2 (by omega) r2 (hnot2 2 (by omega))
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2; exact ⟨hmu_2.1, by omega⟩)
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hnu_0; exact ⟨hnu_0.1, by omega⟩) rfl
      have c3 := hcoord_ok 3 l.base.x3.toNat b.b3 (by omega) r3 (hnot2 3 (by omega))
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmu_2; exact ⟨hmu_2.1, by omega⟩)
        (by intro h; subst h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hnu_0; exact ⟨hnu_0.1, by omega⟩) rfl
      have hsum_nu : (if nu = 0 then 1 else 0) + (if nu = 1 then 1 else 0) +
                     (if nu = 2 then 1 else 0) + (if nu = 3 then 1 else 0) ≤ 1 := by
        rcases hnu_c with rfl | rfl | rfl | rfl <;> decide
      exact ⟨hdir, c0.1, c1.1, c2.1, c3.1, by omega⟩

/-- Theorem 7 (Exact 12 Even-Parity Link-Sharing Neighbors, 72 Shared Links, 88 Free):
    For EVERY even block-torus B = 2*k >= 4 (k >= 2, L = 4*k >= 8):
      1. `evenNeighbors12 B` has exact length 12, all pairwise distinct, all in bounds,
         all non-zero, and all even-parity.
      2. Universally over ALL b in {0..B-1}^4 \ {0} with b.isEven = true:
         b shares a link with B_0^96 on T_B^4 iff b ∈ evenNeighbors12 B.
      3. Out of the 160 links of L(B_0^96), exact 72 are shared with EVEN \ {0}
         and exact 88 are free on T_B^4. -/
theorem thm_07_exact_12_even_neighbors_72_shared_88_free (k : Nat) (hk : 2 ≤ k) :
    let B := 2 * k
    (evenNeighbors12 B).length = 12 ∧
    (evenNeighbors12 B).Nodup ∧
    (∀ b ∈ evenNeighbors12 B, b.inBounds B ∧ b ≠ ⟨0, 0, 0, 0⟩ ∧ b.isEven = true) ∧
    (∀ b : TorusBlock, b.inBounds B → b ≠ ⟨0, 0, 0, 0⟩ → b.isEven = true →
      ((∃ l : LinkZ, inLinkSupport0 l = true ∧
          inTorusLinkSupport B b
            l.base.x0.toNat l.base.x1.toNat l.base.x2.toNat l.base.x3.toNat l.dir) ↔
       b ∈ evenNeighbors12 B)) ∧
    allB0Links.length = 160 ∧
    (allB0Links.filter inEvenSharedLink).length = 72 ∧
    (allB0Links.filter (fun l => !inEvenSharedLink l)).length = 88 := by
  dsimp only
  have hB : 4 ≤ 2 * k := by omega
  have hwrap : (2 * (2 * k - 1) + 2) % (2 * (2 * k)) = 0 := by
    have h1 : 2 * (2 * k - 1) + 2 = 2 * (2 * k) := by omega
    rw [h1, Nat.mod_self]
  have h2mod : 2 % (2 * (2 * k)) = 2 := Nat.mod_eq_of_lt (by omega)
  have h4mod : 4 % (2 * (2 * k)) = 4 := Nat.mod_eq_of_lt (by omega)
  refine ⟨rfl, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold evenNeighbors12
    have hm_ne_0 : 2 * k - 1 ≠ 0 := by omega
    have hm_ne_1 : 2 * k - 1 ≠ 1 := by omega
    simp [List.nodup_cons, hm_ne_0, hm_ne_1, hm_ne_0.symm, hm_ne_1.symm]
  · intro b hb
    unfold evenNeighbors12 at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by unfold TorusBlock.inBounds; dsimp only; omega,
           by intro h; injection h with h0 h1 h2 h3; omega,
           by unfold TorusBlock.isEven; dsimp only; simp only [beq_iff_eq]; omega⟩
  · intro b ⟨hb0, hb1, hb2, hb3⟩ hne heven
    constructor
    · rintro ⟨l, hl, ⟨_, s0, s1, s2, s3, htwb⟩⟩
      obtain ⟨_, r0, r1, r2, r3, htw0, _⟩ := inLinkSupport0_props l hl
      have o0 := torus_axis_overlap_B_ge_4 (2 * k) 0 l.dir l.base.x0.toNat b.b0 hB hb0 r0 s0
      have o1 := torus_axis_overlap_B_ge_4 (2 * k) 1 l.dir l.base.x1.toNat b.b1 hB hb1 r1 s1
      have o2 := torus_axis_overlap_B_ge_4 (2 * k) 2 l.dir l.base.x2.toNat b.b2 hB hb2 r2 s2
      have o3 := torus_axis_overlap_B_ge_4 (2 * k) 3 l.dir l.base.x3.toNat b.b3 hB hb3 r3 s3
      have hones :
          (if b.b0 = 1 then 1 else 0) + (if b.b1 = 1 then 1 else 0) +
          (if b.b2 = 1 then 1 else 0) + (if b.b3 = 1 then 1 else 0) ≤ 1 := by
        have q0 : (if b.b0 = 1 then 1 else 0) ≤ (if l.dir ≠ 0 ∧ l.base.x0.toNat = 2 then 1 else 0) := by
          by_cases h : b.b0 = 1
          · have ⟨hd, hv⟩ := o0.2.1 h; simp [h, hd, hv]
          · simp [h]
        have q1 : (if b.b1 = 1 then 1 else 0) ≤ (if l.dir ≠ 1 ∧ l.base.x1.toNat = 2 then 1 else 0) := by
          by_cases h : b.b1 = 1
          · have ⟨hd, hv⟩ := o1.2.1 h; simp [h, hd, hv]
          · simp [h]
        have q2 : (if b.b2 = 1 then 1 else 0) ≤ (if l.dir ≠ 2 ∧ l.base.x2.toNat = 2 then 1 else 0) := by
          by_cases h : b.b2 = 1
          · have ⟨hd, hv⟩ := o2.2.1 h; simp [h, hd, hv]
          · simp [h]
        have q3 : (if b.b3 = 1 then 1 else 0) ≤ (if l.dir ≠ 3 ∧ l.base.x3.toNat = 2 then 1 else 0) := by
          by_cases h : b.b3 = 1
          · have ⟨hd, hv⟩ := o3.2.1 h; simp [h, hd, hv]
          · simp [h]
        omega
      have hms :
          (if b.b0 = 2 * k - 1 then 1 else 0) + (if b.b1 = 2 * k - 1 then 1 else 0) +
          (if b.b2 = 2 * k - 1 then 1 else 0) + (if b.b3 = 2 * k - 1 then 1 else 0) ≤ 1 := by
        have q0 : (if b.b0 = 2 * k - 1 then 1 else 0) ≤
                  (if l.dir ≠ 0 ∧ l.base.x0.toNat = (2 * b.b0 + 2) % (2 * (2 * k)) then 1 else 0) := by
          by_cases h : b.b0 = 2 * k - 1
          · have ⟨hd, _, hv⟩ := o0.2.2 h; simp [h, hd, hv]
          · simp [h]
        have q1 : (if b.b1 = 2 * k - 1 then 1 else 0) ≤
                  (if l.dir ≠ 1 ∧ l.base.x1.toNat = (2 * b.b1 + 2) % (2 * (2 * k)) then 1 else 0) := by
          by_cases h : b.b1 = 2 * k - 1
          · have ⟨hd, _, hv⟩ := o1.2.2 h; simp [h, hd, hv]
          · simp [h]
        have q2 : (if b.b2 = 2 * k - 1 then 1 else 0) ≤
                  (if l.dir ≠ 2 ∧ l.base.x2.toNat = (2 * b.b2 + 2) % (2 * (2 * k)) then 1 else 0) := by
          by_cases h : b.b2 = 2 * k - 1
          · have ⟨hd, _, hv⟩ := o2.2.2 h; simp [h, hd, hv]
          · simp [h]
        have q3 : (if b.b3 = 2 * k - 1 then 1 else 0) ≤
                  (if l.dir ≠ 3 ∧ l.base.x3.toNat = (2 * b.b3 + 2) % (2 * (2 * k)) then 1 else 0) := by
          by_cases h : b.b3 = 2 * k - 1
          · have ⟨hd, _, hv⟩ := o3.2.2 h; simp [h, hd, hv]
          · simp [h]
        omega
      have heven' : (b.b0 + b.b1 + b.b2 + b.b3) % 2 = 0 := by
        unfold TorusBlock.isEven at heven
        simpa [beq_iff_eq] using heven
      have hne' : ¬ (b.b0 = 0 ∧ b.b1 = 0 ∧ b.b2 = 0 ∧ b.b3 = 0) := by
        intro ⟨z0, z1, z2, z3⟩; cases b; simp_all
      exact (even_tuple_classification k b.b0 b.b1 b.b2 b.b3 hk
        o0.1 o1.1 o2.1 o3.1 hne' heven' hones hms).2.2
    · -- Converse: every block in evenNeighbors12 (2*k) shares a concrete link with B_0^96!
      intro hmem
      unfold evenNeighbors12 at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨⟨2, 0, 0, 0⟩, 2⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨2, 0, 0, 0⟩, 1⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨2, 0, 0, 0⟩, 1⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 2, 0, 0⟩, 2⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 2, 0, 0⟩, 0⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 2, 0, 0⟩, 0⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 0, 2, 0⟩, 1⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 0, 2, 0⟩, 0⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 0, 2, 0⟩, 0⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 0, 0, 2⟩, 1⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 0, 0, 2⟩, 0⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩
      · exact ⟨⟨⟨0, 0, 0, 2⟩, 0⟩, by decide, by unfold inTorusLinkSupport; simp [hwrap, h2mod, h4mod]⟩

/-- Theorem 8 (Zero-Seam Theorem: L_own(0) cap L(EVEN \ {0}) = empty ON THE PERIODIC TORUS):
    For EVERY even block-torus B = 2*k >= 4 (k >= 2, L = 4*k >= 8) and EVERY owned link
    l in L_own(0), NO even-parity block b in EVEN \ {0} on T_B^4 contains l in its
    periodic-torus link support. ZERO PERIODIC SEAM! -/
theorem thm_08_zero_seam_l_own_disjoint_from_even (k : Nat) (hk : 2 ≤ k)
    (l : LinkZ) (hl : isLOwn0 l = true) :
    ¬ ∃ b : TorusBlock,
      b.inBounds (2 * k) ∧
      b ≠ ⟨0, 0, 0, 0⟩ ∧
      b.isEven = true ∧
      inTorusLinkSupport (2 * k) b
        l.base.x0.toNat l.base.x1.toNat l.base.x2.toNat l.base.x3.toNat l.dir := by
  unfold isLOwn0 SiteZ.isUnitBox at hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hd⟩
  have hne2_0 : (l.base.x0 == 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hne2_1 : (l.base.x1 == 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hne2_2 : (l.base.x2 == 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hne2_3 : (l.base.x3 == 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hsup : inLinkSupport0 l = true := by
    unfold inLinkSupport0
    have hnd : ¬ (l.dir ≥ 4) := by omega
    simp only [hnd, ↓reduceIte, hne2_0, hne2_1, hne2_2, hne2_3, Bool.and_false,
      Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, by omega⟩
    · split <;> simp [h0]
    · split <;> simp [h1]
    · split <;> simp [h2]
    · split <;> simp [h3]
  intro hex
  have hsh : inEvenSharedLink l = true := (even_torus_link_shared_iff k hk l hsup).mp hex
  unfold inEvenSharedLink at hsh
  simp only [allDirs, List.any_cons, List.any_nil, Bool.or_false,
    hne2_0, hne2_1, hne2_2, hne2_3, Bool.and_false, Bool.false_and] at hsh
  exact Bool.noConfusion hsh

def countEvenSharedLinks (p : PlaqZ) : Nat :=
  (plaqLinks p).filter inEvenSharedLink |>.length

/-- Theorem 9 (Exact Owned-Plaquette Split {0: 42, 1: 36, 2: 18, 3: 0, 4: 0} on T_{2k}^4):
    For EVERY even block-torus B = 2*k >= 4 (k >= 2, L = 4*k >= 8):
      1. For every owned plaquette p of B_0^96 and every link l of p, l lies in
         L(EVEN \ {0}) on T_B^4 iff `inEvenSharedLink l = true`.
      2. The 96 owned plaquettes of B_0^96 split by their count of links in L(EVEN \ {0})
         EXACTLY as {0: 42, 1: 36, 2: 18, 3: 0, 4: 0} (zero plaquettes with 3 or 4 links
         shared!). -/
theorem thm_09_exact_even_plaquette_split_42_36_18 (k : Nat) (hk : 2 ≤ k) :
    (∀ p ∈ b0Plaqs, ∀ l ∈ plaqLinks p,
      (∃ b : TorusBlock,
        b.inBounds (2 * k) ∧
        b ≠ ⟨0, 0, 0, 0⟩ ∧
        b.isEven = true ∧
        inTorusLinkSupport (2 * k) b
          l.base.x0.toNat l.base.x1.toNat l.base.x2.toNat l.base.x3.toNat l.dir) ↔
      inEvenSharedLink l = true) ∧
    (b0Plaqs.filter (fun p => countEvenSharedLinks p == 0)).length = 42 ∧
    (b0Plaqs.filter (fun p => countEvenSharedLinks p == 1)).length = 36 ∧
    (b0Plaqs.filter (fun p => countEvenSharedLinks p == 2)).length = 18 ∧
    (b0Plaqs.filter (fun p => countEvenSharedLinks p == 3)).length = 0 ∧
    (b0Plaqs.filter (fun p => countEvenSharedLinks p == 4)).length = 0 := by
  have hall_sup : (b0Plaqs.all (fun p => (plaqLinks p).all inLinkSupport0)) = true := by
    decide +kernel
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  intro p hp l hl
  rw [List.all_eq_true] at hall_sup
  have hp' := hall_sup p hp
  rw [List.all_eq_true] at hp'
  exact even_torus_link_shared_iff k hk l (hp' l hl)

-- -------------------------------------------------------------------------
-- 64-Step Decreasing-Coordinate-Sum Ordering & Exact SU(3) Weyl Haar Bound
-- -------------------------------------------------------------------------

def stepKey (l : LinkZ) : Nat :=
  let s0 := l.base.x0.toNat
  let s1 := l.base.x1.toNat
  let s2 := l.base.x2.toNat
  let s3 := l.base.x3.toNat
  let negSum := 4 - (s0 + s1 + s2 + s3)
  negSum * 64 + (s0 * 8 + s1 * 4 + s2 * 2 + s3) * 4 + l.dir

def plaqsCompletedAt (orderKey : LinkZ → Nat) (l : LinkZ) : Nat :=
  (b0Plaqs.filter (fun p =>
    let ownLinks := (plaqLinks p).filter isLOwn0
    ownLinks.contains l && ownLinks.all (fun l' => l' == l || orderKey l' < orderKey l))).length

/-- Paper #576's exact 41 Chebyshev coefficients (scaled by 10^8). -/
def chebCoeffs576 : List Int :=
  [ 56716039, 102014623, 74444472, 38817533, 9332935,
    -8728866, -12170782, -8236180, -1701284, 335929,
    -844482, -4524426, -5295839, -3197566, 2339405,
    6803997, 8929074, 6579500, 2394558, -2308996,
    -4659993, -5334346, -4618370, -4575934, -4909501,
    -5195044, -3255793, 1634811, 9516531, 18211214,
    25386224, 28739241, 27746683, 23115826, 16762586,
    10487145, 5613121, 2490334, 884568, 225832, 35250 ]

def triGet (g : List (List Nat)) (p q : Nat) : Nat :=
  match g[p]? with
  | none => 0
  | some row => row.getD q 0

def su3FusionStep (t : Nat) (g : List (List Nat)) : List (List Nat) :=
  (List.range (t + 2)).map fun p =>
    (List.range (t + 2 - p)).map fun q =>
      (if p > 0 then triGet g (p - 1) q else 0) +
      (if q > 0 then triGet g p (q - 1) else 0) +
      triGet g (p + 1) q +
      triGet g p (q + 1) +
      (if q > 0 then triGet g (p + 1) (q - 1) else 0) +
      (if p > 0 then triGet g (p - 1) (q + 1) else 0)

def triInner (ga gb : List (List Nat)) : Nat :=
  (List.zipWith (fun ra rb =>
    (List.zipWith (fun x y => x * y) ra rb).foldl (· + ·) 0) ga gb).foldl (· + ·) 0

def su3MomentsAux : Nat → Nat → List (List Nat) → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | fuel + 1, t, cur, acc =>
    let nxt := su3FusionStep t cur
    let mOdd := triInner cur nxt
    let mEven := triInner nxt nxt
    su3MomentsAux fuel (t + 1) nxt (mEven :: mOdd :: acc)

def su3Moments41 : List Nat :=
  su3MomentsAux 20 0 [[1]] [1]

def polyAdd (p q : List Int) : List Int :=
  match p, q with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (fun x => c * x)

def polyMulX (p : List Int) : List Int :=
  0 :: p

def chebStepPoly (sPrev sCur : List Int) : List Int :=
  polyAdd (polyAdd (polyScale 6 sCur) (polyScale (-4) (polyMulX sCur)))
          (polyScale (-81) sPrev)

def evalChebHaarAux (moms : List Nat) :
    Nat → List Int → List Int → List Int → Int → Int
  | _, _, _, [], acc => acc
  | j, sPrev, sCur, c :: rest, acc =>
    let sj := if j == 0 then [1] else if j == 1 then [3, -2] else chebStepPoly sPrev sCur
    let esj : Int := (List.zipWith (fun (ci : Int) (mi : Nat) => ci * (mi : Int)) sj moms).foldl (· + ·) 0
    let pow9 : Int := (9 ^ (40 - j) : Nat)
    let term := c * pow9 * esj
    let (nextPrev, nextCur) := if j == 0 then (sPrev, sj) else (sCur, sj)
    evalChebHaarAux moms (j + 1) nextPrev nextCur rest (acc + term)

def evalChebHaarNum (coeffs : List Int) : Int :=
  evalChebHaarAux su3Moments41 0 [1] [3, -2] coeffs 0

def qHaarNumInt : Int := evalChebHaarNum chebCoeffs576
def qHaarNumNat : Nat := qHaarNumInt.toNat
def qHaarDenNat : Nat := (10 ^ 8) * (9 ^ 40)

theorem su3_haar_q_cert :
    0 < qHaarNumInt ∧
    qHaarNumNat * 1000000 < 224030 * qHaarDenNat ∧
    (3 * qHaarNumNat) * 1000 < 673 * qHaarDenNat ∧
    3 * qHaarNumNat < qHaarDenNat := by
  decide +kernel

def haarGoodFloor64 {F : Type} (K : OrderedField F) (q : F) : F :=
  K.mul (K.mul (K.pow (K.sub K.one q) 16)
               (K.pow (K.sub K.one (K.mul (OrderedField.ofNat K 2) q)) 16))
        (K.pow (K.sub K.one (K.mul (OrderedField.ofNat K 3) q)) 16)

/-- Theorem 10 (Phase-1 Zero-Seam 64-Step Simultaneous Extension on T_{2k}^4):
    For EVERY even block-torus B = 2*k >= 4 (k >= 2, L = 4*k >= 8) and ANY
    OrderedField K:
      1. All 64 links of L_own(0) are completely disjoint from L(EVEN \ {0}) on T_B^4.
      2. Under the decreasing-coordinate-sum step ordering `stepKey`, every owned
         plaquette (s, mu, nu) has (s, nu) in L_own(0) as its unique last L_own(0) link,
         completing exact nu <= 3 plaquettes per step with histogram {0:16, 1:16, 2:16, 3:16}
         (total 96).
      3. For #579's exact SU(3) Weyl Haar bound q = qHaarNumNat / qHaarDenNat:
         q < 224030/10^6, 3*q < 673/1000 < 1, and the 64-step simultaneous good-set
         Haar floor (1-q)^16 * (1-2q)^16 * (1-3q)^16 > 0 strictly.
      4. Consequently, for any finite-beta Wilson density with wMin > 0, Zgood >= wMin * muGood,
         muGood >= haarGoodFloor64 K q, Zbad >= 0:
         Pr(B_0^96 | U|_{L(EVEN \ {0})}) = 1 - Zgood / (Zgood + Zbad) < 1 strictly
         on the ENTIRE periodic torus T_{2k}^4 with ZERO periodic seam! -/
theorem thm_10_phase1_zero_seam_64step_extension {F : Type} (K : OrderedField F)
    (k : Nat) (hk : 2 ≤ k) :
    let q := K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)
    let threeQ := K.mul (OrderedField.ofNat K 3) q
    (∀ l : LinkZ, isLOwn0 l = true →
      ¬ ∃ b : TorusBlock, b.inBounds (2 * k) ∧ b ≠ ⟨0, 0, 0, 0⟩ ∧ b.isEven = true ∧
        inTorusLinkSupport (2 * k) b
          l.base.x0.toNat l.base.x1.toNat l.base.x2.toNat l.base.x3.toNat l.dir) ∧
    (b0Plaqs.all (fun p =>
      let lastL : LinkZ := ⟨p.base, p.nu⟩
      isLOwn0 lastL &&
      (plaqLinks p).all (fun l =>
        l == lastL || !isLOwn0 l || stepKey l < stepKey lastL))) = true ∧
    (lOwn0.all (fun l => plaqsCompletedAt stepKey l == l.dir)) = true ∧
    (lOwn0.filter (fun l => plaqsCompletedAt stepKey l == 0)).length = 16 ∧
    (lOwn0.filter (fun l => plaqsCompletedAt stepKey l == 1)).length = 16 ∧
    (lOwn0.filter (fun l => plaqsCompletedAt stepKey l == 2)).length = 16 ∧
    (lOwn0.filter (fun l => plaqsCompletedAt stepKey l == 3)).length = 16 ∧
    K.lt q (K.div (OrderedField.ofNat K 224030) (OrderedField.ofNat K 1000000)) ∧
    K.lt threeQ (K.div (OrderedField.ofNat K 673) (OrderedField.ofNat K 1000)) ∧
    K.lt threeQ K.one ∧
    K.lt K.zero (haarGoodFloor64 K q) ∧
    (∀ muGood wMin Zgood Zbad : F,
      K.le (haarGoodFloor64 K q) muGood →
      K.lt K.zero wMin →
      K.le (K.mul wMin muGood) Zgood →
      K.le K.zero Zbad →
      K.lt (K.sub K.one (K.div Zgood (K.add Zgood Zbad))) K.one) := by
  dsimp only
  have hcert := su3_haar_q_cert
  have hden : 0 < qHaarDenNat := by decide
  have hnum_pos : 0 < qHaarNumNat := by
    have h1 := hcert.1
    unfold qHaarNumNat; omega
  have hq_nn : K.le K.zero (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)) :=
    K.le_of_lt _ _ (OrderedField.ofNat_div_pos K hnum_pos hden)
  have h3q_eq :
      K.mul (OrderedField.ofNat K 3)
            (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)) =
      K.div (OrderedField.ofNat K (3 * qHaarNumNat)) (OrderedField.ofNat K qHaarDenNat) :=
    OrderedField.mul_ofNat_div K 3 qHaarNumNat qHaarDenNat
  have h3q_lt_673 :
      K.lt (K.mul (OrderedField.ofNat K 3)
             (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)))
           (K.div (OrderedField.ofNat K 673) (OrderedField.ofNat K 1000)) := by
    rw [h3q_eq]
    exact OrderedField.ofNat_div_lt K hden (by omega) hcert.2.2.1
  have h673_lt_1 :
      K.lt (K.div (OrderedField.ofNat K 673) (OrderedField.ofNat K 1000)) K.one := by
    have hone : K.one = K.div (OrderedField.ofNat K 1) (OrderedField.ofNat K 1) := by
      simp only [OrderedField.ofNat, K.zero_add]
      exact (K.div_self (K.ne_zero_of_pos K.zero_lt_one)).symm
    rw [hone]
    exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  have h3q_lt_1 :
      K.lt (K.mul (OrderedField.ofNat K 3)
             (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)))
           K.one :=
    K.lt_trans _ _ _ h3q_lt_673 h673_lt_1
  have h1sub3q_pos :
      K.lt K.zero (K.sub K.one (K.mul (OrderedField.ofNat K 3)
        (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)))) :=
    K.sub_pos_of_lt h3q_lt_1
  have h1sub1q_pos :
      K.lt K.zero (K.sub K.one
        (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat))) := by
    have hle : K.le (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat))
                    (K.mul (OrderedField.ofNat K 3)
                      (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat))) := by
      have h13 : K.le (OrderedField.ofNat K 1) (OrderedField.ofNat K 3) :=
        K.le_of_lt _ _ (OrderedField.ofNat_lt_ofNat K (by omega))
      have hmul := K.mul_le_mul_of_nonneg_right hq_nn h13
      have h1x : K.mul (OrderedField.ofNat K 1)
          (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)) =
          K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat) := by
        simp only [OrderedField.ofNat, K.zero_add, K.one_mul]
      rw [h1x] at hmul
      exact hmul
    exact K.lt_of_lt_of_le _ _ _ h1sub3q_pos (K.sub_le_sub_left K.one hle)
  have h1sub2q_pos :
      K.lt K.zero (K.sub K.one (K.mul (OrderedField.ofNat K 2)
        (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat)))) := by
    have h23 : K.le (OrderedField.ofNat K 2) (OrderedField.ofNat K 3) :=
      K.le_of_lt _ _ (OrderedField.ofNat_lt_ofNat K (by omega))
    exact K.lt_of_lt_of_le _ _ _ h1sub3q_pos
      (K.sub_le_sub_left K.one (K.mul_le_mul_of_nonneg_right hq_nn h23))
  have hfloor_pos :
      K.lt K.zero (haarGoodFloor64 K
        (K.div (OrderedField.ofNat K qHaarNumNat) (OrderedField.ofNat K qHaarDenNat))) := by
    unfold haarGoodFloor64
    exact K.mul_pos (K.mul_pos (K.pow_pos h1sub1q_pos 16) (K.pow_pos h1sub2q_pos 16))
      (K.pow_pos h1sub3q_pos 16)
  refine ⟨fun l hl => thm_08_zero_seam_l_own_disjoint_from_even k hk l hl,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    OrderedField.ofNat_div_lt K hden (by omega) hcert.2.1,
    h3q_lt_673, h3q_lt_1, hfloor_pos, ?_⟩
  intro muGood wMin Zgood Zbad hmu hw hZg hZb
  have hmu_pos : K.lt K.zero muGood := K.lt_of_lt_of_le _ _ _ hfloor_pos hmu
  have hZg_pos : K.lt K.zero Zgood := K.lt_of_lt_of_le _ _ _ (K.mul_pos hw hmu_pos) hZg
  have hZ_ge_Zg : K.le Zgood (K.add Zgood Zbad) := by
    have h := K.add_le_add_left K.zero Zbad Zgood hZb
    rw [K.add_zero] at h
    exact h
  have hZ_pos : K.lt K.zero (K.add Zgood Zbad) := K.lt_of_lt_of_le _ _ _ hZg_pos hZ_ge_Zg
  have hpg_pos : K.lt K.zero (K.div Zgood (K.add Zgood Zbad)) := by
    unfold OrderedField.div
    exact K.mul_pos hZg_pos (K.inv_pos hZ_pos)
  have h := K.add_lt_add_left (K.sub K.one (K.div Zgood (K.add Zgood Zbad))) hpg_pos
  rw [K.add_zero, K.sub_add_cancel] at h
  exact h

-- =========================================================================
-- SECTION 4: Exact Literal Lexicographic Half-Space Count (thm_11)
-- =========================================================================

/-- Literal lexicographic strict-greater predicate b >_lex (k, k, k, k) on {0..B-1}^4. -/
def lexGtCenter (k : Nat) (b : TorusBlock) : Bool :=
  (b.b0 > k) ||
  (b.b0 == k && b.b1 > k) ||
  (b.b0 == k && b.b1 == k && b.b2 > k) ||
  (b.b0 == k && b.b1 == k && b.b2 == k && b.b3 > k)

theorem range_filter_gt (B k : Nat) (hk : k < B) :
    ((List.range B).filter (fun x => decide (x > k))).length = B - 1 - k := by
  induction B with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkn : k < n
    · have h1 := ih hkn
      have hgt : decide (n > k) = true := by simp [hkn]
      simp [List.filter, hgt, h1]
      omega
    · have heq : k = n := by omega
      subst heq
      have hall : ((List.range k).filter (fun x => decide (x > k))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_range] at hx
        simp; omega
      simp [List.filter, hall]

theorem range_filter_eq (B k : Nat) (hk : k < B) :
    ((List.range B).filter (fun x => x == k)).length = 1 := by
  induction B with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkn : k < n
    · have h1 := ih hkn
      have hne : (n == k) = false := beq_false_of_ne (by omega)
      simp [List.filter, hne, h1]
    · have heq : k = n := by omega
      subst heq
      have hall : ((List.range k).filter (fun x => x == k)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_range] at hx
        simp [beq_iff_eq]; omega
      simp [List.filter, hall]

theorem filter_flatMap_sum {α β : Type} (p : β → Bool) :
    ∀ (xs : List α) (f : α → List β),
      ((xs.flatMap f).filter p).length = (xs.map (fun x => ((f x).filter p).length)).foldl (· + ·) 0
  | [], _ => rfl
  | x :: xs, f => by
    have hfold : ∀ (ys : List Nat) (acc : Nat),
        ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
      intro ys
      induction ys with
      | nil => intro acc; simp
      | cons y ys ihy =>
        intro acc
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihy (acc + y), ihy y, Nat.add_assoc]
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.foldl_cons, Nat.zero_add]
    rw [filter_flatMap_sum p xs f, hfold (List.map _ xs) ((f x).filter p).length]

theorem sum_ite_range (B k a b c : Nat) (hk : k < B) :
    ((List.range B).map (fun x => if x > k then a else if x == k then b else c)).foldl (· + ·) 0 =
    (B - 1 - k) * a + b + k * c := by
  have hfold_append : ∀ (xs ys : List Nat) (acc : Nat),
      (xs ++ ys).foldl (· + ·) acc = ys.foldl (· + ·) (xs.foldl (· + ·) acc) := by
    intro xs ys acc; rw [List.foldl_append]
  have hfold_shift : ∀ (ys : List Nat) (acc : Nat),
      ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y ys ihy =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ihy (acc + y), ihy y, Nat.add_assoc]
  induction B with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, hfold_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    by_cases hkn : k < n
    · rw [ih hkn]
      have hgt : n > k := hkn
      simp only [hgt, ↓reduceIte]
      have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
    · have heq : k = n := by omega
      subst heq
      have hlt : ∀ m ≤ k,
          ((List.range m).map (fun x => if x > k then a else if x == k then b else c)).foldl (· + ·) 0 =
          m * c := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, hfold_append, ihm (by omega)]
          simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          have h1 : ¬ (m > k) := by omega
          have h2 : (m == k) = false := beq_false_of_ne (by omega)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.succ_mul]
      rw [hlt k (Nat.le_refl k)]
      have h1 : ¬ (k > k) := by omega
      simp only [h1, beq_self_eq_true, ↓reduceIte]
      have hsub : k + 1 - 1 - k = 0 := by omega
      rw [hsub, Nat.zero_mul, Nat.zero_add, Nat.add_comm]

/-- Theorem 11 (Exact Literal Lexicographic Half-Space Count on {0..2k-1}^4):
    For EVERY k >= 1, B = 2*k, at center b_c = (k, k, k, k) in {0..2k-1}^4:
      1. |{b in {0..B-1}^4 : b >_lex (k,k,k,k)}| = (k - 1) * (B^3 + B^2 + B + 1).
      2. At k = 2 (B = 4, L = 8): exact 85, distinct from EVEN_ALL's M/2 - 1 = 127.
      3. At k = 3 (B = 6, L = 12): exact 518, distinct from EVEN_ALL's M/2 - 1 = 647. -/
theorem thm_11_exact_lex_halfspace_count :
    (∀ k : Nat, 1 ≤ k →
      let B := 2 * k
      ((allTorusBlocks B).filter (lexGtCenter k)).length =
      (k - 1) * (B ^ 3 + B ^ 2 + B + 1)) ∧
    ((allTorusBlocks 4).filter (lexGtCenter 2)).length = 85 ∧
    8 * 2 ^ 4 - 1 = 127 ∧
    ((allTorusBlocks 6).filter (lexGtCenter 3)).length = 518 ∧
    8 * 3 ^ 4 - 1 = 647 := by
  have huniv : ∀ k : Nat, 1 ≤ k →
      let B := 2 * k
      ((allTorusBlocks B).filter (lexGtCenter k)).length =
      (k - 1) * (B ^ 3 + B ^ 2 + B + 1) := by
    intro k hk
    dsimp only
    let B := 2 * k
    have hkB : k < B := by omega
    have hsub : B - 1 - k = k - 1 := by omega
    unfold allTorusBlocks
    -- Level 3 (b3): given b0, b1, b2, count b3 in range B satisfying lexGtCenter
    have hL3 : ∀ b0 b1 b2 : Nat,
        (((List.range B).map (fun b3 => TorusBlock.mk b0 b1 b2 b3)).filter (lexGtCenter k)).length =
        if b0 > k then B
        else if b0 == k then
          (if b1 > k then B
           else if b1 == k then
             (if b2 > k then B
              else if b2 == k then k - 1
              else 0)
           else 0)
        else 0 := by
      intro b0 b1 b2
      rw [List.filter_map, List.length_map]
      have hft : ∀ xs : List Nat, xs.filter (fun _ => true) = xs := by
        intro xs; induction xs with | nil => rfl | cons x xs ih => simp [List.filter, ih]
      by_cases h0 : b0 > k
      · have hp : (lexGtCenter k ∘ fun b3 => TorusBlock.mk b0 b1 b2 b3) = (fun _ => true) := by
          funext b3; unfold lexGtCenter; simp [h0]
        rw [hp, ite_pos h0, hft, List.length_range]
      · simp only [h0, ↓reduceIte]
        by_cases h0e : b0 = k
        · rw [h0e]
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases h1 : b1 > k
          · have hp : (lexGtCenter k ∘ fun b3 => TorusBlock.mk k b1 b2 b3) = (fun _ => true) := by
              funext b3; unfold lexGtCenter; simp [h1]
            rw [hp, ite_pos h1, hft, List.length_range]
          · simp only [h1, ↓reduceIte]
            by_cases h1e : b1 = k
            · rw [h1e]
              simp only [beq_self_eq_true, ↓reduceIte]
              by_cases h2 : b2 > k
              · have hp : (lexGtCenter k ∘ fun b3 => TorusBlock.mk k k b2 b3) = (fun _ => true) := by
                  funext b3; unfold lexGtCenter; simp [h2]
                rw [hp, ite_pos h2, hft, List.length_range]
              · simp only [h2, ↓reduceIte]
                by_cases h2e : b2 = k
                · rw [h2e]
                  simp only [beq_self_eq_true, ↓reduceIte]
                  have hp : (lexGtCenter k ∘ fun b3 => TorusBlock.mk k k k b3) =
                      (fun b3 => decide (b3 > k)) := by
                    funext b3; unfold lexGtCenter; simp
                  rw [hp, range_filter_gt B k hkB, hsub]
                · have h2f : (b2 == k) = false := beq_false_of_ne h2e
                  simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                  have hp : (lexGtCenter k ∘ fun b3 => TorusBlock.mk k k b2 b3) = (fun _ => false) := by
                    funext b3; unfold lexGtCenter; simp [h2, h2f]
                  rw [hp]; simp
            · have h1f : (b1 == k) = false := beq_false_of_ne h1e
              simp only [h1f, Bool.false_eq_true, ↓reduceIte]
              have hp : (lexGtCenter k ∘ fun b3 => TorusBlock.mk k b1 b2 b3) = (fun _ => false) := by
                funext b3; unfold lexGtCenter; simp [h1, h1f]
              rw [hp]; simp
        · have h0f : (b0 == k) = false := beq_false_of_ne h0e
          simp only [h0f, Bool.false_eq_true, ↓reduceIte]
          have hp : (lexGtCenter k ∘ fun b3 => TorusBlock.mk b0 b1 b2 b3) = (fun _ => false) := by
            funext b3; unfold lexGtCenter; simp [h0, h0f]
          rw [hp]; simp
    -- Level 2 (b2)
    have hL2 : ∀ b0 b1 : Nat,
        (((List.range B).flatMap fun b2 =>
            (List.range B).map fun b3 => TorusBlock.mk b0 b1 b2 b3).filter (lexGtCenter k)).length =
        if b0 > k then B * B
        else if b0 == k then
          (if b1 > k then B * B
           else if b1 == k then (k - 1) * B + (k - 1)
           else 0)
        else 0 := by
      intro b0 b1
      rw [filter_flatMap_sum]
      have hmap : (List.range B).map (fun b2 =>
          (((List.range B).map fun b3 => TorusBlock.mk b0 b1 b2 b3).filter (lexGtCenter k)).length) =
          (List.range B).map (fun b2 =>
            if b2 > k then (if b0 > k then B else if b0 == k then (if b1 > k then B else if b1 == k then B else 0) else 0)
            else if b2 == k then (if b0 > k then B else if b0 == k then (if b1 > k then B else if b1 == k then k - 1 else 0) else 0)
            else (if b0 > k then B else if b0 == k then (if b1 > k then B else 0) else 0)) := by
        apply List.map_congr_left
        intro b2 _
        rw [hL3 b0 b1 b2]
        by_cases h0 : b0 > k
        · simp [h0]
        · by_cases h0e : (b0 == k) = true
          · by_cases h1 : b1 > k
            · simp [h0, h0e, h1]
            · by_cases h1e : (b1 == k) = true
              · by_cases h2 : b2 > k
                · simp [h0, h0e, h1, h1e, h2]
                · by_cases h2e : (b2 == k) = true <;> simp [h0, h0e, h1, h1e, h2, h2e]
              · simp [h0, h0e, h1, h1e]
          · simp [h0, h0e]
      rw [hmap, sum_ite_range B k _ _ _ hkB, hsub]
      by_cases h0 : b0 > k
      · simp only [h0, ↓reduceIte]
        have : (k - 1) * B + B + k * B = B * B := by
          have h1 : (k - 1) * B + B + k * B = (k - 1 + 1 + k) * B := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          rw [h1]; have : k - 1 + 1 + k = B := by omega
          rw [this]
        exact this
      · by_cases h0e : (b0 == k) = true
        · by_cases h1 : b1 > k
          · simp only [h0, h0e, h1, ↓reduceIte]
            have : (k - 1) * B + B + k * B = B * B := by
              have h1' : (k - 1) * B + B + k * B = (k - 1 + 1 + k) * B := by
                rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
              rw [h1']; have : k - 1 + 1 + k = B := by omega
              rw [this]
            exact this
          · by_cases h1e : (b1 == k) = true
            · simp [h0, h0e, h1, h1e]
            · simp [h0, h0e, h1, h1e]
        · simp [h0, h0e]
    -- Level 1 (b1)
    have hL1 : ∀ b0 : Nat,
        (((List.range B).flatMap fun b1 =>
          (List.range B).flatMap fun b2 =>
            (List.range B).map fun b3 => TorusBlock.mk b0 b1 b2 b3).filter (lexGtCenter k)).length =
        if b0 > k then B * (B * B)
        else if b0 == k then (k - 1) * (B * B) + ((k - 1) * B + (k - 1))
        else 0 := by
      intro b0
      rw [filter_flatMap_sum]
      have hmap : (List.range B).map (fun b1 =>
          (((List.range B).flatMap fun b2 =>
              (List.range B).map fun b3 => TorusBlock.mk b0 b1 b2 b3).filter (lexGtCenter k)).length) =
          (List.range B).map (fun b1 =>
            if b1 > k then (if b0 > k then B * B else if b0 == k then B * B else 0)
            else if b1 == k then (if b0 > k then B * B else if b0 == k then (k - 1) * B + (k - 1) else 0)
            else (if b0 > k then B * B else 0)) := by
        apply List.map_congr_left
        intro b1 _
        rw [hL2 b0 b1]
        by_cases h0 : b0 > k
        · simp [h0]
        · by_cases h0e : (b0 == k) = true
          · by_cases h1 : b1 > k
            · simp [h0, h0e, h1]
            · by_cases h1e : (b1 == k) = true <;> simp [h0, h0e, h1, h1e]
          · simp [h0, h0e]
      rw [hmap, sum_ite_range B k _ _ _ hkB, hsub]
      by_cases h0 : b0 > k
      · simp only [h0, ↓reduceIte]
        have : (k - 1) * (B * B) + B * B + k * (B * B) = B * (B * B) := by
          have h1 : (k - 1) * (B * B) + B * B + k * (B * B) = (k - 1 + 1 + k) * (B * B) := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          rw [h1]; have : k - 1 + 1 + k = B := by omega
          rw [this]
        exact this
      · by_cases h0e : (b0 == k) = true
        · simp [h0, h0e]
        · simp [h0, h0e]
    -- Level 0 (b0)
    rw [filter_flatMap_sum]
    have hmap0 : (List.range B).map (fun b0 =>
        (((List.range B).flatMap fun b1 =>
          (List.range B).flatMap fun b2 =>
            (List.range B).map fun b3 => TorusBlock.mk b0 b1 b2 b3).filter (lexGtCenter k)).length) =
        (List.range B).map (fun b0 =>
          if b0 > k then B * (B * B)
          else if b0 == k then (k - 1) * (B * B) + ((k - 1) * B + (k - 1))
          else 0) := by
      apply List.map_congr_left
      intro b0 _
      exact hL1 b0
    rw [hmap0, sum_ite_range B k _ _ _ hkB, hsub, Nat.mul_zero, Nat.add_zero]
    have hp3 : B ^ 3 = B * (B * B) := by simp [Nat.pow_succ, Nat.mul_comm]
    have hp2 : B ^ 2 = B * B := by simp [Nat.pow_succ]
    rw [hp3, hp2]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    dsimp only [B]
    omega
  refine ⟨huniv, ?_, by decide, ?_, by decide⟩
  · have h2 := huniv 2 (by omega)
    simpa using h2
  · have h3 := huniv 3 (by omega)
    simpa using h3

-- =========================================================================
-- SECTION 5: Explicit Subset-Uniformity Hypothesis Gap (thm_12)
-- =========================================================================

/-- Abstract finite conditional probability system on a finite index type `α`
    over an OrderedField `K`: assigns to every target `b : α` and conditioning
    subset `S : List α` a conditional probability `condProb b S : F`. -/
structure CondProbSystem {F : Type} (K : OrderedField F) (α : Type) where
  condProb : α → List α → F
  condProb_nonneg : ∀ b S, K.le K.zero (condProb b S)

/-- Uniform subset-peeling hypothesis for a 2-phase bipartite partition (T1, T2):
    - Phase 1: for EVERY b ∈ T1 and EVERY subset S1 ⊆ T1 \ {b}, condProb b S1 <= c1.
    - Phase 2: for EVERY b ∈ T2 and EVERY subset S2 with T1 ⊆ S2 ⊆ T1 ∪ (T2 \ {b}),
      condProb b S2 <= c2. -/
def UniformSubsetHyp {F : Type} {K : OrderedField F} {α : Type}
    (sys : CondProbSystem K α) (T1 T2 : List α) (c1 c2 : F) : Prop :=
  (∀ b ∈ T1, ∀ S1 : List α, (∀ x ∈ S1, x ∈ T1 ∧ x ≠ b) → K.le (sys.condProb b S1) c1) ∧
  (∀ b ∈ T2, ∀ S2 : List α,
    (∀ x ∈ T1, x ∈ S2) →
    (∀ x ∈ S2, x ∈ T1 ∨ (x ∈ T2 ∧ x ≠ b)) →
    K.le (sys.condProb b S2) c2)

/-- Endpoint-only hypothesis (EVEN_ALL and ALL_M1):
    - Phase 1 endpoint: only bounds condProb b (T1 \ {b}).
    - Phase 2 endpoint: only bounds condProb b (T1 ∪ (T2 \ {b})). -/
def EndpointOnlyHyp {F : Type} {K : OrderedField F} {α : Type} [DecidableEq α]
    (sys : CondProbSystem K α) (T1 T2 : List α) (c1 c2 : F) : Prop :=
  (∀ b ∈ T1, K.le (sys.condProb b (T1.filter (fun x => x != b))) c1) ∧
  (∀ b ∈ T2, K.le (sys.condProb b (T1 ++ T2.filter (fun x => x != b))) c2)

/-- Sequential chain-rule product of conditional probabilities when peeling `xs`
    one element at a time on top of a fixed base conditioning set `base`. -/
def peelCondProbs {F : Type} {K : OrderedField F} {α : Type}
    (sys : CondProbSystem K α) (base : List α) : List α → List F
  | [] => []
  | b :: rest => sys.condProb b (base ++ rest) :: peelCondProbs sys base rest

theorem peelCondProbs_length {F : Type} {K : OrderedField F} {α : Type}
    (sys : CondProbSystem K α) (base : List α) :
    ∀ xs : List α, (peelCondProbs sys base xs).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (peelCondProbs_length sys base rest)

/-- Concrete 4-outcome finite probability space over any OrderedField K
    witnessing that endpoint bounds do NOT entail intermediate-subset bounds.
    Weights: (1, 49, 40, 10), total = 100.
    Events E_0, E_1, E_2:
      - Outcome 0 (w=1):  E_0=T, E_1=T, E_2=T
      - Outcome 1 (w=49): E_0=F, E_1=T, E_2=T
      - Outcome 2 (w=40): E_0=T, E_1=T, E_2=F
      - Outcome 3 (w=10): E_0=F, E_1=F, E_2=F
    Then:
      Pr(E_0 | E_1 ∩ E_2) = 1 / 50   (endpoint bound HOLDS: 1/50 < 4573/136080)
      Pr(E_0 | E_1)       = 41 / 90  (intermediate subset FAILS: 41/90 > 4573/136080). -/
def countermodelCondProb {F : Type} (K : OrderedField F) (b : Nat) (S : List Nat) : F :=
  if b == 0 then
    if S.contains 2 then K.div (OrderedField.ofNat K 1) (OrderedField.ofNat K 50)
    else if S.contains 1 then K.div (OrderedField.ofNat K 41) (OrderedField.ofNat K 90)
    else K.div (OrderedField.ofNat K 41) (OrderedField.ofNat K 100)
  else
    K.div (OrderedField.ofNat K 1) (OrderedField.ofNat K 50)

def countermodelSys {F : Type} (K : OrderedField F) : CondProbSystem K Nat where
  condProb := countermodelCondProb K
  condProb_nonneg := by
    intro b S
    unfold countermodelCondProb
    split
    · split
      · exact K.le_of_lt _ _ (OrderedField.ofNat_div_pos K (by omega) (by omega))
      · split
        · exact K.le_of_lt _ _ (OrderedField.ofNat_div_pos K (by omega) (by omega))
        · exact K.le_of_lt _ _ (OrderedField.ofNat_div_pos K (by omega) (by omega))
    · exact K.le_of_lt _ _ (OrderedField.ofNat_div_pos K (by omega) (by omega))

/-- Theorem 12 (Explicit Subset-Uniformity Hypothesis Gap):
    Over any OrderedField K:
      1. (Uniform => Endpoint) UniformSubsetHyp strictly implies EndpointOnlyHyp.
      2. (Uniform => Universal 2-Phase Peeling) For any nodup partition (T1, T2)
         with |T1| >= |T2|, |T1| + |T2| = N, and 0 < c1 <= c2, UniformSubsetHyp
         implies that the exact sequential chain-rule peeling products satisfy
         Pr(T1) <= c1^|T1|, Pr(T2 | T1) <= c2^|T2|, and Pr(T)^2 <= (c1 * c2)^N.
      3. (Endpoint =/=> Uniform) There exists a valid finite conditional probability
         system satisfying EndpointOnlyHyp at c1 = c2 = 1/50 < cTarget573, yet
         VIOLATING UniformSubsetHyp at intermediate subset S_1 = [1] subset [1, 2]
         where condProb 0 [1] = 41/90 > cTarget573 > 1/50. -/
theorem thm_12_subset_uniformity_hypothesis_gap {F : Type} (K : OrderedField F) :
    (∀ {α : Type} [DecidableEq α] (sys : CondProbSystem K α) (T1 T2 : List α) (c1 c2 : F),
      UniformSubsetHyp sys T1 T2 c1 c2 → EndpointOnlyHyp sys T1 T2 c1 c2) ∧
    (∀ {α : Type} (sys : CondProbSystem K α) (T1 T2 : List α) (c1 c2 pT : F),
      T1.Nodup → T2.Nodup →
      T2.length ≤ T1.length →
      K.lt K.zero c1 → K.le c1 c2 →
      UniformSubsetHyp sys T1 T2 c1 c2 →
      K.le K.zero pT →
      K.le pT (K.mul (OrderedField.prodList K (peelCondProbs sys [] T1))
                     (OrderedField.prodList K (peelCondProbs sys T1 T2))) →
      K.le (OrderedField.prodList K (peelCondProbs sys [] T1)) (K.pow c1 T1.length) ∧
      K.le (OrderedField.prodList K (peelCondProbs sys T1 T2)) (K.pow c2 T2.length) ∧
      K.le (K.pow pT 2) (K.pow (K.mul c1 c2) (T1.length + T2.length))) ∧
    (∃ (sys : CondProbSystem K Nat) (T1 T2 : List Nat) (c1 c2 : F),
      EndpointOnlyHyp sys T1 T2 c1 c2 ∧ ¬ UniformSubsetHyp sys T1 T2 c1 c2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Uniform => Endpoint
    intro α _ sys T1 T2 c1 c2 ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro b hb
      apply h1 b hb
      intro x hx
      simp only [List.mem_filter, bne_iff_ne] at hx
      exact hx
    · intro b hb
      apply h2 b hb
      · intro x hx; exact List.mem_append_left _ hx
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact Or.inl h
        · simp only [List.mem_filter, bne_iff_ne] at h
          exact Or.inr h
  · -- Part 2: Uniform => Exact Chain-Rule Peeling & Bipartite Bound
    intro α sys T1 T2 c1 c2 pT hnd1 hnd2 hge hc1_pos hc12 ⟨hu1, hu2⟩ hpT_nn hpT
    have hc1_nn : K.le K.zero c1 := K.le_of_lt _ _ hc1_pos
    have hc2_nn : K.le K.zero c2 := K.le_trans _ _ _ hc1_nn hc12
    have hpeel1 : ∀ (xs : List α), xs.Nodup → (∀ x ∈ xs, x ∈ T1) →
        ∀ p ∈ peelCondProbs sys [] xs, K.le K.zero p ∧ K.le p c1 := by
      intro xs
      induction xs with
      | nil => intro _ _ p hp; cases hp
      | cons b rest ih =>
        intro hnd hsub p hp
        rw [List.nodup_cons] at hnd
        simp only [peelCondProbs, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp
        · refine ⟨sys.condProb_nonneg b rest, hu1 b (hsub b (by simp)) rest ?_⟩
          intro x hx
          exact ⟨hsub x (by simp [hx]), fun hxb => hnd.1 (hxb ▸ hx)⟩
        · exact ih hnd.2 (fun x hx => hsub x (by simp [hx])) p hp
    have hpeel2 : ∀ (xs : List α), xs.Nodup → (∀ x ∈ xs, x ∈ T2) →
        ∀ p ∈ peelCondProbs sys T1 xs, K.le K.zero p ∧ K.le p c2 := by
      intro xs
      induction xs with
      | nil => intro _ _ p hp; cases hp
      | cons b rest ih =>
        intro hnd hsub p hp
        rw [List.nodup_cons] at hnd
        simp only [peelCondProbs, List.mem_cons] at hp
        rcases hp with rfl | hp
        · refine ⟨sys.condProb_nonneg b (T1 ++ rest), hu2 b (hsub b (by simp)) (T1 ++ rest)
            (fun x hx => List.mem_append_left _ hx) ?_⟩
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hsub x (by simp [h]), fun hxb => hnd.1 (hxb ▸ h)⟩
        · exact ih hnd.2 (fun x hx => hsub x (by simp [hx])) p hp
    have hb1 : K.le (OrderedField.prodList K (peelCondProbs sys [] T1)) (K.pow c1 T1.length) := by
      have h := OrderedField.chain_rule_prod_le_pow K c1 hc1_nn (peelCondProbs sys [] T1)
        (hpeel1 T1 hnd1 (fun _ hx => hx))
      rwa [peelCondProbs_length] at h
    have hb2 : K.le (OrderedField.prodList K (peelCondProbs sys T1 T2)) (K.pow c2 T2.length) := by
      have h := OrderedField.chain_rule_prod_le_pow K c2 hc2_nn (peelCondProbs sys T1 T2)
        (hpeel2 T2 hnd2 (fun _ hx => hx))
      rwa [peelCondProbs_length] at h
    have hp1_nn := OrderedField.prodList_nonneg K (peelCondProbs sys [] T1)
      (fun p hp => (hpeel1 T1 hnd1 (fun _ hx => hx) p hp).1)
    have hp2_nn := OrderedField.prodList_nonneg K (peelCondProbs sys T1 T2)
      (fun p hp => (hpeel2 T2 hnd2 (fun _ hx => hx) p hp).1)
    have hbip := (thm_02_universal_bipartite_peeling_ineq K c1 c2
      (OrderedField.prodList K (peelCondProbs sys [] T1))
      (OrderedField.prodList K (peelCondProbs sys T1 T2))
      pT T1.length T2.length (T1.length + T2.length)
      hc1_pos hc12 hp1_nn hb1 hp2_nn hb2 hpT_nn hpT hge rfl).2.1
    exact ⟨hb1, hb2, hbip⟩
  · -- Part 3: Endpoint =/=> Uniform (explicit finite countermodel)
    let c := K.div (OrderedField.ofNat K 1) (OrderedField.ofNat K 50)
    refine ⟨countermodelSys K, [0, 1, 2], [], c, c, ?_, ?_⟩
    · refine ⟨?_, by intro b hb; cases hb⟩
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · -- b = 0: T1.filter (!= 0) = [1, 2], contains 2 -> condProb = 1/50 <= 1/50
        change K.le (countermodelCondProb K 0 ([0, 1, 2].filter (fun x => x != 0))) c
        have hfilt : ([0, 1, 2].filter (fun x => x != 0)) = [1, 2] := by decide
        rw [hfilt]
        unfold countermodelCondProb
        have h2 : ([1, 2] : List Nat).contains 2 = true := by decide
        simp only [beq_self_eq_true, ↓reduceIte, h2]
        exact K.le_refl c
      · change K.le (countermodelCondProb K 1 ([0, 1, 2].filter (fun x => x != 1))) c
        unfold countermodelCondProb; simp; exact K.le_refl c
      · change K.le (countermodelCondProb K 2 ([0, 1, 2].filter (fun x => x != 2))) c
        unfold countermodelCondProb; simp; exact K.le_refl c
    · intro ⟨hu1, _⟩
      have hbad := hu1 0 (by simp) [1] (by intro x hx; simp at hx; subst hx; simp)
      change K.le (countermodelCondProb K 0 [1]) c at hbad
      unfold countermodelCondProb at hbad
      have hc2 : ([1] : List Nat).contains 2 = false := by decide
      have hc1 : ([1] : List Nat).contains 1 = true := by decide
      simp only [beq_self_eq_true, ↓reduceIte, hc2, Bool.false_eq_true, hc1] at hbad
      have hlt : K.lt c (K.div (OrderedField.ofNat K 41) (OrderedField.ofNat K 90)) :=
        OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
      exact K.not_le_of_lt hlt hbad

-- =========================================================================
-- SECTION 6: 8 Non-Vacuous Broken-Model Negative Controls (neg_ctrl_01..08)
-- =========================================================================

/-- Negative Control 1: Odd torus B = 3 is NOT bipartite — the 3-cycle
    (0,0,0,0) ~ (1,0,0,0) ~ (2,0,0,0) ~ (0,0,0,0) admits NO valid 2-coloring. -/
theorem neg_ctrl_01_odd_torus_B3_non_bipartite :
    let v0 : TorusBlock := ⟨0, 0, 0, 0⟩
    let v1 : TorusBlock := ⟨1, 0, 0, 0⟩
    let v2 : TorusBlock := ⟨2, 0, 0, 0⟩
    TorusBlock.faceAdj 3 v0 v1 ∧
    TorusBlock.faceAdj 3 v1 v2 ∧
    TorusBlock.faceAdj 3 v2 v0 ∧
    ¬ ∃ color : TorusBlock → Bool,
        ∀ a b : TorusBlock, a.inBounds 3 → b.inBounds 3 →
          TorusBlock.faceAdj 3 a b → color a ≠ color b := by
  dsimp only
  have h01 : TorusBlock.faceAdj 3 ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ := Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩
  have h12 : TorusBlock.faceAdj 3 ⟨1, 0, 0, 0⟩ ⟨2, 0, 0, 0⟩ := Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩
  have h20 : TorusBlock.faceAdj 3 ⟨2, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ := Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩
  refine ⟨h01, h12, h20, ?_⟩
  rintro ⟨color, hcol⟩
  have c01 := hcol ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩ (by unfold TorusBlock.inBounds; dsimp only; omega) (by unfold TorusBlock.inBounds; dsimp only; omega) h01
  have c12 := hcol ⟨1, 0, 0, 0⟩ ⟨2, 0, 0, 0⟩ (by unfold TorusBlock.inBounds; dsimp only; omega) (by unfold TorusBlock.inBounds; dsimp only; omega) h12
  have c20 := hcol ⟨2, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ (by unfold TorusBlock.inBounds; dsimp only; omega) (by unfold TorusBlock.inBounds; dsimp only; omega) h20
  cases h0 : color ⟨0, 0, 0, 0⟩ <;> cases h1 : color ⟨1, 0, 0, 0⟩ <;> cases h2 : color ⟨2, 0, 0, 0⟩ <;>
  simp_all

/-- Negative Control 2: Peeling the SMALLER class first (|T_1| < |T_2|) BREAKS
    (c_1^|T_1| * c_2^|T_2|)^2 <= (c_1 * c_2)^|T| for EVERY 0 < c_1 < c_2! -/
theorem neg_ctrl_02_smaller_class_first_breaks_bound {F : Type} (K : OrderedField F)
    (c1 c2 : F) (hc1_pos : K.lt K.zero c1) (hc12_lt : K.lt c1 c2) :
    (∀ n1 n2 : Nat, n1 < n2 →
      K.lt (K.pow (K.mul c1 c2) (n1 + n2))
           (K.pow (K.mul (K.pow c1 n1) (K.pow c2 n2)) 2) ∧
      ¬ K.le (K.pow (K.mul (K.pow c1 n1) (K.pow c2 n2)) 2)
             (K.pow (K.mul c1 c2) (n1 + n2))) := by
  intro n1 n2 hlt
  have hc1_nn : K.le K.zero c1 := K.le_of_lt _ _ hc1_pos
  have hc2_pos : K.lt K.zero c2 := K.lt_trans _ _ _ hc1_pos hc12_lt
  obtain ⟨d, hd⟩ : ∃ d, n2 = n1 + (d + 1) := ⟨n2 - n1 - 1, by omega⟩
  have hstrict :
      K.lt (K.pow (K.mul c1 c2) (n1 + n2))
           (K.pow (K.mul (K.pow c1 n1) (K.pow c2 n2)) 2) := by
    rw [K.mul_pow (K.pow c1 n1) (K.pow c2 n2) 2, ← K.pow_mul, ← K.pow_mul, hd]
    have hsum : n1 + (n1 + (d + 1)) = 2 * n1 + (d + 1) := by omega
    have hmul2 : (n1 + (d + 1)) * 2 = 2 * n1 + 2 * (d + 1) := by omega
    have h2n1 : n1 * 2 = 2 * n1 := by omega
    rw [hsum, hmul2, h2n1, K.pow_add (K.mul c1 c2) (2 * n1) (d + 1),
        K.pow_add c2 (2 * n1) (2 * (d + 1)), ← K.mul_assoc, ← K.mul_pow]
    have hc12_lt_c2sq : K.lt (K.mul c1 c2) (K.pow c2 2) := by
      rw [K.pow_two]
      exact K.mul_lt_mul_of_pos_right hc2_pos hc12_lt
    have hpow_lt : K.lt (K.pow (K.mul c1 c2) (d + 1)) (K.pow c2 (2 * (d + 1))) := by
      rw [K.pow_mul]
      exact K.pow_lt_pow (K.mul_nonneg _ _ hc1_nn (K.le_of_lt _ _ hc2_pos)) hc12_lt_c2sq (d + 1) (by omega)
    have hbase_pos : K.lt K.zero (K.pow (K.mul c1 c2) (2 * n1)) :=
      K.pow_pos (K.mul_pos hc1_pos hc2_pos) (2 * n1)
    exact K.mul_lt_mul_of_pos_left _ _ _ hbase_pos hpow_lt
  exact ⟨hstrict, K.not_le_of_lt hstrict⟩

/-- Negative Control 3: c_1 = 27/1000, c_2 = 43/1000 FAILS c_1 * c_2 < c^2
    (and fails c_1 * c_2 <= c^2) for c = 4573/136080. -/
theorem neg_ctrl_03_c1_27_c2_43_fails_573 {F : Type} (K : OrderedField F) :
    let c1 := K.div (OrderedField.ofNat K 27) (OrderedField.ofNat K 1000)
    let c2 := K.div (OrderedField.ofNat K 43) (OrderedField.ofNat K 1000)
    K.lt (K.pow (cTarget573 K) 2) (K.mul c1 c2) ∧
    ¬ K.lt (K.mul c1 c2) (K.pow (cTarget573 K) 2) ∧
    ¬ K.le (K.mul c1 c2) (K.pow (cTarget573 K) 2) := by
  dsimp only
  have hgt : K.lt (K.pow (cTarget573 K) 2)
      (K.mul (K.div (OrderedField.ofNat K 27) (OrderedField.ofNat K 1000))
             (K.div (OrderedField.ofNat K 43) (OrderedField.ofNat K 1000))) := by
    unfold cTarget573
    rw [OrderedField.ofNat_div_pow_two K (by omega),
        OrderedField.ofNat_div_mul_div K (by omega) (by omega)]
    exact OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  exact ⟨hgt, fun hlt => K.lt_irrefl _ (K.lt_trans _ _ _ hgt hlt), K.not_le_of_lt hgt⟩

/-- Negative Control 4: A uniform single-step ceiling c_* <= c = 4573/136080
    FAILS at the closing step 429/10000 > 4573/136080. -/
theorem neg_ctrl_04_uniform_single_step_fails_closing {F : Type} (K : OrderedField F) :
    let cClose := K.div (OrderedField.ofNat K 429) (OrderedField.ofNat K 10000)
    K.lt (cTarget573 K) cClose ∧
    ¬ K.le cClose (cTarget573 K) ∧
    (∀ m : Nat, 1 ≤ m → ¬ K.le (K.pow cClose m) (K.pow (cTarget573 K) m)) := by
  dsimp only
  have hlt : K.lt (cTarget573 K) (K.div (OrderedField.ofNat K 429) (OrderedField.ofNat K 10000)) :=
    OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  have hc_nn : K.le K.zero (cTarget573 K) :=
    K.le_of_lt _ _ (OrderedField.ofNat_div_pos K (by omega) (by omega))
  refine ⟨hlt, K.not_le_of_lt hlt, ?_⟩
  intro m hm
  exact K.not_le_of_lt (K.pow_lt_pow hc_nn hlt m hm)

/-- Negative Control 5: Conflating the literal lexicographic half-space count with
    EVEN_ALL's M/2 - 1 = 8k^4 - 1 is FALSE: 127 != 85 (L=8), 647 != 518 (L=12),
    and in fact (k-1)*(B^3+B^2+B+1) < 8*k^4 - 1 for ALL k >= 1. -/
theorem neg_ctrl_05_wrong_halfspace_counts :
    127 ≠ 85 ∧
    647 ≠ 518 ∧
    ((allTorusBlocks 4).filter (lexGtCenter 2)).length ≠ 8 * 2 ^ 4 - 1 ∧
    ((allTorusBlocks 6).filter (lexGtCenter 3)).length ≠ 8 * 3 ^ 4 - 1 ∧
    (∀ k : Nat, 1 ≤ k →
      let B := 2 * k
      (k - 1) * (B ^ 3 + B ^ 2 + B + 1) < 8 * k ^ 4 - 1) := by
  have h11 := thm_11_exact_lex_halfspace_count
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [h11.2.1]; decide
  · rw [h11.2.2.2.1]; decide
  · intro k hk
    dsimp only
    have hp4 : k ^ 4 = k * k * k * k := by simp [Nat.pow_succ]
    have hp3 : (2 * k) ^ 3 = 8 * (k * k * k) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc 2 * k * (2 * k) * (2 * k) = 2 * 2 * 2 * (k * k * k) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 8 * (k * k * k) := rfl
    have hp2 : (2 * k) ^ 2 = 4 * (k * k) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc 2 * k * (2 * k) = 2 * 2 * (k * k) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 4 * (k * k) := rfl
    rw [hp4, hp3, hp2]
    have h1 : (k - 1) * (8 * (k * k * k) + 4 * (k * k) + 2 * k + 1) +
              (4 * (k * k * k) + 2 * (k * k) + k + 1) =
              8 * (k * k * k * k) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        -- Expand both sides in terms of m via simple distributive steps
        have hstep : m * (8 * ((m + 1) * (m + 1) * (m + 1)) + 4 * ((m + 1) * (m + 1)) +
                          2 * (m + 1) + 1) +
                     (4 * ((m + 1) * (m + 1) * (m + 1)) + 2 * ((m + 1) * (m + 1)) + (m + 1) + 1) =
                     8 * ((m + 1) * (m + 1) * (m + 1) * (m + 1)) := by
          have ha : 8 * ((m + 1) * (m + 1) * (m + 1) * (m + 1)) =
                    m * (8 * ((m + 1) * (m + 1) * (m + 1))) + 8 * ((m + 1) * (m + 1) * (m + 1)) := by
            have := Nat.add_mul m 1 (8 * ((m + 1) * (m + 1) * (m + 1)))
            rw [Nat.one_mul] at this
            calc 8 * ((m + 1) * (m + 1) * (m + 1) * (m + 1))
                = (m + 1) * (8 * ((m + 1) * (m + 1) * (m + 1))) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm]
              _ = m * (8 * ((m + 1) * (m + 1) * (m + 1))) + 8 * ((m + 1) * (m + 1) * (m + 1)) := this
          have hb : 4 * ((m + 1) * (m + 1) * (m + 1)) =
                    m * (4 * ((m + 1) * (m + 1))) + 4 * ((m + 1) * (m + 1)) := by
            have := Nat.add_mul m 1 (4 * ((m + 1) * (m + 1)))
            rw [Nat.one_mul] at this
            calc 4 * ((m + 1) * (m + 1) * (m + 1))
                = (m + 1) * (4 * ((m + 1) * (m + 1))) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm]
              _ = m * (4 * ((m + 1) * (m + 1))) + 4 * ((m + 1) * (m + 1)) := this
          have hc : 2 * ((m + 1) * (m + 1)) = m * (2 * (m + 1)) + 2 * (m + 1) := by
            have := Nat.add_mul m 1 (2 * (m + 1))
            rw [Nat.one_mul] at this
            calc 2 * ((m + 1) * (m + 1))
                = (m + 1) * (2 * (m + 1)) := by
                    simp only [Nat.mul_assoc, Nat.mul_comm]
              _ = m * (2 * (m + 1)) + 2 * (m + 1) := this
          rw [ha, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        exact hstep
    have hpos : 4 * (k * k * k) + 2 * (k * k) + k + 1 ≥ 2 := by
      have : k * k ≥ 1 := Nat.mul_pos hk hk
      have : k * k * k ≥ 1 := Nat.mul_pos this hk
      omega
    omega

/-- Closed-cell boundary predicate d[0,2]^4 (equals links frozen by all odd face neighbors). -/
def onClosedCellBoundary (l : LinkZ) : Bool :=
  (l.dir != 0 && (l.base.x0 == 0 || l.base.x0 == 2)) ||
  (l.dir != 1 && (l.base.x1 == 0 || l.base.x1 == 2)) ||
  (l.dir != 2 && (l.base.x2 == 0 || l.base.x2 == 2)) ||
  (l.dir != 3 && (l.base.x3 == 0 || l.base.x3 == 2))

/-- Negative Control 6: Including the 8 odd face neighbors on the periodic torus
    freezes 72 of 96 owned plaquettes of B_0^96 completely (72 != 0), in stark
    contrast to EVEN \ {0} which freezes 0 of 96 owned plaquettes! -/
theorem neg_ctrl_06_odd_face_neighbors_freeze_72_plaquettes :
    (b0Plaqs.filter (fun p => (plaqLinks p).all onClosedCellBoundary)).length = 72 ∧
    (b0Plaqs.filter (fun p => (plaqLinks p).all onClosedCellBoundary)).length ≠ 0 ∧
    (b0Plaqs.filter (fun p => (plaqLinks p).all inEvenSharedLink)).length = 0 := by
  decide +kernel

/-- Negative Control 7: Uncompensated Phase 2 alone (35/1000 > 4573/136080)
    FAILS the #573 target c = 4573/136080. -/
theorem neg_ctrl_07_uncompensated_phase2_35_fails_c {F : Type} (K : OrderedField F) :
    let cPhase2 := K.div (OrderedField.ofNat K 35) (OrderedField.ofNat K 1000)
    K.lt (cTarget573 K) cPhase2 ∧
    ¬ K.le cPhase2 (cTarget573 K) := by
  dsimp only
  have hlt : K.lt (cTarget573 K) (K.div (OrderedField.ofNat K 35) (OrderedField.ofNat K 1000)) :=
    OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  exact ⟨hlt, K.not_le_of_lt hlt⟩

/-- Negative Control 8: Explicit finite probability countermodel (weights 1, 49, 40, 10;
    total 100) showing that an endpoint bound Pr(E_0 | E_1 ∩ E_2) = 1/50 < cTarget573
    does NOT logically entail the intermediate-subset bound Pr(E_0 | E_1) <= cTarget573
    (since Pr(E_0 | E_1) = 41/90 > cTarget573 > 1/50). -/
theorem neg_ctrl_08_endpoint_does_not_entail_intermediate_subset {F : Type} (K : OrderedField F) :
    let w0 := OrderedField.ofNat K 1   -- (E_0=T, E_1=T, E_2=T)
    let w1 := OrderedField.ofNat K 49  -- (E_0=F, E_1=T, E_2=T)
    let w2 := OrderedField.ofNat K 40  -- (E_0=T, E_1=T, E_2=F)
    let w3 := OrderedField.ofNat K 10  -- (E_0=F, E_1=F, E_2=F)
    let prEndpoint := K.div w0 (K.add w0 w1)
    let prMid := K.div (K.add w0 w2) (K.add (K.add w0 w1) w2)
    K.add (K.add (K.add w0 w1) w2) w3 = OrderedField.ofNat K 100 ∧
    prEndpoint = K.div (OrderedField.ofNat K 1) (OrderedField.ofNat K 50) ∧
    prMid = K.div (OrderedField.ofNat K 41) (OrderedField.ofNat K 90) ∧
    K.lt prEndpoint (cTarget573 K) ∧
    K.lt (cTarget573 K) prMid ∧
    ¬ K.le prMid (cTarget573 K) := by
  dsimp only
  have htot : K.add (K.add (K.add (OrderedField.ofNat K 1) (OrderedField.ofNat K 49))
              (OrderedField.ofNat K 40)) (OrderedField.ofNat K 10) = OrderedField.ofNat K 100 := by
    rw [← OrderedField.ofNat_add, ← OrderedField.ofNat_add, ← OrderedField.ofNat_add]
  have hend : K.div (OrderedField.ofNat K 1) (K.add (OrderedField.ofNat K 1) (OrderedField.ofNat K 49)) =
      K.div (OrderedField.ofNat K 1) (OrderedField.ofNat K 50) := by
    rw [← OrderedField.ofNat_add]
  have hmid : K.div (K.add (OrderedField.ofNat K 1) (OrderedField.ofNat K 40))
      (K.add (K.add (OrderedField.ofNat K 1) (OrderedField.ofNat K 49)) (OrderedField.ofNat K 40)) =
      K.div (OrderedField.ofNat K 41) (OrderedField.ofNat K 90) := by
    rw [← OrderedField.ofNat_add, ← OrderedField.ofNat_add, ← OrderedField.ofNat_add]
  have hlt1 : K.lt (K.div (OrderedField.ofNat K 1) (OrderedField.ofNat K 50)) (cTarget573 K) :=
    OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  have hlt2 : K.lt (cTarget573 K) (K.div (OrderedField.ofNat K 41) (OrderedField.ofNat K 90)) :=
    OrderedField.ofNat_div_lt K (by omega) (by omega) (by decide)
  refine ⟨htot, hend, hmid, ?_, ?_, ?_⟩
  · rw [hend]; exact hlt1
  · rw [hmid]; exact hlt2
  · rw [hmid]; exact K.not_le_of_lt hlt2

end Su3Beta6BipartitePeelingLaw

-- =========================================================================
-- AXIOM AUDIT: Confirm EVERY theorem uses only [] or subset of
-- {propext, Classical.choice, Quot.sound} (0 sorry, 0 native_decide).
-- =========================================================================

#print axioms Su3Beta6BipartitePeelingLaw.thm_01_bipartite_parity_partition
#print axioms Su3Beta6BipartitePeelingLaw.thm_02_universal_bipartite_peeling_ineq
#print axioms Su3Beta6BipartitePeelingLaw.thm_03_bipartite_573_sufficiency
#print axioms Su3Beta6BipartitePeelingLaw.thm_04_exact_threshold_instantiations
#print axioms Su3Beta6BipartitePeelingLaw.thm_05_exact_3way_thermodynamic_closure
#print axioms Su3Beta6BipartitePeelingLaw.thm_06_same_parity_zero_face_neighbors
#print axioms Su3Beta6BipartitePeelingLaw.thm_07_exact_12_even_neighbors_72_shared_88_free
#print axioms Su3Beta6BipartitePeelingLaw.thm_08_zero_seam_l_own_disjoint_from_even
#print axioms Su3Beta6BipartitePeelingLaw.thm_09_exact_even_plaquette_split_42_36_18
#print axioms Su3Beta6BipartitePeelingLaw.su3_haar_q_cert
#print axioms Su3Beta6BipartitePeelingLaw.thm_10_phase1_zero_seam_64step_extension
#print axioms Su3Beta6BipartitePeelingLaw.thm_11_exact_lex_halfspace_count
#print axioms Su3Beta6BipartitePeelingLaw.thm_12_subset_uniformity_hypothesis_gap
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_01_odd_torus_B3_non_bipartite
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_02_smaller_class_first_breaks_bound
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_03_c1_27_c2_43_fails_573
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_04_uniform_single_step_fails_closing
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_05_wrong_halfspace_counts
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_06_odd_face_neighbors_freeze_72_plaquettes
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_07_uncompensated_phase2_35_fails_c
#print axioms Su3Beta6BipartitePeelingLaw.neg_ctrl_08_endpoint_does_not_entail_intermediate_subset
